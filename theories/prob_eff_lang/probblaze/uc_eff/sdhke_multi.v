(* The signed Diffie-Hellman key exchange of [sdhke.v] with many sessions
   under one pair of long-term keys.

   In [sdhke.v] every instance of the world generates its own signature
   keys and runs one session, so a signed message from one session never
   verifies in another.  Here the long-term keys are generated once per
   world and the environment starts any number of sessions of each role.
   This is the setting in which the third message matters: without it, a
   signed msg1 from one session can be replayed to the responder in
   another.

   The roles and the libraries are those of [sdhke.v], unchanged:
   * [SIG_LIB_real] generates the keys when the world is created, so they
     are shared by all sessions;
   * [DH_LIB_real] samples a fresh nonce per call, so per session.
   What changes is the network and the ports.  As [main] in the OCaml
   code, the environment gives each session its own connection: a port
   takes the session's [send] and [recv] and runs the session over them
   to completion, returning the key or NONE on an error.  Each port is
   unrestricted, and each call is a new session.  The world takes from
   the adversary only what it needs once: publishing the verification
   keys.  The real world has no session ids.

   The adversary decides which sessions talk to each other: msg1 is
   unsigned, so it may route one initiator session's message to any
   responder session.  The ideal functionality therefore lets the
   simulator name, for each responder session that succeeds, the
   initiator session that is its partner; each initiator session is a
   partner at most once.  To name them, [F_KE_MULTI] numbers its sessions
   (a handle internal to the ideal world) and passes the number to the
   simulator with the session's connection.

   The simulator runs the real world with ideal signatures, as in
   [sdhke.v], each session over its own connection, which it watches: the
   first message an initiator session sends gives its half key, recorded
   in [owner]; the first message a responder session receives gives the
   half key it uses, so its partner is that key's owner.

   [owner] is a table kept as a closure in a reference, read with [let:]
   before use, so that a pure step of both programs follows the read: the
   typings need that step to use the table's type.

   The environment is not limited in the number of sessions it starts,
   but a bound depends on that number: two initiator sessions may draw
   the same half key.  [QB q] counts the sessions of both roles and
   refuses any after the first [q], in the real and the ideal world alike.
   It is a modelling device, not part of the protocol: an environment that
   starts at most [q] sessions sees the same with and without it.  The
   statement is about [QB q ⊳ REAL_SDH_M] and [QB q ⊳ IDEAL_SDH_M].

   The typings are in sdhke_multi_typing.v.  The security statement
   ([sdh_multi_secure], at the end; proved in sdhke_multi_hop4.v, for a
   group of prime order) bounds the advantage by
   * two ε_sigm terms, as in [sdhke.v]: the long-term keys are shared by
     all sessions, and SIGM allows many signatures per key;
   * one DDH term: [DH_LIB_rr] makes every half key and every shared
     secret from a single DDH triple, rerandomised per session;
   * a statistical term in [q] ([ε_stat]): a responder's secret on a
     half key that an initiator makes only later, and the cases where the
     rerandomisation is not a bijection.

   Plan of the proof, as in [sdhke.v], with [W dh sg := QB q ⊳ WORLD_M dh sg]:

     REAL_SDH_Q q = W DH_LIB_real SIG_LIB_real
     ≈ W DH_LIB_real (Sig SIGM_real SIGM_real)        library step
     ≤ W DH_LIB_real (Sig SIGM_ideal SIGM_real)       ε_sigm (RED_SIG_A_M q A)
     ≤ W DH_LIB_real (Sig SIGM_ideal SIGM_ideal)      ε_sigm (RED_SIG_B_M q A)
     ≤ W (DH_LIB_rr DH_real) (Sig SIGM_ideal SIGM_ideal)
          q * q / N (sdhke_multi_rr_step.v): on a real triple every half
          key is uniform and every shared secret is right, for the
          halves that the ideal signatures let a party use
     ≤ W (DH_LIB_rr DH_rand) (Sig SIGM_ideal SIGM_ideal)
          DDH: advantage (RED_DDH_M q A) DH_real DH_rand #true
     ≤ IDEAL_SDH_Q q
          (q * (2 * q + 1) + 1) / N, in three steps: a lazy left world
          (sdhke_multi_lazy_left.v, exact), the bad events of the
          rerandomisation (sdhke_multi_ideal_step.v), a lazy ideal
          functionality (sdhke_multi_lazy_ideal.v, exact) *)

From clutch.prob_eff_lang.probblaze Require Export notation valgroup.
From clutch.prob_eff_lang.probblaze Require Import class_instances.
From clutch.prob_eff_lang.probblaze Require Import logic adequacy sem_def sem_types sem_row sem_judgement.
From iris.bi Require Import monpred.
From clutch.prob_eff_lang.probblaze.uc Require Import advantage.
From clutch.prob_eff_lang.probblaze.examples.dhke Require Import dhke_def.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules sig sigm sdhke.
From Stdlib Require Import Reals.

Import valgroup_notation.

Section multi.
  Context `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  #[local] Notation n := (S n'').

  (* ================================================================ *)
  (* The real world                                                    *)
  (* ================================================================ *)

  (* Each party's library for a session, from the shared libraries and the
     session's connection.  As [WIRING], but the network comes per session. *)
  Definition WIRING_M : val :=
    λ: "libs",
      let, ("dhs", "rest") := "libs" in
      let, ("sigs", "msgs") := "rest" in
      let, ("dhA", "dhB") := "dhs" in
      let, ("sigA", "sigB") := "sigs" in
      let, ("msgA", "msgB") := "msgs" in
      (λ: "net", let, ("send", "recv") := "net" in ("dhA", "sigA", "msgA", "send", "recv"),
       λ: "net", let, ("send", "recv") := "net" in ("dhB", "sigB", "msgB", "send", "recv")).

  (* A session of a role: the role on the session's library, run. *)
  Definition ROLES_M : val :=
    λ: "libs",
      let, ("libA", "libB") := "libs" in
      (λ: "net", INITIATOR ("libA" "net") #()%V,
       λ: "net", RESPONDER ("libB" "net") #()%V).

  (* A world for a DH library and a signature library. *)
  Definition WORLD_M (dh sg : val) : val :=
    (ROLES_M ⊳ (WIRING_M ⊳ (dh ⊗ (sg ⊗ MSG_LIB))))%md.

  Definition REAL_SDH_M : val := WORLD_M DH_LIB_real SIG_LIB_real.

  (* ================================================================ *)
  (* The ideal world                                                   *)
  (* ================================================================ *)

  (* Key exchange with many sessions.  The sessions of each role are
     numbered.  An initiator session samples its key when it starts and
     stores it before [run_a], since a responder may finish inside the
     initiator's run.  A responder session gets the key of the initiator
     session the adversary names as its partner, if that session has
     started and has not been a partner before.  The adversary gets each
     session's number and connection. *)
  Definition F_KE_MULTI : val :=
    λ: "adv",
      let, ("run_a", "run_b") := "adv" in
      let: "cA" := ref #0 in
      let: "cB" := ref #0 in
      let: "keys" := ref (λ: <>, NONE) in        (* session ↦ key *)
      let: "used" := ref (λ: <>, #false) in      (* already a partner *)
      (λ: "net",
         let: "i" := !"cA" in
         "cA" <- "i" + #1;;
         let: "key" := g^(rand #n) in
         let: "ks" := !"keys" in
         "keys" <- (λ: "i'", if: "i'" = "i" then SOME "key" else "ks" "i'");;
         if: "run_a" ("i", "net") then SOME "key" else NONE,
       λ: "net",
         let: "j" := !"cB" in
         "cB" <- "j" + #1;;
         match: "run_b" ("j", "net") with
           NONE => NONE
         | SOME "i" =>
             let: "us" := !"used" in
             if: "us" "i" then NONE
             else
               "used" <- (λ: "i'", ("i'" = "i") || ("us" "i'"));;
               let: "ks" := !"keys" in
               "ks" "i"
         end).

  (* The simulator's world: the real world with ideal signatures. *)
  Definition S_WORLD_M : val := WORLD_M DH_LIB_real (SIG_LIB SIGM_ideal SIGM_ideal).

  (* The simulator.  [run_a (i, net)] runs an initiator session over [net],
     recording the half key of its first message as owned by [i], and
     reports whether the session got a key.  [run_b (j, net)] runs a
     responder session over [net], keeping the half key of the first
     message it receives, and if the session got a key names that half
     key's owner. *)
  Definition S_SDH_M : val :=
    λ: "libadv",
      let, ("pA", "pB") := S_WORLD_M "libadv" in
      let: "owner" := ref (λ: <>, NONE) in       (* half key ↦ session *)
      (λ: "in",
         let, ("i", "net") := "in" in
         let, ("send", "recv") := "net" in
         let: "first" := ref #true in
         let: "send'" := λ: "b",
           (if: !"first" then
              "first" <- #false;;
              match: unmarshal_msg1 "b" with
                NONE => #()%V
              | SOME "x" =>
                  let: "o" := !"owner" in
                  "owner" <- (λ: "x'", if: veq "x'" "x" then SOME "i" else "o" "x'")
              end
            else #()%V);;
           "send" "b" in
         match: "pA" ("send'", "recv") with NONE => #false | SOME <> => #true end,
       λ: "in",
         let, ("j", "net") := "in" in
         let, ("send", "recv") := "net" in
         let: "got" := ref #false in
         let: "half" := ref NONE in
         let: "recv'" := λ: <>,
           let: "b" := "recv" #()%V in
           (if: !"got" then #()%V
            else
              "got" <- #true;;
              match: unmarshal_msg1 "b" with
                NONE => #()%V
              | SOME "x" => "half" <- SOME "x"
              end);;
           "b" in
         match: "pB" ("send", "recv'") with
           NONE => NONE
         | SOME <> =>
             match: !"half" with
               NONE => NONE
             | SOME "x" => let: "o" := !"owner" in "o" "x"
             end
         end).

  Definition IDEAL_SDH_M : val := (F_KE_MULTI ⊳ S_SDH_M)%md.

  (* ================================================================ *)
  (* At most q sessions                                                *)
  (* ================================================================ *)

  (* The ports, refusing any session after the first [q] of both roles
     together.  A modelling device: the protocol does not count. *)
  Definition QB (q : nat) : val :=
    λ: "ports",
      let, ("pA", "pB") := "ports" in
      let: "used" := ref #0 in
      let: "start" := λ: "p" "net",
        let: "u" := !"used" in
        if: "u" < #(Z.of_nat q) then "used" <- "u" + #1;; "p" "net"
        else NONE in
      ("start" "pA", "start" "pB").

  Definition REAL_SDH_Q (q : nat) : val := (QB q ⊳ REAL_SDH_M)%md.
  Definition IDEAL_SDH_Q (q : nat) : val := (QB q ⊳ IDEAL_SDH_M)%md.

  (* ================================================================ *)
  (* The reductions                                                    *)
  (* ================================================================ *)

  (* The DH library on one DDH triple (A, B, C) = (g^a, g^b, g^c), for
     every session of both roles.  A nonce is the session's index.
     Initiator session i draws r, s and has the half key X = A^r g^s;
     responder session j draws t, u and has Y = B^t g^u.  The shared
     secret of X and Y is C^(rt) A^(ru) B^(st) g^(su), which is
     g^((ar+s)(bt+u)) when c = ab.  A half key that no session of the
     other role made gives itself (never output, see the plan). *)
  (* The shared secret of two exponent pairs. *)
  Definition rr_key : val :=
    λ: "ga" "gb" "gc" "rs" "tu",
      let, ("r", "s") := "rs" in
      let, ("t", "u") := "tu" in
      ("gc" ^ ("r" * "t")) · (("ga" ^ ("r" * "u")) · (("gb" ^ ("s" * "t")) · (g ^ ("s" * "u")))).
  (* A new session: its index from the counter [c], its exponents in [n]. *)
  Definition rr_fresh : val :=
    λ: "c" "n",
      let: "i" := !"c" in
      "c" <- "i" + #1;;
      let: "a" := rand #n in
      let: "b" := rand #n in
      let: "ns" := !"n" in
      "n" <- (λ: "i'", if: "i'" = "i" then SOME ("a", "b") else "ns" "i'");;
      "i".
  (* Session [i]'s half key over [base], registered in [h]. *)
  Definition rr_half : val :=
    λ: "n" "h" "base" "i",
      let: "ns" := !"n" in
      match: "ns" "i" with
        NONE => g
      | SOME "ab" =>
          let, ("a", "b") := "ab" in
          let: "x" := ("base" ^ "a") · (g ^ "b") in
          let: "hs" := !"h" in
          "h" <- (λ: "x'", if: veq "x'" "x" then SOME "ab" else "hs" "x'");;
          "x"
      end.
  (* Session [i]'s secret with the half key [y], looked up in [h']. *)
  Definition rr_secret : val :=
    λ: "ga" "gb" "gc" "n" "h'" "mine_first" "i" "y",
      let: "ns" := !"n" in
      let: "hs" := !"h'" in
      match: "ns" "i" with
        NONE => "y"
      | SOME "mine" =>
          match: "hs" "y" with
            NONE => "y"
          | SOME "theirs" =>
              if: "mine_first" then rr_key "ga" "gb" "gc" "mine" "theirs"
              else rr_key "ga" "gb" "gc" "theirs" "mine"
          end
      end.

  Definition DH_LIB_rr_body (d : expr) : expr :=
    let, ("ga", "gb", "gc") := d #()%V in
    let: "cA" := ref #0 in
    let: "cB" := ref #0 in
    let: "nA" := ref (λ: <>, NONE) in          (* i ↦ (r, s) *)
    let: "nB" := ref (λ: <>, NONE) in          (* j ↦ (t, u) *)
    let: "hA" := ref (λ: <>, NONE) in          (* X ↦ (r, s) *)
    let: "hB" := ref (λ: <>, NONE) in          (* Y ↦ (t, u) *)
    ((λ: <>, rr_fresh "cA" "nA",
      λ: "i", rr_half "nA" "hA" "ga" "i",
      λ: "i" "y", rr_secret "ga" "gb" "gc" "nA" "hB" #true "i" "y"),
     (λ: <>, rr_fresh "cB" "nB",
      λ: "i", rr_half "nB" "hB" "gb" "i",
      λ: "i" "y", rr_secret "ga" "gb" "gc" "nB" "hA" #false "i" "y")).
  Definition DH_LIB_rr (d : val) : val := (λ: <>, DH_LIB_rr_body d)%V.
  Definition DH_LIB_rr_app : val := (λ: "d" <>, DH_LIB_rr_body "d")%V.

  (* The bounded world as a program over its two libraries. *)
  Definition WORLD_Q_app (q : nat) : val :=
    λ: "dh" "sg",
      comp_app (QB q)
        (comp_app ROLES_M (comp_app WIRING_M (tens_app "dh" (tens_app "sg" MSG_LIB)))).

  (* The environment with the rest of the world around the challenger:
     A's signatures, then B's, then the DDH triple. *)
  Definition RED_SIG_A_M (q : nat) (A : val) : val :=
    λ: "v", A (WORLD_Q_app q DH_LIB_real (SIG_LIB_app "v" SIGM_real)).
  Definition RED_SIG_B_M (q : nat) (A : val) : val :=
    λ: "v", A (WORLD_Q_app q DH_LIB_real (SIG_LIB_app SIGM_ideal "v")).
  Definition RED_DDH_M (q : nat) (A : val) : val :=
    λ: "v", A (WORLD_Q_app q (DH_LIB_rr_app "v") (SIG_LIB SIGM_ideal SIGM_ideal)).
End multi.

(* ================================================================== *)
(* Interfaces                                                          *)
(* ================================================================== *)

Section types.
  Context `{!probblazeRGS Σ} `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.

  (* What the world takes from the adversary once: publishing the
     verification keys (the libraries' interface). *)
  Definition SDHAdvM : sem_row Σ → sem_ty Σ := IProd NoAdv (IProd VKPub NoAdv).

  (* The ports: each call is a new session over the connection it is
     given ([NetP], as in [sdhke.v]), which returns the key or an error.
     Unrestricted, at the one-shot row. *)
  Definition KEPortM (θ : sem_row Σ) : sem_ty Σ := (NetP θ -{ ¡ θ }-> Option 𝔾)%T.
  Definition KEPortsM : sem_row Σ → sem_ty Σ := IProd KEPortM KEPortM.

  (* The ideal side's adversarial interface: run initiator session [i]
     over a connection and say whether it succeeded; run responder session
     [j] over a connection and name its partner, if it succeeded. *)
  Definition KEAdvM (θ : sem_row Σ) : sem_ty Σ :=
    (((ℤ × NetP θ) -{ ¡ θ }-> 𝔹) × ((ℤ × NetP θ) -{ ¡ θ }-> Option ℤ))%T.

  (* Typings (proved in sdhke_multi_typing.v):
       WORLD_M dh sg : Mod SDHAdvM KEPortsM,   F_KE_MULTI : Mod KEAdvM KEPortsM,
       S_SDH_M : Mod SDHAdvM KEAdvM,           QB q : Mod KEPortsM KEPortsM,
     so REAL_SDH_M, IDEAL_SDH_M, REAL_SDH_Q q, IDEAL_SDH_Q q : Mod SDHAdvM KEPortsM. *)
End types.

(* ================================================================== *)
(* The security statement                                              *)
(* ================================================================== *)

(* The statistical term for [q] sessions in a group of order [N]:
   [q * q / N] for the step to [DH_LIB_rr DH_real] (a responder computes
   its secret on a half key that an initiator may make later:
   sdhke_multi_rr_step.v), and [(q * (2 * q + 1) + 1) / N] for the step
   to the ideal world (sdhke_multi_ideal_step.v): per session, a fresh
   half key that collides with one already made or received (2 * q), a
   zero rerandomisation exponent (1), and once a zero exponent [d]. *)
Definition ε_stat {vg : val_group} {vgg : @val_group_generator vg} (q : nat) : R :=
  (INR (3 * q * q + q + 1) / INR (S (S n'')))%R.

(* An environment that instantiates the bounded world once tells the real
   from the ideal world with at most two forging advantages, a DDH
   advantage and the statistical term.  The environment is typed at
   [ModA]: the statistical term is paid in error credits, which a world
   instantiated many times cannot share. *)
Definition sdh_multi_secure `{!probblazeRGpreS Σ} `{WIRE} `{SIGM_scheme}
    {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg} : Prop :=
  ∀ (q : nat) (A : val),
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (ModA SDHAdvM KEPortsM → 𝔹)%T) →
    (advantage A (REAL_SDH_Q q) (IDEAL_SDH_Q q) #true
       <= ε_sigm (RED_SIG_A_M q A) + ε_sigm (RED_SIG_B_M q A)
          + advantage (RED_DDH_M q A) DH_real DH_rand #true
          + ε_stat q)%R.
