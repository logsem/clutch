(* A variant of the signed Diffie-Hellman key exchange of [sdhke.v] in
   which the initiator signs its first message instead of its last:

     msg1 = sign_A (2|A|B|X)       A → B
     msg2 = sign_B (0|B|A|X|Y)     B → A
     msg3 = (1|A|B|Y|X)            A → B, unsigned
     key  = g^(xy)

   The roles follow [INITIATOR] and [RESPONDER] of [sdhke.v] line by line;
   only the signing moves:
   * the initiator signs the marshalled msg1 with [sign] and sends msg3 as
     its marshalled data, without a signature;
   * the responder opens msg1 under the initiator's key with [open_]
     before unmarshalling it and checking its ids, and unmarshals msg3
     directly.
   msg1 carries the ids, as in messages.ml of signed-msg1 ([WIRE1]).

   The responder's run carries no value of its own that the initiator
   signs, so nothing ties a signed msg1 to one responder session.  This
   variant is not expected to realise [F_KE_MULTI] with many sessions
   under one pair of long-term keys (see [sdhke_multi.v]).

   The DH and signature libraries, the wiring, the ports, [QB] and the
   ideal world are those of [sdhke_multi.v], unchanged; the roles and the
   marshalling library ([MSG_LIB_S1], for msg1) differ.

   [REPLAY_H] is an environment, following bin/multi.ml of signed-msg1:
   one initiator session runs honestly with a first responder session,
   and its msg1 is replayed to a second one; it checks that the
   initiator and both responders return a key.  The
   result, [replay_real]: in the real world of this variant it returns
   [true] with probability [1], so one initiator session is the partner
   of two responder sessions.  [F_KE_MULTI] allows at most one responder
   partner per initiator session, which is why the variant is not
   expected to realise it; that no simulator makes up for this is not
   proved here. *)

From iris.proofmode Require Import base proofmode classes environments.
From iris.base_logic.lib Require Import na_invariants.
From iris.bi Require Import monpred.
From iris.proofmode Require Import monpred.
From clutch Require Import stdpp_ext.
From clutch.prob_eff_lang.probblaze Require Export notation valgroup.
From clutch.prob_eff_lang.probblaze Require Import primitive_laws proofmode.
From clutch.prob_eff_lang.probblaze Require Import spec_rules spec_ra class_instances tactics.
From clutch.prob_eff_lang.probblaze Require Import metatheory semantics logic adequacy mode.
From clutch.prob_eff_lang.probblaze Require Import sem_def sem_types sem_row sem_sig sem_env sem_judgement compatibility.
From clutch.prob_eff_lang.probblaze.uc Require Import advantage.
From Stdlib Require Import Reals Lra.
From clutch.prob_eff_lang.probblaze.examples.dhke Require Import dhke_def.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules sig sigm sdhke sdhke_multi.

Import valgroup_notation.
Import valgroup_tactics.

#[local] Set Default Proof Using "All".

(* msg1 of this variant: (tag 2 | id_a | id_b | X), as messages.ml of
   signed-msg1; msg2 and msg3 are those of [WIRE].  [marshal_msg1i] and
   [unmarshal_msg1i] are the functions, [WIRE1_model] their model. *)
Class WIRE1 := {
  marshal_msg1i : val;  unmarshal_msg1i : val;   (* ℤ × ℤ × 𝔾 ↔ bytes, tag 2 *)
}.

#[local] Notation G := (fingroup.FinGroup.sort vgG).
Definition Msg1 `{vg : val_group} : Type := (Z * Z * G)%type.
Definition msg1_val `{vg : val_group} (m : Msg1) : val :=
  let '(a, b, x) := m in (#a, #b, vgval x)%V.

Class WIRE1_model `{WIRE} `{WIRE1} {vg : val_group} := {
  enc_msg1i : Msg1 → val;  dec_msg1i : val → option Msg1;
  enc_msg1i_ok m : bytes_ok (enc_msg1i m);
  dec_enc_msg1i m : dec_msg1i (enc_msg1i m) = Some m;
}.

Section s1.
  Context `{WIRE} `{WIRE1} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.

  (* ================================================================ *)
  (* The roles                                                         *)
  (* ================================================================ *)

  (* The initiator: msg1 signed, msg3 sent as plain data. *)
  Definition INITIATOR_S1 : val :=
    λ: "lib",
      let, ("dh", "sig", "msg", "send", "recv") := "lib" in
      let, ("create_nonce", "dh_exp", "dh_shared_secret") := "dh" in
      let, ("setup", "sign", "open_") := "sig" in
      let, ("marshal_msg1", "unmarshal_msg1", "marshal_msg2", "unmarshal_msg2",
            "marshal_msg3", "unmarshal_msg3") := "msg" in

      let: "send_msg1" := λ: "i" "x_half",
        let, ("id_a", "id_b", "sk_a", "pk_b") := "i" in
        let: "msg1_data" := "marshal_msg1" ("id_a", "id_b", "x_half") in
        let: "signed_msg1" := "sign" "msg1_data" "sk_a" in
        "send" "signed_msg1" in

      let: "recv_msg2" := λ: "i" "x_half",
        let, ("id_a", "id_b", "sk_a", "pk_b") := "i" in
        let: "signed_msg2" := "recv" #()%V in
        let:m "msg2_data" := "open_" "signed_msg2" "pk_b" in
        let:m "msg2" := "unmarshal_msg2" "msg2_data" in
        let, ("msg2_id_a", "msg2_id_b", "msg2_x", "msg2_y") := "msg2" in
        if: ("msg2_id_a" ≠ "id_a") || ("msg2_id_b" ≠ "id_b") then
          NONE                                   (* "IDs in msg2 do not match" *)
        else if: ~ (veq "x_half" "msg2_x") then
          NONE                                   (* "Received X does not match" *)
        else SOME "msg2_y" in

      let: "send_msg3" := λ: "i" "x_half" "y_half",
        let, ("id_a", "id_b", "sk_a", "pk_b") := "i" in
        let: "msg3_data" := "marshal_msg3" ("id_a", "id_b", "x_half", "y_half") in
        "send" "msg3_data" in

      (* run *)
      λ: <>,
        let, ("id_a", "id_b", "sk_a", "pk_b") := "setup" #()%V in
        let: "i" := ("id_a", "id_b", "sk_a", "pk_b") in
        let: "x" := "create_nonce" #()%V in
        let: "x_half" := "dh_exp" "x" in
        "send_msg1" "i" "x_half";;
        let:m "y_half" := "recv_msg2" "i" "x_half" in
        let: "shared_secret" := "dh_shared_secret" "x" "y_half" in
        "send_msg3" "i" "x_half" "y_half";;
        SOME "shared_secret".

  (* The responder: msg1 opened under the initiator's key, msg3 taken as
     plain data. *)
  Definition RESPONDER_S1 : val :=
    λ: "lib",
      let, ("dh", "sig", "msg", "send", "recv") := "lib" in
      let, ("create_nonce", "dh_exp", "dh_shared_secret") := "dh" in
      let, ("setup", "sign", "open_") := "sig" in
      let, ("marshal_msg1", "unmarshal_msg1", "marshal_msg2", "unmarshal_msg2",
            "marshal_msg3", "unmarshal_msg3") := "msg" in

      let: "recv_msg1" := λ: "r",
        let, ("id_a", "id_b", "sk_b", "pk_a") := "r" in
        let: "signed_msg1" := "recv" #()%V in
        let:m "msg1_data" := "open_" "signed_msg1" "pk_a" in
        let:m "msg1" := "unmarshal_msg1" "msg1_data" in
        let, ("msg1_id_a", "msg1_id_b", "msg1_x") := "msg1" in
        if: ("msg1_id_a" ≠ "id_a") || ("msg1_id_b" ≠ "id_b") then
          NONE                                   (* "IDs in msg1 do not match" *)
        else SOME "msg1_x" in

      let: "send_msg2" := λ: "r" "y_half" "x_half",
        let, ("id_a", "id_b", "sk_b", "pk_a") := "r" in
        let: "msg2_data" := "marshal_msg2" ("id_a", "id_b", "x_half", "y_half") in
        let: "signed_msg2" := "sign" "msg2_data" "sk_b" in
        "send" "signed_msg2" in

      let: "recv_msg3" := λ: <>,
        let: "msg3_data" := "recv" #()%V in
        "unmarshal_msg3" "msg3_data" in

      (* run *)
      λ: <>,
        let, ("id_a", "id_b", "sk_b", "pk_a") := "setup" #()%V in
        let: "r" := ("id_a", "id_b", "sk_b", "pk_a") in
        let:m "x_half" := "recv_msg1" "r" in
        let: "y" := "create_nonce" #()%V in
        let: "y_half" := "dh_exp" "y" in
        let: "shared_secret" := "dh_shared_secret" "y" "x_half" in
        "send_msg2" "r" "y_half" "x_half";;
        let:m "msg3" := "recv_msg3" #()%V in
        let, ("msg3_id_a", "msg3_id_b", "msg3_x", "msg3_y") := "msg3" in
        if: ("msg3_id_a" ≠ "id_a") || ("msg3_id_b" ≠ "id_b") then
          NONE                                   (* "IDs in msg3 do not match" *)
        else if: ~ (veq "x_half" "msg3_x") then
          NONE                                   (* "Received X does not match" *)
        else if: ~ (veq "y_half" "msg3_y") then
          NONE                                   (* "Received Y does not match" *)
        else SOME "shared_secret".

  (* ================================================================ *)
  (* The worlds, as in [sdhke_multi.v]                                 *)
  (* ================================================================ *)

  (* A session of a role: the role on the session's library, run. *)
  Definition ROLES_M_S1 : val :=
    λ: "libs",
      let, ("libA", "libB") := "libs" in
      (λ: "net", INITIATOR_S1 ("libA" "net") #()%V,
       λ: "net", RESPONDER_S1 ("libB" "net") #()%V).

  (* messages.ml of the variant: msg1 with the ids. *)
  Definition MSG_LIB_S1 : val :=
    λ: <>,
      let: "msg" := (marshal_msg1i, unmarshal_msg1i, marshal_msg2, unmarshal_msg2,
                     marshal_msg3, unmarshal_msg3) in
      ("msg", "msg").

  Definition WORLD_M_S1 (dh sg : val) : val :=
    (ROLES_M_S1 ⊳ (WIRING_M ⊳ (dh ⊗ (sg ⊗ MSG_LIB_S1))))%md.

  Definition REAL_SDH_S1_M : val := WORLD_M_S1 DH_LIB_real SIG_LIB_real.
  Definition REAL_SDH_S1_Q (q : nat) : val := (QB q ⊳ REAL_SDH_S1_M)%md.

  (* ================================================================ *)
  (* The distinguisher                                                 *)
  (* ================================================================ *)

  (* msg3 forged from a signed msg1 and a signed msg2, as [forge_msg3]
     in multi.ml: the ids and X from msg1, Y from msg2, no signature
     checked (the signatures are only split off).  [NONE] on bytes that
     do not decode, where [forge_msg3] gives [None] and the adversary
     gives up. *)
  Definition FORGE_MSG3 : val :=
    λ: "b1" "b2",
      match: detach "b1" with NONE => NONE | SOME "sd1" =>
      match: unmarshal_msg1i (Snd "sd1") with NONE => NONE | SOME "m1" =>
      match: detach "b2" with NONE => NONE | SOME "sd2" =>
      match: unmarshal_msg2 (Snd "sd2") with NONE => NONE | SOME "m2" =>
        let, ("id_a", "id_b", "x") := "m1" in
        let, ("id_a'", "id_b'", "x'", "y") := "m2" in
        SOME (marshal_msg3 ("id_a", "id_b", "x", "y"))
      end end end end.

  (* The environment, as the schedule of multi.ml with two responder
     sessions.  It starts one initiator session A and two responder
     sessions B1 and B2, all under the same long-term keys:
     - A's signed msg1 goes to B1 and to B2;
     - session 1 is honest: B1's msg2 goes to A, and A's msg3 back to B1;
     - session 2 is a replay: B2 gets the same msg1, and its msg2 is
       answered with a msg3 the environment forges ([FORGE_MSG3]).
     The result is [true] when A and both responders return a key (as
     [ok_a && accepted > 1] in multi.ml): then A's single session is the
     partner of two responder sessions, which [F_KE_MULTI] never allows.

     The network performs [w]; [step f x] runs [f x] until its next
     network operation, [InjR (op, k)] with [op] = [InjL bytes] for a
     send and [InjR ()] for a receive, or its result, [InjL v].  A
     paused session is resumed by [step k v].  The environment ignores
     the published verification keys. *)
  Definition REPLAY_H : val :=
    λ: "W",
      let: "ports" := "W" (#()%V, (λ: <>, #()%V, #()%V)) in
      let, ("pA", "pB") := "ports" in
      effect "w"
        let: "net" := (λ: "b", do: "w" (InjL "b"), λ: <>, do: "w" (InjR #()%V)) in
        let: "step" := λ: "f" "x",
          handle: "f" "x" with
          | effect "w" "op", "k" => InjR ("op", "k")
          | return "y" => InjL "y"
          end in
        let: "is_key" := λ: "r", match: "r" with NONE => #false | SOME <> => #true end in
        (* Session 1, honest.  [kA] is A, paused at its send of [m1].
           [true] exactly when A and B1 both return a key. *)
        let: "resp1" := λ: "m1" "kA",
          match: "step" "pB" "net" with InjL <> => #false | InjR "s" =>     (* B1 waits for msg1 *)
          match: "step" (Snd "s") "m1" with InjL <> => #false | InjR "s" => (* B1 sends msg2 *)
          match: Fst "s" with InjR <> => #false | InjL "m2" =>
          match: "step" "kA" #()%V with InjL <> => #false | InjR "a" =>     (* A waits for msg2 *)
          match: "step" (Snd "a") "m2" with InjL <> => #false | InjR "a" => (* A sends msg3 *)
          match: Fst "a" with InjR <> => #false | InjL "m3" =>
          match: "step" (Snd "a") #()%V with InjR <> => #false | InjL "ra" =>  (* A finishes *)
          if: ~ ("is_key" "ra") then #false else                              (* A must accept *)
          match: "step" (Snd "s") #()%V with InjL <> => #false | InjR "s" => (* B1 waits for msg3 *)
          match: "step" (Snd "s") "m3" with                                  (* B1 gets A's msg3 *)
            InjR <> => #false
          | InjL "r" => "is_key" "r"
          end end end end end end end end end in
        (* Session 2, a replay of [m1] with a forged msg3.  [true]
           exactly when B2 returns a key. *)
        let: "resp2" := λ: "m1",
          match: "step" "pB" "net" with InjL <> => #false | InjR "s" =>     (* B2 waits for msg1 *)
          match: "step" (Snd "s") "m1" with InjL <> => #false | InjR "s" => (* B2 sends msg2 *)
          match: Fst "s" with InjR <> => #false | InjL "m2" =>
          match: "step" (Snd "s") #()%V with InjL <> => #false | InjR "s" => (* B2 waits for msg3 *)
          match: FORGE_MSG3 "m1" "m2" with                                  (* the forgery *)
            NONE => #false                     (* cannot forge: give up, B2 never accepts *)
          | SOME "m3" =>
          match: "step" (Snd "s") "m3" with                                  (* B2 gets the forgery *)
            InjR <> => #false
          | InjL "r" => "is_key" "r"
          end end end end end end in
        (* The initiator runs until it sends its first message, the
           package [m1] (its signed msg1).  If it does not send one,
           the result is [false]. *)
        match: "step" "pA" "net" with InjL <> => #false | InjR "s" =>
        match: Fst "s" with InjR <> => #false | InjL "m1" =>
        (* THE RESULT:
             [true]  if the initiator accepts (returns a key) AND
                     responder 1 AND responder 2 both accept the same
                     package [m1] from the initiator (each returns a key);
             [false] otherwise (the initiator or either responder
                     rejects).
           Responder 1 runs the honest session with A; responder 2 gets
           the replayed [m1]. *)
        if: "resp1" "m1" (Snd "s")  (* A and responder 1 accept? *)
        then "resp2" "m1"           (* then: does responder 2 accept the same m1? *)
        else #false                 (* A or responder 1 rejected *)
        end end.
End s1.

(* ================================================================== *)
(* Correctness of the algorithms, on the right                        *)
(* ================================================================== *)

(* What the real-world run needs of the abstract algorithms, as rules
   for the right program alone (the left one is the constant [true]):
   a generated key pair signs messages that verify under its key, and
   the wire functions compute the models of [WIRE_model] and
   [WIRE1_model].  The security
   proof never needs these: it relates each algorithm only to itself. *)
Class SDH_correct_r `{!probblazeRGS Σ} `{WIRE} `{WIRE1} `{SIGM_scheme} {vg : val_group}
    `{!WIRE_model} `{!WIRE1_model} := {
  sigm_pair : val → val → Prop;
  sigm_valid : val → val → val → Prop;
  sigm_keygen_r e K E L R :
    (∀ vk sk, ⌜sigm_pair vk sk⌝ -∗ BREL e ≤ fill K (vk, sk)%V @ E <|L|> {{R}}) ⊢
    BREL e ≤ fill K (sigm_keygen #()%V) @ E <|L|> {{R}};
  sigm_sign_r vk sk m e K E L R : sigm_pair vk sk →
    (∀ s, ⌜sigm_valid vk m s ∧ sigm_sg_ok s⌝ -∗ BREL e ≤ fill K s @ E <|L|> {{R}}) ⊢
    BREL e ≤ fill K (sigm_sign sk m) @ E <|L|> {{R}};
  sigm_verify_r vk m s e K E L R : sigm_valid vk m s →
    BREL e ≤ fill K #true @ E <|L|> {{R}} ⊢
    BREL e ≤ fill K (sigm_verify vk m s) @ E <|L|> {{R}};
  marshal_msg1i_r m e K E L R :
    BREL e ≤ fill K (enc_msg1i m) @ E <|L|> {{R}} ⊢
    BREL e ≤ fill K (marshal_msg1i (msg1_val m)) @ E <|L|> {{R}};
  marshal_msg2_r m e K E L R :
    BREL e ≤ fill K (enc_msg2 m) @ E <|L|> {{R}} ⊢
    BREL e ≤ fill K (marshal_msg2 (msg_val m)) @ E <|L|> {{R}};
  marshal_msg3_r m e K E L R :
    BREL e ≤ fill K (enc_msg3 m) @ E <|L|> {{R}} ⊢
    BREL e ≤ fill K (marshal_msg3 (msg_val m)) @ E <|L|> {{R}};
  attach_r s d e K E L R : sigm_sg_ok s → bytes_ok d →
    BREL e ≤ fill K (enc_signed s d) @ E <|L|> {{R}} ⊢
    BREL e ≤ fill K (attach s d) @ E <|L|> {{R}};
  unmarshal_msg1i_r b e K E L R : bytes_ok b →
    BREL e ≤ fill K (opt_val msg1_val (dec_msg1i b)) @ E <|L|> {{R}} ⊢
    BREL e ≤ fill K (unmarshal_msg1i b) @ E <|L|> {{R}};
  unmarshal_msg2_r b e K E L R : bytes_ok b →
    BREL e ≤ fill K (opt_val msg_val (dec_msg2 b)) @ E <|L|> {{R}} ⊢
    BREL e ≤ fill K (unmarshal_msg2 b) @ E <|L|> {{R}};
  unmarshal_msg3_r b e K E L R : bytes_ok b →
    BREL e ≤ fill K (opt_val msg_val (dec_msg3 b)) @ E <|L|> {{R}} ⊢
    BREL e ≤ fill K (unmarshal_msg3 b) @ E <|L|> {{R}};
  detach_r b e K E L R : bytes_ok b →
    BREL e ≤ fill K (opt_val pair_val (dec_signed b)) @ E <|L|> {{R}} ⊢
    BREL e ≤ fill K (detach b) @ E <|L|> {{R}};
}.

(* ================================================================== *)
(* The real world                                                      *)
(* ================================================================== *)

Section replay_real.
  Context `{!probblazeRGS Σ} `{WIRE} `{WIRE1} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)}.
  Context `{!WIRE_model} `{!WIRE1_model} {SC : SDH_correct_r}.
  #[local] Notation n := (S n'').

  (* Pausing a session at a network operation, on the right: the
     handler [Handle] around the [Do] is found by [reshape_expr]. *)
  Ltac brel_do_r k Hk :=
    lazymatch goal with
    | |- envs_entails _ (brel _ _ ?e _ _) =>
      reshape_expr e ltac:(fun Ko eh =>
        lazymatch eh with
        | Handle _ _ _ ?b _ _ =>
            reshape_expr b ltac:(fun Ki ed =>
              lazymatch ed with
              | Do _ _ => iApply (brel_handle_os_r Ko Ki)
              end)
        end)
    end; [simpl; set_solver | iIntros (k) Hk].

  (* Resuming a paused session under a new handler, on the right. *)
  Ltac brel_resume_r Hk :=
    lazymatch goal with
    | |- envs_entails _ (brel _ _ ?e _ _) =>
      reshape_expr e ltac:(fun Ko eh =>
        match eh with
        | Handle ?hs ?m (EffLabel ?l) (App (Val (ContV ?r ?k')) (Val ?v)) ?h ?ret =>
            iApply (brel_cont_r (Ko ++ [HandleCtx hs m l h ret]) k' v r with Hk)
        end)
    end; simpl.

  (* Both responders accept the replayed msg1. *)
  Lemma replay_real_correct (q : nat) :
    (3 ≤ q)%nat →
    ⊢ BREL #true ≤ REPLAY_H (REAL_SDH_S1_Q q) <|⊥|> {{ λ v1 v2, ⌜v1 = v2⌝ }}.
  Proof.
    intros Hq.
    rewrite /REPLAY_H /REAL_SDH_S1_Q /REAL_SDH_S1_M /WORLD_M_S1 /comp_op /tens_op.
    brel_pures_r.
    (* The world: keys, libraries, the session counter. *)
    rewrite /DH_LIB_real. brel_pures_r. rewrite /SIG_LIB_real. brel_pures_r.
    brel_bind_r. iApply sigm_keygen_r. iIntros (vkA skA HA). simpl. brel_pures_r.
    brel_bind_r. iApply sigm_keygen_r. iIntros (vkB skB HB). simpl. brel_pures_r.
    rewrite /MSG_LIB_S1. brel_pures_r. rewrite /WIRING_M. brel_pures_r.
    rewrite /ROLES_M_S1. brel_pures_r. rewrite /QB. brel_pures_r.
    brel_alloc_r u as "Hu". brel_pures_r. brel_effect_r w as "Hw". brel_pures_r.
    (* A, to its signed msg1. *)
    brel_load_r. brel_pures_r. rewrite bool_decide_eq_true_2; last lia. brel_pures_r.
    brel_store_r. brel_pures_r. rewrite /INITIATOR_S1. brel_pures_r.
    brel_bind_r. iApply brel_randU_r. iIntros (x Hx). simpl. brel_pures_r.
    brel_exp_r. brel_pures_r.
    brel_bind_r. iApply (marshal_msg1i_r (_, _, _)). simpl. brel_pures_r.
    brel_bind_r. iApply (sigm_sign_r vkA); first done. iIntros (s1 [Hs1 Hs1ok]). simpl.
    brel_bind_r. iApply attach_r; [done|apply enc_msg1i_ok|]. simpl. brel_pures_r.
    brel_do_r kA "HkA". brel_pures_r.
    (* B1 gets msg1. *)
    brel_load_r. brel_pures_r. rewrite bool_decide_eq_true_2; last lia. brel_pures_r.
    brel_store_r. brel_pures_r. rewrite {1}/RESPONDER_S1. brel_pures_r.
    brel_do_r kB1 "HkB1". brel_pures_r.
    brel_resume_r "HkB1". brel_pures_r.
    brel_bind_r. iApply detach_r; first by apply enc_signed_ok, enc_msg1i_ok.
    rewrite dec_enc_signed //; last apply enc_msg1i_ok. simpl. brel_pures_r.
    brel_bind_r. iApply sigm_verify_r; first done. simpl. brel_pures_r.
    brel_bind_r. iApply unmarshal_msg1i_r; first apply enc_msg1i_ok.
    rewrite dec_enc_msg1i. simpl. brel_pures_r.
    (* B1's msg2. *)
    brel_bind_r. iApply brel_randU_r. iIntros (y1 Hy1). simpl. brel_pures_r.
    brel_exp_r. brel_pures_r. brel_exp_r. brel_pures_r.
    brel_bind_r. iApply (marshal_msg2_r (_, _, _, _)). simpl. brel_pures_r.
    brel_bind_r. iApply (sigm_sign_r vkB); first done. iIntros (s2 [Hs2 Hs2ok]). simpl.
    brel_bind_r. iApply attach_r; [done|apply enc_msg2_ok|]. simpl. brel_pures_r.
    brel_do_r kB1' "HkB1'". brel_pures_r.
    (* A gets B1's msg2 and sends msg3. *)
    brel_resume_r "HkA". brel_pures_r.
    brel_do_r kA' "HkA'". brel_pures_r.
    brel_resume_r "HkA'". brel_pures_r.
    brel_bind_r. iApply detach_r; first by apply enc_signed_ok, enc_msg2_ok.
    rewrite dec_enc_signed //; last apply enc_msg2_ok. simpl. brel_pures_r.
    brel_bind_r. iApply sigm_verify_r; first done. simpl. brel_pures_r.
    brel_bind_r. iApply unmarshal_msg2_r; first apply enc_msg2_ok.
    rewrite dec_enc_msg2. simpl. brel_pures_r.
    brel_eq_r. rewrite bool_decide_eq_true_2 //. brel_pures_r.
    brel_exp_r. brel_pures_r.
    brel_bind_r. iApply (marshal_msg3_r (_, _, _, _)). simpl. brel_pures_r.
    brel_do_r kA'' "HkA''". brel_pures_r.
    (* A finishes with a key. *)
    brel_resume_r "HkA''". brel_pures_r.
    (* B1 gets A's msg3. *)
    brel_resume_r "HkB1'". brel_pures_r.
    brel_do_r kB1'' "HkB1''". brel_pures_r.
    brel_resume_r "HkB1''". brel_pures_r.
    brel_bind_r. iApply unmarshal_msg3_r; first apply enc_msg3_ok.
    rewrite dec_enc_msg3. simpl. brel_pures_r.
    brel_eq_r. rewrite bool_decide_eq_true_2 //. brel_pures_r.
    brel_eq_r. rewrite bool_decide_eq_true_2 //. brel_pures_r.
    (* B2 gets the same msg1. *)
    brel_load_r. brel_pures_r. rewrite bool_decide_eq_true_2; last lia. brel_pures_r.
    brel_store_r. brel_pures_r. rewrite {1}/RESPONDER_S1. brel_pures_r.
    brel_do_r kB2 "HkB2". brel_pures_r.
    brel_resume_r "HkB2". brel_pures_r.
    brel_bind_r. iApply detach_r; first by apply enc_signed_ok, enc_msg1i_ok.
    rewrite dec_enc_signed //; last apply enc_msg1i_ok. simpl. brel_pures_r.
    brel_bind_r. iApply sigm_verify_r; first done. simpl. brel_pures_r.
    brel_bind_r. iApply unmarshal_msg1i_r; first apply enc_msg1i_ok.
    rewrite dec_enc_msg1i. simpl. brel_pures_r.
    (* B2's msg2. *)
    brel_bind_r. iApply brel_randU_r. iIntros (y2 Hy2). simpl. brel_pures_r.
    brel_exp_r. brel_pures_r. brel_exp_r. brel_pures_r.
    brel_bind_r. iApply (marshal_msg2_r (_, _, _, _)). simpl. brel_pures_r.
    brel_bind_r. iApply (sigm_sign_r vkB); first done. iIntros (s3 [Hs3 Hs3ok]). simpl.
    brel_bind_r. iApply attach_r; [done|apply enc_msg2_ok|]. simpl. brel_pures_r.
    brel_do_r kB2' "HkB2'". brel_pures_r.
    (* B2 gets the forged msg3. *)
    brel_resume_r "HkB2'". brel_pures_r.
    brel_do_r kB2'' "HkB2''". brel_pures_r.
    rewrite /FORGE_MSG3.
    brel_bind_r. iApply detach_r; first by apply enc_signed_ok, enc_msg1i_ok.
    rewrite dec_enc_signed //; last apply enc_msg1i_ok. simpl. brel_pures_r.
    brel_bind_r. iApply unmarshal_msg1i_r; first apply enc_msg1i_ok.
    rewrite dec_enc_msg1i. simpl. brel_pures_r.
    brel_bind_r. iApply detach_r; first by apply enc_signed_ok, enc_msg2_ok.
    rewrite dec_enc_signed //; last apply enc_msg2_ok. simpl. brel_pures_r.
    brel_bind_r. iApply unmarshal_msg2_r; first apply enc_msg2_ok.
    rewrite dec_enc_msg2. simpl. brel_pures_r.
    brel_bind_r. iApply (marshal_msg3_r (_, _, _, _)). simpl. brel_pures_r.
    brel_resume_r "HkB2''". brel_pures_r.
    brel_bind_r. iApply unmarshal_msg3_r; first apply enc_msg3_ok.
    rewrite dec_enc_msg3. simpl. brel_pures_r.
    brel_eq_r. rewrite bool_decide_eq_true_2 //. brel_pures_r.
    brel_eq_r. rewrite bool_decide_eq_true_2 //. brel_pures_r.
    by iModIntro.
  Qed.
End replay_real.

(* ================================================================== *)
(* Probabilities                                                       *)
(* ================================================================== *)

Section replay_adequacy.
  Context `{Hpre : probblazeRGpreS Σ}.
  #[local] Open Scope R_scope.

  (* A program related to a value [v], with equal results, returns [v]
     with probability [1] (as [brel_lim_exec_1] in ot_rev_schedule.v). *)
  Lemma brel_lim_exec_one (e : expr) (v : val) σ :
    (∀ `{!probblazeRGS Σ}, ⊢ BREL v ≤ e <|⊥|> {{ λ v1 v2, ⌜v1 = v2⌝ }}) →
    lim_exec (e, σ) v = 1.
  Proof.
    intros Hrel.
    assert (ARcoupl (lim_exec (Val v, σ)) (lim_exec (e, σ)) (λ v1 v2, v1 = v2) 0) as Hc.
    { apply (brel_refines_coupling Σ (λ _ v1 v2, ⌜v1 = v2⌝)%I).
      - iIntros (? v1 v2) "$".
      - intros HRGS. iApply Hrel. }
    apply Rle_antisym; first apply pmf_le_1.
    set (f := λ w : val, if bool_decide (w = v) then 1 else 0).
    assert (∀ a, 0 <= f a <= 1) as Hf.
    { intros a. rewrite /f. case_bool_decide; lra. }
    specialize (Hc f f Hf Hf ltac:(by intros a b ->)).
    rewrite Rplus_0_r (lim_exec_final (Val v, σ) v) // in Hc.
    rewrite (SeriesC_ext (λ a, dret v a * f a) (λ a, if bool_decide (a = v) then 1 else 0))
      in Hc.
    2: { intros a. rewrite /f /pmf /= /dret_pmf. by repeat case_bool_decide; simplify_eq; lra. }
    rewrite SeriesC_singleton in Hc.
    rewrite (SeriesC_ext _ (λ b, if bool_decide (b = v) then lim_exec (e, σ) b else 0)) in Hc.
    2: { intros b. rewrite /f. case_bool_decide; lra. }
    by rewrite SeriesC_singleton_dependent in Hc.
  Qed.

  Context `{WIRE} `{WIRE1} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  Context {G : ∀ `{!probblazeRGS Σ}, clutch_group}.
  Context `{!WIRE_model} `{!WIRE1_model}.

  (* In the real world of the variant, with room for three sessions, the
     environment returns [true] with probability [1]. *)
  Theorem replay_real (q : nat) σ :
    (3 ≤ q)%nat →
    (∀ `{!probblazeRGS Σ}, SDH_correct_r) →
    lim_exec (REPLAY_H (REAL_SDH_S1_Q q), σ) #true = 1.
  Proof.
    intros Hq SC. apply brel_lim_exec_one. intros HRGS.
    by iApply (replay_real_correct (G := G HRGS) (SC := SC HRGS)).
  Qed.
End replay_adequacy.
