(* The signed Diffie-Hellman key exchange of dh-ocaml_v3 (an OCaml port of
   Arquint et al., S&P 2023), both parties honest.

     msg1 = X                      A → B, unsigned
     msg2 = sign_B (0|B|A|X|Y)     B → A
     msg3 = sign_A (1|A|B|Y|X)     A → B
     key  = g^(xy)

   The roles [INITIATOR] and [RESPONDER] follow initiator.ml and
   responder.ml line by line.  Each takes its library (lib_intf.ml) as
   the tuple [(dh, sig, msg, send, recv)]:
   * [dh]   crypto.ml: create_nonce, dh_exp, dh_shared_secret;
   * [sig]  signature.ml with main's keys: setup, sign, open_;
   * [msg]  messages.ml: marshal/unmarshal for the three messages;
   * [send], [recv]  the network, i.e. the adversary's operations.
   A fallible call is bound with [let:m]: an [Error] is [NONE], and the
   party's port returns its [Option] result as main does.

   The crypto and the marshalling are libraries, i.e. modules below the
   roles, so that a proof step replaces a library and leaves the roles
   untouched: [WORLD dh sg] is the world for a DH library and a signature
   library.  The real world is [WORLD DH_LIB_real SIG_LIB_real]; the
   other libraries are proof devices.  The wire format is abstract
   ([WIRE]), and signatures are many per key ([sigm.v]).

   The ideal world: [F_KE_OPT] samples a key when the initiator starts and
   lets the adversary decide, per party, whether it succeeds.  The
   simulator runs the real world with ideal signatures and reports whether
   each party got a key ([DUMMY_KE]).

   Plan of the proof (done: [sdh_security] in sdhke_proof.v), with
   [Sig s s' := SIG_LIB s s']:

     REAL_SDH = WORLD DH_LIB_real SIG_LIB_real
     1 ≈ WORLD DH_LIB_real (Sig SIGM_real SIGM_real)
          library step  ⊢ ⟪ Mod VKPub SigLibs ⟫ SIG_LIB_real (SIG_LIB SIGM_real SIGM_real)
     2 ≤ WORLD DH_LIB_real (Sig SIGM_ideal SIGM_real)     ε_sigm (RED_SIG_A A)
     3 ≤ WORLD DH_LIB_real (Sig SIGM_ideal SIGM_ideal)    ε_sigm (RED_SIG_B A)
          (= S_WORLD, the simulator's world)
     4 ≈ WORLD DH_LIB_tape (Sig SIGM_ideal SIGM_ideal)
          library step  ⊢ ⟪ Mod NoAdv DHLibs ⟫ DH_LIB_real DH_LIB_tape
     5 ≈ WORLD (DH_LIB_ddh DH_real) (Sig SIGM_ideal SIGM_ideal)
          whole world: [DH_LIB_ddh] answers wrongly on a half key other
          than the peer's, which the ideal signatures keep from the output
     6 ≤ WORLD (DH_LIB_ddh DH_rand) (Sig SIGM_ideal SIGM_ideal)
          DDH: advantage (RED_DDH A) DH_real DH_rand #true
     7 ≈ IDEAL_SDH
          whole world, ⊢ ⟪ Mod SDHNet KEPorts ⟫ _ IDEAL_SDH

   A library step is lifted to the world by typings of the roles,
   [WIRING] and [MSG_LIB].  Since the simulator's world is the world after
   step 3, no step is taken again under [F_KE_OPT]: the bound
   ([sdh_secure]) has three terms. *)

From clutch.prob_eff_lang.probblaze Require Export notation valgroup.
From clutch.prob_eff_lang.probblaze Require Import class_instances.
From clutch.prob_eff_lang.probblaze Require Import logic adequacy sem_def sem_types sem_row sem_judgement.
From iris.bi Require Import monpred.
From clutch.prob_eff_lang.probblaze.eq Require Import eq_logic.
From clutch.prob_eff_lang.probblaze.uc Require Import advantage.
From clutch.prob_eff_lang.probblaze.examples.dhke Require Import dhke_def.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules sig sigm.
From Stdlib Require Import Reals.

Import valgroup_notation.

(* ================================================================== *)
(* The wire format (messages.ml, and signature.ml's signed messages)   *)
(* ================================================================== *)

Class WIRE := {
  marshal_msg1 : val;  unmarshal_msg1 : val;   (* 𝔾 ↔ bytes *)
  marshal_msg2 : val;  unmarshal_msg2 : val;   (* ℤ × ℤ × 𝔾 × 𝔾 ↔ bytes, tag 0 *)
  marshal_msg3 : val;  unmarshal_msg3 : val;   (* tag 1 *)
  attach : val;        detach : val;           (* signature, then data *)
  bytes_ok : val → Prop;
}.

(* A model of the wire format: messages.ml and signature.ml's signed
   messages as functions in Coq, with their round trips.  A message's
   fields are ints (the ids) and group elements; msg2 and msg3 have the
   same fields, distinguished by their tag. *)
#[local] Notation G := (fingroup.FinGroup.sort vgG).
Definition Msg `{vg : val_group} : Type := (Z * Z * G * G)%type.
Definition msg_val `{vg : val_group} (m : Msg) : val :=
  let '(a, b, x, y) := m in (#a, #b, vgval x, vgval y)%V.
Definition opt_val {A} (f : A → val) (o : option A) : val :=
  match o with None => NONEV | Some a => SOMEV (f a) end.
Definition pair_val (p : val * val) : val := (p.1, p.2)%V.

Class WIRE_model `{WIRE} `{SIGM_scheme} {vg : val_group} := {
  enc_msg1 : G → val;            dec_msg1 : val → option G;
  enc_msg2 : Msg → val;          dec_msg2 : val → option Msg;
  enc_msg3 : Msg → val;          dec_msg3 : val → option Msg;
  enc_signed : val → val → val;  dec_signed : val → option (val * val);

  (* Encodings are bytes; bytes decode to a signature and bytes. *)
  enc_msg1_ok x : bytes_ok (enc_msg1 x);
  enc_msg2_ok m : bytes_ok (enc_msg2 m);
  enc_msg3_ok m : bytes_ok (enc_msg3 m);
  enc_signed_ok s d : sigm_sg_ok s → bytes_ok d → bytes_ok (enc_signed s d);
  dec_signed_ok b s d : dec_signed b = Some (s, d) → sigm_sg_ok s ∧ bytes_ok d;

  (* Round trips. *)
  dec_enc_msg1 x : dec_msg1 (enc_msg1 x) = Some x;
  dec_enc_msg2 m : dec_msg2 (enc_msg2 m) = Some m;
  dec_enc_msg3 m : dec_msg3 (enc_msg3 m) = Some m;
  dec_enc_signed s d : sigm_sg_ok s → bytes_ok d → dec_signed (enc_signed s d) = Some (s, d);

  (* What is signed is bytes. *)
  bytes_msg_ok b : bytes_ok b → sigm_msg_ok b;
}.

(* That the functions compute the model, alike on both sides, as rules of
   the equivalence logic (in the style of [SIG_spec]). *)
Class WIRE_spec `{!probblazeRGS Σ} `{WIRE} `{SIGM_scheme} {vg : val_group} `{!WIRE_model} := {
  marshal_msg1_eq x E Kl Kr (X : eqThy Σ) (R : val → val → iPropD Σ) :
    EQ fill Kl (enc_msg1 x) ≈ fill Kr (enc_msg1 x) @ E <|X|> {{ R }} ⊢
    EQ fill Kl (marshal_msg1 (vgval x)) ≈ fill Kr (marshal_msg1 (vgval x)) @ E <|X|> {{ R }};
  marshal_msg2_eq m E Kl Kr (X : eqThy Σ) (R : val → val → iPropD Σ) :
    EQ fill Kl (enc_msg2 m) ≈ fill Kr (enc_msg2 m) @ E <|X|> {{ R }} ⊢
    EQ fill Kl (marshal_msg2 (msg_val m)) ≈ fill Kr (marshal_msg2 (msg_val m)) @ E <|X|> {{ R }};
  marshal_msg3_eq m E Kl Kr (X : eqThy Σ) (R : val → val → iPropD Σ) :
    EQ fill Kl (enc_msg3 m) ≈ fill Kr (enc_msg3 m) @ E <|X|> {{ R }} ⊢
    EQ fill Kl (marshal_msg3 (msg_val m)) ≈ fill Kr (marshal_msg3 (msg_val m)) @ E <|X|> {{ R }};
  attach_eq s d E Kl Kr (X : eqThy Σ) (R : val → val → iPropD Σ) :
    sigm_sg_ok s → bytes_ok d →
    EQ fill Kl (enc_signed s d) ≈ fill Kr (enc_signed s d) @ E <|X|> {{ R }} ⊢
    EQ fill Kl (attach s d) ≈ fill Kr (attach s d) @ E <|X|> {{ R }};
  unmarshal_msg1_eq b E Kl Kr (X : eqThy Σ) (R : val → val → iPropD Σ) : bytes_ok b →
    EQ fill Kl (opt_val vgval (dec_msg1 b)) ≈ fill Kr (opt_val vgval (dec_msg1 b)) @ E <|X|> {{ R }} ⊢
    EQ fill Kl (unmarshal_msg1 b) ≈ fill Kr (unmarshal_msg1 b) @ E <|X|> {{ R }};
  unmarshal_msg2_eq b E Kl Kr (X : eqThy Σ) (R : val → val → iPropD Σ) : bytes_ok b →
    EQ fill Kl (opt_val msg_val (dec_msg2 b)) ≈ fill Kr (opt_val msg_val (dec_msg2 b)) @ E <|X|> {{ R }} ⊢
    EQ fill Kl (unmarshal_msg2 b) ≈ fill Kr (unmarshal_msg2 b) @ E <|X|> {{ R }};
  unmarshal_msg3_eq b E Kl Kr (X : eqThy Σ) (R : val → val → iPropD Σ) : bytes_ok b →
    EQ fill Kl (opt_val msg_val (dec_msg3 b)) ≈ fill Kr (opt_val msg_val (dec_msg3 b)) @ E <|X|> {{ R }} ⊢
    EQ fill Kl (unmarshal_msg3 b) ≈ fill Kr (unmarshal_msg3 b) @ E <|X|> {{ R }};
  detach_eq b E Kl Kr (X : eqThy Σ) (R : val → val → iPropD Σ) : bytes_ok b →
    EQ fill Kl (opt_val pair_val (dec_signed b)) ≈ fill Kr (opt_val pair_val (dec_signed b)) @ E <|X|> {{ R }} ⊢
    EQ fill Kl (detach b) ≈ fill Kr (detach b) @ E <|X|> {{ R }};
}.

(* ================================================================== *)
(* The libraries                                                       *)
(* ================================================================== *)

Section libs.
  Context `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  #[local] Notation n := (S n'').

  (* crypto.ml, for both parties *)
  Definition DH_LIB_real : val :=
    λ: <>,
      let: "dh" := (λ: <>, rand #n, λ: "x", g^"x", λ: "x" "h", "h"^"x") in
      ("dh", "dh").

  (* The same with a tape per party: a proof device. *)
  Definition DH_LIB_tape : val :=
    λ: <>,
      let: "α" := alloc #n in
      let: "β" := alloc #n in
      ((λ: <>, rand("α") #n, λ: "x", g^"x", λ: "x" "h", "h"^"x"),
       (λ: <>, rand("β") #n, λ: "x", g^"x", λ: "x" "h", "h"^"x")).

  (* On a DDH triple: the halves are g^a and g^b, and the peer's half
     gives g^c.  Another half key gives itself (never output, see the
     whole-world step). *)
  Definition DH_LIB_ddh_body (d : expr) : expr :=
      let, ("ga", "gb", "gc") := d #()%V in
      ((λ: <>, #0, λ: <>, "ga", λ: <> "h", if: veq "h" "gb" then "gc" else "h"),
       (λ: <>, #0, λ: <>, "gb", λ: <> "h", if: veq "h" "ga" then "gc" else "h")).
  Definition DH_LIB_ddh (d : val) : val := (λ: <>, DH_LIB_ddh_body d)%V.
  (* The same as a program over the triple's sampler, for the reduction. *)
  Definition DH_LIB_ddh_app : val := (λ: "d" <>, DH_LIB_ddh_body "d")%V.

  (* signature.ml with main's keys: raw keys, the public algorithms. *)
  Definition SIG_LIB_real : val :=
    λ: "publish",
      let, ("vkA", "skA") := sigm_keygen #()%V in
      let, ("vkB", "skB") := sigm_keygen #()%V in
      "publish" ("vkA", "vkB");;
      let: "sign" := λ: "data" "sk", attach (sigm_sign "sk" "data") "data" in
      let: "open_" := λ: "signed" "pk",
        let:m "sd" := detach "signed" in
        let, ("signature", "data") := "sd" in
        if: sigm_verify "pk" "data" "signature" then SOME "data" else NONE in
      ((λ: <>, (#0, #1, "skA", "vkB"), "sign", "open_"),
       (λ: <>, (#0, #1, "skB", "vkA"), "sign", "open_")).

  (* The same over two signature modules: a secret key is its module's
     signing function, and each party opens with its peer's module (the
     roles open only under the peer's key, from setup). *)
  Definition SIG_LIB_body (sA sB : expr) : expr :=
      let, ("signerA", "verifyA") := sA #()%V in
      let, ("vkA", "signA") := "signerA" in
      let, ("signerB", "verifyB") := sB #()%V in
      let, ("vkB", "signB") := "signerB" in
      "publish" ("vkA", "vkB");;
      let: "sign" := λ: "data" "sk", attach ("sk" "data") "data" in
      let: "open_" := λ: "verify" "signed" "pk",
        let:m "sd" := detach "signed" in
        let, ("signature", "data") := "sd" in
        if: "verify" "pk" "data" "signature" then SOME "data" else NONE in
      ((λ: <>, (#0, #1, "signA", "vkB"), "sign", "open_" "verifyB"),
       (λ: <>, (#0, #1, "signB", "vkA"), "sign", "open_" "verifyA")).
  Definition SIG_LIB (sA sB : val) : val := (λ: "publish", SIG_LIB_body sA sB)%V.
  (* The same as a program over the two signature modules. *)
  Definition SIG_LIB_app : val := (λ: "sA" "sB" "publish", SIG_LIB_body "sA" "sB")%V.

  (* messages.ml *)
  Definition MSG_LIB : val :=
    λ: <>,
      let: "msg" := (marshal_msg1, unmarshal_msg1, marshal_msg2, unmarshal_msg2,
                     marshal_msg3, unmarshal_msg3) in
      ("msg", "msg").

  (* ================================================================ *)
  (* The roles                                                         *)
  (* ================================================================ *)

  Definition INITIATOR : val :=
    λ: "lib",
      let, ("dh", "sig", "msg", "send", "recv") := "lib" in
      let, ("create_nonce", "dh_exp", "dh_shared_secret") := "dh" in
      let, ("setup", "sign", "open_") := "sig" in
      let, ("marshal_msg1", "unmarshal_msg1", "marshal_msg2", "unmarshal_msg2",
            "marshal_msg3", "unmarshal_msg3") := "msg" in

      let: "send_msg1" := λ: "x_half",
        let: "msg1_data" := "marshal_msg1" "x_half" in
        "send" "msg1_data" in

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
        let: "signed_msg3" := "sign" "msg3_data" "sk_a" in
        "send" "signed_msg3" in

      (* run *)
      λ: <>,
        let, ("id_a", "id_b", "sk_a", "pk_b") := "setup" #()%V in
        let: "i" := ("id_a", "id_b", "sk_a", "pk_b") in
        let: "x" := "create_nonce" #()%V in
        let: "x_half" := "dh_exp" "x" in
        "send_msg1" "x_half";;
        let:m "y_half" := "recv_msg2" "i" "x_half" in
        let: "shared_secret" := "dh_shared_secret" "x" "y_half" in
        "send_msg3" "i" "x_half" "y_half";;
        SOME "shared_secret".

  (* responder.ml; the record r in setup's order. *)
  Definition RESPONDER : val :=
    λ: "lib",
      let, ("dh", "sig", "msg", "send", "recv") := "lib" in
      let, ("create_nonce", "dh_exp", "dh_shared_secret") := "dh" in
      let, ("setup", "sign", "open_") := "sig" in
      let, ("marshal_msg1", "unmarshal_msg1", "marshal_msg2", "unmarshal_msg2",
            "marshal_msg3", "unmarshal_msg3") := "msg" in

      let: "recv_msg1" := λ: <>,
        let: "msg1_data" := "recv" #()%V in
        let:m "msg1" := "unmarshal_msg1" "msg1_data" in
        SOME "msg1" in

      let: "send_msg2" := λ: "r" "y_half" "x_half",
        let, ("id_a", "id_b", "sk_b", "pk_a") := "r" in
        let: "msg2_data" := "marshal_msg2" ("id_a", "id_b", "x_half", "y_half") in
        let: "signed_msg2" := "sign" "msg2_data" "sk_b" in
        "send" "signed_msg2" in

      let: "recv_msg3" := λ: "r",
        let, ("id_a", "id_b", "sk_b", "pk_a") := "r" in
        let: "signed_msg3" := "recv" #()%V in
        let:m "msg3_data" := "open_" "signed_msg3" "pk_a" in
        "unmarshal_msg3" "msg3_data" in

      (* run *)
      λ: <>,
        let, ("id_a", "id_b", "sk_b", "pk_a") := "setup" #()%V in
        let: "r" := ("id_a", "id_b", "sk_b", "pk_a") in
        let:m "x_half" := "recv_msg1" #()%V in
        let: "y" := "create_nonce" #()%V in
        let: "y_half" := "dh_exp" "y" in
        let: "shared_secret" := "dh_shared_secret" "y" "x_half" in
        "send_msg2" "r" "y_half" "x_half";;
        let:m "msg3" := "recv_msg3" "r" in
        let, ("msg3_id_a", "msg3_id_b", "msg3_x", "msg3_y") := "msg3" in
        if: ("msg3_id_a" ≠ "id_a") || ("msg3_id_b" ≠ "id_b") then
          NONE                                   (* "IDs in msg3 do not match" *)
        else if: ~ (veq "x_half" "msg3_x") then
          NONE                                   (* "Received X does not match" *)
        else if: ~ (veq "y_half" "msg3_y") then
          NONE                                   (* "Received Y does not match" *)
        else SOME "shared_secret".

  (* ================================================================ *)
  (* The world: main                                                   *)
  (* ================================================================ *)

  (* Each party's library from the shared libraries and its own network. *)
  Definition WIRING : val :=
    λ: "x",
      let, ("libs", "nets") := "x" in
      let, ("dhs", "rest") := "libs" in
      let, ("sigs", "msgs") := "rest" in
      let, ("dhA", "dhB") := "dhs" in
      let, ("sigA", "sigB") := "sigs" in
      let, ("msgA", "msgB") := "msgs" in
      let, ("netA", "netB") := "nets" in
      let, ("sendA", "recvA") := "netA" in
      let, ("sendB", "recvB") := "netB" in
      (("dhA", "sigA", "msgA", "sendA", "recvA"),
       ("dhB", "sigB", "msgB", "sendB", "recvB")).

  (* A world for a DH library and a signature library. *)
  Definition WORLD (dh sg : val) : val :=
    ((INITIATOR ⊗ RESPONDER) ⊳ (WIRING ⊳ ((dh ⊗ (sg ⊗ MSG_LIB)) ⊗ id_mod)))%md.

  Definition REAL_SDH : val := WORLD DH_LIB_real SIG_LIB_real.

  (* WORLD as a program over its two libraries, for the reductions. *)
  Definition WORLD_app : val :=
    λ: "dh" "sg",
      comp_app (INITIATOR ⊗ RESPONDER)%md
        (comp_app WIRING (tens_app (tens_app "dh" (tens_app "sg" MSG_LIB)) id_mod)).

  (* ---------------------------------------------------------------- *)
  (* The ideal world                                                    *)
  (* ---------------------------------------------------------------- *)

  (* Key exchange where the adversary decides whether each party
     succeeds.  The key is sampled when the initiator starts, and stored
     before [run_a]: the responder may finish inside the initiator's run.
     The responder gets the stored key, NONE if the initiator has not
     started (cannot happen with ideal signatures: the responder only
     succeeds on a msg3 that the initiator signed). *)
  Definition F_KE_OPT : val :=
    λ: "adv",
      let, ("run_a", "run_b") := "adv" in
      let: "kr" := ref NONE in
      (λ: <>,
         let: "key" := g^(rand #n) in
         "kr" <- SOME "key";;
         if: "run_a" #()%V then SOME "key" else NONE,
       λ: <>,
         if: "run_b" #()%V then !"kr" else NONE).

  (* The simulator: runs the real party and reports whether it got a key. *)
  Definition DUMMY_KE : val :=
    λ: "ports",
      let, ("pA", "pB") := "ports" in
      (λ: <>, match: "pA" #()%V with NONE => #false | SOME <> => #true end,
       λ: <>, match: "pB" #()%V with NONE => #false | SOME <> => #true end).

  (* The real world with ideal signatures: the simulator's world. *)
  Definition S_WORLD : val := WORLD DH_LIB_real (SIG_LIB SIGM_ideal SIGM_ideal).
  Definition S_SDH : val := (DUMMY_KE ⊳ S_WORLD)%md.
  Definition IDEAL_SDH : val := (F_KE_OPT ⊳ S_SDH)%md.

  (* The reductions: the environment with the rest of the world around
     the challenger.  A's signatures, then B's, then the DDH triple. *)
  Definition RED_SIG_A (A : val) : val :=
    λ: "v", A (WORLD_app DH_LIB_real (SIG_LIB_app "v" SIGM_real)).
  Definition RED_SIG_B (A : val) : val :=
    λ: "v", A (WORLD_app DH_LIB_real (SIG_LIB_app SIGM_ideal "v")).
  Definition RED_DDH (A : val) : val :=
    λ: "v", A (WORLD_app (DH_LIB_ddh_app "v") (SIG_LIB SIGM_ideal SIGM_ideal)).
End libs.

(* ================================================================== *)
(* Interfaces                                                          *)
(* ================================================================== *)

Section types.
  Context `{!probblazeRGS Σ} `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.

  Definition Bytes : sem_ty Σ := sem_ty_gnd bytes_ok.

  (* The adversary: the network of each party, and the public keys. *)
  Definition NetP (θ : sem_row Σ) : sem_ty Σ := ((Bytes -{ θ }-> 𝟙) × (𝟙 -{ θ }-> Bytes))%T.
  Definition VKPub (θ : sem_row Σ) : sem_ty Σ := ((VKm × VKm) → 𝟙)%T.
  Definition SDHNet : sem_row Σ → sem_ty Σ :=
    IProd (IProd NoAdv (IProd VKPub NoAdv)) (IProd NetP NetP).

  (* The ports: the key, or an error. *)
  Definition KEPort (θ : sem_row Σ) : sem_ty Σ := (𝟙 -{ ¡ θ }-∘ Option 𝔾)%T.
  Definition KEPorts : sem_row Σ → sem_ty Σ := IProd KEPort KEPort.

  (* The DH library, per party.  A nonce is an exponent [#k], [k : nat]. *)
  Definition Nonce : sem_ty Σ := sem_ty_gnd (λ v, ∃ k : nat, v = #k)%type.
  Definition DHLib : sem_ty Σ := (((𝟙 → Nonce) × (Nonce → 𝔾)) × (Nonce → 𝔾 → 𝔾))%T.
  Definition DHLibs (θ : sem_row Σ) : sem_ty Σ := (DHLib × DHLib)%T.

  (* The signature library, per party, with the secret-key type SK left
     abstract: a raw key in SIG_LIB_real, a signing function in SIG_LIB. *)
  Definition SigLib (SK : sem_ty Σ) : sem_ty Σ :=
    (((𝟙 → (((ℤ × ℤ) × SK) × VKm)) × (Bytes → SK → Bytes)) × (Bytes → VKm → Option Bytes))%T.
  Definition SigLibs (θ : sem_row Σ) : sem_ty Σ := (∃ₜ SK, SigLib SK × SigLib SK)%T.

  (* The marshalling library, per party: msg1 is a half key, msg2 and
     msg3 are (id_a, id_b, x, y). *)
  Definition MsgT : sem_ty Σ := (((ℤ × ℤ) × 𝔾) × 𝔾)%T.
  Definition MsgLib : sem_ty Σ :=
    ((((((𝔾 → Bytes) × (Bytes → Option 𝔾)) × (MsgT → Bytes)) × (Bytes → Option MsgT))
       × (MsgT → Bytes)) × (Bytes → Option MsgT))%T.
  Definition MsgLibs (θ : sem_row Σ) : sem_ty Σ := (MsgLib × MsgLib)%T.

  (* A party's library (the roles' interface), for a secret-key type SK
     kept abstract. *)
  Definition PLib (SK : sem_ty Σ) (θ : sem_row Σ) : sem_ty Σ :=
    ((((DHLib × SigLib SK) × MsgLib) × (Bytes -{ θ }-> 𝟙)) × (𝟙 -{ θ }-> Bytes))%T.
  Definition PLibE (θ : sem_row Σ) : sem_ty Σ := (∃ₜ SK, PLib SK θ)%T.

  (* The ideal side's adversarial interface: one operation per party,
     which runs it and says whether it succeeded.  One-shot. *)
  Definition KEAdv (θ : sem_row Σ) : sem_ty Σ := ((𝟙 -{ ¡ θ }-∘ 𝔹) × (𝟙 -{ ¡ θ }-∘ 𝔹))%T.

  (* Typings (proved in sdhke_typing.v): F_KE_OPT : Mod KEAdv KEPorts,
     DUMMY_KE : Mod KEPorts KEAdv, so S_SDH : Mod SDHNet KEAdv and
     IDEAL_SDH : Mod SDHNet KEPorts. *)

End types.

(* The security statement: an environment that instantiates the world
   once tells the real from the ideal world with at most two forging
   advantages and a DDH advantage. *)
Definition sdh_secure `{!probblazeRGpreS Σ} `{WIRE} `{SIGM_scheme}
    {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg} : Prop :=
  ∀ A : val,
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (Mod SDHNet KEPorts → 𝔹)%T) →
    (advantage A REAL_SDH IDEAL_SDH #true
       <= ε_sigm (RED_SIG_A A) + ε_sigm (RED_SIG_B A)
          + advantage (RED_DDH A) DH_real DH_rand #true)%R.

