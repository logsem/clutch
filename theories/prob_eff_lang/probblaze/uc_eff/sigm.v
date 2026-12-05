(* Signature schemes for many signatures per key, abstractly, and their
   security as a pair of modules.

   [sig.v] is the one-time variant over group elements; this one is for
   protocols that sign several messages under one key and whose messages
   are first-order values of their own (e.g. bytes), compared with the
   scheme's [sigm_msg_eq].  Security is existential unforgeability under a
   chosen-message attack, in real-or-ideal form:

     module SIGM_real () = struct             module SIGM_ideal () = struct
       let (vk, sk) = keygen ()                 let (vk, sk) = keygen ()
                                                let signed = ref (fun _ -> false)
       let sign m = Sig.sign sk m               let sign m =
                                                  let old = !signed in
                                                  signed := (fun m' -> m' = m || old m');
                                                  Sig.sign sk m
       let verify vk' m s =                     let verify vk' m s =
         Sig.verify vk' m s                       Sig.verify vk' m s
                                                  && (vk' <> vk || !signed m)
     end                                      end

   The set of signed messages is kept as its membership test.  Under the
   module's own key the ideal module accepts only signed messages, so
   [ε_sigm B], the advantage of an environment [B] between the two, is its
   probability of forging. *)

From clutch.prob_eff_lang.probblaze Require Export notation valgroup.
From clutch.prob_eff_lang.probblaze Require Import class_instances.
From clutch.prob_eff_lang.probblaze Require Import logic adequacy sem_def sem_types sem_row sem_judgement.
From iris.bi Require Import monpred.
From clutch.prob_eff_lang.probblaze.eq Require Import eq_logic.
From clutch.prob_eff_lang.probblaze.uc Require Import advantage.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import sig.
From Stdlib Require Import Reals.

Class SIGM_scheme := {
  sigm_keygen : val;   (* 𝟙 → vk × sk *)
  sigm_sign   : val;   (* sk → msg → sig *)
  sigm_verify : val;   (* vk → msg → sig → bool *)
  sigm_vk_eq  : val;   (* vk → vk → bool *)
  sigm_msg_eq : val;   (* msg → msg → bool *)
  sigm_vk_ok : val → Prop;
  sigm_msg_ok : val → Prop;
  sigm_sk_ok : val → Prop;
  sigm_sg_ok : val → Prop;
}.

Section sigm.
  Context `{SIGM_scheme}.

  Definition SIGM_real : val :=
    λ: <>,
      let, ("vk", "sk") := sigm_keygen #()%V in
      (("vk", λ: "m", sigm_sign "sk" "m"),
       λ: "vk'" "m" "s", sigm_verify "vk'" "m" "s").

  (* Records every message it signs (the set as a membership test in a
     reference); under its own key it accepts only those. *)
  Definition SIGM_ideal : val :=
    λ: <>,
      let, ("vk", "sk") := sigm_keygen #()%V in
      let: "signed" := ref (λ: <>, #false) in
      (("vk", λ: "m",
          let: "old" := !"signed" in
          "signed" <- (λ: "m'", (sigm_msg_eq "m'" "m") || ("old" "m'"));;
          sigm_sign "sk" "m"),
       λ: "vk'" "m" "s",
         if: sigm_verify "vk'" "m" "s" then
           if: sigm_vk_eq "vk'" "vk" then (!"signed") "m" else #true
         else #false).
End sigm.

Definition ε_sigm `{SIGM_scheme} {vg : val_group} {cg : clutch_group_struct} (B : val) : R :=
  advantage B SIGM_real SIGM_ideal #true.

Section sigm_types.
  Context `{!probblazeRGS Σ} `{SIGM_scheme}.

  Definition VKm : sem_ty Σ := sem_ty_gnd sigm_vk_ok.
  Definition SKm : sem_ty Σ := sem_ty_gnd sigm_sk_ok.
  Definition SGm : sem_ty Σ := sem_ty_gnd sigm_sg_ok.
  Definition MSGm : sem_ty Σ := sem_ty_gnd sigm_msg_ok.

  (* The module's ports: the verification key and the signer (for any
     number of messages), and verification.  It takes nothing from the
     adversary. *)
  Definition SigMPorts (θ : sem_row Σ) : sem_ty Σ :=
    ((VKm × (MSGm → SGm)) × (VKm → MSGm → SGm → 𝔹))%T.
End sigm_types.

(* That the algorithms behave the same on equal inputs, that a key
   compared with itself is equal, and that comparing messages decides
   their equality (the ideal module's set of signed messages is a
   membership test built from it), as rules of the equivalence logic. *)
Class SIGM_spec `{!probblazeRGS Σ} `{SIGM_scheme} := {
  sigm_keygen_typed : ⊢ ⊨ᵥ sigm_keygen ≤ sigm_keygen : (𝟙 → VKm × SKm);
  sigm_sign_typed   : ⊢ ⊨ᵥ sigm_sign ≤ sigm_sign : (SKm → MSGm → SGm);
  sigm_verify_typed : ⊢ ⊨ᵥ sigm_verify ≤ sigm_verify : (VKm → MSGm → SGm → 𝔹);
  sigm_vk_eq_typed  : ⊢ ⊨ᵥ sigm_vk_eq ≤ sigm_vk_eq : (VKm → VKm → 𝔹);
  sigm_vk_eq_refl (a : val) E Kl Kr (X : eqThy Σ) (R : val → val → iPropD Σ) : sigm_vk_ok a →
    EQ fill Kl #true ≈ fill Kr #true @ E <|X|> {{ R }} ⊢
    EQ fill Kl (sigm_vk_eq a a) ≈ fill Kr (sigm_vk_eq a a) @ E <|X|> {{ R }};
  sigm_msg_eq_dec (a b : val) E Kl Kr (X : eqThy Σ) (R : val → val → iPropD Σ) :
    sigm_msg_ok a → sigm_msg_ok b →
    EQ fill Kl #(bool_decide (a = b)) ≈ fill Kr #(bool_decide (a = b)) @ E <|X|> {{ R }} ⊢
    EQ fill Kl (sigm_msg_eq a b) ≈ fill Kr (sigm_msg_eq a b) @ E <|X|> {{ R }};
}.
