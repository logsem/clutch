(* Signature schemes, abstractly, and their security as a pair of modules.

   A scheme is given by its algorithms ([SIG_scheme]) and by typings that
   say they behave the same on equal inputs ([SIG_spec]): the logic only
   needs them as functions that sample and compute alike on both sides,
   and that a key compared with itself is equal to itself.
   Messages are group elements; verification keys, signing keys and
   signatures are first-order values, each with a predicate.

   Security is existential unforgeability under a chosen-message attack,
   in real-or-ideal form, for a signer that signs one message:

     module SIG_real () = struct              module SIG_ideal () = struct
       let (vk, sk) = keygen ()                 let (vk, sk) = keygen ()
                                                let signed = ref None
       let sign m = Sig.sign sk m               let sign m = signed := Some m; Sig.sign sk m
       let verify vk' m s =                     let verify vk' m s =
         Sig.verify vk' m s                       Sig.verify vk' m s
                                                  && (vk' <> vk || !signed = Some m)
     end                                      end

   Verification is the public algorithm for any key; under the module's
   own key, the ideal module accepts only the message that was signed.
   The two differ exactly when a forgery on another message verifies, so
   [ε_sig B], the advantage of an environment [B] between them, is its
   probability of forging.  One signature per key is enough for a one-shot
   channel, so this is the one-time variant of the notion. *)

From clutch.prob_eff_lang.probblaze Require Export notation valgroup.
From clutch.prob_eff_lang.probblaze Require Import class_instances.
From clutch.prob_eff_lang.probblaze Require Import logic adequacy sem_def sem_types sem_row sem_judgement.
From iris.bi Require Import monpred.
From clutch.prob_eff_lang.probblaze.eq Require Import eq_logic.
From clutch.prob_eff_lang.probblaze.uc Require Import advantage.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules.
From Stdlib Require Import Reals.

Import valgroup_notation.

(* The algorithms, and the values keys and signatures range over. *)
Class SIG_scheme := {
  sig_keygen : val;   (* 𝟙 → vk × sk *)
  sig_sign   : val;   (* sk → msg → sig *)
  sig_verify : val;   (* vk → msg → sig → bool *)
  sig_vk_eq  : val;   (* vk → vk → bool *)
  vk_ok : val → Prop;
  sk_ok : val → Prop;
  sg_ok : val → Prop;
}.

Section sig.
  Context `{SIG_scheme} {vg : val_group} {cg : clutch_group_struct}.

  (* The real module: the algorithms under a fresh key. *)
  Definition SIG_real : val :=
    λ: <>,
      let, ("vk", "sk") := sig_keygen #()%V in
      (("vk", λ: "m", sig_sign "sk" "m"),
       λ: "vk'" "m" "s", sig_verify "vk'" "m" "s").

  (* The ideal module: it records the message it signs, and accepts under
     its own key only that message. *)
  Definition SIG_ideal : val :=
    λ: <>,
      let, ("vk", "sk") := sig_keygen #()%V in
      let: "signed" := ref NONE in
      (("vk", λ: "m", "signed" <- SOME "m";; sig_sign "sk" "m"),
       λ: "vk'" "m" "s",
         if: sig_verify "vk'" "m" "s" then
           if: sig_vk_eq "vk'" "vk" then
             match: !"signed" with
               NONE => #false
             | SOME "m0" => veq "m0" "m"
             end
           else #true
         else #false).

End sig.

Section sig_types.
  Context `{!probblazeRGS Σ} `{SIG_scheme} {vg : val_group}.

  (* First-order values with a predicate: related values are equal. *)
  Definition sem_ty_gnd (φ : val → Prop) : sem_ty Σ := (λ v1 v2, ⌜v1 = v2 ∧ φ v1⌝)%I.

  Definition VK : sem_ty Σ := sem_ty_gnd vk_ok.
  Definition SK : sem_ty Σ := sem_ty_gnd sk_ok.
  Definition SG : sem_ty Σ := sem_ty_gnd sg_ok.

  (* The module's ports: the verification key and the one signature, and
     verification.  It takes nothing from the adversary. *)
  Definition SigPorts (θ : sem_row Σ) : sem_ty Σ :=
    ((VK × (𝔾 -{ ⟨⟩ }-∘ SG)) × (VK → 𝔾 → SG → 𝔹))%T.
  Definition NoAdv (θ : sem_row Σ) : sem_ty Σ := 𝟙%T.

End sig_types.

(* That the algorithms behave alike on both sides, and that a key compared
   with itself is equal, as a rule of the equivalence logic: comparing
   keys need not be a pure reduction (it compares group elements). *)
Class SIG_spec `{!probblazeRGS Σ} `{SIG_scheme} {vg : val_group} := {
  keygen_typed : ⊢ ⊨ᵥ sig_keygen ≤ sig_keygen : (𝟙 → VK × SK);
  sign_typed   : ⊢ ⊨ᵥ sig_sign ≤ sig_sign : (SK → 𝔾 → SG);
  verify_typed : ⊢ ⊨ᵥ sig_verify ≤ sig_verify : (VK → 𝔾 → SG → 𝔹);
  vk_eq_typed  : ⊢ ⊨ᵥ sig_vk_eq ≤ sig_vk_eq : (VK → VK → 𝔹);
  vk_eq_refl (a : val) E Kl Kr (X : eqThy Σ) (R : val → val → iPropD Σ) : vk_ok a →
    EQ fill Kl #true ≈ fill Kr #true @ E <|X|> {{ R }} ⊢
    EQ fill Kl (sig_vk_eq a a) ≈ fill Kr (sig_vk_eq a a) @ E <|X|> {{ R }};
}.

(* The advantage of an environment of the signature module, which is
   [Mod NoAdv SigPorts → 𝔹]: its probability of forging. *)
Definition ε_sig `{SIG_scheme} {vg : val_group} {cg : clutch_group_struct} (B : val) : R :=
  advantage B SIG_real SIG_ideal #true.
