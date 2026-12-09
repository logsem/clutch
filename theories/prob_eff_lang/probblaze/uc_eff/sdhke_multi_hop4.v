(* The last step of [sdh_multi_secure] as a bound on advantages, and the
   statement.

     QB q ⊳ WORLD_M (DH_LIB_rr DH_rand) (SIG_LIB SIGM_ideal SIGM_ideal)
     ≈ H1_Q q             exact               (sdhke_multi_lazy_left.v)
     ≤ IL_Q q             (q * (2 * q + 1) + 1) / N
                                              (sdhke_multi_ideal_step.v)
     ≈ IDEAL_SDH_Q q      exact               (sdhke_multi_lazy_ideal.v)

   With the step to [DH_LIB_rr DH_real] (q * q / N,
   sdhke_multi_rr_step.v) this is [ε_stat q] = (3 q² + q + 1) / N.

   The middle step needs the group order N to be prime (a nonzero
   exponent is invertible) and [WIRE_spec_r]: the simulator decodes a
   msg1 on the right only. *)

From iris.proofmode Require Import base proofmode classes.
From iris.bi Require Import monpred.
From iris.proofmode Require Import monpred.
From clutch.prob_eff_lang.probblaze Require Import primitive_laws proofmode.
From clutch.prob_eff_lang.probblaze Require Import notation metatheory semantics logic class_instances adequacy mode.
From clutch.prob_eff_lang.probblaze Require Import sem_def sem_types sem_row sem_judgement.
From clutch.prob_eff_lang.probblaze.eq Require Import eq_logic.
From clutch.prob_eff_lang.probblaze.examples.dhke Require Import dhke_def.
From clutch.prob_eff_lang.probblaze.uc Require Import advantage.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules sigm sdhke sdhke_typing
  sdhke_lib_steps sdhke_multi sdhke_multi_typing sdhke_multi_proof sdhke_multi_rr_step
  sdhke_multi_lazy sdhke_multi_lazy_left sdhke_multi_lazy_ideal sdhke_multi_ideal_step.
From Stdlib Require Import Reals Lra.

#[local] Set Default Proof Using "All".

Section hop4.
  Context `{WIRE} `{SIGM_scheme}.
  Context `{Hpre : probblazeRGpreS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  Context {G : ∀ `{!probblazeRGS Σ}, clutch_group (vg:=vg) (cg:=cg)}.
  Context `{!WIRE_model}.
  Context {WS : ∀ `{!probblazeRGS Σ}, @WIRE_spec Σ _ _ _ vg _}.
  Context {WSR : ∀ `{!probblazeRGS Σ}, @WIRE_spec_r Σ _ _ _ vg _}.
  Context {SS : ∀ `{!probblazeRGS Σ}, @SIGM_spec Σ _ _}.
  Context (n_prime : is_true (prime.prime (S (S n'')))).

  Lemma step_lz_M (q : nat) (A : val) (b : bool) :
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (ModA SDHAdvM KEPortsM → 𝔹)%T) →
    (advantage A (QB q ⊳ WORLD_M (DH_LIB_rr DH_rand) (SIG_LIB SIGM_ideal SIGM_ideal))%md
                 (H1_Q q) #b <= 0)%R.
  Proof.
    intros HA.
    apply (sem_typed_advantage_aff A _ _ (λ H : probblazeRGS Σ, ModA SDHAdvM KEPortsM) 0);
      [lra|exact HA|].
    split; intros HRGS; iIntros "_".
    - pose proof (world_step_lz (G := G HRGS) (WS := WS HRGS) (SS := SS HRGS) q) as [Hw].
      specialize (Hw Fwd). rewrite monPred_at_emp eq_lift_at /pick /= in Hw. by iApply Hw.
    - pose proof (world_step_lz (G := G HRGS) (WS := WS HRGS) (SS := SS HRGS) q) as [Hw].
      specialize (Hw Bwd). rewrite monPred_at_emp eq_lift_at /pick /= in Hw. by iApply Hw.
  Qed.

  Lemma step_p2_M (q : nat) (A : val) (b : bool) :
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (ModA SDHAdvM KEPortsM → 𝔹)%T) →
    (advantage A (H1_Q q) (IL_Q q) #b
       <= INR (q * (2 * q + 1) + 1) / INR (S (S n'')))%R.
  Proof.
    intros HA.
    apply (sem_typed_advantage_aff A _ _ (λ H : probblazeRGS Σ, ModA SDHAdvM KEPortsM)).
    { apply Rmult_le_pos; [apply pos_INR|left; apply Rinv_0_lt_compat, lt_0_INR; lia]. }
    { exact HA. }
    split; intros HRGS; iIntros "Herr".
    - pose proof (world_step_p2 (G := G HRGS) (WS := WS HRGS) (WSR := WSR HRGS)
                    (SS := SS HRGS) n_prime q) as [Hw].
      specialize (Hw Fwd). rewrite /Nr !monPred_at_embed eq_lift_at /pick /= in Hw. by iApply Hw.
    - pose proof (world_step_p2 (G := G HRGS) (WS := WS HRGS) (WSR := WSR HRGS)
                    (SS := SS HRGS) n_prime q) as [Hw].
      specialize (Hw Bwd). rewrite /Nr !monPred_at_embed eq_lift_at /pick /= in Hw. by iApply Hw.
  Qed.

  Lemma step_il_M (q : nat) (A : val) (b : bool) :
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (ModA SDHAdvM KEPortsM → 𝔹)%T) →
    (advantage A (IL_Q q) (IDEAL_SDH_Q q) #b <= 0)%R.
  Proof.
    intros HA.
    apply (sem_typed_advantage_aff A _ _ (λ H : probblazeRGS Σ, ModA SDHAdvM KEPortsM) 0);
      [lra|exact HA|].
    split; intros HRGS; iIntros "_";
      destruct (IL_IDEAL_typed (G := G HRGS) (WS := WS HRGS) (SS := SS HRGS) q)
        as [Hw2 Hw1].
    - pose proof (transitivity Hw1 (Mod_ModA_typed _ _ _ _)) as Hw1'.
      rewrite /sem_val_typed /tc_opaque in Hw1'. iDestruct (Hw1' with "[//]") as "#H". by iApply "H".
    - pose proof (transitivity Hw2 (Mod_ModA_typed _ _ _ _)) as Hw2'.
      rewrite /sem_val_typed /tc_opaque in Hw2'. iDestruct (Hw2' with "[//]") as "#H". by iApply "H".
  Qed.

  Lemma step_ideal_M (q : nat) (A : val) :
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (ModA SDHAdvM KEPortsM → 𝔹)%T) →
    (advantage A (QB q ⊳ WORLD_M (DH_LIB_rr DH_rand) (SIG_LIB SIGM_ideal SIGM_ideal))%md
                 (IDEAL_SDH_Q q) #true
       <= INR (q * (2 * q + 1) + 1) / INR (S (S n'')))%R.
  Proof.
    intros HA.
    apply (advantage_triangle _ _ (H1_Q q) _ _ 0 (INR (q * (2 * q + 1) + 1) / INR (S (S n'')))%R);
      [by apply step_lz_M| |lra].
    apply (advantage_triangle _ _ (IL_Q q) _ _ (INR (q * (2 * q + 1) + 1) / INR (S (S n''))) 0)%R;
      [by apply step_p2_M|by apply step_il_M|lra].
  Qed.

  Theorem sdh_multi_security : sdh_multi_secure.
  Proof.
    apply (sdh_multi_secure_of_world_steps (G := G) (WS := WS) (SS := SS)
             (λ q, INR (q * q) / INR (S (S n'')))
             (λ q, INR (q * (2 * q + 1) + 1) / INR (S (S n'')))%R).
    - intros q. rewrite /ε_stat. cbv beta.
      assert (3 * q * q + q + 1 = q * q + (q * (2 * q + 1) + 1))%nat as -> by lia.
      rewrite (plus_INR (q * q)) Rdiv_plus_distr. lra.
    - intros q A HA. by apply step_rr_M.
    - intros q A HA. by apply step_ideal_M.
  Qed.
End hop4.
