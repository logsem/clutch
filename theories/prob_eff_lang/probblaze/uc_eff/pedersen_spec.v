(* The Pedersen-style signature (pedersen.v) meets [SIG_spec]: its
   algorithms are related to themselves at the types of sig.v, and a key
   compared with itself is equal.  The proofs run the algorithms on both
   sides with the lemmas of pedersen_steps.v. *)

From iris.proofmode Require Import base proofmode classes.
From iris.bi Require Import monpred.
From iris.proofmode Require Import monpred.
From clutch Require Import stdpp_ext.
From clutch.prob_eff_lang.probblaze Require Import primitive_laws proofmode.
From clutch.prob_eff_lang.probblaze Require Import spec_rules spec_ra class_instances tactics.
From clutch.prob_eff_lang.probblaze Require Import notation metatheory semantics logic adequacy mode.
From clutch.prob_eff_lang.probblaze Require Import sem_def sem_types sem_row sem_sig sem_env sem_judgement compatibility.
From clutch.prob_eff_lang.probblaze.eq Require Import eq_logic eq_valgroup eq_compat.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules sig pedersen pedersen_steps.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".
#[local] Arguments Nat.modulo : simpl never.

Section pedersen_spec.
  Context `{!probblazeRGS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)}.
  Context {vgg : @val_group_generator vg}.
  #[local] Notation q := (S (S n'')).
  #[local] Existing Instance PS.
  #[local] Open Scope bi_scope.

  Lemma ps_keygen_eq : ⊢ ⟪ 𝟙 → VK × SK ⟫ ps_keygen ps_keygen.
  Proof.
    iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /ps_keygen /ot.sample. eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (a Ha). eq_pures_l. eq_pures_r.
    eq_exp_l. eq_exp_r. eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (x2 Hx2). eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (y2 Hy2). eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (x1 Hx1). eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (y1 Hy1). eq_pures_l. eq_pures_r.
    eq_exp_l. eq_exp_r. eq_exp_l. eq_exp_r. eq_mult_l. eq_mult_r.
    eq_exp_l. eq_exp_r. eq_exp_l. eq_exp_r. eq_mult_l. eq_mult_r. eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
    { iEval (rewrite (eq_ground_gnd' vk_ok)). iPureIntro. split; first done. by eexists _, _, _. }
    iEval (rewrite (eq_ground_gnd' sk_ok)). iPureIntro. split; first done.
    eexists _, _, _, _. split; last done. lia.
  Qed.

  Lemma ps_sign_eq : ⊢ ⟪ SK → 𝔾 → SG ⟫ ps_sign ps_sign.
  Proof.
    iModIntro. iApply eq_lift_arr. iIntros (kl kr) "Hk".
    iEval (rewrite (eq_ground_gnd' sk_ok)) in "Hk".
    iDestruct "Hk" as %[<- (x1 & x2 & y1 & y2 & Hlt & ->)].
    rewrite /ps_sign. eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. iModIntro. iApply eq_lift_arr. iIntros (ml mr) "Hm".
    iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(m & -> & ->).
    eq_pures_l. eq_pures_r. eq_int_of_vg_l. eq_int_of_vg_r. eq_pures_l. eq_pures_r.
    rewrite -!Nat2Z.inj_mul -!Nat2Z.inj_add !rem_nat.
    iApply eq_value. iModIntro. iEval (rewrite (eq_ground_gnd' sg_ok)). iPureIntro.
    split; first done. eexists _, _. split; last done. split; apply Nat.mod_upper_bound; lia.
  Qed.

  Lemma ps_verify_eq : ⊢ ⟪ VK → 𝔾 → SG → 𝔹 ⟫ ps_verify ps_verify.
  Proof.
    iModIntro. iApply eq_lift_arr. iIntros (kl kr) "Hk".
    iEval (rewrite (eq_ground_gnd' vk_ok)) in "Hk". iDestruct "Hk" as %[<- (h & X & Y & ->)].
    rewrite /ps_verify. eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. iModIntro. iApply eq_lift_arr. iIntros (ml mr) "Hm".
    iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(m & -> & ->).
    eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hs".
    iEval (rewrite (eq_ground_gnd' sg_ok)) in "Hs". iDestruct "Hs" as %[<- (s1 & s2 & _ & ->)].
    eq_pures_l. eq_pures_r. eq_int_of_vg_l. eq_int_of_vg_r.
    eq_exp_l. eq_exp_r. eq_mult_l. eq_mult_r. eq_exp_l. eq_exp_r. eq_exp_l. eq_exp_r.
    eq_mult_l. eq_mult_r. eq_eq_l. eq_eq_r.
    iApply eq_value. iModIntro. iApply eq_bool.
  Qed.

  Lemma ps_vk_eq_eq : ⊢ ⟪ VK → VK → 𝔹 ⟫ ps_vk_eq ps_vk_eq.
  Proof.
    iModIntro. iApply eq_lift_arr. iIntros (kl kr) "Hk".
    iEval (rewrite (eq_ground_gnd' vk_ok)) in "Hk". iDestruct "Hk" as %[<- (h & X & Y & ->)].
    rewrite /ps_vk_eq. eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. iModIntro. iApply eq_lift_arr. iIntros (kl kr) "Hk".
    iEval (rewrite (eq_ground_gnd' vk_ok)) in "Hk". iDestruct "Hk" as %[<- (h' & X' & Y' & ->)].
    eq_pures_l. eq_pures_r. eq_eq_l. eq_eq_r.
    destruct (bool_decide (h = h')); eq_pures_l; eq_pures_r.
    - eq_eq_l. eq_eq_r. destruct (bool_decide (X = X')); eq_pures_l; eq_pures_r.
      + eq_eq_l. eq_eq_r. iApply eq_value. iModIntro. iApply eq_bool.
      + iApply eq_value. iModIntro. iApply eq_bool.
    - iApply eq_value. iModIntro. iApply eq_bool.
  Qed.

  Lemma ps_vk_eq_refl (a : val) E Kl Kr X R : ps_vk_ok a →
    EQ fill Kl #true ≈ fill Kr #true @ E <|X|> {{ R }} ⊢
    EQ fill Kl (ps_vk_eq a a) ≈ fill Kr (ps_vk_eq a a) @ E <|X|> {{ R }}.
  Proof.
    intros (h & X' & Y & ->). iIntros "H".
    iApply eq_ps_vk_eq_l. iApply eq_ps_vk_eq_r.
    by rewrite bool_decide_eq_true_2.
  Qed.

  #[export] Instance PS_spec : @SIG_spec Σ _ PS vg := {|
    keygen_typed := eq_val_typed _ _ ps_keygen_eq;
    sign_typed := eq_val_typed _ _ ps_sign_eq;
    verify_typed := eq_val_typed _ _ ps_verify_eq;
    vk_eq_typed := eq_val_typed _ _ ps_vk_eq_eq;
    vk_eq_refl := ps_vk_eq_refl;
  |}.

End pedersen_spec.
