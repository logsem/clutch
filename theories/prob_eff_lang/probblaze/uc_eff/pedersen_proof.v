(* Security of the Pedersen-style one-time signature (pedersen.v): for an
   environment that instantiates the signature module once, its forging
   advantage is at most the advantage of the reduction against the
   discrete-logarithm relation problem, plus [1/q].  The steps are in
   pedersen_steps.v; here the reduction on the real challenger, and the
   chain. *)

From iris.proofmode Require Import base proofmode classes.
From iris.base_logic.lib Require Import na_invariants.
From iris.bi Require Import monpred.
From iris.proofmode Require Import monpred.
From clutch Require Import stdpp_ext.
From clutch.prob_eff_lang.probblaze Require Import primitive_laws proofmode.
From clutch.prob_eff_lang.probblaze Require Import spec_rules spec_ra class_instances tactics.
From clutch.prob_eff_lang.probblaze Require Import notation metatheory semantics logic adequacy mode.
From clutch.prob_eff_lang.probblaze Require Import sem_def sem_types sem_row sem_sig sem_env sem_judgement compatibility.
From clutch.prob_eff_lang.probblaze.eq Require Import eq_logic eq_valgroup eq_compat.
From clutch.prob_eff_lang.probblaze.uc Require Import advantage uc_advantage.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules sig ot ot_eq ot_arith pedersen
  pedersen_arith pedersen_steps.
From Stdlib Require Import Reals.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".
#[local] Arguments Nat.modulo : simpl never.

Section ps_real.
  Context `{!probblazeRGS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)}.
  Context {vgg : @val_group_generator vg}.
  #[local] Notation q := (S (S n'')).
  Context `{q_prime : is_true (prime.prime q)}.
  #[local] Existing Instance PS.
  #[local] Open Scope bi_scope.

  Ltac decide_lit :=
    match goal with
    | |- context [@bool_decide (?a = ?b) _] =>
        let H := fresh "Hd" in
        destruct (decide (a = b)) as [H|H];
        [rewrite (@bool_decide_eq_true_2 _ _ H)|rewrite (@bool_decide_eq_false_2 _ _ H)]
    end.

  (* The reduction on the real challenger accepts what verifies: the
     relation it reports at the first forgery is always valid. *)
  Definition real_inv (sr rr : loc) : iPropD Σ :=
    (∃ ov : val, sr ↦ᵣ ov ∗ ⌜ov = NONEV ∨ ∃ m0 : vgG, ov = SOMEV (vgval m0)⌝) ∗
    (rr ↦ᵣ NONEV ∨ rr ↦ᵣ SOMEV #true).

  (* Closing the invariant with the answer [true]. *)
  Ltac close_W :=
    iApply eq_na_close_rule; iFrame "Hclose";
    iSplitL "Hsr Hrr";
    [iNext; iSplitL "Hsr"; [iExists _; iFrame; iPureIntro; first [by left|right; by eexists]|by iRight]|];
    iApply eq_value; iModIntro; iApply eq_bool.

  (* The challenger's check of the reported relation: in range,
     different, and of the same element. *)
  Ltac check_W H :=
    rewrite /dlr_check /in_range; eq_pures_r;
    do 8 (rewrite bool_decide_eq_true_2; [|lia]; eq_pures_r);
    decide_lit; eq_pures_r;
    [decide_lit; eq_pures_r; [exfalso; apply H; simplify_eq; split; lia|]|];
    repeat (first [eq_exp_r | eq_mult_r]); eq_eq_r;
    rewrite bool_decide_eq_true_2 //; eq_pures_r; eq_store_r; eq_pures_r; close_W.

  Lemma real_W_EQ : ⊢ ⟪ Mod NoAdv SigPorts ⟫ SIG_real (PS_W DLR_real).
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /SIG_real /PS_W /PS_W_body /DLR_real /PS_PORTS /ps_ports.
    cbn [sig_keygen sig_sign sig_verify sig_vk_eq PS].
    rewrite /ps_keygen /sample. eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (a Ha). eq_pures'.
    eq_couple_rand_rand. iIntros (x2 Hx2). eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (y2 Hy2). eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (x1 Hx1). eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (y1 Hy1). eq_pures'.
    eq_alloc_r sr as "Hsr". eq_pures_r. eq_alloc_r rr as "Hrr". eq_pures_r.
    iApply (eq_na_alloc (real_inv sr rr) NPS).
    iSplitL "Hsr Hrr"; first (iNext; iSplitL "Hsr"; [iExists _; iFrame; by iLeft|by iLeft]).
    iIntros "#I". iApply eq_value. iModIntro.
    rewrite /SigPorts. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
      { iEval (rewrite (eq_ground_gnd' vk_ok)). iPureIntro. split; first done. by eexists _, _, _. }
      (* The signature. *)
      iApply eq_lift_arr. iIntros (ml mr) "Hm".
      iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(m & -> & ->).
      eq_pures_l. eq_pures_r.
      iApply (eq_na_open _ _ NPS); first done. iFrame "I".
      iIntros "[>((%ov & Hsr & _) & Hr) Hclose]".
      eq_store_r. eq_pures_r.
      iApply (eq_ps_sign_l _ _ _ _ _ _ []). iApply (eq_ps_sign_r _ _ _ _ _ _ []). rewrite /ps_sign_sem.
      iApply eq_na_close_rule. iFrame "Hclose".
      iSplitL "Hsr Hr"; first (iNext; iFrame; iPureIntro; right; by exists m).
      iApply eq_value. iModIntro. iEval (rewrite (eq_ground_gnd' sg_ok)). iPureIntro.
      split; first done. eexists _, _. split; last done. split; apply Nat.mod_upper_bound; lia. }
    (* Verification. *)
    iModIntro. iApply eq_lift_arr. iIntros (kl kr) "Hk".
    iEval (rewrite (eq_ground_gnd' vk_ok)) in "Hk". iDestruct "Hk" as %[<- (h' & X' & Y' & ->)].
    eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. iModIntro. iApply eq_lift_arr. iIntros (ml mr) "Hm".
    iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(m & -> & ->).
    eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hs".
    iEval (rewrite (eq_ground_gnd' sg_ok)) in "Hs".
    iDestruct "Hs" as %[<- (s1 & s2 & [Hs1 Hs2] & ->)].
    eq_pures_l. eq_pures_r.
    iApply (eq_ps_verify_l _ _ _ _ _ _ _ []). eq_reshape_r (ps_verify _ _ _). iApply eq_ps_verify_r.
    destruct (ps_verify_sem h' X' Y' m s1 s2) eqn:Hver; last first.
    { eq_pures_r. iApply eq_value. iModIntro. iApply eq_bool. }
    eq_pures_r.
    eq_reshape_r (ps_vk_eq _ _). iApply eq_ps_vk_eq_r.
    destruct (decide (h' = (g ^+ a)%g ∧ X' = (g ^+ x1 * g ^+ a ^+ x2)%g ∧ Y' = (g ^+ y1 * g ^+ a ^+ y2)%g))
      as [(-> & -> & ->)|Hne]; last first.
    { rewrite bool_decide_eq_false_2 //. eq_pures_r. iApply eq_value. iModIntro. iApply eq_bool. }
    rewrite bool_decide_eq_true_2 //. eq_pures_r.
    (* The relation that the reduction reports is valid: the forgery and the
       signature both verify. *)
    have Hrel : ∀ r1 r2 : nat, r1 = ((x1 + int_of_vg_sem m * y1) `mod` q)%nat →
                r2 = ((x2 + int_of_vg_sem m * y2) `mod` q)%nat →
                (g ^+ s1 * (g ^+ a) ^+ s2 = g ^+ r1 * (g ^+ a) ^+ r2)%g.
    { intros r1 r2 -> ->. rewrite /ps_verify_sem in Hver. apply bool_decide_eq_true_1 in Hver.
      rewrite Hver (sign_correct q_prime) //. }
    iApply (eq_na_open _ _ NPS); first done. iFrame "I".
    iIntros "[>((%ov & Hsr & %Hov) & Hr) Hclose]".
    set (r1 := ((x1 + int_of_vg_sem m * y1) `mod` q)%nat).
    set (r2 := ((x2 + int_of_vg_sem m * y2) `mod` q)%nat).
    have Hr1 : (r1 < q)%nat by apply Nat.mod_upper_bound; lia.
    have Hr2 : (r2 < q)%nat by apply Nat.mod_upper_bound; lia.
    have Hgr := Hrel r1 r2 eq_refl eq_refl.
    destruct Hov as [->|(m0 & ->)]; eq_load_r; eq_pures_r.
    - iDestruct "Hr" as "[Hrr|Hrr]".
      + eq_load_r. eq_pures_r. (eq_reshape_r (ps_sign _ _); iApply eq_ps_sign_r; rewrite /ps_sign_sem -/r1 -/r2; eq_pures_r;
          destruct (decide (s1 = r1 ∧ s2 = r2)) as [[-> ->]|Hnh];
          [rewrite bool_decide_eq_true_2 //; eq_pures_r; rewrite bool_decide_eq_true_2 //; eq_pures_r;
           eq_store_r; eq_pures_r; close_W
          |decide_lit; eq_pures_r;
           [decide_lit; eq_pures_r; [exfalso; apply Hnh; simplify_eq; split; lia|check_W Hnh]
           |check_W Hnh]]).
      + eq_load_r. eq_pures_r. close_W.
    - eq_eq_r. destruct (decide (m0 = m)) as [<-|Hm].
      + rewrite bool_decide_eq_true_2 //. eq_pures_r.
        iApply eq_na_close_rule; iFrame "Hclose".
        iSplitL "Hsr Hr"; first (iNext; iFrame; iPureIntro; right; by exists m0).
        iApply eq_value; iModIntro; iApply eq_bool.
      + rewrite bool_decide_eq_false_2 //. eq_pures_r.
        iDestruct "Hr" as "[Hrr|Hrr]".
        * eq_load_r. eq_pures_r. (eq_reshape_r (ps_sign _ _); iApply eq_ps_sign_r; rewrite /ps_sign_sem -/r1 -/r2; eq_pures_r;
          destruct (decide (s1 = r1 ∧ s2 = r2)) as [[-> ->]|Hnh];
          [rewrite bool_decide_eq_true_2 //; eq_pures_r; rewrite bool_decide_eq_true_2 //; eq_pures_r;
           eq_store_r; eq_pures_r; close_W
          |decide_lit; eq_pures_r;
           [decide_lit; eq_pures_r; [exfalso; apply Hnh; simplify_eq; split; lia|check_W Hnh]
           |check_W Hnh]]).
        * eq_load_r. eq_pures_r. close_W.
  Qed.

End ps_real.

Lemma PS_W_app_pure {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}
    (dl : val) : rtc pure_step (PS_W_app dl) (PS_W dl).
Proof.
  rewrite /PS_W_app /PS_W.
  eapply rtc_l; first (apply nsteps_once_inv, (pure_exec (φ := True)); done).
  simpl. eapply rtc_l; first (apply nsteps_once_inv, (pure_exec (φ := True)); done).
  done.
Qed.

Section ps_security.
  Context `{Hpre : probblazeRGpreS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  Context {G : ∀ `{!probblazeRGS Σ}, clutch_group (vg:=vg) (cg:=cg)}.
  #[local] Notation q := (S (S n'')).
  Context `{q_prime : is_true (prime.prime q)}.
  #[local] Existing Instance PS.
  #[local] Open Scope R_scope.

  Lemma one_q_nonneg : 0 <= 1 / q.
  Proof. apply Rcomplements.Rdiv_le_0_compat; first lra. apply lt_0_INR. lia. Qed.

  (* An exact step, for an environment of the module, in either direction. *)
  Lemma exact_adv (B e e' : val) :
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed B B (Mod NoAdv SigPorts → 𝔹)%T) →
    (∀ `{probblazeRGS Σ}, ⊢ ⟪ Mod NoAdv SigPorts ⟫ e e') →
    advantage B e e' #true <= 0 ∧ advantage B e' e #true <= 0.
  Proof.
    intros HB Heq. split.
    - apply (sem_typed_advantage_aff B _ _ (λ H : probblazeRGS Σ, Mod NoAdv SigPorts) 0);
        [lra|exact HB|].
      split; intros HRGS; iIntros "_".
      + pose proof (Heq HRGS) as [Hq]. specialize (Hq Fwd).
        rewrite eq_lift_at /pick /= in Hq. by iApply Hq.
      + pose proof (Heq HRGS) as [Hq]. specialize (Hq Bwd).
        rewrite eq_lift_at /pick /= in Hq. by iApply Hq.
    - apply (sem_typed_advantage_aff B _ _ (λ H : probblazeRGS Σ, Mod NoAdv SigPorts) 0);
        [lra|exact HB|].
      split; intros HRGS; iIntros "_".
      + pose proof (Heq HRGS) as [Hq]. specialize (Hq Bwd).
        rewrite eq_lift_at /pick /= in Hq. by iApply Hq.
      + pose proof (Heq HRGS) as [Hq]. specialize (Hq Fwd).
        rewrite eq_lift_at /pick /= in Hq. by iApply Hq.
  Qed.

  (* The [1/q] step, for an environment that instantiates the module once. *)
  Lemma hl_adv (B : val) :
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed B B (ModA NoAdv SigPorts → 𝔹)%T) →
    advantage B (PS_H_l true) (PS_H_l false) #true <= 1 / q.
  Proof.
    intros HB.
    apply (sem_typed_advantage_aff B _ _ (λ H : probblazeRGS Σ, ModA NoAdv SigPorts) (1 / q)
             one_q_nonneg); first exact HB.
    split; intros HRGS; iIntros "He".
    - pose proof (hl_EQ (G := G HRGS) (q_prime := q_prime)) as [H]. specialize (H Fwd).
      rewrite !monPred_at_embed eq_lift_at /pick /= in H. by iApply H.
    - pose proof (hl_EQ (G := G HRGS) (q_prime := q_prime)) as [H]. specialize (H Bwd).
      rewrite !monPred_at_embed eq_lift_at /pick /= in H. by iApply H.
  Qed.

  (* The reduction. *)
  Lemma dlr_adv (B : val) :
    advantage B (PS_W DLR_real) (PS_W DLR_ideal) #true <= ε_dlr (RED_PS B).
  Proof.
    etrans; first apply (advantage_pure_l_rev _ [] (PS_W_app DLR_real) _ _);
      [done|apply PS_W_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [] _ (PS_W_app DLR_ideal) _);
      [done|apply PS_W_app_pure|].
    etrans; first apply (advantage_reduction_ctx B [AppRCtx PS_W_app]).
    { done. }
    { intros vs w Hw. simpl. by rewrite Hw. }
    apply Rle_refl.
  Qed.

  Theorem ps_security : ps_secure.
  Proof.
    intros B HB. rewrite /ε_sig.
    have HBm : ∀ `{probblazeRGS Σ}, ⊢ sem_val_typed B B (Mod NoAdv SigPorts → 𝔹)%T.
    { intros HRGS. iApply env_ModA_Mod. iApply HB. }
    pose proof (exact_adv _ _ _ HBm (λ H, real_W_EQ (G := G H) (q_prime := q_prime))) as [H0 _].
    pose proof (exact_adv _ _ _ HBm (λ H, W_ideal_He_EQ (G := G H) (q_prime := q_prime))) as [H1 _].
    pose proof (exact_adv _ _ _ HBm (λ H, He_E1_EQ (G := G H) (q_prime := q_prime) true)) as [H2 _].
    pose proof (exact_adv _ _ _ HBm (λ H, E1_E2_EQ (G := G H) (q_prime := q_prime) true)) as [H3 _].
    pose proof (exact_adv _ _ _ HBm (λ H, E2_Hl_EQ (G := G H) (q_prime := q_prime) true)) as [H4 _].
    pose proof (exact_adv _ _ _ HBm (λ H, E2_Hl_EQ (G := G H) (q_prime := q_prime) false)) as [_ H5].
    pose proof (exact_adv _ _ _ HBm (λ H, E1_E2_EQ (G := G H) (q_prime := q_prime) false)) as [_ H6].
    pose proof (exact_adv _ _ _ HBm (λ H, He_E1_EQ (G := G H) (q_prime := q_prime) false)) as [_ H7].
    pose proof (exact_adv _ _ _ HBm (λ H, ideal_He_EQ (G := G H) (q_prime := q_prime))) as [_ H8].
    pose proof (hl_adv B HB) as Hl.
    pose proof (dlr_adv B) as Hd.
    apply (advantage_triangle _ _ (PS_W DLR_real) _ _ 0 (ε_dlr (RED_PS B) + 1 / q)); [done| |lra].
    apply (advantage_triangle _ _ (PS_W DLR_ideal) _ _ (ε_dlr (RED_PS B)) (1 / q)); [done| |lra].
    apply (advantage_triangle _ _ (PS_H_e true) _ _ 0 (1 / q)); [done| |lra].
    apply (advantage_triangle _ _ (PS_E1 true) _ _ 0 (1 / q)); [done| |lra].
    apply (advantage_triangle _ _ (PS_E2 true) _ _ 0 (1 / q)); [done| |lra].
    apply (advantage_triangle _ _ (PS_H_l true) _ _ 0 (1 / q)); [done| |lra].
    apply (advantage_triangle _ _ (PS_H_l false) _ _ (1 / q) 0); [done| |lra].
    apply (advantage_triangle _ _ (PS_E2 false) _ _ 0 0); [done| |lra].
    apply (advantage_triangle _ _ (PS_E1 false) _ _ 0 0); [done| |lra].
    apply (advantage_triangle _ _ (PS_H_e false) _ _ 0 0); [done|done|lra].
  Qed.

End ps_security.
