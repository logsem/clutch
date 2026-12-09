(* Towards [sdh_multi_secure] (sdhke_multi.v, the plan in its header).

   With [W dh sg := QB q ⊳ WORLD_M dh sg], this file proves the steps
   that are a library step or a reduction:

     REAL_SDH_Q q = W DH_LIB_real SIG_LIB_real
     ≈ W DH_LIB_real (Sig SIGM_real SIGM_real)        [step_sig_real_M], 0
     ≤ W DH_LIB_real (Sig SIGM_ideal SIGM_real)       [step_sig_A_M], ε_sigm (RED_SIG_A_M q A)
     ≤ W DH_LIB_real (Sig SIGM_ideal SIGM_ideal)      [step_sig_B_M], ε_sigm (RED_SIG_B_M q A)
     ...
     W (DH_LIB_rr DH_real) (Sig SIGM_ideal SIGM_ideal)
     ≤ W (DH_LIB_rr DH_rand) (Sig SIGM_ideal SIGM_ideal) [step_ddh_M], the DDH advantage

   The two whole-world steps in between and after are in
   sdhke_multi_rr_step.v and sdhke_multi_{lazy_left,ideal_step,lazy_ideal}.v;
   the statement follows from them ([sdh_multi_secure_of_world_steps]),
   in sdhke_multi_hop4.v.

   The library step is the one of [sdhke_lib_steps.v]
   ([SIG_LIB_real_mod_eq]), lifted through the bounded world.  The
   reductions are as in [sdhke_proof.v]: the reduction builds the world
   with the program [WORLD_Q_app], which reduces to it by pure steps. *)

From iris.proofmode Require Import base proofmode classes.
From iris.bi Require Import monpred.
From iris.proofmode Require Import monpred.
From clutch.prob_eff_lang.probblaze Require Import primitive_laws proofmode.
From clutch.prob_eff_lang.probblaze Require Import notation metatheory semantics logic class_instances adequacy mode.
From clutch.prob_eff_lang.probblaze Require Import sem_def sem_types sem_row sem_judgement.
From clutch.prob_eff_lang.probblaze.eq Require Import eq_logic.
From clutch.prob_eff_lang.probblaze.uc Require Import advantage uc_advantage.
From clutch.prob_eff_lang.probblaze.examples.dhke Require Import dhke_def.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules sig sigm sdhke sdhke_typing
  sdhke_lib_steps sdhke_proof sdhke_multi sdhke_multi_typing.
From Stdlib Require Import Reals Lra.

#[local] Set Default Proof Using "All".

(* ------------------------------------------------------------------ *)
(* The programs reduce to the worlds.                                  *)
(* ------------------------------------------------------------------ *)

Section pure.
  Context `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.

  (* One pure step of an application of values, under [K]. *)
  Ltac step K :=
    eapply rtc_l;
      [ apply (@language.pure_step_ctx _ _ (fill_ctx_no_handler K eq_refl)),
          nsteps_once_inv, (pure_exec (φ := True)); done | simpl ].
  Ltac step0 :=
    eapply rtc_l; [ apply nsteps_once_inv, (pure_exec (φ := True)); done | simpl ].

  Lemma WORLD_Q_app_pure (q : nat) (dh sg : val) :
    rtc pure_step (WORLD_Q_app q dh sg) (QB q ⊳ WORLD_M dh sg)%md.
  Proof.
    rewrite /WORLD_Q_app /WORLD_M. step [AppLCtx sg]. step [AppLCtx sg]. step0.
    etrans.
    { apply (rtc_pure_ctx [AppRCtx (comp_app (QB q)); AppRCtx (comp_app ROLES_M);
                           AppRCtx (comp_app WIRING_M); AppRCtx (tens_app dh)]).
      apply tens_app_pure. }
    etrans.
    { apply (rtc_pure_ctx [AppRCtx (comp_app (QB q)); AppRCtx (comp_app ROLES_M);
                           AppRCtx (comp_app WIRING_M)]).
      apply tens_app_pure. }
    etrans.
    { apply (rtc_pure_ctx [AppRCtx (comp_app (QB q)); AppRCtx (comp_app ROLES_M)]).
      apply comp_app_pure. }
    etrans.
    { apply (rtc_pure_ctx [AppRCtx (comp_app (QB q))]). apply comp_app_pure. }
    apply comp_app_pure.
  Qed.

  Lemma WORLD_Q_sig_app_pure (q : nat) (dh sA sB : val) :
    rtc pure_step (WORLD_Q_app q dh (SIG_LIB_app sA sB)) (QB q ⊳ WORLD_M dh (SIG_LIB sA sB))%md.
  Proof.
    etrans; first by apply (rtc_pure_ctx [AppRCtx (WORLD_Q_app q dh)]), SIG_LIB_app_pure.
    apply WORLD_Q_app_pure.
  Qed.

  Lemma DH_LIB_rr_app_pure (d : val) : rtc pure_step (DH_LIB_rr_app d) (DH_LIB_rr d).
  Proof. rewrite /DH_LIB_rr_app /DH_LIB_rr. step0. step0. done. Qed.

  Lemma WORLD_Q_rr_app_pure (q : nat) (d sg : val) :
    rtc pure_step (WORLD_Q_app q (DH_LIB_rr_app d) sg) (QB q ⊳ WORLD_M (DH_LIB_rr d) sg)%md.
  Proof.
    etrans; first by apply (rtc_pure_ctx [AppLCtx sg; AppRCtx (WORLD_Q_app q)]),
      DH_LIB_rr_app_pure.
    apply WORLD_Q_app_pure.
  Qed.
End pure.

(* ------------------------------------------------------------------ *)
(* The reductions: A's signatures, B's signatures, the DDH triple.     *)
(* ------------------------------------------------------------------ *)

Section reductions.
  Context `{WIRE} `{SIGM_scheme}.
  Context `{Hpre : probblazeRGpreS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.

  Lemma step_sig_A_M (q : nat) (A : val) (b : bool) :
    (advantage A (QB q ⊳ WORLD_M DH_LIB_real (SIG_LIB SIGM_real SIGM_real))%md
                 (QB q ⊳ WORLD_M DH_LIB_real (SIG_LIB SIGM_ideal SIGM_real))%md #b
       <= advantage (RED_SIG_A_M q A) SIGM_real SIGM_ideal #b)%R.
  Proof.
    etrans; first apply (advantage_pure_l_rev _ []
      (WORLD_Q_app q DH_LIB_real (SIG_LIB_app SIGM_real SIGM_real)) _ _);
      [done|apply WORLD_Q_sig_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [] _
      (WORLD_Q_app q DH_LIB_real (SIG_LIB_app SIGM_ideal SIGM_real)) _);
      [done|apply WORLD_Q_sig_app_pure|].
    etrans; first apply (advantage_reduction_ctx A
      [AppRCtx (WORLD_Q_app q DH_LIB_real); AppLCtx SIGM_real; AppRCtx SIG_LIB_app]).
    { done. }
    { intros vs w Hw. simpl. by rewrite Hw. }
    apply Rle_refl.
  Qed.

  Lemma step_sig_B_M (q : nat) (A : val) (b : bool) :
    (advantage A (QB q ⊳ WORLD_M DH_LIB_real (SIG_LIB SIGM_ideal SIGM_real))%md
                 (QB q ⊳ WORLD_M DH_LIB_real (SIG_LIB SIGM_ideal SIGM_ideal))%md #b
       <= advantage (RED_SIG_B_M q A) SIGM_real SIGM_ideal #b)%R.
  Proof.
    etrans; first apply (advantage_pure_l_rev _ []
      (WORLD_Q_app q DH_LIB_real (SIG_LIB_app SIGM_ideal SIGM_real)) _ _);
      [done|apply WORLD_Q_sig_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [] _
      (WORLD_Q_app q DH_LIB_real (SIG_LIB_app SIGM_ideal SIGM_ideal)) _);
      [done|apply WORLD_Q_sig_app_pure|].
    etrans; first apply (advantage_reduction_ctx A
      [AppRCtx (WORLD_Q_app q DH_LIB_real); AppRCtx (SIG_LIB_app SIGM_ideal)]).
    { done. }
    { intros vs w Hw. simpl. by rewrite Hw. }
    apply Rle_refl.
  Qed.

  Lemma step_ddh_M (q : nat) (A : val) (b : bool) :
    (advantage A (QB q ⊳ WORLD_M (DH_LIB_rr DH_real) (SIG_LIB SIGM_ideal SIGM_ideal))%md
                 (QB q ⊳ WORLD_M (DH_LIB_rr DH_rand) (SIG_LIB SIGM_ideal SIGM_ideal))%md #b
       <= advantage (RED_DDH_M q A) DH_real DH_rand #b)%R.
  Proof.
    set (sg := SIG_LIB SIGM_ideal SIGM_ideal).
    etrans; first apply (advantage_pure_l_rev _ [] (WORLD_Q_app q (DH_LIB_rr_app DH_real) sg) _ _);
      [done|apply WORLD_Q_rr_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [] _ (WORLD_Q_app q (DH_LIB_rr_app DH_rand) sg) _);
      [done|apply WORLD_Q_rr_app_pure|].
    etrans; first apply (advantage_reduction_ctx A
      [AppLCtx sg; AppRCtx (WORLD_Q_app q); AppRCtx DH_LIB_rr_app]).
    { done. }
    { intros vs w Hw. simpl. by rewrite Hw. }
    apply Rle_refl.
  Qed.
End reductions.

(* ------------------------------------------------------------------ *)
(* The library step in the bounded world.                              *)
(* ------------------------------------------------------------------ *)

Section lib_typing.
  Context `{!probblazeRGS Σ} `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.
  Context `{!WIRE_model} {WS : WIRE_spec} {SS : SIGM_spec}.

  (* The bounded world over related libraries. *)
  Lemma WORLD_Q_typed2 (q : nat) (dh dh' sg sg' : val) :
    (⊢ ⊨ᵥ dh ≤ dh' : Mod NoAdv DHLibs) →
    (⊢ ⊨ᵥ sg ≤ sg' : Mod VKPub SigLibs) →
    ⊢ ⊨ᵥ (QB q ⊳ WORLD_M dh sg)%md ≤ (QB q ⊳ WORLD_M dh' sg')%md : Mod SDHAdvM KEPortsM.
  Proof.
    intros Hdh Hsg. rewrite /WORLD_M /SDHAdvM.
    iApply comp_op_typed; first by iApply eq_val_typed; iApply QB_eq.
    iApply comp_op_typed; first by iApply eq_val_typed; iApply ROLES_M_eq.
    iApply comp_op_typed; first by iApply eq_val_typed; iApply WIRING_M_eq.
    iApply tens_op_typed; first iApply Hdh.
    iApply tens_op_typed; first iApply Hsg.
    iApply eq_val_typed. iApply MSG_LIB_eq.
  Qed.

  Lemma world_step_sig_real_M (q : nat) :
    (⊢ ⊨ᵥ REAL_SDH_Q q ≤ (QB q ⊳ WORLD_M DH_LIB_real (SIG_LIB SIGM_real SIGM_real))%md
       : Mod SDHAdvM KEPortsM) ∧
    (⊢ ⊨ᵥ (QB q ⊳ WORLD_M DH_LIB_real (SIG_LIB SIGM_real SIGM_real))%md ≤ REAL_SDH_Q q
       : Mod SDHAdvM KEPortsM).
  Proof.
    destruct (eq_val_typed_both _ _ _ SIG_LIB_real_mod_eq) as [Hs1 Hs2].
    pose proof (eq_val_typed _ _ DH_LIB_real_eq) as Hdh.
    split; by apply WORLD_Q_typed2.
  Qed.
End lib_typing.

(* ------------------------------------------------------------------ *)
(* The library step, and the statement from the remaining steps.       *)
(* ------------------------------------------------------------------ *)

Section security.
  Context `{WIRE} `{SIGM_scheme}.
  Context `{Hpre : probblazeRGpreS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  Context {G : ∀ `{!probblazeRGS Σ}, clutch_group (vg:=vg) (cg:=cg)}.
  Context `{!WIRE_model}.
  Context {WS : ∀ `{!probblazeRGS Σ}, @WIRE_spec Σ _ _ _ vg _}.
  Context {SS : ∀ `{!probblazeRGS Σ}, @SIGM_spec Σ _ _}.

  Lemma step_sig_real_M (q : nat) (A : val) (b : bool) :
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (ModA SDHAdvM KEPortsM → 𝔹)%T) →
    (advantage A (REAL_SDH_Q q)
                 (QB q ⊳ WORLD_M DH_LIB_real (SIG_LIB SIGM_real SIGM_real))%md #b <= 0)%R.
  Proof.
    intros HA.
    apply (sem_typed_advantage_aff A _ _ (λ H : probblazeRGS Σ, ModA SDHAdvM KEPortsM) 0);
      [lra|exact HA|].
    split; intros HRGS; iIntros "_";
      destruct (world_step_sig_real_M (G := G HRGS) (WS := WS HRGS) (SS := SS HRGS) q)
        as [Hw1 Hw2].
    - pose proof (transitivity Hw1 (Mod_ModA_typed _ _ _ _)) as Hw1'.
      rewrite /sem_val_typed /tc_opaque in Hw1'. iDestruct (Hw1' with "[//]") as "#H". by iApply "H".
    - pose proof (transitivity Hw2 (Mod_ModA_typed _ _ _ _)) as Hw2'.
      rewrite /sem_val_typed /tc_opaque in Hw2'. iDestruct (Hw2' with "[//]") as "#H". by iApply "H".
  Qed.

  (* The two whole-world steps that remain, with the statistical terms
     they cost, give the statement. *)
  Theorem sdh_multi_secure_of_world_steps (ε_rr ε_ideal : nat → R) :
    (∀ q, ε_rr q + ε_ideal q <= ε_stat q)%R →
    (∀ q A, (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (ModA SDHAdvM KEPortsM → 𝔹)%T) →
       advantage A (QB q ⊳ WORLD_M DH_LIB_real (SIG_LIB SIGM_ideal SIGM_ideal))%md
                   (QB q ⊳ WORLD_M (DH_LIB_rr DH_real) (SIG_LIB SIGM_ideal SIGM_ideal))%md #true
         <= ε_rr q)%R →
    (∀ q A, (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (ModA SDHAdvM KEPortsM → 𝔹)%T) →
       advantage A (QB q ⊳ WORLD_M (DH_LIB_rr DH_rand) (SIG_LIB SIGM_ideal SIGM_ideal))%md
                   (IDEAL_SDH_Q q) #true
         <= ε_ideal q)%R →
    sdh_multi_secure.
  Proof.
    intros Hε Hrr Hideal q A HA.
    set (εA := ε_sigm (RED_SIG_A_M q A)). set (εB := ε_sigm (RED_SIG_B_M q A)).
    set (εD := advantage (RED_DDH_M q A) DH_real DH_rand #true).
    specialize (Hε q).
    set (W := λ dh sg, (QB q ⊳ WORLD_M dh sg)%md).
    apply (advantage_triangle _ _ (W DH_LIB_real (SIG_LIB SIGM_real SIGM_real)) _ _
             0 (εA + εB + εD + ε_stat q)); [by apply step_sig_real_M| |lra].
    apply (advantage_triangle _ _ (W DH_LIB_real (SIG_LIB SIGM_ideal SIGM_real)) _ _
             εA (εB + εD + ε_stat q)); [apply step_sig_A_M| |lra].
    apply (advantage_triangle _ _ (W DH_LIB_real (SIG_LIB SIGM_ideal SIGM_ideal)) _ _
             εB (εD + ε_stat q)); [apply step_sig_B_M| |lra].
    apply (advantage_triangle _ _ (W (DH_LIB_rr DH_real) (SIG_LIB SIGM_ideal SIGM_ideal)) _ _
             (ε_rr q) (εD + ε_ideal q)); [by apply Hrr| |lra].
    apply (advantage_triangle _ _ (W (DH_LIB_rr DH_rand) (SIG_LIB SIGM_ideal SIGM_ideal)) _ _
             εD (ε_ideal q)); [apply step_ddh_M|by apply Hideal|lra].
  Qed.
End security.
