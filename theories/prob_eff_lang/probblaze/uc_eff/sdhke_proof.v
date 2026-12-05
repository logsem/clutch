(* The steps of the signed DHKE's proof (sdhke.v, the plan in its header).

   Steps 1 and 4 are library steps ([sdhke_lib_steps.v]): the worlds are
   equivalent, so no environment tells them apart.

   Steps 2, 3 and 6 replace a challenger inside the world: A's signature
   module, B's signature module, and the DDH triple.  Each is a reduction:
   the environment, with the rest of the world around the challenger,
   is an environment of the challenger ([RED_SIG_A], [RED_SIG_B],
   [RED_DDH]).  The worlds are values built from module operators; the
   reductions build them with the programs [WORLD_app], [SIG_LIB_app] and
   [DH_LIB_ddh_app], which reduce to them by pure steps. *)

From iris.proofmode Require Import base proofmode classes.
From iris.bi Require Import monpred.
From iris.proofmode Require Import monpred.
From clutch.prob_eff_lang.probblaze Require Import primitive_laws proofmode.
From clutch.prob_eff_lang.probblaze Require Import notation metatheory semantics logic class_instances adequacy mode.
From clutch.prob_eff_lang.probblaze Require Import sem_def sem_types sem_row sem_judgement.
From clutch.prob_eff_lang.probblaze.eq Require Import eq_logic.
From clutch.prob_eff_lang.probblaze.uc Require Import advantage uc_advantage.
From clutch.prob_eff_lang.probblaze.examples.dhke Require Import dhke_def.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules sig sigm sdhke sdhke_typing sdhke_lib_steps sdhke_world_steps
  sdhke_ideal_steps.
From Stdlib Require Import Reals Lra.

#[local] Set Default Proof Using "All".

(* ------------------------------------------------------------------ *)
(* The programs reduce to the worlds.                                  *)
(* ------------------------------------------------------------------ *)

Section pure.
  Context `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.

  Lemma rtc_pure_ctx K e e' : rtc pure_step e e' → rtc pure_step (fill K e) (fill K e').
  Proof. apply rtc_congruence. intros ???. by apply logic.pure_step_ctx. Qed.

  (* One pure step of an application of values, under [K]. *)
  Ltac step K :=
    eapply rtc_l;
      [ apply (@language.pure_step_ctx _ _ (fill_ctx_no_handler K eq_refl)),
          nsteps_once_inv, (pure_exec (φ := True)); done | simpl ].
  Ltac step0 :=
    eapply rtc_l; [ apply nsteps_once_inv, (pure_exec (φ := True)); done | simpl ].

  Lemma SIG_LIB_app_pure (sA sB : val) : rtc pure_step (SIG_LIB_app sA sB) (SIG_LIB sA sB).
  Proof. rewrite /SIG_LIB_app /SIG_LIB. step [AppLCtx sB]. step [AppLCtx sB]. step0. step0. done. Qed.

  Lemma DH_LIB_ddh_app_pure (d : val) : rtc pure_step (DH_LIB_ddh_app d) (DH_LIB_ddh d).
  Proof. rewrite /DH_LIB_ddh_app /DH_LIB_ddh. step0. step0. done. Qed.

  Lemma WORLD_app_pure (dh sg : val) : rtc pure_step (WORLD_app dh sg) (WORLD dh sg).
  Proof.
    rewrite /WORLD_app /WORLD. step [AppLCtx sg]. step [AppLCtx sg]. step0.
    set (IR := (INITIATOR ⊗ RESPONDER)%md).
    etrans.
    { apply (rtc_pure_ctx [AppRCtx (comp_app IR); AppRCtx (comp_app WIRING); AppLCtx id_mod;
                           AppRCtx tens_app; AppRCtx (tens_app dh)]).
      apply tens_app_pure. }
    etrans.
    { apply (rtc_pure_ctx [AppRCtx (comp_app IR); AppRCtx (comp_app WIRING); AppLCtx id_mod;
                           AppRCtx tens_app]).
      apply tens_app_pure. }
    etrans.
    { apply (rtc_pure_ctx [AppRCtx (comp_app IR); AppRCtx (comp_app WIRING)]).
      apply tens_app_pure. }
    etrans.
    { apply (rtc_pure_ctx [AppRCtx (comp_app IR)]). apply comp_app_pure. }
    apply comp_app_pure.
  Qed.

  Lemma WORLD_sig_app_pure (dh sA sB : val) :
    rtc pure_step (WORLD_app dh (SIG_LIB_app sA sB)) (WORLD dh (SIG_LIB sA sB)).
  Proof.
    etrans; first by apply (rtc_pure_ctx [AppRCtx (WORLD_app dh)]), SIG_LIB_app_pure.
    apply WORLD_app_pure.
  Qed.

  Lemma WORLD_ddh_app_pure (d sg : val) :
    rtc pure_step (WORLD_app (DH_LIB_ddh_app d) sg) (WORLD (DH_LIB_ddh d) sg).
  Proof.
    etrans; first by apply (rtc_pure_ctx [AppLCtx sg; AppRCtx WORLD_app]), DH_LIB_ddh_app_pure.
    apply WORLD_app_pure.
  Qed.
End pure.

(* ------------------------------------------------------------------ *)
(* Steps 2, 3 and 6.                                                   *)
(* ------------------------------------------------------------------ *)

Section reductions.
  Context `{WIRE} `{SIGM_scheme}.
  Context `{Hpre : probblazeRGpreS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.

  (* Step 2: A's signatures become ideal. *)
  Lemma step_sig_A (A : val) (b : bool) :
    (advantage A (WORLD DH_LIB_real (SIG_LIB SIGM_real SIGM_real))
                 (WORLD DH_LIB_real (SIG_LIB SIGM_ideal SIGM_real)) #b
       <= advantage (RED_SIG_A A) SIGM_real SIGM_ideal #b)%R.
  Proof.
    etrans; first apply (advantage_pure_l_rev _ []
      (WORLD_app DH_LIB_real (SIG_LIB_app SIGM_real SIGM_real)) _ _);
      [done|apply WORLD_sig_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [] _
      (WORLD_app DH_LIB_real (SIG_LIB_app SIGM_ideal SIGM_real)) _);
      [done|apply WORLD_sig_app_pure|].
    etrans; first apply (advantage_reduction_ctx A
      [AppRCtx (WORLD_app DH_LIB_real); AppLCtx SIGM_real; AppRCtx SIG_LIB_app]).
    { done. }
    { intros vs w Hw. simpl. by rewrite Hw. }
    apply Rle_refl.
  Qed.

  (* Step 3: B's signatures become ideal. *)
  Lemma step_sig_B (A : val) (b : bool) :
    (advantage A (WORLD DH_LIB_real (SIG_LIB SIGM_ideal SIGM_real))
                 (WORLD DH_LIB_real (SIG_LIB SIGM_ideal SIGM_ideal)) #b
       <= advantage (RED_SIG_B A) SIGM_real SIGM_ideal #b)%R.
  Proof.
    etrans; first apply (advantage_pure_l_rev _ []
      (WORLD_app DH_LIB_real (SIG_LIB_app SIGM_ideal SIGM_real)) _ _);
      [done|apply WORLD_sig_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [] _
      (WORLD_app DH_LIB_real (SIG_LIB_app SIGM_ideal SIGM_ideal)) _);
      [done|apply WORLD_sig_app_pure|].
    etrans; first apply (advantage_reduction_ctx A
      [AppRCtx (WORLD_app DH_LIB_real); AppRCtx (SIG_LIB_app SIGM_ideal)]).
    { done. }
    { intros vs w Hw. simpl. by rewrite Hw. }
    apply Rle_refl.
  Qed.

  (* Step 6: the DDH triple becomes random. *)
  Lemma step_ddh (A : val) (b : bool) :
    (advantage A (WORLD (DH_LIB_ddh DH_real) (SIG_LIB SIGM_ideal SIGM_ideal))
                 (WORLD (DH_LIB_ddh DH_rand) (SIG_LIB SIGM_ideal SIGM_ideal)) #b
       <= advantage (RED_DDH A) DH_real DH_rand #b)%R.
  Proof.
    set (sg := SIG_LIB SIGM_ideal SIGM_ideal).
    etrans; first apply (advantage_pure_l_rev _ [] (WORLD_app (DH_LIB_ddh_app DH_real) sg) _ _);
      [done|apply WORLD_ddh_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [] _ (WORLD_app (DH_LIB_ddh_app DH_rand) sg) _);
      [done|apply WORLD_ddh_app_pure|].
    etrans; first apply (advantage_reduction_ctx A
      [AppLCtx sg; AppRCtx WORLD_app; AppRCtx DH_LIB_ddh_app]).
    { done. }
    { intros vs w Hw. simpl. by rewrite Hw. }
    apply Rle_refl.
  Qed.
End reductions.

(* ------------------------------------------------------------------ *)
(* Steps 1, 4 and 5.                                                   *)
(* ------------------------------------------------------------------ *)

Section lib_steps.
  Context `{WIRE} `{SIGM_scheme}.
  Context `{Hpre : probblazeRGpreS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  Context {G : ∀ `{!probblazeRGS Σ}, clutch_group (vg:=vg) (cg:=cg)}.
  Context `{!WIRE_model}.
  Context {WS : ∀ `{!probblazeRGS Σ}, @WIRE_spec Σ _ _ _ vg _}.
  Context {SS : ∀ `{!probblazeRGS Σ}, @SIGM_spec Σ _ _}.

  (* Step 1: raw keys and the public algorithms are [SIGM_real]. *)
  Lemma step_sig_real (A : val) (b : bool) :
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (Mod SDHNet KEPorts → 𝔹)%T) →
    (advantage A REAL_SDH (WORLD DH_LIB_real (SIG_LIB SIGM_real SIGM_real)) #b <= 0)%R.
  Proof.
    intros HA.
    apply (sem_typed_advantage_aff A _ _ (λ H : probblazeRGS Σ, Mod SDHNet KEPorts) 0);
      [lra|exact HA|].
    split; intros HRGS; iIntros "_";
      destruct (world_step_sig_real (G := G HRGS) (WS := WS HRGS) (SS := SS HRGS)) as [Hw1 Hw2].
    - rewrite /sem_val_typed /tc_opaque in Hw1. iDestruct Hw1 as "#H". by iApply "H".
    - rewrite /sem_val_typed /tc_opaque in Hw2. iDestruct Hw2 as "#H". by iApply "H".
  Qed.

  (* Step 4: a tape per party, under the ideal signatures. *)
  Lemma step_dh_tape (A : val) (b : bool) :
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (Mod SDHNet KEPorts → 𝔹)%T) →
    (advantage A (WORLD DH_LIB_real (SIG_LIB SIGM_ideal SIGM_ideal))
                 (WORLD DH_LIB_tape (SIG_LIB SIGM_ideal SIGM_ideal)) #b <= 0)%R.
  Proof.
    intros HA.
    apply (sem_typed_advantage_aff A _ _ (λ H : probblazeRGS Σ, Mod SDHNet KEPorts) 0);
      [lra|exact HA|].
    split; intros HRGS; iIntros "_";
      destruct (world_step_dh_tape_ideal (G := G HRGS) (WS := WS HRGS) (SS := SS HRGS))
        as [Hw1 Hw2].
    - rewrite /sem_val_typed /tc_opaque in Hw1. iDestruct Hw1 as "#H". by iApply "H".
    - rewrite /sem_val_typed /tc_opaque in Hw2. iDestruct Hw2 as "#H". by iApply "H".
  Qed.
  (* Step 5: each party's exponent is fixed in advance, and the shared
     key is the DDH triple's third component. *)
  Lemma step_ddh_real (A : val) (b : bool) :
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (Mod SDHNet KEPorts → 𝔹)%T) →
    (advantage A (WORLD DH_LIB_tape (SIG_LIB SIGM_ideal SIGM_ideal))
                 (WORLD (DH_LIB_ddh DH_real) (SIG_LIB SIGM_ideal SIGM_ideal)) #b <= 0)%R.
  Proof.
    intros HA.
    apply (sem_typed_advantage_aff A _ _ (λ H : probblazeRGS Σ, Mod SDHNet KEPorts) 0);
      [lra|exact HA|].
    split; intros HRGS; iIntros "_";
      destruct (world_step_ddh_real_typed (G := G HRGS) (WS := WS HRGS) (SS := SS HRGS))
        as [Hw1 Hw2].
    - rewrite /sem_val_typed /tc_opaque in Hw1. iDestruct Hw1 as "#H". by iApply "H".
    - rewrite /sem_val_typed /tc_opaque in Hw2. iDestruct Hw2 as "#H". by iApply "H".
  Qed.

  (* Step 7: the world over a random DDH triple is the ideal world.
     7a: c is read lazily; 7d: the whole world is F with its key on a
     tape, over the simulator; 7c: back to the real DH library; 7b: F
     samples its key directly. *)
  Lemma step_ideal (A : val) (b : bool) :
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (Mod SDHNet KEPorts → 𝔹)%T) →
    (advantage A (WORLD (DH_LIB_ddh DH_rand) (SIG_LIB SIGM_ideal SIGM_ideal))
                 IDEAL_SDH #b <= 0)%R.
  Proof.
    intros HA.
    apply (advantage_triangle _ _ (WORLD DH_LIB_ddh_lazy (SIG_LIB SIGM_ideal SIGM_ideal))
             _ _ 0 0); [| |lra].
    { apply (sem_typed_advantage_aff A _ _ (λ H : probblazeRGS Σ, Mod SDHNet KEPorts) 0);
        [lra|exact HA|].
      split; intros HRGS; iIntros "_";
        destruct (world_step_lazy_typed (G := G HRGS) (WS := WS HRGS) (SS := SS HRGS))
          as [Hw1 Hw2].
      - rewrite /sem_val_typed /tc_opaque in Hw1. iDestruct Hw1 as "#H". by iApply "H".
      - rewrite /sem_val_typed /tc_opaque in Hw2. iDestruct Hw2 as "#H". by iApply "H". }
    apply (advantage_triangle _ _
             (F_KE_OPT_tape ⊳ (DUMMY_KE ⊳ WORLD DH_LIB_tape (SIG_LIB SIGM_ideal SIGM_ideal)))%md
             _ _ 0 0); [| |lra].
    { apply (sem_typed_advantage_aff A _ _ (λ H : probblazeRGS Σ, Mod SDHNet KEPorts) 0);
        [lra|exact HA|].
      split; intros HRGS; iIntros "_";
        pose proof (eq_val_typed_both _ _ _
          (world_step_ideal (G := G HRGS) (WS := WS HRGS) (SS := SS HRGS))) as [Hw1 Hw2].
      - rewrite /sem_val_typed /tc_opaque in Hw1. iDestruct Hw1 as "#H". by iApply "H".
      - rewrite /sem_val_typed /tc_opaque in Hw2. iDestruct Hw2 as "#H". by iApply "H". }
    apply (advantage_triangle _ _ (F_KE_OPT_tape ⊳ S_SDH)%md _ _ 0 0); [| |lra].
    { apply (sem_typed_advantage_aff A _ _ (λ H : probblazeRGS Σ, Mod SDHNet KEPorts) 0);
        [lra|exact HA|].
      split; intros HRGS; iIntros "_";
        destruct (world_step_F_real_typed (G := G HRGS) (WS := WS HRGS) (SS := SS HRGS))
          as [Hw1 Hw2].
      - rewrite /sem_val_typed /tc_opaque in Hw1. iDestruct Hw1 as "#H". by iApply "H".
      - rewrite /sem_val_typed /tc_opaque in Hw2. iDestruct Hw2 as "#H". by iApply "H". }
    { apply (sem_typed_advantage_aff A _ _ (λ H : probblazeRGS Σ, Mod SDHNet KEPorts) 0);
        [lra|exact HA|].
      split; intros HRGS; iIntros "_";
        destruct (F_tape_step_typed (G := G HRGS) (WS := WS HRGS) (SS := SS HRGS))
          as [Hw1 Hw2].
      - rewrite /sem_val_typed /tc_opaque in Hw2. iDestruct Hw2 as "#H". by iApply "H".
      - rewrite /sem_val_typed /tc_opaque in Hw1. iDestruct Hw1 as "#H". by iApply "H". }
  Qed.
End lib_steps.

(* ------------------------------------------------------------------ *)
(* The security theorem.                                               *)
(* ------------------------------------------------------------------ *)

Section security.
  Context `{WIRE} `{SIGM_scheme}.
  Context `{Hpre : probblazeRGpreS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  Context {G : ∀ `{!probblazeRGS Σ}, clutch_group (vg:=vg) (cg:=cg)}.
  Context `{!WIRE_model}.
  Context {WS : ∀ `{!probblazeRGS Σ}, @WIRE_spec Σ _ _ _ vg _}.
  Context {SS : ∀ `{!probblazeRGS Σ}, @SIGM_spec Σ _ _}.

  (* Steps 1–7: the library and whole-world steps cost nothing, the
     two signature steps and the DDH step cost their reductions'
     advantages. *)
  Theorem sdh_security : sdh_secure.
  Proof.
    intros A HA.
    set (εA := ε_sigm (RED_SIG_A A)). set (εB := ε_sigm (RED_SIG_B A)).
    set (εD := advantage (RED_DDH A) DH_real DH_rand #true).
    (* 1 *)
    apply (advantage_triangle _ _ (WORLD DH_LIB_real (SIG_LIB SIGM_real SIGM_real)) _ _
             0 (εA + εB + εD)); [by apply step_sig_real| |lra].
    (* 2 *)
    apply (advantage_triangle _ _ (WORLD DH_LIB_real (SIG_LIB SIGM_ideal SIGM_real)) _ _
             εA (εB + εD)); [apply step_sig_A| |lra].
    (* 3 *)
    apply (advantage_triangle _ _ (WORLD DH_LIB_real (SIG_LIB SIGM_ideal SIGM_ideal)) _ _
             εB εD); [apply step_sig_B| |lra].
    (* 4 *)
    apply (advantage_triangle _ _ (WORLD DH_LIB_tape (SIG_LIB SIGM_ideal SIGM_ideal)) _ _
             0 εD); [by apply step_dh_tape| |lra].
    (* 5 *)
    apply (advantage_triangle _ _ (WORLD (DH_LIB_ddh DH_real) (SIG_LIB SIGM_ideal SIGM_ideal))
             _ _ 0 εD); [by apply step_ddh_real| |lra].
    (* 6, 7 *)
    apply (advantage_triangle _ _ (WORLD (DH_LIB_ddh DH_rand) (SIG_LIB SIGM_ideal SIGM_ideal))
             _ _ εD 0); [apply step_ddh|by apply step_ideal|lra].
  Qed.
End security.
