(* The signed channel realises the authenticated channel ([auth_sig.v]).

   Three steps:
   1. [HYB_AUTH SIG_real] to [HYB_AUTH SIG_ideal]: the forger [RED_AUTH A].
   2. [HYB_AUTH SIG_ideal] to [F_OAUTH ⊳ S_AUTH SIG_ideal], perfectly
      ([hyb_ideal_EQ]): Bob, in the hybrid world or simulated, receives the
      same messages and accepts the same ones; under Alice's key the ideal
      module accepts only the message Alice signed, which is the one in
      [F_OAUTH]'s box.  The key Bob retrieves is the one Alice registered.
   3. Back to [SIG_real] inside the simulator: the forger [DENV_AUTH A]. *)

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
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules auth sig reg auth_sig.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".

Section auth_sig_proof.
  Context `{!probblazeRGS Σ}.
  Context `{SIG_scheme} {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.
  Context {SIGS : SIG_spec}.
  #[local] Open Scope bi_scope.

  Lemma eq_ground_gnd φ : eq_ground (Σ := Σ) (sem_ty_gnd φ) φ.
  Proof.
    intros vl vr. split=> d. rewrite monPred_at_pure eq_lift_at.
    destruct d; rewrite /pick /sem_ty_gnd /=; iSplit; iPureIntro; naive_solver.
  Qed.

  (* A key compared with itself. *)
  Lemma eq_vk_eq_refl (a : val) Kl Kr X R :
    vk_ok a →
    EQ fill Kl #true ≈ fill Kr #true <|X|> {{ R }} ⊢
      EQ fill Kl (sig_vk_eq a a) ≈ fill Kr (sig_vk_eq a a) <|X|> {{ R }}.
  Proof.
    intros Ha. destruct (vk_eq_pure a a Ha Ha) as [n Hn].
    rewrite bool_decide_eq_true_2 // in Hn.
    iIntros "H". iApply eq_pure_l; [apply pure_exec_ctx, Hn|done|].
    iApply eq_pure_r; [apply pure_exec_ctx, Hn|done|]. done.
  Qed.

  Definition NA : namespace := nroot .@ "authsig".

  (* The message Alice signed, on both sides, and [F_OAUTH]'s box: all
     empty, or all the same message. *)
  Definition msg_rel (sl sr br : loc) : iPropD Σ :=
    (sl ↦ₗ NONEV ∗ sr ↦ᵣ NONEV ∗ br ↦ᵣ NONEV) ∨
    (∃ g : vgG, sl ↦ₗ SOMEV (vgval g) ∗ sr ↦ᵣ SOMEV (vgval g) ∗ br ↦ᵣ SOMEV (vgval g)).

  Lemma hyb_ideal_EQ :
    ⊢ ⟪ Mod AuthNet OEp ⟫ (HYB_AUTH SIG_ideal) (F_OAUTH ⊳ S_AUTH SIG_ideal)%md.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /AuthNet /IProd. iEval (rewrite eq_lift_prod) in "Hadv".
    iDestruct "Hadv" as (rul rur nl nr) "(-> & -> & Hru & Hnet)".
    iEval (rewrite eq_lift_prod) in "Hru". iDestruct "Hru" as (ral rar ul ur) "(-> & -> & Hra & Hu)".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /RegAdv. iEval (rewrite eq_lift_prod) in "Hra".
    iDestruct "Hra" as (rgl rgr rtl rtr) "(-> & -> & #Hrg & #Hrt)".
    rewrite /SNet. iEval (rewrite eq_lift_prod) in "Hnet".
    iDestruct "Hnet" as (sdl sdr rcl rcr) "(-> & -> & #Hsend & #Hrecv)".
    iAssert (⎡(¡ ⟨⟩)%R ≤ᵣ (⟨⟩%R : sem_row Σ)⎤)%I as "#H0"; first by iApply row_le_mfbang_elim_nil.
    iAssert (⎡(¡ ⟨⟩)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hn"; first by iApply row_le_nil_flip.
    iAssert (⎡(¡ θ)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hρ"; first by iApply row_le_refl.
    iPoseProof (val_typed_eq _ _ keygen_typed) as "#Hkg".
    iPoseProof (val_typed_eq _ _ sign_typed) as "#Hsg".
    iPoseProof (val_typed_eq _ _ verify_typed) as "#Hvf".
    rewrite /HYB_AUTH /comp_op /tens_op /id_mod /F_REG /SIG_ideal /AUTH_SIG /F_OAUTH
      /S_AUTH /S_AUTH_body.
    (* The registration service's box, and the key. *)
    eq_pures_l. eq_alloc_l key as "Hk". eq_pures_l. eq_pures_r.
    eq_reshape_l (sig_keygen _). eq_reshape_r (sig_keygen _).
    iApply (eq_call_frame ⟨⟩%R ⟨⟩%R 𝟙%T (VK × SK)%T (key ↦ₗ NONEV)%I with "H0 Hkg [] Hk");
      try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (pl pr) "Hp Hk". iEval (rewrite eq_lift_prod) in "Hp".
    iDestruct "Hp" as (vkl vkr skl skr) "(-> & -> & Hvk & Hsk)".
    iEval (rewrite (eq_ground_gnd vk_ok)) in "Hvk". iDestruct "Hvk" as %[<- Hvk].
    iEval (rewrite (eq_ground_gnd sk_ok)) in "Hsk". iDestruct "Hsk" as %[<- Hsk].
    simpl.
    (* The ideal modules' boxes; registration. *)
    eq_pures_l. eq_alloc_l sl as "Hsl". eq_pures_l. eq_store_l. eq_pures_l.
    eq_pures_r. eq_alloc_r sr as "Hsr". eq_pures_r.
    eq_reshape_l (rgl _). eq_reshape_r (rgr _).
    iApply (eq_call_frame ⟨⟩%R ⟨⟩%R VK 𝟙%T (key ↦ₗ SOMEV vkl ∗ sl ↦ₗ NONEV ∗ sr ↦ᵣ NONEV)%I
              with "H0 Hrg [] [$Hk $Hsl $Hsr]"); try (intros; apply _).
    { by iEval (rewrite (eq_ground_gnd vk_ok)). }
    iIntros "!>" (??) "_ (Hk & Hsl & Hsr)". simpl.
    eq_pures_l. eq_pures_r. eq_alloc_r sent as "Hsent". eq_pures_r.
    eq_alloc_r br as "Hbr". eq_pures_r.
    iApply (eq_na_alloc (key ↦ₗ SOMEV vkl)%I (NA .@ "key")).
    iSplitL "Hk"; first by iNext. iIntros "#Ikey".
    iApply (eq_na_alloc (msg_rel sl sr br) (NA .@ "msg")).
    iSplitL "Hsl Hsr Hbr"; first (iNext; iLeft; iFrame). iIntros "#Imsg".
    iApply eq_value. iModIntro. rewrite /OEp. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. iSplit; first done. iSplit; first done.
    iSplitL "Hsent".
    - (* Alice *)
      iApply eq_lift_arr. iIntros (ml mr) "Hm".
      iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(g & -> & ->).
      eq_pures_l. eq_pures_r.
      (* Alice's message signed, on both sides, and F_OAUTH's box. *)
      iApply (eq_na_open _ _ (NA .@ "msg")); first solve_ndisj. iFrame "Imsg".
      iIntros "[>H Hclose]".
      iAssert (∃ a b c, sl ↦ₗ a ∗ sr ↦ᵣ b ∗ br ↦ᵣ c)%I with "[H]" as (a b c) "(Hsl & Hsr & Hbr)".
      { iDestruct "H" as "[(?&?&?)|(% & ? & ? & ?)]"; iExists _, _, _; iFrame. }
      eq_store_l. eq_pures_l.
      eq_store_r. eq_pures_r. eq_load_r. eq_pures_r. eq_store_r. eq_pures_r.
      eq_store_r. eq_pures_r.
      iApply eq_na_close_rule. iFrame "Hclose".
      iSplitL "Hsl Hsr Hbr"; first (iNext; iRight; iExists g; iFrame).
      (* The signature. *)
      eq_reshape_l (sig_sign _). eq_reshape_r (sig_sign _).
      iApply (eq_call_frame ⟨⟩%R (¡ θ)%R SK (𝔾 → SG)%T emp%I with "Hn Hsg [] [//]");
        try (intros; apply _).
      { by iEval (rewrite (eq_ground_gnd sk_ok)). }
      iIntros "!>" (fl fr) "#Hf _". simpl.
      eq_reshape_l (fl _). eq_reshape_r (fr _).
      iApply (eq_call_frame ⟨⟩%R (¡ θ)%R 𝔾 SG emp%I with "Hn Hf [] [//]");
        try (intros; apply _).
      { by iEval (rewrite eq_lift_group); iExists g. }
      iIntros "!>" (sgl sgr) "Hs _". iEval (rewrite (eq_ground_gnd sg_ok)) in "Hs".
      iDestruct "Hs" as %[<- Hs]. simpl. eq_pures_l. eq_pures_r.
      (* Sent to the network. *)
      iApply (eq_call_frame θ (¡ θ)%R (𝔾 × SG)%T 𝟙%T emp%I sdl sdr _ _ [] [] with "Hρ Hsend [] [//]");
        try (intros; apply _).
      { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
        iSplitL; [by iEval (rewrite eq_lift_group); iExists g|by iEval (rewrite (eq_ground_gnd sg_ok))]. }
      iIntros "!>" (??) "Hu _". by iApply eq_value.
    - (* Bob *)
      iApply eq_lift_arr. iIntros (ul ur) "Hu".
      iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
      eq_pures_l. eq_pures_r.
      (* The retrieval. *)
      eq_reshape_l (rtl _). eq_reshape_r (rtr _).
      iApply (eq_call_frame θ (¡ θ)%R 𝟙%T 𝟙%T emp%I with "Hρ Hrt [] [//]"); try (intros; apply _).
      { by iEval (rewrite eq_lift_unit). }
      iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
      simpl. eq_pures_l.
      iApply (eq_na_open _ _ (NA .@ "key")); first solve_ndisj. iFrame "Ikey".
      iIntros "[>Hk Hclose]". eq_load_l.
      iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hk"; first by iNext.
      eq_pures_l. eq_pures_r.
      (* Receiving, until a message verifies. *)
      iLöb as "IH".
      eq_reshape_l (rcl _). eq_reshape_r (rcr _).
      iApply (eq_call_frame θ (¡ θ)%R 𝟙%T (𝔾 × SG)%T emp%I rcl rcr with "Hρ Hrecv [] [//]");
        try (intros; apply _).
      { by iEval (rewrite eq_lift_unit). }
      iIntros "!>" (wl wr) "Hw _". iEval (rewrite eq_lift_prod) in "Hw".
      iDestruct "Hw" as (ml mr sl' sr') "(-> & -> & Hm & Hs)".
      iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(g & -> & ->).
      iEval (rewrite (eq_ground_gnd sg_ok)) in "Hs". iDestruct "Hs" as %[<- Hs].
      simpl. eq_pures_l. eq_pures_r.
      eq_reshape_l (sig_verify _). eq_reshape_r (sig_verify _).
      iApply (eq_call_frame ⟨⟩%R (¡ θ)%R VK (𝔾 → SG → 𝔹)%T emp%I with "Hn Hvf [] [//]");
        try (intros; apply _).
      { by iEval (rewrite (eq_ground_gnd vk_ok)). }
      iIntros "!>" (f1l f1r) "#Hf1 _". simpl.
      eq_reshape_l (f1l _). eq_reshape_r (f1r _).
      iApply (eq_call_frame ⟨⟩%R (¡ θ)%R 𝔾 (SG → 𝔹)%T emp%I with "Hn Hf1 [] [//]");
        try (intros; apply _).
      { by iEval (rewrite eq_lift_group); iExists g. }
      iIntros "!>" (f2l f2r) "#Hf2 _". simpl.
      eq_reshape_l (f2l _). eq_reshape_r (f2r _).
      iApply (eq_call_frame ⟨⟩%R (¡ θ)%R SG 𝔹 emp%I with "Hn Hf2 [] [//]");
        try (intros; apply _).
      { by iEval (rewrite (eq_ground_gnd sg_ok)). }
      iIntros "!>" (bl br') "Hb _". iEval (rewrite eq_lift_bool) in "Hb".
      iDestruct "Hb" as %(b & -> & ->). simpl.
      destruct b; last first.
      { (* Rejected: receive again. *)
        eq_pures_lr. try (try eq_pures_l). try (try eq_pures_r). iApply "IH". }
      eq_pures_l. eq_pures_r.
      (* Under Alice's key: the message she signed. *)
      eq_reshape_l (sig_vk_eq _ _). eq_reshape_r (sig_vk_eq _ _).
      iApply eq_vk_eq_refl; first done. simpl. eq_pures_l. eq_pures_r.
      iApply (eq_na_open _ _ (NA .@ "msg")); first solve_ndisj. iFrame "Imsg".
      iIntros "[>[(Hsl & Hsr & Hbr)|(%g0 & Hsl & Hsr & Hbr)] Hclose]".
      + (* Nothing signed: rejected. *)
        eq_load_l. eq_load_r.
        iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hsl Hsr Hbr"; first (iNext; iLeft; iFrame).
        eq_pures_lr. try (try eq_pures_l). try (try eq_pures_r). iApply "IH".
      + eq_load_l. eq_load_r.
        destruct (decide (g0 = g)) as [<-|Hne].
        * (* Accepted: Alice's message, which is in F_OAUTH's box. *)
          eq_pures'. rewrite bool_decide_eq_true_2 //. eq_pures_l. eq_pures_r.
          eq_load_r. eq_pures_r.
          iApply eq_na_close_rule. iFrame "Hclose".
          iSplitL "Hsl Hsr Hbr"; first (iNext; iRight; iExists g0; iFrame).
          iApply eq_value. iModIntro. iEval (rewrite eq_lift_group). by iExists g0.
        * (* Another message: rejected. *)
          iApply eq_na_close_rule. iFrame "Hclose".
          iSplitL "Hsl Hsr Hbr"; first (iNext; iRight; iExists g0; iFrame).
          eq_pures_lr. eq_pures'. rewrite_bool_decides. try (try eq_pures_l). try (try eq_pures_r). iApply "IH".
  Qed.

End auth_sig_proof.

Lemma S_AUTH_app_pure `{SIG_scheme} {vg : val_group} (sig : val) :
  rtc pure_step (S_AUTH_app sig) (S_AUTH sig).
Proof.
  rewrite /S_AUTH_app /S_AUTH.
  eapply rtc_l.
  { apply nsteps_once_inv, (pure_exec (φ := True)); done. }
  simpl. eapply rtc_l.
  { apply nsteps_once_inv, (pure_exec (φ := True)); done. }
  done.
Qed.

Section auth_sig_security.
  Context `{!probblazeRGpreS Σ} `{SIG_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  Context {G : ∀ `{!probblazeRGS Σ}, clutch_group (vg:=vg) (cg:=cg)}.
  Context {SIGS : ∀ `{!probblazeRGS Σ}, @SIG_spec Σ _ _ vg}.
  #[local] Open Scope R_scope.

  (* Step 1: the forger with the rest of the hybrid world around the
     signature module. *)
  Lemma hyb_sig_adv (A : val) :
    advantage A (HYB_AUTH SIG_real) (HYB_AUTH SIG_ideal) #true <= ε_sig (RED_AUTH A).
  Proof.
    rewrite /HYB_AUTH.
    etrans; first apply (advantage_pure_l_rev _ [] (comp_app AUTH_SIG ((F_REG ⊗ SIG_real) ⊗ id_mod)%md) _ _);
      [done|apply comp_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [] _ (comp_app AUTH_SIG ((F_REG ⊗ SIG_ideal) ⊗ id_mod)%md) _);
      [done|apply comp_app_pure|].
    etrans; first apply (advantage_pure_l_rev _ [AppRCtx (comp_app AUTH_SIG)]
                           (tens_app (F_REG ⊗ SIG_real)%md id_mod) _ _); [done|apply tens_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [AppRCtx (comp_app AUTH_SIG)] _
                           (tens_app (F_REG ⊗ SIG_ideal)%md id_mod) _); [done|apply tens_app_pure|].
    etrans; first apply (advantage_pure_l_rev _ [AppRCtx (comp_app AUTH_SIG); AppLCtx id_mod; AppRCtx tens_app]
                           (tens_app F_REG SIG_real) _ _); [done|apply tens_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [AppRCtx (comp_app AUTH_SIG); AppLCtx id_mod; AppRCtx tens_app] _
                           (tens_app F_REG SIG_ideal) _); [done|apply tens_app_pure|].
    etrans; first apply (advantage_reduction_ctx A
      [AppRCtx (comp_app AUTH_SIG); AppLCtx id_mod; AppRCtx tens_app; AppRCtx (tens_app F_REG)]).
    { done. }
    { intros vs w Hw. simpl. by rewrite Hw. }
    apply Rle_refl.
  Qed.

  (* Step 2, for any environment: perfect. *)
  Lemma hyb_ideal_adv (A : val) :
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (Mod AuthNet OEp → 𝔹)%T) →
    advantage A (HYB_AUTH SIG_ideal) (F_OAUTH ⊳ S_AUTH SIG_ideal)%md #true <= 0.
  Proof.
    intros HA.
    apply (sem_typed_advantage_aff A _ _ (λ H : probblazeRGS Σ, Mod AuthNet OEp) 0);
      [lra|exact HA|].
    split; intros HRGS; iIntros "_".
    - pose proof (hyb_ideal_EQ (G := G HRGS) (SIGS := SIGS HRGS)) as [Hq]. specialize (Hq Fwd).
      rewrite monPred_at_emp eq_lift_at /pick /= in Hq. by iApply Hq.
    - pose proof (hyb_ideal_EQ (G := G HRGS) (SIGS := SIGS HRGS)) as [Hq]. specialize (Hq Bwd).
      rewrite monPred_at_emp eq_lift_at /pick /= in Hq. by iApply Hq.
  Qed.

  (* Step 3: the forger with F_OAUTH and the simulator around the
     signature module. *)
  Lemma sim_sig_adv (A : val) :
    advantage A (F_OAUTH ⊳ S_AUTH SIG_ideal)%md (F_OAUTH ⊳ S_AUTH SIG_real)%md #true
      <= advantage (DENV_AUTH A) SIG_ideal SIG_real #true.
  Proof.
    etrans; first apply (advantage_pure_l_rev _ [] (comp_app F_OAUTH (S_AUTH SIG_ideal)) _ _);
      [done|apply comp_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [] _ (comp_app F_OAUTH (S_AUTH SIG_real)) _);
      [done|apply comp_app_pure|].
    etrans; first apply (advantage_pure_l_rev _ [AppRCtx (comp_app F_OAUTH)] (S_AUTH_app SIG_ideal) _ _);
      [done|apply S_AUTH_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [AppRCtx (comp_app F_OAUTH)] _ (S_AUTH_app SIG_real) _);
      [done|apply S_AUTH_app_pure|].
    etrans; first apply (advantage_reduction_ctx A [AppRCtx (comp_app F_OAUTH); AppRCtx S_AUTH_app]).
    { done. }
    { intros vs w Hw. simpl. by rewrite Hw. }
    apply Rle_refl.
  Qed.

  Theorem auth_sig_security : auth_sig_secure.
  Proof.
    intros A HA. rewrite /REAL_AUTH /IDEAL_AUTH.
    apply (advantage_triangle _ _ (HYB_AUTH SIG_ideal) _ _ (ε_sig (RED_AUTH A)) (ε_sig (DENV_AUTH A)));
      [apply hyb_sig_adv| |lra].
    apply (advantage_triangle _ _ (F_OAUTH ⊳ S_AUTH SIG_ideal)%md _ _ 0 (ε_sig (DENV_AUTH A)));
      [by apply hyb_ideal_adv| |lra].
    etrans; first apply sim_sig_adv. right. unfold ε_sig. apply advantage_sym.
  Qed.

End auth_sig_security.
