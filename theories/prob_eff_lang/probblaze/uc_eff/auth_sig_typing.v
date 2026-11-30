(* The typings of the signed channel's components, as self-equivalences
   in the logic of [eq/]: the real signature module, the registration
   service, the protocol, the hybrid world on the real signature module,
   and the simulator.  They are what composing the signed channel with a
   protocol above it needs; the real signature module's typing and the
   call rule for one-shot functions of row [⟨⟩] are also used by the two
   channels over a shared registry ([auth2_sig_proof.v]). *)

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
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules auth sig reg auth_sig
  auth_sig_proof.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".

Section call_nil.
  Context `{!probblazeRGS Σ}.

  (* Calling a one-shot function of the empty row, from any row, keeping a
     frame [P]: the frame needs nothing of the row. *)
  Lemma brel_call_frame_aff_nil (ρ : sem_row Σ) (A B : sem_ty Σ) (P : iProp Σ)
      (f1 f2 w1 w2 : val) K1 K2 R :
    (∀ l1s, NeutralEctx l1s K1) → (∀ l2s, NeutralEctx l2s K2) →
    ⊢ ⟨⟩%R ≤ᵣ ρ -∗ (A -{ ⟨⟩ }-∘ B)%T f1 f2 -∗ A w1 w2 -∗ P -∗
      □ (∀ v1 v2, B v1 v2 -∗ P -∗
           BREL fill K1 (Val v1) ≤ fill K2 (Val v2) <|iLblSig_to_iLblThy ρ|> {{ R }}) -∗
      BREL fill K1 (f1 w1) ≤ fill K2 (f2 w2) <|iLblSig_to_iLblThy ρ|> {{ R }}.
  Proof.
    iIntros (HK1 HK2) "#Hρ Hf Hw HP #Hc".
    iApply (brel_bind K1 K2); [by iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand _ _ _ (λ v1 v2, B v1 v2 ∗ P)%I with "[Hf Hw HP]"); last first.
    { iIntros "!# % % [HB HP]". iApply ("Hc" with "HB HP"). }
    iApply brel_introduction_mono; first iApply "Hρ".
    iApply (brel_mono_on_prop _ _ _ P with "[] HP").
    { iApply (row_type_sub (ρ := ⟨⟩%R) (τ := λ _ _, P) $! #()%V #()%V). }
    rewrite /sem_ty_arr /=. iApply ("Hf" with "Hw").
  Qed.

  Lemma eq_call_frame_aff_nil (ρ : sem_row Σ) (A B : sem_ty Σ) (P : iPropD Σ)
      (fl fr wl wr : val) Kl Kr R :
    (∀ l1s, NeutralEctx l1s Kl) → (∀ l2s, NeutralEctx l2s Kr) →
    ⊢ ⎡⟨⟩%R ≤ᵣ ρ⎤ -∗ ⟪ A -{ ⟨⟩ }-∘ B ⟫ fl fr -∗ ⟪ A ⟫ wl wr -∗ P -∗
      □ (∀ vl vr, ⟪ B ⟫ vl vr -∗ P -∗
           EQ fill Kl (Val vl) ≈ fill Kr (Val vr) <|iLblSig_to_iLblThy ρ|> {{ R }}) -∗
      EQ fill Kl (fl wl) ≈ fill Kr (fr wr) <|iLblSig_to_iLblThy ρ|> {{ R }}.
  Proof.
    intros ??. iStartProof (iProp _). iIntros (d) "#Hρ Hf Hw HP #Hc".
    iEval (rewrite eq_lift_at) in "Hf". iEval (rewrite eq_lift_at) in "Hw".
    destruct d; rewrite eq_rel_at /pick /=.
    - iApply (brel_call_frame_aff_nil ρ A B (P Fwd) with "Hρ Hf Hw HP").
      iIntros "!>" (v1 v2) "HB HP". iApply (eq_rel_at_elim_const Fwd).
      iApply ("Hc" $! v1 v2 with "[HB] HP"). by rewrite eq_lift_at.
    - iApply (brel_call_frame_aff_nil ρ A B (P Bwd) with "Hρ Hf Hw HP").
      iIntros "!>" (v1 v2) "HB HP". iApply (eq_rel_at_elim_const Bwd).
      iApply ("Hc" $! v2 v1 with "[HB] HP"). by rewrite eq_lift_at.
  Qed.

End call_nil.

Section auth_sig_typing.
  Context `{!probblazeRGS Σ}.
  Context `{SIG_scheme} {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.
  Context {SIGS : SIG_spec}.
  #[local] Open Scope bi_scope.

  (* The real signature module. *)
  Lemma SIG_real_eq : ⊢ ⟪ Mod NoAdv SigPorts ⟫ SIG_real SIG_real.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    iAssert (⎡(¡ ⟨⟩)%R ≤ᵣ (⟨⟩%R : sem_row Σ)⎤)%I as "#H0"; first by iApply row_le_mfbang_elim_nil.
    iPoseProof (val_typed_eq _ _ keygen_typed) as "#Hkg".
    iPoseProof (val_typed_eq _ _ sign_typed) as "#Hsg".
    iPoseProof (val_typed_eq _ _ verify_typed) as "#Hvf".
    rewrite /SIG_real. eq_pures_l. eq_pures_r.
    eq_reshape_l (sig_keygen _). eq_reshape_r (sig_keygen _).
    iApply (eq_call_frame ⟨⟩%R ⟨⟩%R 𝟙%T (VK × SK)%T emp%I with "H0 Hkg [] [//]");
      try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (pl pr) "Hp _". iEval (rewrite eq_lift_prod) in "Hp".
    iDestruct "Hp" as (vkl vkr skl skr) "(-> & -> & Hvk & Hsk)".
    iEval (rewrite (eq_ground_gnd vk_ok)) in "Hvk". iDestruct "Hvk" as %[<- Hvk].
    iEval (rewrite (eq_ground_gnd sk_ok)) in "Hsk". iDestruct "Hsk" as %[<- Hsk].
    simpl. eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. rewrite /SigPorts. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
    - iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
      + by iEval (rewrite (eq_ground_gnd vk_ok)).
      + (* the signature *)
        iApply eq_lift_arr. iIntros (ml mr) "Hm". eq_pures_l. eq_pures_r.
        eq_reshape_l (sig_sign _). eq_reshape_r (sig_sign _).
        iApply (eq_call_frame ⟨⟩%R ⟨⟩%R SK (𝔾 → SG)%T (⟪ 𝔾 ⟫ ml mr)%I with "H0 Hsg [] Hm");
          try (intros; apply _).
        { by iEval (rewrite (eq_ground_gnd sk_ok)). }
        iIntros "!>" (fl fr) "#Hf Hm". simpl.
        eq_reshape_l (fl _). eq_reshape_r (fr _).
        iApply (eq_call_frame ⟨⟩%R ⟨⟩%R 𝔾 SG emp%I with "H0 Hf Hm [//]"); try (intros; apply _).
        iIntros "!>" (sl sr) "Hs _". simpl. by iApply eq_value.
    - (* verification *)
      iModIntro. iApply eq_lift_arr. iIntros (kl kr) "Hk".
      iEval (rewrite (eq_ground_gnd vk_ok)) in "Hk". iDestruct "Hk" as %[<- Hk].
      eq_pures_l. eq_pures_r.
      iApply eq_value. iModIntro. iModIntro. iApply eq_lift_arr. iIntros (ml mr) "Hm".
      iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(g & -> & ->).
      eq_pures_l. eq_pures_r.
      iApply eq_value. iModIntro. iModIntro. iApply eq_lift_arr. iIntros (sl sr) "Hs".
      iEval (rewrite (eq_ground_gnd sg_ok)) in "Hs". iDestruct "Hs" as %[<- Hs].
      eq_pures_l. eq_pures_r.
      eq_reshape_l (sig_verify _). eq_reshape_r (sig_verify _).
      iApply (eq_call_frame ⟨⟩%R ⟨⟩%R VK (𝔾 → SG → 𝔹)%T emp%I with "H0 Hvf [] [//]");
        try (intros; apply _).
      { by iEval (rewrite (eq_ground_gnd vk_ok)). }
      iIntros "!>" (f1l f1r) "#Hf1 _". simpl.
      eq_reshape_l (f1l _). eq_reshape_r (f1r _).
      iApply (eq_call_frame ⟨⟩%R ⟨⟩%R 𝔾 (SG → 𝔹)%T emp%I with "H0 Hf1 [] [//]");
        try (intros; apply _).
      { by iEval (rewrite eq_lift_group); iExists g. }
      iIntros "!>" (f2l f2r) "#Hf2 _". simpl.
      eq_reshape_l (f2l _). eq_reshape_r (f2r _).
      iApply (eq_call_frame ⟨⟩%R ⟨⟩%R SG 𝔹 emp%I with "H0 Hf2 [] [//]"); try (intros; apply _).
      { by iEval (rewrite (eq_ground_gnd sg_ok)). }
      iIntros "!>" (bl br) "Hb _". simpl. by iApply eq_value.
  Qed.

  Lemma SIG_real_typed : ⊢ ⊨ᵥ SIG_real ≤ SIG_real : Mod NoAdv SigPorts.
  Proof. apply eq_val_typed, SIG_real_eq. Qed.

  Definition NR : namespace := nroot .@ "reg".

  (* The registration service, for keys of a first-order type. *)
  Lemma F_REG_eq (K : sem_ty Σ) φ :
    eq_ground K φ → ⊢ ⟪ Mod (RegAdv K) (RegPorts K) ⟫ F_REG F_REG.
  Proof.
    intros HK. rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /RegAdv. iEval (rewrite eq_lift_prod) in "Hadv".
    iDestruct "Hadv" as (rgl rgr rtl rtr) "(-> & -> & #Hrg & #Hrt)".
    rewrite /F_REG. eq_pures_l. eq_alloc_l key as "Hk". eq_pures_l.
    eq_pures_r. eq_alloc_r key' as "Hk'". eq_pures_r.
    iApply (eq_na_alloc (box_rel_gen φ key key') NR).
    iSplitL "Hk Hk'"; first (iNext; iLeft; iFrame). iIntros "#Hinv".
    iAssert (⎡(¡ ⟨⟩)%R ≤ᵣ (⟨⟩%R : sem_row Σ)⎤)%I as "#H0"; first by iApply row_le_mfbang_elim_nil.
    iAssert (⎡(¡ θ)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hρ"; first by iApply row_le_refl.
    iApply eq_value. iModIntro. rewrite /RegPorts. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
    - (* register *)
      iApply eq_lift_arr. iIntros (kl kr) "Hkk". iEval (rewrite HK) in "Hkk".
      iDestruct "Hkk" as %[<- Hk]. eq_pures_l. eq_pures_r.
      eq_reshape_l (Store _ _). eq_reshape_r (Store _ _).
      iApply (eq_na_store_box _ _ _ _ _ _ _ _ _ Hk with "Hinv"). eq_pures_l. eq_pures_r.
      iApply (eq_call_frame ⟨⟩%R ⟨⟩%R K 𝟙%T emp%I rgl rgr _ _ [] [] with "H0 Hrg [] [//]");
        try (intros; apply _).
      { by iEval (rewrite HK). }
      iIntros "!>" (??) "Hu _". by iApply eq_value.
    - (* retrieve *)
      iApply eq_lift_arr. iIntros (ul ur) "Hu". iEval (rewrite eq_lift_unit) in "Hu".
      iDestruct "Hu" as %[-> ->]. eq_pures_l. eq_pures_r.
      eq_reshape_l (rtl _). eq_reshape_r (rtr _).
      iApply (eq_call_frame θ (¡ θ)%R 𝟙%T 𝟙%T emp%I with "Hρ Hrt [] [//]"); try (intros; apply _).
      { by iEval (rewrite eq_lift_unit). }
      iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
      simpl. eq_pures_l. eq_pures_r.
      eq_reshape_l (Load _). eq_reshape_r (Load _).
      iApply (eq_na_load_box with "Hinv"). iIntros (w) "%Hw". simpl.
      iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
      destruct Hw as [->|(x & Hx & ->)]; first by iLeft.
      iRight. iExists _, _. iSplit; first done. by iEval (rewrite HK).
  Qed.

  Lemma F_REG_typed : ⊢ ⊨ᵥ F_REG ≤ F_REG : Mod (RegAdv VK) (RegPorts VK).
  Proof. apply eq_val_typed, (F_REG_eq VK vk_ok (eq_ground_gnd vk_ok)). Qed.

  (* The protocol. *)
  Lemma AUTH_SIG_eq :
    ⊢ ⟪ Mod (IProd (IProd (RegPorts VK) SigPorts) SNet) OEp ⟫ AUTH_SIG AUTH_SIG.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (resl resr) "Hres".
    rewrite /IProd. iEval (rewrite eq_lift_prod) in "Hres".
    iDestruct "Hres" as (rsl rsr nl nr) "(-> & -> & Hrs & Hnet)".
    iEval (rewrite eq_lift_prod) in "Hrs".
    iDestruct "Hrs" as (rgl rgr sgl sgr) "(-> & -> & Hreg & Hsig)".
    rewrite /RegPorts. iEval (rewrite eq_lift_prod) in "Hreg".
    iDestruct "Hreg" as (rl rr tl tr) "(-> & -> & Hregister & Hretrieve)".
    rewrite /SigPorts. iEval (rewrite eq_lift_prod) in "Hsig".
    iDestruct "Hsig" as (snl snr vfl vfr) "(-> & -> & Hsigner & #Hvf)".
    iEval (rewrite eq_lift_prod) in "Hsigner".
    iDestruct "Hsigner" as (vkl vkr sil sir) "(-> & -> & Hvk & Hsign)".
    iEval (rewrite (eq_ground_gnd vk_ok)) in "Hvk". iDestruct "Hvk" as %[<- Hvk].
    rewrite /SNet. iEval (rewrite eq_lift_prod) in "Hnet".
    iDestruct "Hnet" as (sdl sdr rcl rcr) "(-> & -> & #Hsend & #Hrecv)".
    iAssert (⎡(⟨⟩%R : sem_row Σ) ≤ᵣ ⟨⟩%R⎤)%I as "#Hnn"; first by iApply row_le_refl.
    iAssert (⎡(⟨⟩%R : sem_row Σ) ≤ᵣ (¡ θ)%R⎤)%I as "#Hn0"; first by iApply row_le_nil.
    iAssert (⎡(¡ ⟨⟩)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hn"; first by iApply row_le_nil_flip.
    iAssert (⎡(¡ θ)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hρ"; first by iApply row_le_refl.
    rewrite /AUTH_SIG. eq_pures_l. eq_pures_r.
    (* Registration. *)
    eq_reshape_l (rl _). eq_reshape_r (rr _).
    iApply (eq_call_frame_aff_nil ⟨⟩%R VK 𝟙%T
              (⟪ 𝔾 -{ ⟨⟩ }-∘ SG ⟫ sil sir ∗ ⟪ 𝟙 -{ ¡ θ }-∘ Option VK ⟫ tl tr)%I
              with "Hnn Hregister [] [$Hsign $Hretrieve]"); try (intros; apply _).
    { by iEval (rewrite (eq_ground_gnd vk_ok)). }
    iIntros "!>" (??) "_ [Hsign Hretrieve]". simpl. eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. rewrite /OEp. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitL "Hsign".
    - (* Alice *)
      iApply eq_lift_arr. iIntros (ml mr) "Hm".
      iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(g & -> & ->).
      eq_pures_l. eq_pures_r.
      eq_reshape_l (sil _). eq_reshape_r (sir _).
      iApply (eq_call_frame_aff_nil (¡ θ)%R 𝔾 SG emp%I with "Hn0 Hsign [] [//]");
        try (intros; apply _).
      { by iEval (rewrite eq_lift_group); iExists g. }
      iIntros "!>" (sl sr) "Hs _". iEval (rewrite (eq_ground_gnd sg_ok)) in "Hs".
      iDestruct "Hs" as %[<- Hs]. simpl. eq_pures_l. eq_pures_r.
      iApply (eq_call_frame θ (¡ θ)%R (𝔾 × SG)%T 𝟙%T emp%I sdl sdr _ _ [] [] with "Hρ Hsend [] [//]");
        try (intros; apply _).
      { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
        iSplitL; [by iEval (rewrite eq_lift_group); iExists g|by iEval (rewrite (eq_ground_gnd sg_ok))]. }
      iIntros "!>" (??) "Hu _". by iApply eq_value.
    - (* Bob *)
      iApply eq_lift_arr. iIntros (ul ur) "Hu".
      iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
      eq_pures_l. eq_pures_r.
      eq_reshape_l (tl _). eq_reshape_r (tr _).
      iApply (eq_call_frame_aff θ (¡ θ)%R 𝟙%T (Option VK)%T emp%I with "Hρ Hretrieve [] [//]");
        try (intros; apply _).
      { by iEval (rewrite eq_lift_unit). }
      iIntros "!>" (ol or) "Ho _". iEval (rewrite eq_lift_option) in "Ho".
      iDestruct "Ho" as "[[-> ->]|(%kl & %kr & [-> ->] & Hk)]".
      { eq_pures_l. eq_pures_r. iApply eq_loop. }
      iEval (rewrite (eq_ground_gnd vk_ok)) in "Hk". iDestruct "Hk" as %[<- Hk].
      eq_pures_l. eq_pures_r.
      iLöb as "IH".
      eq_reshape_l (rcl _). eq_reshape_r (rcr _).
      iApply (eq_call_frame θ (¡ θ)%R 𝟙%T (𝔾 × SG)%T emp%I with "Hρ Hrecv [] [//]");
        try (intros; apply _).
      { by iEval (rewrite eq_lift_unit). }
      iIntros "!>" (wl wr) "Hw _". iEval (rewrite eq_lift_prod) in "Hw".
      iDestruct "Hw" as (ml mr sl sr) "(-> & -> & Hm & Hs)".
      iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(g & -> & ->).
      iEval (rewrite (eq_ground_gnd sg_ok)) in "Hs". iDestruct "Hs" as %[<- Hs].
      simpl. eq_pures_l. eq_pures_r.
      eq_reshape_l (vfl _). eq_reshape_r (vfr _).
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
      iApply (eq_call_frame ⟨⟩%R (¡ θ)%R SG 𝔹 emp%I with "Hn Hf2 [] [//]"); try (intros; apply _).
      { by iEval (rewrite (eq_ground_gnd sg_ok)). }
      iIntros "!>" (bl br) "Hb _". iEval (rewrite eq_lift_bool) in "Hb".
      iDestruct "Hb" as %(b & -> & ->). simpl.
      destruct b.
      + eq_pures_l. eq_pures_r. iApply eq_value. iModIntro.
        iEval (rewrite eq_lift_group). by iExists g.
      + eq_pures_lr. try (try eq_pures_l). try (try eq_pures_r). iApply "IH".
  Qed.

  Lemma AUTH_SIG_typed :
    ⊢ ⊨ᵥ AUTH_SIG ≤ AUTH_SIG : Mod (IProd (IProd (RegPorts VK) SigPorts) SNet) OEp.
  Proof. apply eq_val_typed, AUTH_SIG_eq. Qed.

  (* The hybrid world on the real signature module. *)
  Lemma HYB_AUTH_real_typed : ⊢ ⊨ᵥ HYB_AUTH SIG_real ≤ HYB_AUTH SIG_real : Mod AuthNet OEp.
  Proof.
    iApply comp_op_typed; first iApply AUTH_SIG_typed.
    iApply tens_op_typed; [iApply tens_op_typed; [iApply F_REG_typed|iApply SIG_real_typed]|].
    iApply id_mod_typed.
  Qed.

  Definition NSA : namespace := nroot .@ "sauth".

  (* The simulator, for any signature module. *)
  Lemma S_AUTH_eq (sig : val) :
    (⊢ ⟪ Mod NoAdv SigPorts ⟫ sig sig) → ⊢ ⟪ Mod AuthNet ONet ⟫ (S_AUTH sig) (S_AUTH sig).
  Proof.
    intros Hsig. rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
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
    iAssert (⎡(⟨⟩%R : sem_row Σ) ≤ᵣ θ⎤)%I as "#Hθ0"; first by iApply row_le_nil.
    iAssert (⎡(¡ ⟨⟩)%R ≤ᵣ θ⎤)%I as "#Hn".
    { iApply (row_le_trans _ ⟨⟩%R); [iApply row_le_mfbang_elim_nil|iApply row_le_nil]. }
    rewrite /S_AUTH /S_AUTH_body. eq_pures_l. eq_pures_r.
    (* The simulator's signature module. *)
    iPoseProof Hsig as "Hsig".
    iEval (rewrite /Mod /ModM eq_lift_forall) in "Hsig". iSpecialize ("Hsig" $! θ).
    eq_reshape_l (sig _). eq_reshape_r (sig _).
    iApply (eq_call_frame ⟨⟩%R ⟨⟩%R 𝟙%T (SigPorts θ) emp%I with "H0 Hsig [] [//]");
      try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (pl pr) "Hp _". rewrite /SigPorts. iEval (rewrite eq_lift_prod) in "Hp".
    iDestruct "Hp" as (snl snr vfl vfr) "(-> & -> & Hsigner & #Hvf)".
    iEval (rewrite eq_lift_prod) in "Hsigner".
    iDestruct "Hsigner" as (vkl vkr sil sir) "(-> & -> & Hvk & Hsign)".
    iEval (rewrite (eq_ground_gnd vk_ok)) in "Hvk". iDestruct "Hvk" as %[<- Hvk].
    simpl. eq_pures_l. eq_pures_r.
    (* Registration. *)
    eq_reshape_l (rgl _). eq_reshape_r (rgr _).
    iApply (eq_call_frame ⟨⟩%R ⟨⟩%R VK 𝟙%T (⟪ 𝔾 -{ ⟨⟩ }-∘ SG ⟫ sil sir)%I with "H0 Hrg [] Hsign");
      try (intros; apply _).
    { by iEval (rewrite (eq_ground_gnd vk_ok)). }
    iIntros "!>" (??) "_ Hsign". simpl. eq_pures_l. eq_pures_r.
    eq_alloc_l sent as "Hs". eq_alloc_r sent' as "Hs'". eq_pures_l. eq_pures_r.
    iApply (eq_na_alloc ((sent ↦ₗ #false ∗ sent' ↦ᵣ #false ∗ ⟪ 𝔾 -{ ⟨⟩ }-∘ SG ⟫ sil sir) ∨
                         (sent ↦ₗ #true ∗ sent' ↦ᵣ #true))%I NSA).
    iSplitL; first (iNext; iLeft; iFrame). iIntros "#Isent".
    iApply eq_value. iModIntro. rewrite /ONet. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplit.
    - (* leak: Alice's signature and message, once *)
      iModIntro. iApply eq_lift_arr. iIntros (ml mr) "Hm".
      iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(g & -> & ->).
      (* The flag holds the signature, which is not timeless: its later is
         taken from the first step. *)
      iApply (eq_na_open _ _ NSA); first done. iFrame "Isent".
      iIntros "[H Hclose]". eq_pures_lr.
      try (try eq_pures_l). try (try eq_pures_r).
      iDestruct "H" as "[(Hs & Hs' & Hsign)|(Hs & Hs')]".
      + eq_load_l. eq_load_r. eq_pures_l. eq_pures_r. eq_store_l. eq_store_r.
        eq_pures_l. eq_pures_r.
        iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hs Hs'"; first (iNext; iRight; iFrame).
        eq_reshape_l (sil _). eq_reshape_r (sir _).
        iApply (eq_call_frame_aff_nil θ 𝔾 SG emp%I with "Hθ0 Hsign [] [//]"); try (intros; apply _).
        { by iEval (rewrite eq_lift_group); iExists g. }
        iIntros "!>" (sl sr) "Hsg _". iEval (rewrite (eq_ground_gnd sg_ok)) in "Hsg".
        iDestruct "Hsg" as %[<- Hsg]. simpl. eq_pures_l. eq_pures_r.
        iApply (eq_call MS θ (𝔾 × SG)%T 𝟙%T sdl sdr _ _ [] [] with "Hsend []"); try (intros; apply _).
        { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
          iSplitL; [by iEval (rewrite eq_lift_group); iExists g|by iEval (rewrite (eq_ground_gnd sg_ok))]. }
        iIntros "!>" (??) "Hu". by iApply eq_value.
      + eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
        iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hs Hs'"; first (iNext; iRight; iFrame).
        iApply eq_value. iModIntro. by iEval (rewrite eq_lift_unit).
    - (* deliver: Bob's retrieval, and receiving until a message verifies *)
      iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
      iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
      eq_pures_l. eq_pures_r.
      eq_reshape_l (rtl _). eq_reshape_r (rtr _).
      iApply (eq_call MS θ 𝟙%T 𝟙%T with "Hrt []"); try (intros; apply _).
      { by iEval (rewrite eq_lift_unit). }
      iIntros "!>" (??) "Hu". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
      simpl. eq_pures_l. eq_pures_r.
      iLöb as "IH".
      eq_reshape_l (rcl _). eq_reshape_r (rcr _).
      iApply (eq_call MS θ 𝟙%T (𝔾 × SG)%T with "Hrecv []"); try (intros; apply _).
      { by iEval (rewrite eq_lift_unit). }
      iIntros "!>" (wl wr) "Hw". iEval (rewrite eq_lift_prod) in "Hw".
      iDestruct "Hw" as (ml mr sl sr) "(-> & -> & Hm & Hs)".
      iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(g & -> & ->).
      iEval (rewrite (eq_ground_gnd sg_ok)) in "Hs". iDestruct "Hs" as %[<- Hs].
      simpl. eq_pures_l. eq_pures_r.
      eq_reshape_l (vfl _). eq_reshape_r (vfr _).
      iApply (eq_call_frame ⟨⟩%R θ VK (𝔾 → SG → 𝔹)%T emp%I with "Hn Hvf [] [//]");
        try (intros; apply _).
      { by iEval (rewrite (eq_ground_gnd vk_ok)). }
      iIntros "!>" (f1l f1r) "#Hf1 _". simpl.
      eq_reshape_l (f1l _). eq_reshape_r (f1r _).
      iApply (eq_call_frame ⟨⟩%R θ 𝔾 (SG → 𝔹)%T emp%I with "Hn Hf1 [] [//]");
        try (intros; apply _).
      { by iEval (rewrite eq_lift_group); iExists g. }
      iIntros "!>" (f2l f2r) "#Hf2 _". simpl.
      eq_reshape_l (f2l _). eq_reshape_r (f2r _).
      iApply (eq_call_frame ⟨⟩%R θ SG 𝔹 emp%I with "Hn Hf2 [] [//]"); try (intros; apply _).
      { by iEval (rewrite (eq_ground_gnd sg_ok)). }
      iIntros "!>" (bl br) "Hb _". iEval (rewrite eq_lift_bool) in "Hb".
      iDestruct "Hb" as %(b & -> & ->). simpl.
      destruct b.
      + eq_pures_l. eq_pures_r. iApply eq_value. iModIntro. by iEval (rewrite eq_lift_unit).
      + eq_pures_lr. try (try eq_pures_l). try (try eq_pures_r). iApply "IH".
  Qed.

  Lemma S_AUTH_real_typed : ⊢ ⊨ᵥ S_AUTH SIG_real ≤ S_AUTH SIG_real : Mod AuthNet ONet.
  Proof. apply eq_val_typed, S_AUTH_eq, SIG_real_eq. Qed.
End auth_sig_typing.
