(* Typings for the two signed channels (auth2_sig.v) at one-instance
   modules, and the forgers of auth2_sig_proof.v as environments of a
   one-instance signature module.

   A statistical bound on a signature scheme holds for environments that
   instantiate the scheme once ([ModA], e.g. [ps_secure] in pedersen.v).
   The forgers [RED2_A A], …, [DENV2_B A] wrap the environment [A] of the
   channels around one signature module; when [A] instantiates the channels
   once, each forger instantiates its module once.  The hybrid world is
   built from module operators, which keep the mode; the simulator [S2] is
   typed in either mode in auth2_sig_proof.v ([S2_sem]). *)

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
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules auth auth_typing
  sig reg auth_sig auth_sig_proof auth_sig_typing auth2_sig auth2_sig_proof.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".

Section auth2_sig_typing.
  Context `{!probblazeRGS Σ}.
  Context `{SIG_scheme} {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.
  Context {SIGS : SIG_spec}.
  #[local] Open Scope bi_scope.

  Definition NSI : namespace := nroot .@ "sigideal".

  (* The ideal signature module. *)
  Lemma SIG_ideal_eq : ⊢ ⟪ Mod NoAdv SigPorts ⟫ SIG_ideal SIG_ideal.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    iAssert (⎡(¡ ⟨⟩)%R ≤ᵣ (⟨⟩%R : sem_row Σ)⎤)%I as "#H0"; first by iApply row_le_mfbang_elim_nil.
    iPoseProof (val_typed_eq _ _ keygen_typed) as "#Hkg".
    iPoseProof (val_typed_eq _ _ sign_typed) as "#Hsg".
    iPoseProof (val_typed_eq _ _ verify_typed) as "#Hvf".
    iPoseProof (val_typed_eq _ _ vk_eq_typed) as "#Hveq".
    rewrite /SIG_ideal. eq_pures_l. eq_pures_r.
    eq_reshape_l (sig_keygen _). eq_reshape_r (sig_keygen _).
    iApply (eq_call_frame ⟨⟩%R ⟨⟩%R 𝟙%T (VK × SK)%T emp%I with "H0 Hkg [] [//]");
      try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (pl pr) "Hp _". iEval (rewrite eq_lift_prod) in "Hp".
    iDestruct "Hp" as (vkl vkr skl skr) "(-> & -> & Hvk & Hsk)".
    iEval (rewrite (eq_ground_gnd vk_ok)) in "Hvk". iDestruct "Hvk" as %[<- Hvk].
    iEval (rewrite (eq_ground_gnd sk_ok)) in "Hsk". iDestruct "Hsk" as %[<- Hsk].
    simpl. eq_pures_l. eq_pures_r.
    (* The signed message, the same on both sides. *)
    eq_alloc_l sl as "Hsl". eq_alloc_r sr as "Hsr". eq_pures_l. eq_pures_r.
    iApply (eq_na_alloc (box_rel_gen (λ v, ∃ x : vgG, v = vgval x)%type sl sr) NSI).
    iSplitL "Hsl Hsr"; first (iNext; iLeft; iFrame). iIntros "#Hinv".
    iApply eq_value. iModIntro. rewrite /SigPorts. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
    - iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
      + by iEval (rewrite (eq_ground_gnd vk_ok)).
      + (* the signature *)
        iApply eq_lift_arr. iIntros (ml mr) "Hm".
        iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(g & -> & ->).
        eq_pures_l. eq_pures_r.
        eq_reshape_l (Store _ _). eq_reshape_r (Store _ _).
        iApply (eq_na_store_box _ _ _ _ (vgval g) with "Hinv"); first by eexists.
        eq_pures_l. eq_pures_r.
        eq_reshape_l (sig_sign _). eq_reshape_r (sig_sign _).
        iApply (eq_call_frame ⟨⟩%R ⟨⟩%R SK (𝔾 → SG)%T emp%I with "H0 Hsg [] [//]");
          try (intros; apply _).
        { by iEval (rewrite (eq_ground_gnd sk_ok)). }
        iIntros "!>" (fl fr) "#Hf _". simpl.
        eq_reshape_l (fl _). eq_reshape_r (fr _).
        iApply (eq_call_frame ⟨⟩%R ⟨⟩%R 𝔾 SG emp%I with "H0 Hf [] [//]"); try (intros; apply _).
        { by iEval (rewrite eq_lift_group); iExists g. }
        iIntros "!>" (sl' sr') "Hs _". simpl. by iApply eq_value.
    - (* verification *)
      iModIntro. iApply eq_lift_arr. iIntros (kl kr) "Hk".
      iEval (rewrite (eq_ground_gnd vk_ok)) in "Hk". iDestruct "Hk" as %[<- Hk].
      eq_pures_l. eq_pures_r.
      iApply eq_value. iModIntro. iModIntro. iApply eq_lift_arr. iIntros (ml mr) "Hm".
      iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(g & -> & ->).
      eq_pures_l. eq_pures_r.
      iApply eq_value. iModIntro. iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hs".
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
      iIntros "!>" (bl br) "Hb _". iEval (rewrite eq_lift_bool) in "Hb".
      iDestruct "Hb" as %(b & -> & ->). simpl.
      destruct b; eq_pures_l; eq_pures_r.
      + eq_reshape_l (sig_vk_eq _). eq_reshape_r (sig_vk_eq _).
        iApply (eq_call_frame ⟨⟩%R ⟨⟩%R VK (VK → 𝔹)%T emp%I with "H0 Hveq [] [//]");
          try (intros; apply _).
        { by iEval (rewrite (eq_ground_gnd vk_ok)). }
        iIntros "!>" (e1l e1r) "#He1 _". simpl.
        eq_reshape_l (e1l _). eq_reshape_r (e1r _).
        iApply (eq_call_frame ⟨⟩%R ⟨⟩%R VK 𝔹 emp%I with "H0 He1 [] [//]"); try (intros; apply _).
        { by iEval (rewrite (eq_ground_gnd vk_ok)). }
        iIntros "!>" (bl br) "Hb _". iEval (rewrite eq_lift_bool) in "Hb".
        iDestruct "Hb" as %(b & -> & ->). simpl.
        destruct b; eq_pures_l; eq_pures_r.
        * eq_reshape_l (! _)%E. eq_reshape_r (! _)%E.
          iApply (eq_na_load_box with "Hinv"). iIntros (w) "%Hw". simpl.
          destruct Hw as [->|(x & (g0 & ->) & ->)]; eq_pures_l; eq_pures_r.
          -- iApply eq_value. iModIntro. iApply eq_bool.
          -- eq_eq_l. eq_eq_r. iApply eq_value. iModIntro. iApply eq_bool.
        * iApply eq_value. iModIntro. iApply eq_bool.
      + iApply eq_value. iModIntro. iApply eq_bool.
  Qed.

  Definition NRA : namespace := nroot .@ "reg2A".
  Definition NRB : namespace := nroot .@ "reg2B".

  (* The registration service of two owners, for keys of a first-order
     type. *)
  Lemma F_REG2_eq (K : sem_ty Σ) φ :
    eq_ground K φ → ⊢ ⟪ Mod (RegAdv2 K) (RegPorts2 K) ⟫ F_REG2 F_REG2.
  Proof.
    intros HK. rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /RegAdv2. iEval (rewrite eq_lift_prod) in "Hadv".
    iDestruct "Hadv" as (rgl rgr rtl rtr) "(-> & -> & #Hrg & #Hrt)".
    rewrite /F_REG2. eq_pures_l. eq_pures_r.
    eq_alloc_l kA as "HkA". eq_alloc_r kA' as "HkA'". eq_pures_l. eq_pures_r.
    eq_alloc_l kB as "HkB". eq_alloc_r kB' as "HkB'". eq_pures_l. eq_pures_r.
    iApply (eq_na_alloc (box_rel_gen φ kA kA') NRA).
    iSplitL "HkA HkA'"; first (iNext; iLeft; iFrame). iIntros "#HinvA".
    iApply (eq_na_alloc (box_rel_gen φ kB kB') NRB).
    iSplitL "HkB HkB'"; first (iNext; iLeft; iFrame). iIntros "#HinvB".
    iAssert (⎡(¡ ⟨⟩)%R ≤ᵣ (⟨⟩%R : sem_row Σ)⎤)%I as "#H0"; first by iApply row_le_mfbang_elim_nil.
    iApply eq_value. iModIntro. rewrite /RegPorts2. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
    - (* registration, A then B *)
      iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
      + iApply eq_lift_arr. iIntros (kl kr) "Hkk". iEval (rewrite HK) in "Hkk".
        iDestruct "Hkk" as %[<- Hk]. eq_pures_l. eq_pures_r.
        eq_reshape_l (Store _ _). eq_reshape_r (Store _ _).
        iApply (eq_na_store_box _ _ _ _ _ _ _ _ _ Hk with "HinvA"). eq_pures_l. eq_pures_r.
        iApply (eq_call_frame ⟨⟩%R ⟨⟩%R (𝔹 × K)%T 𝟙%T emp%I rgl rgr _ _ [] []
                  with "H0 Hrg [] [//]"); try (intros; apply _).
        { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
          iSplitL; [iApply eq_bool|by iEval (rewrite HK)]. }
        iIntros "!>" (??) "Hu _". by iApply eq_value.
      + iApply eq_lift_arr. iIntros (kl kr) "Hkk". iEval (rewrite HK) in "Hkk".
        iDestruct "Hkk" as %[<- Hk]. eq_pures_l. eq_pures_r.
        eq_reshape_l (Store _ _). eq_reshape_r (Store _ _).
        iApply (eq_na_store_box _ _ _ _ _ _ _ _ _ Hk with "HinvB"). eq_pures_l. eq_pures_r.
        iApply (eq_call_frame ⟨⟩%R ⟨⟩%R (𝔹 × K)%T 𝟙%T emp%I rgl rgr _ _ [] []
                  with "H0 Hrg [] [//]"); try (intros; apply _).
        { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
          iSplitL; [iApply eq_bool|by iEval (rewrite HK)]. }
        iIntros "!>" (??) "Hu _". by iApply eq_value.
    - (* retrieval *)
      iModIntro. iApply eq_lift_arr. iIntros (pl pr) "Hp".
      iEval (rewrite eq_lift_bool) in "Hp". iDestruct "Hp" as %(b & -> & ->).
      eq_pures_l. eq_pures_r.
      eq_reshape_l (rtl _). eq_reshape_r (rtr _).
      iApply (eq_call MS θ 𝔹 𝟙%T with "Hrt []"); try (intros; apply _).
      { iApply eq_bool. }
      iIntros "!>" (??) "Hu". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
      simpl. eq_pures_l. eq_pures_r.
      destruct b; eq_pures_l; eq_pures_r.
      + iApply (eq_na_load_box _ _ _ _ [] [] with "HinvA"). iIntros (w) "%Hw". simpl.
        iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
        destruct Hw as [->|(x & Hx & ->)]; first by iLeft.
        iRight. iExists _, _. iSplit; first done. by iEval (rewrite HK).
      + iApply (eq_na_load_box _ _ _ _ [] [] with "HinvB"). iIntros (w) "%Hw". simpl.
        iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
        destruct Hw as [->|(x & Hx & ->)]; first by iLeft.
        iRight. iExists _, _. iSplit; first done. by iEval (rewrite HK).
  Qed.

  (* One direction of the protocol: the sender signs and sends; the
     receiver retrieves the sender's key ([b] names the sender) and
     receives until a message verifies. *)
  Definition auth2_send (sd si : val) : val := λ: "m", sd ("m", si "m").
  Definition auth2_recv (rt : val) (b : bool) (rc vf : val) : val :=
    λ: <>,
      match: rt #b with
        NONE => loop #()%V
      | SOME "vk" =>
          (rec: "rcv" <> :=
             let, ("m", "s") := rc #()%V in
             if: vf "vk" "m" "s" then "m" else "rcv" #()%V) #()%V
      end.

  Lemma auth2_dir_eq θ (b : bool) (rtl rtr vfl vfr sdl sdr rcl rcr sil sir : val) :
    ⊢ ⟪ 𝔹 -{ θ }-> Option VK ⟫ rtl rtr -∗ ⟪ VK → 𝔾 → SG → 𝔹 ⟫ vfl vfr -∗
      ⟪ (𝔾 × SG) -{ θ }-> 𝟙 ⟫ sdl sdr -∗ ⟪ 𝟙 -{ θ }-> 𝔾 × SG ⟫ rcl rcr -∗
      ⟪ 𝔾 ⊸ SG ⟫ sil sir -∗
      ⟪ OEp θ ⟫ (auth2_send sdl sil, auth2_recv rtl b rcl vfl)%V
                (auth2_send sdr sir, auth2_recv rtr b rcr vfr)%V.
  Proof.
    iIntros "#Hrt #Hvf #Hsend #Hrecv Hsign".
    iAssert (⎡(⟨⟩%R : sem_row Σ) ≤ᵣ (¡ θ)%R⎤)%I as "#Hn0"; first by iApply row_le_nil.
    iAssert (⎡(¡ ⟨⟩)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hn"; first by iApply row_le_nil_flip.
    iAssert (⎡(¡ θ)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hρ"; first by iApply row_le_refl.
    rewrite /OEp. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitL "Hsign".
    - (* the sender *)
      iApply eq_lift_arr. iIntros (ml mr) "Hm".
      iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(g & -> & ->).
      rewrite /auth2_send. eq_pures_l. eq_pures_r.
      eq_reshape_l (sil _). eq_reshape_r (sir _).
      iApply (eq_call_frame_aff_nil (¡ θ)%R 𝔾 SG emp%I with "Hn0 Hsign [] [//]");
        try (intros; apply _).
      { by iEval (rewrite eq_lift_group); iExists g. }
      iIntros "!>" (sl sr) "Hs _". iEval (rewrite (eq_ground_gnd sg_ok)) in "Hs".
      iDestruct "Hs" as %[<- Hs]. simpl. eq_pures_l. eq_pures_r.
      iApply (eq_call_frame θ (¡ θ)%R (𝔾 × SG)%T 𝟙%T emp%I sdl sdr _ _ [] []
                with "Hρ Hsend [] [//]"); try (intros; apply _).
      { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
        iSplitL; [by iEval (rewrite eq_lift_group); iExists g|by iEval (rewrite (eq_ground_gnd sg_ok))]. }
      iIntros "!>" (??) "Hu _". by iApply eq_value.
    - (* the receiver *)
      iApply eq_lift_arr. iIntros (ul ur) "Hu".
      iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
      rewrite /auth2_recv. eq_pures_l. eq_pures_r.
      eq_reshape_l (rtl _). eq_reshape_r (rtr _).
      iApply (eq_call_frame θ (¡ θ)%R 𝔹 (Option VK)%T emp%I with "Hρ Hrt [] [//]");
        try (intros; apply _).
      { iApply eq_bool. }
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
      iDestruct "Hb" as %(b' & -> & ->). simpl.
      destruct b'.
      + eq_pures_l. eq_pures_r. iApply eq_value. iModIntro.
        iEval (rewrite eq_lift_group). by iExists g.
      + eq_pures_lr. try (try eq_pures_l). try (try eq_pures_r). iApply "IH".
  Qed.

  (* The protocol of the two channels. *)
  Lemma AUTH2_SIG_eq :
    ⊢ ⟪ Mod (IProd (IProd (RegPorts2 VK) (IProd SigPorts SigPorts)) (IProd SNet SNet)) Eps ⟫
        AUTH2_SIG AUTH2_SIG.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (resl resr) "Hres".
    rewrite /IProd. iEval (rewrite eq_lift_prod) in "Hres".
    iDestruct "Hres" as (rsl rsr nl nr) "(-> & -> & Hrs & Hnet)".
    iEval (rewrite eq_lift_prod) in "Hrs".
    iDestruct "Hrs" as (rgl rgr sgl sgr) "(-> & -> & Hreg & Hsigs)".
    rewrite /RegPorts2. iEval (rewrite eq_lift_prod) in "Hreg".
    iDestruct "Hreg" as (rsAl rsAr rtl rtr) "(-> & -> & Hregs & #Hretrieve)".
    iEval (rewrite eq_lift_prod) in "Hregs".
    iDestruct "Hregs" as (rAl rAr rBl rBr) "(-> & -> & HregA & HregB)".
    iEval (rewrite eq_lift_prod) in "Hsigs".
    iDestruct "Hsigs" as (sAl sAr sBl sBr) "(-> & -> & HsigA & HsigB)".
    rewrite /SigPorts. iEval (rewrite eq_lift_prod) in "HsigA".
    iDestruct "HsigA" as (snAl snAr vfAl vfAr) "(-> & -> & HsignerA & #HvfA)".
    iEval (rewrite eq_lift_prod) in "HsignerA".
    iDestruct "HsignerA" as (vkA vkA' siAl siAr) "(-> & -> & HvkA & HsignA)".
    iEval (rewrite (eq_ground_gnd vk_ok)) in "HvkA". iDestruct "HvkA" as %[<- HvkA].
    iEval (rewrite eq_lift_prod) in "HsigB".
    iDestruct "HsigB" as (snBl snBr vfBl vfBr) "(-> & -> & HsignerB & #HvfB)".
    iEval (rewrite eq_lift_prod) in "HsignerB".
    iDestruct "HsignerB" as (vkB vkB' siBl siBr) "(-> & -> & HvkB & HsignB)".
    iEval (rewrite (eq_ground_gnd vk_ok)) in "HvkB". iDestruct "HvkB" as %[<- HvkB].
    iEval (rewrite eq_lift_prod) in "Hnet".
    iDestruct "Hnet" as (nABl nABr nBAl nBAr) "(-> & -> & HnAB & HnBA)".
    rewrite /SNet. iEval (rewrite eq_lift_prod) in "HnAB".
    iDestruct "HnAB" as (sdABl sdABr rcABl rcABr) "(-> & -> & #HsdAB & #HrcAB)".
    iEval (rewrite eq_lift_prod) in "HnBA".
    iDestruct "HnBA" as (sdBAl sdBAr rcBAl rcBAr) "(-> & -> & #HsdBA & #HrcBA)".
    iAssert (⎡(⟨⟩%R : sem_row Σ) ≤ᵣ ⟨⟩%R⎤)%I as "#Hnn"; first by iApply row_le_refl.
    rewrite /AUTH2_SIG. eq_pures_l. eq_pures_r.
    (* Registration, A then B. *)
    eq_reshape_l (rAl _). eq_reshape_r (rAr _).
    iApply (eq_call_frame_aff_nil ⟨⟩%R VK 𝟙%T
              (⟪ VK ⊸ 𝟙 ⟫ rBl rBr ∗ ⟪ 𝔾 -{ ⟨⟩ }-∘ SG ⟫ siAl siAr ∗ ⟪ 𝔾 -{ ⟨⟩ }-∘ SG ⟫ siBl siBr)%I
              with "Hnn HregA [] [$HregB $HsignA $HsignB]"); try (intros; apply _).
    { by iEval (rewrite (eq_ground_gnd vk_ok)). }
    iIntros "!>" (??) "_ (HregB & HsignA & HsignB)". simpl. eq_pures_l. eq_pures_r.
    eq_reshape_l (rBl _). eq_reshape_r (rBr _).
    iApply (eq_call_frame_aff_nil ⟨⟩%R VK 𝟙%T
              (⟪ 𝔾 -{ ⟨⟩ }-∘ SG ⟫ siAl siAr ∗ ⟪ 𝔾 -{ ⟨⟩ }-∘ SG ⟫ siBl siBr)%I
              with "Hnn HregB [] [$HsignA $HsignB]"); try (intros; apply _).
    { by iEval (rewrite (eq_ground_gnd vk_ok)). }
    iIntros "!>" (??) "_ [HsignA HsignB]". simpl. eq_pures_l. eq_pures_r.
    (* The two directions. *)
    iApply eq_value. iModIntro. rewrite /Eps /IProd. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitL "HsignA".
    - iApply (auth2_dir_eq θ true with "Hretrieve HvfA HsdAB HrcAB HsignA").
    - iApply (auth2_dir_eq θ false with "Hretrieve HvfB HsdBA HrcBA HsignB").
  Qed.

  Lemma SIG_ideal_typed : ⊢ ⊨ᵥ SIG_ideal ≤ SIG_ideal : Mod NoAdv SigPorts.
  Proof. apply eq_val_typed, SIG_ideal_eq. Qed.

  Lemma F_REG2_typed : ⊢ ⊨ᵥ F_REG2 ≤ F_REG2 : Mod (RegAdv2 VK) (RegPorts2 VK).
  Proof. apply eq_val_typed, (F_REG2_eq VK vk_ok (eq_ground_gnd vk_ok)). Qed.

  Lemma AUTH2_SIG_typed :
    ⊢ ⊨ᵥ AUTH2_SIG ≤ AUTH2_SIG
      : Mod (IProd (IProd (RegPorts2 VK) (IProd SigPorts SigPorts)) (IProd SNet SNet)) Eps.
  Proof. apply eq_val_typed, AUTH2_SIG_eq. Qed.

  (* ---------------------------------------------------------------- *)
  (* In either mode, at the level of semantic types.                    *)
  (* ---------------------------------------------------------------- *)

  (* A typed module, in either mode. *)
  Lemma typed_ModM m (v : val) X Y : (⊢ ⊨ᵥ v ≤ v : Mod X Y) → ⊢ ModM m X Y v v.
  Proof.
    rewrite /sem_val_typed /tc_opaque. intros Hv. iDestruct Hv as "#Hv".
    destruct m; [by iApply Mod_ModA|done].
  Qed.

  (* A wand between equivalences, in the forward direction, is a wand
     between the types. *)
  Lemma eq_wand2_fwd (A B C : sem_ty Σ) al ar bl br cl cr :
    (⊢ ⟪ A ⟫ al ar -∗ ⟪ B ⟫ bl br -∗ ⟪ C ⟫ cl cr) → ⊢ A al ar -∗ B bl br -∗ C cl cr.
  Proof.
    intros [Hw]. specialize (Hw Fwd). rewrite monPred_at_emp in Hw.
    iIntros "Ha Hb". iPoseProof (Hw with "[//]") as "Hw".
    iEval (rewrite monPred_at_wand) in "Hw".
    iSpecialize ("Hw" $! Fwd with "[//] [Ha]"); first by rewrite eq_lift_at.
    iEval (rewrite monPred_at_wand) in "Hw".
    iSpecialize ("Hw" $! Fwd with "[//] [Hb]"); first by rewrite eq_lift_at.
    by rewrite eq_lift_at.
  Qed.

  (* The hybrid world, for two signature modules that may differ on the
     two sides. *)
  Lemma HYB2_sem m (sAl sAr sBl sBr : val) :
    ⊢ ModM m NoAdv SigPorts sAl sAr -∗ ModM m NoAdv SigPorts sBl sBr -∗
      ModM m AuthNet2 Eps (HYB2 sAl sBl) (HYB2 sAr sBr).
  Proof.
    iIntros "HA HB". rewrite /HYB2.
    iApply (comp_op_sem with "[] [HA HB]"); first iApply (typed_ModM m _ _ _ AUTH2_SIG_typed).
    iApply (tens_op_sem with "[HA HB] []").
    - iApply (tens_op_sem with "[] [HA HB]"); first iApply (typed_ModM m _ _ _ F_REG2_typed).
      iApply (tens_op_sem with "HA HB").
    - iApply typed_ModM. iApply id_mod_typed.
  Qed.

  (* The simulator, likewise. *)
  Lemma S2_sem_ty m (sAl sAr sBl sBr : val) :
    ⊢ ModM m NoAdv SigPorts sAl sAr -∗ ModM m NoAdv SigPorts sBl sBr -∗
      ModM m AuthNet2 Net (S2 sAl sBl) (S2 sAr sBr).
  Proof. apply eq_wand2_fwd, S2_sem. Qed.

  (* ---------------------------------------------------------------- *)
  (* The forgers, as environments of one signature module.              *)
  (* ---------------------------------------------------------------- *)

  Lemma RED2_A_typed (A : val) :
    ⊢ ⊨ᵥ A ≤ A : (ModA AuthNet2 Eps → 𝔹) -∗
      ⊨ᵥ RED2_A A ≤ RED2_A A : (ModA NoAdv SigPorts → 𝔹).
  Proof.
    rewrite /sem_val_typed /tc_opaque. iIntros "#HA".
    rewrite /sem_ty_mbang /sem_ty_arr /=.
    iIntros "!> !>" (v1 v2) "Hv". rewrite /RED2_A /HYB2_app /comp_app /tens_app.
    brel_pures_l. brel_pures_r.
    iApply "HA". iApply (HYB2_sem with "Hv"). iApply typed_ModM. iApply SIG_real_typed.
  Qed.

  Lemma RED2_B_typed (A : val) :
    ⊢ ⊨ᵥ A ≤ A : (ModA AuthNet2 Eps → 𝔹) -∗
      ⊨ᵥ RED2_B A ≤ RED2_B A : (ModA NoAdv SigPorts → 𝔹).
  Proof.
    rewrite /sem_val_typed /tc_opaque. iIntros "#HA".
    rewrite /sem_ty_mbang /sem_ty_arr /=.
    iIntros "!> !>" (v1 v2) "Hv". rewrite /RED2_B /HYB2_app /comp_app /tens_app.
    brel_pures_l. brel_pures_r.
    iApply "HA". iApply (HYB2_sem with "[] Hv"). iApply typed_ModM. iApply SIG_ideal_typed.
  Qed.

  Lemma DENV2_A_typed (A : val) :
    ⊢ ⊨ᵥ A ≤ A : (ModA AuthNet2 Eps → 𝔹) -∗
      ⊨ᵥ DENV2_A A ≤ DENV2_A A : (ModA NoAdv SigPorts → 𝔹).
  Proof.
    rewrite /sem_val_typed /tc_opaque. iIntros "#HA".
    rewrite /sem_ty_mbang /sem_ty_arr /=.
    iIntros "!> !>" (v1 v2) "Hv". rewrite /DENV2_A /S2_app /comp_app.
    brel_pures_l. brel_pures_r.
    iApply "HA". iApply (comp_op_sem with "[] [Hv]").
    { iApply typed_ModM. iApply F_AUTH_typed. }
    iApply (S2_sem_ty with "Hv"). iApply typed_ModM. iApply SIG_ideal_typed.
  Qed.

  Lemma DENV2_B_typed (A : val) :
    ⊢ ⊨ᵥ A ≤ A : (ModA AuthNet2 Eps → 𝔹) -∗
      ⊨ᵥ DENV2_B A ≤ DENV2_B A : (ModA NoAdv SigPorts → 𝔹).
  Proof.
    rewrite /sem_val_typed /tc_opaque. iIntros "#HA".
    rewrite /sem_ty_mbang /sem_ty_arr /=.
    iIntros "!> !>" (v1 v2) "Hv". rewrite /DENV2_B /S2_app /comp_app.
    brel_pures_l. brel_pures_r.
    iApply "HA". iApply (comp_op_sem with "[] [Hv]").
    { iApply typed_ModM. iApply F_AUTH_typed. }
    iApply (S2_sem_ty with "[] Hv"). iApply typed_ModM. iApply SIG_real_typed.
  Qed.

End auth2_sig_typing.
