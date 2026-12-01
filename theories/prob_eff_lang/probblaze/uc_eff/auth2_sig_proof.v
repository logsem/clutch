(* Two signed channels over one registration service realise [F_AUTH]
   ([auth2_sig.v]), and DHKE over them realises the ideal key exchange.

   The steps for the channels:
   1. Alice's signature module, then Bob's, made ideal in the hybrid world:
      the forgers [RED2_A A], [RED2_B A].
   2. The hybrid world with both modules ideal and [F_AUTH ⊳ S2] with both
      ideal, perfectly ([hyb2_ideal_EQ]): each receiver, in the hybrid
      world or simulated, accepts only the message the sender signed,
      which is the one in [F_OAUTH]'s box of that direction; the key a
      receiver retrieves is the one the sender registered.  One invariant
      keeps the registry, one per direction the two signed messages and
      the box.
   3. Back to the real modules inside the simulator: the forgers
      [DENV2_A A], [DENV2_B A].
   Then [uc_composition] with DHKE ([dhke_sig2_security]). *)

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
From clutch.prob_eff_lang.probblaze.examples.dhke Require Import dhke_def.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules auth auth_typing
  dhke dhke_typing dhke_proof sig reg auth_sig auth_sig_proof auth_sig_typing auth2_sig.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".

Section auth2_sig_proof.
  Context `{!probblazeRGS Σ}.
  Context `{SIG_scheme} {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.
  Context {SIGS : SIG_spec}.
  #[local] Open Scope bi_scope.

  Definition NA2 : namespace := nroot .@ "auth2sig".

  Lemma hyb2_ideal_EQ :
    ⊢ ⟪ Mod AuthNet2 Eps ⟫ (HYB2 SIG_ideal SIG_ideal) (F_AUTH ⊳ S2 SIG_ideal SIG_ideal)%md.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /AuthNet2 /IProd. iEval (rewrite eq_lift_prod) in "Hadv".
    iDestruct "Hadv" as (rul rur nl nr) "(-> & -> & Hru & Hnet)".
    iEval (rewrite eq_lift_prod) in "Hru". iDestruct "Hru" as (ral rar ul ur) "(-> & -> & Hra & Hu)".
    iEval (rewrite eq_lift_prod) in "Hu". iDestruct "Hu" as (uAl uAr uBl uBr) "(-> & -> & HuA & HuB)".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "HuA". iDestruct "HuA" as %[-> ->].
    iEval (rewrite eq_lift_unit) in "HuB". iDestruct "HuB" as %[-> ->].
    rewrite /RegAdv2. iEval (rewrite eq_lift_prod) in "Hra".
    iDestruct "Hra" as (rgl rgr rtl rtr) "(-> & -> & #Hrg & #Hrt)".
    iEval (rewrite eq_lift_prod) in "Hnet".
    iDestruct "Hnet" as (nABl nABr nBAl nBAr) "(-> & -> & HnAB & HnBA)".
    rewrite /SNet. iEval (rewrite eq_lift_prod) in "HnAB".
    iDestruct "HnAB" as (sdABl sdABr rcABl rcABr) "(-> & -> & #HsdAB & #HrcAB)".
    iEval (rewrite eq_lift_prod) in "HnBA".
    iDestruct "HnBA" as (sdBAl sdBAr rcBAl rcBAr) "(-> & -> & #HsdBA & #HrcBA)".
    iAssert (⎡(¡ ⟨⟩)%R ≤ᵣ (⟨⟩%R : sem_row Σ)⎤)%I as "#H0"; first by iApply row_le_mfbang_elim_nil.
    iAssert (⎡(¡ ⟨⟩)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hn"; first by iApply row_le_nil_flip.
    iAssert (⎡(¡ θ)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hρ"; first by iApply row_le_refl.
    iPoseProof (val_typed_eq _ _ keygen_typed) as "#Hkg".
    iPoseProof (val_typed_eq _ _ sign_typed) as "#Hsg".
    iPoseProof (val_typed_eq _ _ verify_typed) as "#Hvf".
    rewrite /HYB2 /F_AUTH /comp_op /tens_op /id_mod /F_REG2 /SIG_ideal /AUTH2_SIG /F_OAUTH
      /S2 /S2_body.
    (* The registry's boxes; Alice's key. *)
    eq_pures_l. eq_alloc_l kA as "HkA". eq_pures_l. eq_alloc_l kB as "HkB". eq_pures_l.
    eq_pures_r.
    eq_reshape_l (sig_keygen _). eq_reshape_r (sig_keygen _).
    iApply (eq_call_frame ⟨⟩%R ⟨⟩%R 𝟙%T (VK × SK)%T (kA ↦ₗ NONEV ∗ kB ↦ₗ NONEV)%I
              with "H0 Hkg [] [$HkA $HkB]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (pl pr) "Hp [HkA HkB]". iEval (rewrite eq_lift_prod) in "Hp".
    iDestruct "Hp" as (vkAl vkAr skAl skAr) "(-> & -> & Hvk & Hsk)".
    iEval (rewrite (eq_ground_gnd vk_ok)) in "Hvk". iDestruct "Hvk" as %[<- HvkA].
    iEval (rewrite (eq_ground_gnd sk_ok)) in "Hsk". iDestruct "Hsk" as %[<- HskA].
    simpl. eq_pures_l. eq_alloc_l slA as "HslA". eq_pures_l.
    eq_pures_r. eq_alloc_r srA as "HsrA". eq_pures_r.
    (* Bob's key. *)
    eq_reshape_l (sig_keygen _). eq_reshape_r (sig_keygen _).
    iApply (eq_call_frame ⟨⟩%R ⟨⟩%R 𝟙%T (VK × SK)%T
              (kA ↦ₗ NONEV ∗ kB ↦ₗ NONEV ∗ slA ↦ₗ NONEV ∗ srA ↦ᵣ NONEV)%I
              with "H0 Hkg [] [$HkA $HkB $HslA $HsrA]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (pl pr) "Hp (HkA & HkB & HslA & HsrA)". iEval (rewrite eq_lift_prod) in "Hp".
    iDestruct "Hp" as (vkBl vkBr skBl skBr) "(-> & -> & Hvk & Hsk)".
    iEval (rewrite (eq_ground_gnd vk_ok)) in "Hvk". iDestruct "Hvk" as %[<- HvkB].
    iEval (rewrite (eq_ground_gnd sk_ok)) in "Hsk". iDestruct "Hsk" as %[<- HskB].
    simpl. eq_pures_l. eq_alloc_l slB as "HslB". eq_pures_l.
    eq_pures_r. eq_alloc_r srB as "HsrB". eq_pures_r.
    (* Registration, A then B. *)
    eq_store_l. eq_pures_l.
    eq_reshape_l (rgl _). eq_reshape_r (rgr _).
    iApply (eq_call_frame ⟨⟩%R ⟨⟩%R (𝔹 × VK)%T 𝟙%T
              (kA ↦ₗ SOMEV vkAl ∗ kB ↦ₗ NONEV ∗ slA ↦ₗ NONEV ∗ srA ↦ᵣ NONEV ∗
               slB ↦ₗ NONEV ∗ srB ↦ᵣ NONEV)%I
              with "H0 Hrg [] [$HkA $HkB $HslA $HsrA $HslB $HsrB]"); try (intros; apply _).
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
      iSplitL; [iApply eq_bool|by iEval (rewrite (eq_ground_gnd vk_ok))]. }
    iIntros "!>" (??) "_ (HkA & HkB & HslA & HsrA & HslB & HsrB)". simpl.
    eq_pures_l. eq_store_l. eq_pures_l. eq_pures_r.
    eq_reshape_l (rgl _). eq_reshape_r (rgr _).
    iApply (eq_call_frame ⟨⟩%R ⟨⟩%R (𝔹 × VK)%T 𝟙%T
              (kA ↦ₗ SOMEV vkAl ∗ kB ↦ₗ SOMEV vkBl ∗ slA ↦ₗ NONEV ∗ srA ↦ᵣ NONEV ∗
               slB ↦ₗ NONEV ∗ srB ↦ᵣ NONEV)%I
              with "H0 Hrg [] [$HkA $HkB $HslA $HsrA $HslB $HsrB]"); try (intros; apply _).
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
      iSplitL; [iApply eq_bool|by iEval (rewrite (eq_ground_gnd vk_ok))]. }
    iIntros "!>" (??) "_ (HkA & HkB & HslA & HsrA & HslB & HsrB)". simpl.
    eq_pures_l. eq_pures_r.
    eq_alloc_r sentAB as "HsAB". eq_pures_r. eq_alloc_r sentBA as "HsBA". eq_pures_r.
    eq_alloc_r bAB as "HbAB". eq_pures_r. eq_alloc_r bBA as "HbBA". eq_pures_r.
    iApply (eq_na_alloc (kA ↦ₗ SOMEV vkAl ∗ kB ↦ₗ SOMEV vkBl)%I (NA2 .@ "keys")).
    iSplitL "HkA HkB"; first (iNext; iFrame). iIntros "#Ikeys".
    iApply (eq_na_alloc (msg_rel slA srA bAB) (NA2 .@ "ab")).
    iSplitL "HslA HsrA HbAB"; first (iNext; iLeft; iFrame). iIntros "#Iab".
    iApply (eq_na_alloc (msg_rel slB srB bBA) (NA2 .@ "ba")).
    iSplitL "HslB HsrB HbBA"; first (iNext; iLeft; iFrame). iIntros "#Iba".
    iApply eq_value. iModIntro. rewrite /Eps /IProd. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitL "HsAB".
    { (* A to B *)
      rewrite /OEp. iEval (rewrite eq_lift_prod).
      iExists _, _, _, _. do 2 (iSplit; first done). iSplitL "HsAB".
      - (* Alice sends *)
        iApply eq_lift_arr. iIntros (ml mr) "Hm".
        iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(g & -> & ->).
        eq_pures_l. eq_pures_r.
        iApply (eq_na_open _ _ (NA2 .@ "ab")); first solve_ndisj. iFrame "Iab".
        iIntros "[>H Hclose]".
        iAssert (∃ a b c, slA ↦ₗ a ∗ srA ↦ᵣ b ∗ bAB ↦ᵣ c)%I with "[H]" as (a b c) "(Hsl & Hsr & Hb)".
        { iDestruct "H" as "[(?&?&?)|(% & ? & ? & ?)]"; iExists _, _, _; iFrame. }
        eq_store_l. eq_pures_l.
        eq_store_r. eq_pures_r. eq_load_r. eq_pures_r. eq_store_r. eq_pures_r.
        eq_store_r. eq_pures_r.
        iApply eq_na_close_rule. iFrame "Hclose".
        iSplitL "Hsl Hsr Hb"; first (iNext; iRight; iExists g; iFrame).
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
        iApply (eq_call_frame θ (¡ θ)%R (𝔾 × SG)%T 𝟙%T emp%I sdABl sdABr _ _ [] []
                  with "Hρ HsdAB [] [//]"); try (intros; apply _).
        { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
          iSplitL; [by iEval (rewrite eq_lift_group); iExists g|by iEval (rewrite (eq_ground_gnd sg_ok))]. }
        iIntros "!>" (??) "Hu _". by iApply eq_value.
      - (* Bob receives *)
        iApply eq_lift_arr. iIntros (ul ur) "Hu".
        iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
        eq_pures_l. eq_pures_r.
        eq_reshape_l (rtl _). eq_reshape_r (rtr _).
        iApply (eq_call_frame θ (¡ θ)%R 𝔹 𝟙%T emp%I with "Hρ Hrt [] [//]"); try (intros; apply _).
        { iApply eq_bool. }
        iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
        simpl. eq_pures_l.
        iApply (eq_na_open _ _ (NA2 .@ "keys")); first solve_ndisj. iFrame "Ikeys".
        iIntros "[>[HkA HkB] Hclose]". eq_load_l.
        iApply eq_na_close_rule. iFrame "Hclose". iSplitL "HkA HkB"; first (iNext; iFrame).
        eq_pures_l. eq_pures_r.
        iLöb as "IH".
        eq_reshape_l (rcABl _). eq_reshape_r (rcABr _).
        iApply (eq_call_frame θ (¡ θ)%R 𝟙%T (𝔾 × SG)%T emp%I with "Hρ HrcAB [] [//]");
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
        iApply (eq_call_frame ⟨⟩%R (¡ θ)%R SG 𝔹 emp%I with "Hn Hf2 [] [//]"); try (intros; apply _).
        { by iEval (rewrite (eq_ground_gnd sg_ok)). }
        iIntros "!>" (bl br') "Hb _". iEval (rewrite eq_lift_bool) in "Hb".
        iDestruct "Hb" as %(b & -> & ->). simpl.
        destruct b; last first.
        { eq_pures_lr. try (try eq_pures_l). try (try eq_pures_r). iApply "IH". }
        eq_pures_l. eq_pures_r.
        eq_reshape_l (sig_vk_eq _ _). eq_reshape_r (sig_vk_eq _ _).
        iApply vk_eq_refl; first done. simpl. eq_pures_l. eq_pures_r.
        iApply (eq_na_open _ _ (NA2 .@ "ab")); first solve_ndisj. iFrame "Iab".
        iIntros "[>[(Hsl & Hsr & Hb)|(%g0 & Hsl & Hsr & Hb)] Hclose]".
        + eq_load_l. eq_load_r.
          iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hsl Hsr Hb"; first (iNext; iLeft; iFrame).
          eq_pures_lr. try (try eq_pures_l). try (try eq_pures_r). iApply "IH".
        + eq_load_l. eq_load_r.
          destruct (decide (g0 = g)) as [<-|Hne].
          * eq_pures'. rewrite bool_decide_eq_true_2 //. eq_pures_l. eq_pures_r.
            eq_load_r. eq_pures_r.
            iApply eq_na_close_rule. iFrame "Hclose".
            iSplitL "Hsl Hsr Hb"; first (iNext; iRight; iExists g0; iFrame).
            iApply eq_value. iModIntro. iEval (rewrite eq_lift_group). by iExists g0.
          * iApply eq_na_close_rule. iFrame "Hclose".
            iSplitL "Hsl Hsr Hb"; first (iNext; iRight; iExists g0; iFrame).
            eq_pures_lr. eq_pures'. rewrite_bool_decides.
            try (try eq_pures_l). try (try eq_pures_r). iApply "IH". }
    (* B to A *)
    rewrite /OEp. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitL "HsBA".
    - (* Bob sends *)
      iApply eq_lift_arr. iIntros (ml mr) "Hm".
      iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(g & -> & ->).
      eq_pures_l. eq_pures_r.
      iApply (eq_na_open _ _ (NA2 .@ "ba")); first solve_ndisj. iFrame "Iba".
      iIntros "[>H Hclose]".
      iAssert (∃ a b c, slB ↦ₗ a ∗ srB ↦ᵣ b ∗ bBA ↦ᵣ c)%I with "[H]" as (a b c) "(Hsl & Hsr & Hb)".
      { iDestruct "H" as "[(?&?&?)|(% & ? & ? & ?)]"; iExists _, _, _; iFrame. }
      eq_store_l. eq_pures_l.
      eq_store_r. eq_pures_r. eq_load_r. eq_pures_r. eq_store_r. eq_pures_r.
      eq_store_r. eq_pures_r.
      iApply eq_na_close_rule. iFrame "Hclose".
      iSplitL "Hsl Hsr Hb"; first (iNext; iRight; iExists g; iFrame).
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
      iApply (eq_call_frame θ (¡ θ)%R (𝔾 × SG)%T 𝟙%T emp%I sdBAl sdBAr _ _ [] []
                with "Hρ HsdBA [] [//]"); try (intros; apply _).
      { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
        iSplitL; [by iEval (rewrite eq_lift_group); iExists g|by iEval (rewrite (eq_ground_gnd sg_ok))]. }
      iIntros "!>" (??) "Hu _". by iApply eq_value.
    - (* Alice receives *)
      iApply eq_lift_arr. iIntros (ul ur) "Hu".
      iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
      eq_pures_l. eq_pures_r.
      eq_reshape_l (rtl _). eq_reshape_r (rtr _).
      iApply (eq_call_frame θ (¡ θ)%R 𝔹 𝟙%T emp%I with "Hρ Hrt [] [//]"); try (intros; apply _).
      { iApply eq_bool. }
      iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
      simpl. eq_pures_l.
      iApply (eq_na_open _ _ (NA2 .@ "keys")); first solve_ndisj. iFrame "Ikeys".
      iIntros "[>[HkA HkB] Hclose]". eq_load_l.
      iApply eq_na_close_rule. iFrame "Hclose". iSplitL "HkA HkB"; first (iNext; iFrame).
      eq_pures_l. eq_pures_r.
      iLöb as "IH".
      eq_reshape_l (rcBAl _). eq_reshape_r (rcBAr _).
      iApply (eq_call_frame θ (¡ θ)%R 𝟙%T (𝔾 × SG)%T emp%I with "Hρ HrcBA [] [//]");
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
      iApply (eq_call_frame ⟨⟩%R (¡ θ)%R SG 𝔹 emp%I with "Hn Hf2 [] [//]"); try (intros; apply _).
      { by iEval (rewrite (eq_ground_gnd sg_ok)). }
      iIntros "!>" (bl br') "Hb _". iEval (rewrite eq_lift_bool) in "Hb".
      iDestruct "Hb" as %(b & -> & ->). simpl.
      destruct b; last first.
      { eq_pures_lr. try (try eq_pures_l). try (try eq_pures_r). iApply "IH". }
      eq_pures_l. eq_pures_r.
      eq_reshape_l (sig_vk_eq _ _). eq_reshape_r (sig_vk_eq _ _).
      iApply vk_eq_refl; first done. simpl. eq_pures_l. eq_pures_r.
      iApply (eq_na_open _ _ (NA2 .@ "ba")); first solve_ndisj. iFrame "Iba".
      iIntros "[>[(Hsl & Hsr & Hb)|(%g0 & Hsl & Hsr & Hb)] Hclose]".
      + eq_load_l. eq_load_r.
        iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hsl Hsr Hb"; first (iNext; iLeft; iFrame).
        eq_pures_lr. try (try eq_pures_l). try (try eq_pures_r). iApply "IH".
      + eq_load_l. eq_load_r.
        destruct (decide (g0 = g)) as [<-|Hne].
        * eq_pures'. rewrite bool_decide_eq_true_2 //. eq_pures_l. eq_pures_r.
          eq_load_r. eq_pures_r.
          iApply eq_na_close_rule. iFrame "Hclose".
          iSplitL "Hsl Hsr Hb"; first (iNext; iRight; iExists g0; iFrame).
          iApply eq_value. iModIntro. iEval (rewrite eq_lift_group). by iExists g0.
        * iApply eq_na_close_rule. iFrame "Hclose".
          iSplitL "Hsl Hsr Hb"; first (iNext; iRight; iExists g0; iFrame).
          eq_pures_lr. eq_pures'. rewrite_bool_decides.
          try (try eq_pures_l). try (try eq_pures_r). iApply "IH".
  Qed.

  (* The simulator, at one row, for two signature modules that may differ
     on the two sides: it instantiates each once. *)
  Lemma S2_arr (θ : sem_row Σ) (sAl sAr sBl sBr : val) :
    ⊢ ⟪ NoAdv θ ⊸ SigPorts θ ⟫ sAl sAr -∗ ⟪ NoAdv θ ⊸ SigPorts θ ⟫ sBl sBr -∗
      ⟪ AuthNet2 θ ⊸ Net θ ⟫ (S2 sAl sBl) (S2 sAr sBr).
  Proof.
    iIntros "HsA HsB". iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /AuthNet2 /IProd. iEval (rewrite eq_lift_prod) in "Hadv".
    iDestruct "Hadv" as (rul rur nl nr) "(-> & -> & Hru & Hnet)".
    iEval (rewrite eq_lift_prod) in "Hru". iDestruct "Hru" as (ral rar ul ur) "(-> & -> & Hra & Hu)".
    iEval (rewrite eq_lift_prod) in "Hu". iDestruct "Hu" as (uAl uAr uBl uBr) "(-> & -> & HuA & HuB)".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "HuA". iDestruct "HuA" as %[-> ->].
    iEval (rewrite eq_lift_unit) in "HuB". iDestruct "HuB" as %[-> ->].
    rewrite /RegAdv2. iEval (rewrite eq_lift_prod) in "Hra".
    iDestruct "Hra" as (rgl rgr rtl rtr) "(-> & -> & #Hrg & #Hrt)".
    iEval (rewrite eq_lift_prod) in "Hnet".
    iDestruct "Hnet" as (nABl nABr nBAl nBAr) "(-> & -> & HnAB & HnBA)".
    rewrite /SNet. iEval (rewrite eq_lift_prod) in "HnAB".
    iDestruct "HnAB" as (sdABl sdABr rcABl rcABr) "(-> & -> & #HsdAB & #HrcAB)".
    iEval (rewrite eq_lift_prod) in "HnBA".
    iDestruct "HnBA" as (sdBAl sdBAr rcBAl rcBAr) "(-> & -> & #HsdBA & #HrcBA)".
    iAssert (⎡(¡ ⟨⟩)%R ≤ᵣ (⟨⟩%R : sem_row Σ)⎤)%I as "#H0"; first by iApply row_le_mfbang_elim_nil.
    iAssert (⎡(⟨⟩%R : sem_row Σ) ≤ᵣ θ⎤)%I as "#Hθ0"; first by iApply row_le_nil.
    iAssert (⎡(¡ ⟨⟩)%R ≤ᵣ θ⎤)%I as "#Hn".
    { iApply (row_le_trans _ ⟨⟩%R); [iApply row_le_mfbang_elim_nil|iApply row_le_nil]. }
    rewrite /S2 /S2_body. eq_pures_l. eq_pures_r.
    (* The two signature modules. *)
    iAssert (⎡(⟨⟩%R : sem_row Σ) ≤ᵣ ⟨⟩%R⎤)%I as "#Hnn"; first by iApply row_le_refl.
    eq_reshape_l (sAl _). eq_reshape_r (sAr _).
    iApply (eq_call_frame_aff_nil ⟨⟩%R 𝟙%T (SigPorts θ) (⟪ NoAdv θ ⊸ SigPorts θ ⟫ sBl sBr)%I
              with "Hnn HsA [] HsB"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (pl pr) "Hp HsB". rewrite /SigPorts. iEval (rewrite eq_lift_prod) in "Hp".
    iDestruct "Hp" as (snl snr vfAl vfAr) "(-> & -> & Hsigner & #HvfA)".
    iEval (rewrite eq_lift_prod) in "Hsigner".
    iDestruct "Hsigner" as (vkA vkA' siAl siAr) "(-> & -> & Hvk & HsignA)".
    iEval (rewrite (eq_ground_gnd vk_ok)) in "Hvk". iDestruct "Hvk" as %[<- HvkA].
    simpl. eq_pures_l. eq_pures_r.
    eq_reshape_l (sBl _). eq_reshape_r (sBr _).
    iApply (eq_call_frame_aff_nil ⟨⟩%R 𝟙%T (SigPorts θ) (⟪ 𝔾 -{ ⟨⟩ }-∘ SG ⟫ siAl siAr)%I
              with "Hnn HsB [] HsignA"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (pl pr) "Hp HsignA". rewrite /SigPorts. iEval (rewrite eq_lift_prod) in "Hp".
    iDestruct "Hp" as (snl snr vfBl vfBr) "(-> & -> & Hsigner & #HvfB)".
    iEval (rewrite eq_lift_prod) in "Hsigner".
    iDestruct "Hsigner" as (vkB vkB' siBl siBr) "(-> & -> & Hvk & HsignB)".
    iEval (rewrite (eq_ground_gnd vk_ok)) in "Hvk". iDestruct "Hvk" as %[<- HvkB].
    simpl. eq_pures_l. eq_pures_r.
    (* Registration, A then B. *)
    eq_reshape_l (rgl _). eq_reshape_r (rgr _).
    iApply (eq_call_frame ⟨⟩%R ⟨⟩%R (𝔹 × VK)%T 𝟙%T
              (⟪ 𝔾 -{ ⟨⟩ }-∘ SG ⟫ siAl siAr ∗ ⟪ 𝔾 -{ ⟨⟩ }-∘ SG ⟫ siBl siBr)%I
              with "H0 Hrg [] [$HsignA $HsignB]"); try (intros; apply _).
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
      iSplitL; [iApply eq_bool|by iEval (rewrite (eq_ground_gnd vk_ok))]. }
    iIntros "!>" (??) "_ [HsignA HsignB]". simpl. eq_pures_l. eq_pures_r.
    eq_reshape_l (rgl _). eq_reshape_r (rgr _).
    iApply (eq_call_frame ⟨⟩%R ⟨⟩%R (𝔹 × VK)%T 𝟙%T
              (⟪ 𝔾 -{ ⟨⟩ }-∘ SG ⟫ siAl siAr ∗ ⟪ 𝔾 -{ ⟨⟩ }-∘ SG ⟫ siBl siBr)%I
              with "H0 Hrg [] [$HsignA $HsignB]"); try (intros; apply _).
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
      iSplitL; [iApply eq_bool|by iEval (rewrite (eq_ground_gnd vk_ok))]. }
    iIntros "!>" (??) "_ [HsignA HsignB]". simpl. eq_pures_l. eq_pures_r.
    eq_alloc_l sAB as "HsAB". eq_alloc_r sAB' as "HsAB'". eq_pures_l. eq_pures_r.
    eq_alloc_l sBA as "HsBA". eq_alloc_r sBA' as "HsBA'". eq_pures_l. eq_pures_r.
    iApply (eq_na_alloc ((sAB ↦ₗ #false ∗ sAB' ↦ᵣ #false ∗ ⟪ 𝔾 -{ ⟨⟩ }-∘ SG ⟫ siAl siAr) ∨
                         (sAB ↦ₗ #true ∗ sAB' ↦ᵣ #true))%I (NA2 .@ "sab")).
    iSplitL "HsAB HsAB' HsignA"; first (iNext; iLeft; iFrame). iIntros "#IsAB".
    iApply (eq_na_alloc ((sBA ↦ₗ #false ∗ sBA' ↦ᵣ #false ∗ ⟪ 𝔾 -{ ⟨⟩ }-∘ SG ⟫ siBl siBr) ∨
                         (sBA ↦ₗ #true ∗ sBA' ↦ᵣ #true))%I (NA2 .@ "sba")).
    iSplitL "HsBA HsBA' HsignB"; first (iNext; iLeft; iFrame). iIntros "#IsBA".
    iApply eq_value. iModIntro. rewrite /Net /IProd /ONet. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
    { (* A to B *)
      iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplit.
      - (* leak *)
        iModIntro. iApply eq_lift_arr. iIntros (ml mr) "Hm".
        iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(g & -> & ->).
        iApply (eq_na_open _ _ (NA2 .@ "sab")); first solve_ndisj. iFrame "IsAB".
        iIntros "[H Hclose]". eq_pures_lr.
        try (try eq_pures_l). try (try eq_pures_r).
        iDestruct "H" as "[(Hs & Hs' & Hsign)|(Hs & Hs')]".
        + eq_load_l. eq_load_r. eq_pures_l. eq_pures_r. eq_store_l. eq_store_r.
          eq_pures_l. eq_pures_r.
          iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hs Hs'"; first (iNext; iRight; iFrame).
          eq_reshape_l (siAl _). eq_reshape_r (siAr _).
          iApply (eq_call_frame_aff_nil θ 𝔾 SG emp%I with "Hθ0 Hsign [] [//]"); try (intros; apply _).
          { by iEval (rewrite eq_lift_group); iExists g. }
          iIntros "!>" (sl sr) "Hsg _". iEval (rewrite (eq_ground_gnd sg_ok)) in "Hsg".
          iDestruct "Hsg" as %[<- Hsg]. simpl. eq_pures_l. eq_pures_r.
          iApply (eq_call MS θ (𝔾 × SG)%T 𝟙%T sdABl sdABr _ _ [] [] with "HsdAB []");
            try (intros; apply _).
          { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
            iSplitL; [by iEval (rewrite eq_lift_group); iExists g|by iEval (rewrite (eq_ground_gnd sg_ok))]. }
          iIntros "!>" (??) "Hu". by iApply eq_value.
        + eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
          iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hs Hs'"; first (iNext; iRight; iFrame).
          iApply eq_value. iModIntro. by iEval (rewrite eq_lift_unit).
      - (* deliver *)
        iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
        iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
        eq_pures_l. eq_pures_r.
        eq_reshape_l (rtl _). eq_reshape_r (rtr _).
        iApply (eq_call MS θ 𝔹 𝟙%T with "Hrt []"); try (intros; apply _).
        { iApply eq_bool. }
        iIntros "!>" (??) "Hu". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
        simpl. eq_pures_l. eq_pures_r.
        iLöb as "IH".
        eq_reshape_l (rcABl _). eq_reshape_r (rcABr _).
        iApply (eq_call MS θ 𝟙%T (𝔾 × SG)%T with "HrcAB []"); try (intros; apply _).
        { by iEval (rewrite eq_lift_unit). }
        iIntros "!>" (wl wr) "Hw". iEval (rewrite eq_lift_prod) in "Hw".
        iDestruct "Hw" as (ml mr sl sr) "(-> & -> & Hm & Hs)".
        iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(g & -> & ->).
        iEval (rewrite (eq_ground_gnd sg_ok)) in "Hs". iDestruct "Hs" as %[<- Hs].
        simpl. eq_pures_l. eq_pures_r.
        eq_reshape_l (vfAl _). eq_reshape_r (vfAr _).
        iApply (eq_call_frame ⟨⟩%R θ VK (𝔾 → SG → 𝔹)%T emp%I with "Hn HvfA [] [//]");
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
        + eq_pures_lr. try (try eq_pures_l). try (try eq_pures_r). iApply "IH". }
    (* B to A *)
    iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplit.
    - (* leak *)
      iModIntro. iApply eq_lift_arr. iIntros (ml mr) "Hm".
      iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(g & -> & ->).
      iApply (eq_na_open _ _ (NA2 .@ "sba")); first solve_ndisj. iFrame "IsBA".
      iIntros "[H Hclose]". eq_pures_lr.
      try (try eq_pures_l). try (try eq_pures_r).
      iDestruct "H" as "[(Hs & Hs' & Hsign)|(Hs & Hs')]".
      + eq_load_l. eq_load_r. eq_pures_l. eq_pures_r. eq_store_l. eq_store_r.
        eq_pures_l. eq_pures_r.
        iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hs Hs'"; first (iNext; iRight; iFrame).
        eq_reshape_l (siBl _). eq_reshape_r (siBr _).
        iApply (eq_call_frame_aff_nil θ 𝔾 SG emp%I with "Hθ0 Hsign [] [//]"); try (intros; apply _).
        { by iEval (rewrite eq_lift_group); iExists g. }
        iIntros "!>" (sl sr) "Hsg _". iEval (rewrite (eq_ground_gnd sg_ok)) in "Hsg".
        iDestruct "Hsg" as %[<- Hsg]. simpl. eq_pures_l. eq_pures_r.
        iApply (eq_call MS θ (𝔾 × SG)%T 𝟙%T sdBAl sdBAr _ _ [] [] with "HsdBA []");
          try (intros; apply _).
        { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
          iSplitL; [by iEval (rewrite eq_lift_group); iExists g|by iEval (rewrite (eq_ground_gnd sg_ok))]. }
        iIntros "!>" (??) "Hu". by iApply eq_value.
      + eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
        iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hs Hs'"; first (iNext; iRight; iFrame).
        iApply eq_value. iModIntro. by iEval (rewrite eq_lift_unit).
    - (* deliver *)
      iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
      iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
      eq_pures_l. eq_pures_r.
      eq_reshape_l (rtl _). eq_reshape_r (rtr _).
      iApply (eq_call MS θ 𝔹 𝟙%T with "Hrt []"); try (intros; apply _).
      { iApply eq_bool. }
      iIntros "!>" (??) "Hu". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
      simpl. eq_pures_l. eq_pures_r.
      iLöb as "IH".
      eq_reshape_l (rcBAl _). eq_reshape_r (rcBAr _).
      iApply (eq_call MS θ 𝟙%T (𝔾 × SG)%T with "HrcBA []"); try (intros; apply _).
      { by iEval (rewrite eq_lift_unit). }
      iIntros "!>" (wl wr) "Hw". iEval (rewrite eq_lift_prod) in "Hw".
      iDestruct "Hw" as (ml mr sl sr) "(-> & -> & Hm & Hs)".
      iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(g & -> & ->).
      iEval (rewrite (eq_ground_gnd sg_ok)) in "Hs". iDestruct "Hs" as %[<- Hs].
      simpl. eq_pures_l. eq_pures_r.
      eq_reshape_l (vfBl _). eq_reshape_r (vfBr _).
      iApply (eq_call_frame ⟨⟩%R θ VK (𝔾 → SG → 𝔹)%T emp%I with "Hn HvfB [] [//]");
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

  (* The simulator, in either mode. *)
  Lemma S2_sem m (sAl sAr sBl sBr : val) :
    ⊢ ⟪ ModM m NoAdv SigPorts ⟫ sAl sAr -∗ ⟪ ModM m NoAdv SigPorts ⟫ sBl sBr -∗
      ⟪ ModM m AuthNet2 Net ⟫ (S2 sAl sBl) (S2 sAr sBr).
  Proof.
    iIntros "HsA HsB". rewrite /ModM. iEval (rewrite eq_lift_forall) in "HsA".
    iEval (rewrite eq_lift_forall) in "HsB". iEval (rewrite eq_lift_forall). iIntros (θ).
    iSpecialize ("HsA" $! θ). iSpecialize ("HsB" $! θ).
    iEval (rewrite eq_lift_mbang) in "HsA". iEval (rewrite eq_lift_mbang) in "HsB".
    rewrite eq_lift_mbang. destruct m; simpl.
    - iApply (S2_arr with "HsA HsB").
    - iDestruct "HsA" as "#HsA". iDestruct "HsB" as "#HsB". iModIntro.
      iApply (S2_arr with "HsA HsB").
  Qed.

  (* The simulator, for any two signature modules. *)
  Lemma S2_eq (sA sB : val) :
    (⊢ ⟪ Mod NoAdv SigPorts ⟫ sA sA) → (⊢ ⟪ Mod NoAdv SigPorts ⟫ sB sB) →
    ⊢ ⟪ Mod AuthNet2 Net ⟫ (S2 sA sB) (S2 sA sB).
  Proof. intros HsA HsB. iApply (S2_sem with "[] []"); [iApply HsA|iApply HsB]. Qed.

  Lemma S2_real_typed : ⊢ ⊨ᵥ S2 SIG_real SIG_real ≤ S2 SIG_real SIG_real : Mod AuthNet2 Net.
  Proof. apply eq_val_typed, S2_eq; apply SIG_real_eq. Qed.
End auth2_sig_proof.

(* Pure steps, under any context. *)
Lemma rtc_pure_step_fill K (e e' : expr) : rtc pure_step e e' → rtc pure_step (fill K e) (fill K e').
Proof. induction 1; first done. eapply rtc_l; [by apply pure_step_ctx|done]. Qed.

Section auth2_sig_pure.
  Context `{SIG_scheme} {vg : val_group}.

  Lemma HYB2_app_pure (a b : val) : rtc pure_step (HYB2_app a b) (HYB2 a b).
  Proof.
    rewrite /HYB2_app /HYB2.
    eapply rtc_l.
    { apply (@language.pure_step_ctx _ _ (fill_ctx_no_handler [AppLCtx b] eq_refl)),
        nsteps_once_inv, (pure_exec (φ := True)); done. }
    simpl. eapply rtc_l.
    { apply (@language.pure_step_ctx _ _ (fill_ctx_no_handler [AppLCtx b] eq_refl)),
        nsteps_once_inv, (pure_exec (φ := True)); done. }
    simpl. eapply rtc_l.
    { apply nsteps_once_inv, (pure_exec (φ := True)); done. }
    simpl. etrans.
    { apply (rtc_pure_step_fill [AppRCtx (comp_app AUTH2_SIG); AppLCtx id_mod; AppRCtx tens_app;
                                 AppRCtx (tens_app F_REG2)]), tens_app_pure. }
    simpl. etrans.
    { apply (rtc_pure_step_fill [AppRCtx (comp_app AUTH2_SIG); AppLCtx id_mod; AppRCtx tens_app]),
        tens_app_pure. }
    simpl. etrans.
    { apply (rtc_pure_step_fill [AppRCtx (comp_app AUTH2_SIG)]), tens_app_pure. }
    simpl. apply comp_app_pure.
  Qed.

  Lemma S2_app_pure (a b : val) : rtc pure_step (S2_app a b) (S2 a b).
  Proof.
    rewrite /S2_app /S2.
    eapply rtc_l.
    { apply (@language.pure_step_ctx _ _ (fill_ctx_no_handler [AppLCtx b] eq_refl)),
        nsteps_once_inv, (pure_exec (φ := True)); done. }
    simpl. eapply rtc_l.
    { apply (@language.pure_step_ctx _ _ (fill_ctx_no_handler [AppLCtx b] eq_refl)),
        nsteps_once_inv, (pure_exec (φ := True)); done. }
    simpl. eapply rtc_l.
    { apply nsteps_once_inv, (pure_exec (φ := True)); done. }
    simpl. eapply rtc_l.
    { apply nsteps_once_inv, (pure_exec (φ := True)); done. }
    done.
  Qed.

End auth2_sig_pure.

Section auth2_sig_defs.
  Context `{SIG_scheme} {vg : val_group} {cg : clutch_group_struct}.

  (* The bound of the two channels, for an environment [B]. *)
  Definition ε_auth2s (B : val) : R :=
    (ε_sig (RED2_A B) + ε_sig (RED2_B B) + ε_sig (DENV2_A B) + ε_sig (DENV2_B B))%R.

End auth2_sig_defs.

Section auth2_sig_security.
  Context `{Hpre : probblazeRGpreS Σ} `{SIG_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  Context {G : ∀ `{!probblazeRGS Σ}, clutch_group (vg:=vg) (cg:=cg)}.
  Context {SIGS : ∀ `{!probblazeRGS Σ}, @SIG_spec Σ _ _ vg}.
  #[local] Open Scope R_scope.

  (* The perfect step, for any environment. *)
  Lemma hyb2_ideal_adv (A : val) :
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (Mod AuthNet2 Eps → 𝔹)%T) →
    advantage A (HYB2 SIG_ideal SIG_ideal) (F_AUTH ⊳ S2 SIG_ideal SIG_ideal)%md #true <= 0.
  Proof.
    intros HA.
    apply (sem_typed_advantage_aff A _ _ (λ H : probblazeRGS Σ, Mod AuthNet2 Eps) 0);
      [lra|exact HA|].
    split; intros HRGS; iIntros "_".
    - pose proof (hyb2_ideal_EQ (G := G HRGS) (SIGS := SIGS HRGS)) as [Hq]. specialize (Hq Fwd).
      rewrite monPred_at_emp eq_lift_at /pick /= in Hq. by iApply Hq.
    - pose proof (hyb2_ideal_EQ (G := G HRGS) (SIGS := SIGS HRGS)) as [Hq]. specialize (Hq Bwd).
      rewrite monPred_at_emp eq_lift_at /pick /= in Hq. by iApply Hq.
  Qed.

  (* Alice's, then Bob's signature module, in the hybrid world. *)
  Lemma hyb2_sigA_adv (A : val) :
    advantage A (HYB2 SIG_real SIG_real) (HYB2 SIG_ideal SIG_real) #true <= ε_sig (RED2_A A).
  Proof.
    etrans; first apply (advantage_pure_l_rev _ [] (HYB2_app SIG_real SIG_real) _ _);
      [done|apply HYB2_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [] _ (HYB2_app SIG_ideal SIG_real) _);
      [done|apply HYB2_app_pure|].
    etrans; first apply (advantage_reduction_ctx A [AppLCtx SIG_real; AppRCtx HYB2_app]).
    { done. }
    { intros vs w Hw. simpl. by rewrite Hw. }
    apply Rle_refl.
  Qed.

  Lemma hyb2_sigB_adv (A : val) :
    advantage A (HYB2 SIG_ideal SIG_real) (HYB2 SIG_ideal SIG_ideal) #true <= ε_sig (RED2_B A).
  Proof.
    etrans; first apply (advantage_pure_l_rev _ [] (HYB2_app SIG_ideal SIG_real) _ _);
      [done|apply HYB2_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [] _ (HYB2_app SIG_ideal SIG_ideal) _);
      [done|apply HYB2_app_pure|].
    etrans; first apply (advantage_reduction_ctx A [AppRCtx (HYB2_app SIG_ideal)]).
    { done. }
    { intros vs w Hw. simpl. by rewrite Hw. }
    apply Rle_refl.
  Qed.

  (* Alice's, then Bob's signature module, inside the simulator. *)
  Lemma sim2_sigA_adv (A : val) :
    advantage A (F_AUTH ⊳ S2 SIG_ideal SIG_ideal)%md (F_AUTH ⊳ S2 SIG_real SIG_ideal)%md #true
      <= advantage (DENV2_A A) SIG_ideal SIG_real #true.
  Proof.
    etrans; first apply (advantage_pure_l_rev _ [] (comp_app F_AUTH (S2 SIG_ideal SIG_ideal)) _ _);
      [done|apply comp_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [] _ (comp_app F_AUTH (S2 SIG_real SIG_ideal)) _);
      [done|apply comp_app_pure|].
    etrans; first apply (advantage_pure_l_rev _ [AppRCtx (comp_app F_AUTH)]
                           (S2_app SIG_ideal SIG_ideal) _ _); [done|apply S2_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [AppRCtx (comp_app F_AUTH)] _
                           (S2_app SIG_real SIG_ideal) _); [done|apply S2_app_pure|].
    etrans; first apply (advantage_reduction_ctx A
                           [AppRCtx (comp_app F_AUTH); AppLCtx SIG_ideal; AppRCtx S2_app]).
    { done. }
    { intros vs w Hw. simpl. by rewrite Hw. }
    apply Rle_refl.
  Qed.

  Lemma sim2_sigB_adv (A : val) :
    advantage A (F_AUTH ⊳ S2 SIG_real SIG_ideal)%md (F_AUTH ⊳ S2 SIG_real SIG_real)%md #true
      <= advantage (DENV2_B A) SIG_ideal SIG_real #true.
  Proof.
    etrans; first apply (advantage_pure_l_rev _ [] (comp_app F_AUTH (S2 SIG_real SIG_ideal)) _ _);
      [done|apply comp_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [] _ (comp_app F_AUTH (S2 SIG_real SIG_real)) _);
      [done|apply comp_app_pure|].
    etrans; first apply (advantage_pure_l_rev _ [AppRCtx (comp_app F_AUTH)]
                           (S2_app SIG_real SIG_ideal) _ _); [done|apply S2_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [AppRCtx (comp_app F_AUTH)] _
                           (S2_app SIG_real SIG_real) _); [done|apply S2_app_pure|].
    etrans; first apply (advantage_reduction_ctx A
                           [AppRCtx (comp_app F_AUTH); AppRCtx (S2_app SIG_real)]).
    { done. }
    { intros vs w Hw. simpl. by rewrite Hw. }
    apply Rle_refl.
  Qed.

  Theorem auth2_sig_security : auth2_sig_secure.
  Proof.
    intros A HA. rewrite /REAL_AUTH2 /IDEAL_AUTH2.
    apply (advantage_triangle _ _ (HYB2 SIG_ideal SIG_real) _ _ (ε_sig (RED2_A A))
             (ε_sig (RED2_B A) + ε_sig (DENV2_A A) + ε_sig (DENV2_B A))); [apply hyb2_sigA_adv| |lra].
    apply (advantage_triangle _ _ (HYB2 SIG_ideal SIG_ideal) _ _ (ε_sig (RED2_B A))
             (ε_sig (DENV2_A A) + ε_sig (DENV2_B A))); [apply hyb2_sigB_adv| |lra].
    apply (advantage_triangle _ _ (F_AUTH ⊳ S2 SIG_ideal SIG_ideal)%md _ _ 0
             (ε_sig (DENV2_A A) + ε_sig (DENV2_B A))); [by apply hyb2_ideal_adv| |lra].
    apply (advantage_triangle _ _ (F_AUTH ⊳ S2 SIG_real SIG_ideal)%md _ _
             (ε_sig (DENV2_A A)) (ε_sig (DENV2_B A))); [| |lra].
    - etrans; first apply sim2_sigA_adv. right. unfold ε_sig. apply advantage_sym.
    - etrans; first apply sim2_sigB_adv. right. unfold ε_sig. apply advantage_sym.
  Qed.

  (* Diffie-Hellman key exchange over two signed channels sharing one
     registration service realises the ideal key exchange, with the
     simulator [S_DHKE ⊳ S2 SIG_real SIG_real]. *)
  Theorem dhke_sig2_security (A : val) :
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (Mod AuthNet2 Keys → 𝔹)%T) →
    advantage A (DH_KE ⊳ REAL_AUTH2)%md (F_KE ⊳ (S_DHKE ⊳ S2 SIG_real SIG_real))%md #true
      <= ε_auth2s (λ: "v", A (comp_app DH_KE "v"))%V
         + advantage (RED_DHKE (λ: "v", A (comp_app "v" (S2 SIG_real SIG_real)))%V)
             DH_real DH_rand #true.
  Proof.
    intros HA.
    apply (uc_composition MS REAL_AUTH2 (S2 SIG_real SIG_real) F_AUTH DH_KE S_DHKE F_KE true
             ε_auth2s (λ B, advantage (RED_DHKE B) DH_real DH_rand #true)
             (λ H, AuthNet2) (λ H, Net) (λ H, Ctl) (λ H, Eps) (λ H, Keys));
      [| | | | | | |exact HA].
    - intros HRGS. iApply (S2_real_typed (G := G _) (SIGS := SIGS _)).
    - intros HRGS. iApply (F_AUTH_typed (G := G _)).
    - intros HRGS. iApply (DH_KE_typed (G := G _)).
    - intros HRGS. iApply (S_DHKE_typed (G := G _)).
    - intros HRGS. iApply (F_KE_typed (G := G _)).
    - intros B HB. by apply auth2_sig_security.
    - intros B HB. by apply dhke_security.
  Qed.

End auth2_sig_security.
