(* The library steps of the signed DHKE's proof (sdhke.v, steps 1 and 4):
   two libraries that are equivalent as modules, so that the worlds over
   them are equivalent ([sdhke_proof.v] lifts them through [WORLD]).

     step 1  ⊢ ⟪ Mod VKPub SigLibs ⟫ SIG_LIB_real (SIG_LIB SIGM_real SIGM_real)
     step 4  ⊢ ⟪ Mod NoAdv DHLibs ⟫ DH_LIB_real DH_LIB_tape

   In step 1 the secret keys differ: a raw key on the left, [SIGM_real]'s
   signing closure on the right.  The type of secret keys is abstract
   ([SigLibs = ∃ₜ SK, …]), and its witness depends on the direction: the
   relation "raw key, then its closure" read forwards or backwards
   ([orient]).  [eq_lift_dep] carries such types through products and
   arrows. *)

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
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules sig sigm sdhke sdhke_typing.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".

(* ------------------------------------------------------------------ *)
(* Types that depend on the direction.                                *)
(* ------------------------------------------------------------------ *)

Section dep.
  Context `{!probblazeRGS Σ}.
  #[local] Open Scope bi_scope.

  Lemma eq_lift_dep_const (τ : sem_ty Σ) vl vr : eq_lift_dep (λ _, τ) vl vr ⊣⊢ ⟪ τ ⟫ vl vr.
  Proof. split=> d. by rewrite eq_lift_at. Qed.

  Lemma eq_lift_dep_prod (τ κ : dir → sem_ty Σ) al ar bl br :
    eq_lift_dep τ al ar ∗ eq_lift_dep κ bl br ⊢
    eq_lift_dep (λ d, τ d × κ d)%T (al, bl)%V (ar, br)%V.
  Proof.
    split=> d. rewrite monPred_at_sep /eq_lift_dep /=. iIntros "[H1 H2]".
    destruct d; rewrite /pick /sem_ty_prod /=; iExists _, _, _, _; by iFrame.
  Qed.

  Lemma eq_lift_dep_mbang (τ : dir → sem_ty Σ) vl vr :
    □ eq_lift_dep τ vl vr ⊢ eq_lift_dep (λ d, ![MS] (τ d))%T vl vr.
  Proof. split=> d. by rewrite monPred_at_intuitionistically /eq_lift_dep /sem_ty_mbang /=. Qed.

  Lemma eq_lift_dep_arr (ρ : sem_row Σ) (τ κ : dir → sem_ty Σ) (fl fr : val) :
    (∀ wl wr, eq_lift_dep τ wl wr -∗ EQ fl wl ≈ fr wr <|iLblSig_to_iLblThy ρ|> {{ eq_lift_dep κ }})
    ⊢ eq_lift_dep (λ d, τ d -{ ρ }-∘ κ d)%T fl fr.
  Proof.
    split=> d. rewrite monPred_at_forall /eq_lift_dep /=. iIntros "H" (w1 w2) "Hw".
    iSpecialize ("H" $! (pick d w1 w2)). rewrite monPred_at_forall.
    iSpecialize ("H" $! (pick d w2 w1)). rewrite monPred_at_wand.
    iSpecialize ("H" $! d with "[//] [Hw]"); first by rewrite /= pick_pick_l pick_pick_r.
    rewrite eq_rel_at. destruct d; rewrite /pick /=; iApply (brel_wand with "H");
      iIntros "!> % % H"; done.
  Qed.

  (* The function type, as the logic's [→]. *)
  Lemma eq_lift_dep_fn (τ κ : dir → sem_ty Σ) (fl fr : val) :
    □ (∀ wl wr, eq_lift_dep τ wl wr -∗ EQ fl wl ≈ fr wr <|iLblSig_to_iLblThy ⟨⟩|> {{ eq_lift_dep κ }})
    ⊢ eq_lift_dep (λ d, τ d → κ d)%T fl fr.
  Proof.
    iIntros "#H". iApply eq_lift_dep_mbang. iModIntro. by iApply eq_lift_dep_arr.
  Qed.

  Lemma eq_lift_dep_exists (C : sem_ty Σ → sem_ty Σ) (α : dir → sem_ty Σ) vl vr :
    eq_lift_dep (λ d, C (α d)) vl vr ⊢ ⟪ ∃ₜ β, C β ⟫ vl vr.
  Proof. split=> d. rewrite eq_lift_at /eq_lift_dep /sem_ty_exists /=. iIntros "H". by iExists (α d). Qed.

  (* A relation, read in the direction of the proof. *)
  Definition orient (φ : val → val → Prop) (d : dir) : sem_ty Σ :=
    λ v1 v2, ⌜pick d (φ v1 v2) (φ v2 v1)⌝%I.

  Lemma eq_lift_dep_orient φ vl vr : eq_lift_dep (orient φ) vl vr ⊣⊢ ⌜φ vl vr⌝.
  Proof. split=> d. rewrite monPred_at_pure /eq_lift_dep /orient /=. by destruct d. Qed.
End dep.

(* ------------------------------------------------------------------ *)
(* The library steps.                                                  *)
(* ------------------------------------------------------------------ *)

Section lib_steps.
  Context `{!probblazeRGS Σ} `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.
  Context `{!WIRE_model} {WS : WIRE_spec} {SS : SIGM_spec}.
  #[local] Notation n := (S n'').
  #[local] Open Scope bi_scope.

  (* ---------------------------------------------------------------- *)
  (* Step 1: raw keys and the public algorithms are [SIGM_real].        *)
  (* ---------------------------------------------------------------- *)

  (* A raw key, and [SIGM_real]'s signer for it. *)
  Definition sk_rel (v1 v2 : val) : Prop :=
    (∃ sk, sigm_sk_ok sk ∧ v1 = sk ∧ v2 = (λ: "m", sigm_sign sk "m")%V)%type.

  (* The verification function of [SIGM_real]. *)
  Definition verify_mod : val := (λ: "vk'" "m" "s", sigm_verify "vk'" "m" "s")%V.

  (* open_ with the public algorithm, and with [SIGM_real]'s
     verification: both verify fully applied. *)
  Lemma eq_open_real_mod :
    ⊢@{iPropD Σ} ⟪ Bytes → VKm → Option Bytes ⟫
        (λ: "signed" "pk",
           let:m "sd" := detach "signed" in
           let, ("signature", "data") := "sd" in
           if: sigm_verify "pk" "data" "signature" then SOME "data" else NONE)%V
        (λ: "signed" "pk",
           let:m "sd" := detach "signed" in
           let, ("signature", "data") := "sd" in
           if: verify_mod "pk" "data" "signature" then SOME "data" else NONE)%V.
  Proof.
    iPoseProof (val_typed_eq _ _ sigm_verify_typed) as "#Hvf".
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (bl br) "Hb".
    iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb].
    eq_pures'. iApply eq_value. iModIntro.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (kl kr) "Hk".
    iEval (rewrite (eq_gnd _)) in "Hk". iDestruct "Hk" as %[<- Hk].
    eq_pures'.
    eq_reshape_l (detach _). eq_reshape_r (detach _).
    iApply detach_eq; first done.
    destruct (dec_signed bl) as [[sg d]|] eqn:Hdec; simpl.
    - destruct (dec_signed_ok _ _ _ Hdec) as [Hsg Hd]. rewrite /verify_mod. eq_pures'.
      eq_reshape_l (sigm_verify _). eq_reshape_r (sigm_verify _).
      iApply (eq_call0 VKm (MSGm → SGm → 𝔹)%T emp%I with "Hvf [] [//]"); try (intros; apply _).
      { by iEval (rewrite (eq_gnd _)). }
      iIntros "!>" (f1l f1r) "#Hf1 _". simpl.
      eq_reshape_l (f1l _). eq_reshape_r (f1r _).
      iApply (eq_call0 MSGm (SGm → 𝔹)%T emp%I with "Hf1 [] [//]"); try (intros; apply _).
      { iEval (rewrite (eq_gnd _)). iPureIntro. split; first done. by apply bytes_msg_ok. }
      iIntros "!>" (f2l f2r) "#Hf2 _". simpl.
      eq_reshape_l (f2l _). eq_reshape_r (f2r _).
      iApply (eq_call0 SGm 𝔹 emp%I with "Hf2 [] [//]"); try (intros; apply _).
      { by iEval (rewrite (eq_gnd _)). }
      iIntros "!>" (cl cr) "Hc _". iEval (rewrite eq_lift_bool) in "Hc".
      iDestruct "Hc" as %(c & -> & ->). simpl.
      destruct c; eq_pures'; iApply eq_value; iModIntro; iEval (rewrite eq_lift_option).
      + iRight. iExists _, _. iSplit; first done. by iApply eq_bytes.
      + by iLeft.
    - eq_pures'. iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). by iLeft.
  Qed.

  (* sign, with a raw key and with its closure. *)
  Lemma eq_sign_real_mod :
    ⊢@{iPropD Σ} eq_lift_dep (λ d, Bytes → orient sk_rel d → Bytes)%T
        (λ: "data" "sk", attach (sigm_sign "sk" "data") "data")%V
        (λ: "data" "sk", attach ("sk" "data") "data")%V.
  Proof.
    iPoseProof (val_typed_eq _ _ sigm_sign_typed) as "#Hsg".
    iApply eq_lift_dep_fn. iIntros "!>" (dl dr) "Hd".
    rewrite eq_lift_dep_const. iEval (rewrite (eq_gnd _)) in "Hd". iDestruct "Hd" as %[<- Hd].
    eq_pures'. iApply eq_value. iModIntro.
    iApply eq_lift_dep_fn. iIntros "!>" (skl skr) "Hsk".
    rewrite eq_lift_dep_orient. iDestruct "Hsk" as %(sk & Hsk & -> & ->).
    eq_pures'.
    eq_reshape_l (sigm_sign _). eq_reshape_r (sigm_sign _).
    iApply (eq_call0 SKm (MSGm → SGm)%T emp%I with "Hsg [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (fl fr) "#Hf _". simpl.
    eq_reshape_l (fl _). eq_reshape_r (fr _).
    iApply (eq_call0 MSGm SGm emp%I with "Hf [] [//]"); try (intros; apply _).
    { iEval (rewrite (eq_gnd _)). iPureIntro. split; first done. by apply bytes_msg_ok. }
    iIntros "!>" (sl sr) "Hs _". iEval (rewrite (eq_gnd _)) in "Hs". iDestruct "Hs" as %[<- Hs].
    simpl. iApply (attach_eq sl dl _ [] []); [done|done|].
    iApply eq_value. iModIntro. rewrite eq_lift_dep_const. iApply eq_bytes. by apply enc_signed_ok.
  Qed.

  (* main's setup, with a raw key and with its closure. *)
  Lemma eq_setup_real_mod (sk vk : val) :
    sigm_sk_ok sk → sigm_vk_ok vk →
    ⊢@{iPropD Σ} eq_lift_dep (λ d, 𝟙 → (((ℤ × ℤ) × orient sk_rel d) × VKm))%T
        (λ: <>, (#0, #1, sk, vk))%V (λ: <>, (#0, #1, (λ: "m", sigm_sign sk "m")%V, vk))%V.
  Proof.
    intros Hsk Hvk.
    iApply eq_lift_dep_fn. iIntros "!>" (ul ur) "Hu".
    rewrite eq_lift_dep_const. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    eq_pures'. iApply eq_value. iModIntro.
    iApply eq_lift_dep_prod. iSplitL; last by rewrite eq_lift_dep_const; iEval (rewrite (eq_gnd _)).
    iApply eq_lift_dep_prod. iSplitL; last by rewrite eq_lift_dep_orient; iPureIntro; exists sk.
    rewrite eq_lift_dep_const. iEval (rewrite eq_lift_prod). iExists _, _, _, _.
    do 2 (iSplit; first done). iSplitL; iApply eq_int.
  Qed.

  Lemma SIG_LIB_real_mod_eq :
    ⊢@{iPropD Σ} ⟪ Mod VKPub SigLibs ⟫ SIG_LIB_real (SIG_LIB SIGM_real SIGM_real).
  Proof.
    iPoseProof (val_typed_eq _ _ sigm_keygen_typed) as "#Hkg".
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (pl pr) "#Hp".
    rewrite /SIG_LIB_real /SIG_LIB /SIG_LIB_body /SIGM_real. eq_pures'.
    (* A's keys *)
    eq_reshape_l (sigm_keygen _). eq_reshape_r (sigm_keygen _).
    iApply (eq_call0 𝟙%T (VKm × SKm)%T emp%I with "Hkg [] [//]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (al ar) "Ha _". iEval (rewrite eq_lift_prod) in "Ha".
    iDestruct "Ha" as (?? ??) "(-> & -> & HvkA & HskA)".
    iEval (rewrite (eq_gnd _)) in "HvkA". iDestruct "HvkA" as %[<- HvkA].
    iEval (rewrite (eq_gnd _)) in "HskA". iDestruct "HskA" as %[<- HskA].
    eq_pures'.
    (* B's keys *)
    eq_reshape_l (sigm_keygen _). eq_reshape_r (sigm_keygen _).
    iApply (eq_call0 𝟙%T (VKm × SKm)%T emp%I with "Hkg [] [//]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (kbl kbr) "Hb _". iEval (rewrite eq_lift_prod) in "Hb".
    iDestruct "Hb" as (?? ??) "(-> & -> & HvkB & HskB)".
    iEval (rewrite (eq_gnd _)) in "HvkB". iDestruct "HvkB" as %[<- HvkB].
    iEval (rewrite (eq_gnd _)) in "HskB". iDestruct "HskB" as %[<- HskB].
    eq_pures'.
    (* publishing the keys *)
    eq_reshape_l (pl _). eq_reshape_r (pr _).
    iApply (eq_call0 (VKm × VKm)%T 𝟙%T emp%I with "Hp [] [//]"); try (intros; apply _).
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
      iSplitL; by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    eq_pures'.
    iApply eq_value. iModIntro. rewrite /SigLibs.
    iApply (eq_lift_dep_exists _ (orient sk_rel)). rewrite /SigLib.
    iApply eq_lift_dep_prod. iSplitL;
      (iApply eq_lift_dep_prod; iSplitL;
       [iApply eq_lift_dep_prod; iSplitL; [|iApply eq_sign_real_mod]
       |rewrite eq_lift_dep_const; iApply eq_open_real_mod]).
    - by iApply eq_setup_real_mod.
    - by iApply eq_setup_real_mod.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Step 4: a tape per party.                                         *)
  (* ---------------------------------------------------------------- *)

  Definition NDH : namespace := nroot .@ "dh_tape".

  (* The functions of [DH_LIB_real] and of [DH_LIB_tape] on a tape [α]
     kept empty in an invariant. *)
  Lemma eq_dh_fns_tape (α : loc) N :
    eq_na_inv N (α ↪ᵣN (n; [])) ⊢
    ⟪ DHLib ⟫ (λ: <>, rand #n, λ: "x", g^"x", λ: "x" "h", "h"^"x")%V
              (λ: <>, rand(#lbl:α) #n, λ: "x", g^"x", λ: "x" "h", "h"^"x")%V.
  Proof.
    iIntros "#Hinv". rewrite /DHLib.
    iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplitL.
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplitL.
      - (* create_nonce: the left's sample goes on the tape, the tape is read *)
        iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hw".
        iEval (rewrite eq_lift_unit) in "Hw". iDestruct "Hw" as %[-> ->]. eq_pures'.
        iApply (eq_na_open _ _ N); first done. iFrame "Hinv". iIntros "[>Hα Hclose]".
        eq_reshape_l (rand _)%E.
        iApply (eq_couple_rand_tape _ _ _ α); [done|]. iFrame "Hα".
        iIntros (k Hk) "Hα". simpl.
        eq_reshape_r (rand(_) _)%E.
        iApply eq_rand_r. iFrame "Hα". iIntros "Hα _". simpl.
        iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hα"; first done.
        iApply eq_value. iModIntro. iApply eq_nonce.
      - (* dh_exp *)
        iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hw".
        iEval (rewrite (eq_gnd _)) in "Hw". iDestruct "Hw" as %[<- [k ->]].
        eq_pures'. iApply eq_value. iModIntro. by iApply eq_group_val. }
    (* dh_shared_secret *)
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hw".
    iEval (rewrite (eq_gnd _)) in "Hw". iDestruct "Hw" as %[<- [k ->]].
    eq_pures'. iApply eq_value. iModIntro.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (hl hr) "Hh".
    iEval (rewrite eq_lift_group) in "Hh". iDestruct "Hh" as %(h & -> & ->).
    eq_pures'. iApply eq_value. iModIntro. by iApply eq_group_val.
  Qed.

  Lemma DH_LIB_real_tape_eq : ⊢@{iPropD Σ} ⟪ Mod NoAdv DHLibs ⟫ DH_LIB_real DH_LIB_tape.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /DH_LIB_real /DH_LIB_tape. eq_pures'.
    eq_reshape_r (alloc _)%E. iApply eq_alloctape_r. iIntros (α) "Hα". simpl. eq_pures'.
    eq_reshape_r (alloc _)%E. iApply eq_alloctape_r. iIntros (β) "Hβ". simpl. eq_pures'.
    iApply (eq_na_alloc (α ↪ᵣN (n; [])) (NDH .@ "α")). iSplitL "Hα"; first done. iIntros "#Hα".
    iApply (eq_na_alloc (β ↪ᵣN (n; [])) (NDH .@ "β")). iSplitL "Hβ"; first done. iIntros "#Hβ".
    iApply eq_value. iModIntro. rewrite /DHLibs. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done).
    iSplitL; [iApply (eq_dh_fns_tape with "Hα")|iApply (eq_dh_fns_tape with "Hβ")].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Lifting the library steps to the worlds.                           *)
  (* ---------------------------------------------------------------- *)

  (* An equivalence is a typing in each direction. *)
  Lemma eq_val_typed_both (v v' : val) (τ : sem_ty Σ) :
    (⊢@{iPropD Σ} ⟪ τ ⟫ v v') → (⊢ ⊨ᵥ v ≤ v' : τ) ∧ (⊢ ⊨ᵥ v' ≤ v : τ).
  Proof.
    intros [He]. pose proof (He Fwd) as HF. pose proof (He Bwd) as HB.
    rewrite monPred_at_emp eq_lift_at /pick /= in HF.
    rewrite monPred_at_emp eq_lift_at /pick /= in HB.
    split; rewrite /sem_val_typed /tc_opaque; iModIntro; [by iApply HF|by iApply HB].
  Qed.

  (* The world over related libraries. *)
  Lemma WORLD_typed2 (dh dh' sg sg' : val) :
    (⊢ ⊨ᵥ dh ≤ dh' : Mod NoAdv DHLibs) →
    (⊢ ⊨ᵥ sg ≤ sg' : Mod VKPub SigLibs) →
    ⊢ ⊨ᵥ WORLD dh sg ≤ WORLD dh' sg' : Mod SDHNet KEPorts.
  Proof.
    intros Hdh Hsg. rewrite /WORLD /SDHNet /KEPorts.
    iApply comp_op_typed.
    { iApply tens_op_typed; iApply eq_val_typed; [iApply INITIATOR_eq|iApply RESPONDER_eq]. }
    iApply comp_op_typed; first by iApply eq_val_typed; iApply WIRING_eq.
    iApply tens_op_typed; last iApply id_mod_typed.
    iApply tens_op_typed; first iApply Hdh.
    iApply tens_op_typed; first iApply Hsg.
    iApply eq_val_typed. iApply MSG_LIB_eq.
  Qed.

  (* Step 1 in the world. *)
  Lemma world_step_sig_real :
    (⊢ ⊨ᵥ REAL_SDH ≤ WORLD DH_LIB_real (SIG_LIB SIGM_real SIGM_real) : Mod SDHNet KEPorts) ∧
    (⊢ ⊨ᵥ WORLD DH_LIB_real (SIG_LIB SIGM_real SIGM_real) ≤ REAL_SDH : Mod SDHNet KEPorts).
  Proof.
    destruct (eq_val_typed_both _ _ _ SIG_LIB_real_mod_eq) as [Hs1 Hs2].
    pose proof (eq_val_typed _ _ DH_LIB_real_eq) as Hdh.
    split; by apply WORLD_typed2.
  Qed.

  (* Step 4 in the world, for any typed signature library. *)
  Lemma world_step_dh_tape (sg : val) :
    (⊢@{iPropD Σ} ⟪ Mod VKPub SigLibs ⟫ sg sg) →
    (⊢ ⊨ᵥ WORLD DH_LIB_real sg ≤ WORLD DH_LIB_tape sg : Mod SDHNet KEPorts) ∧
    (⊢ ⊨ᵥ WORLD DH_LIB_tape sg ≤ WORLD DH_LIB_real sg : Mod SDHNet KEPorts).
  Proof.
    intros Hsg. destruct (eq_val_typed_both _ _ _ DH_LIB_real_tape_eq) as [Hd1 Hd2].
    pose proof (eq_val_typed _ _ Hsg) as Hsg'.
    split; by apply WORLD_typed2.
  Qed.

  (* Step 4 as taken: under the ideal signatures. *)
  Lemma world_step_dh_tape_ideal :
    let sg := SIG_LIB SIGM_ideal SIGM_ideal in
    (⊢ ⊨ᵥ WORLD DH_LIB_real sg ≤ WORLD DH_LIB_tape sg : Mod SDHNet KEPorts) ∧
    (⊢ ⊨ᵥ WORLD DH_LIB_tape sg ≤ WORLD DH_LIB_real sg : Mod SDHNet KEPorts).
  Proof. apply world_step_dh_tape, SIG_LIB_eq; apply SIGM_ideal_eq. Qed.

End lib_steps.
