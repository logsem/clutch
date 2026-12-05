(* The typings of the signed DHKE's components (sdhke.v), as
   self-equivalences in the logic of [eq/]: the libraries, the wiring,
   the roles, and the ideal functionality and its simulator.  They lift
   the library steps of the proof to the world, and make the reductions
   environments of the challengers. *)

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
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules sig sigm sdhke.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".

Section sdhke_typing.
  Context `{!probblazeRGS Σ} `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.
  Context `{!WIRE_model} {WS : WIRE_spec} {SS : SIGM_spec}.
  #[local] Notation n := (S n'').
  #[local] Open Scope bi_scope.

  (* ---------------------------------------------------------------- *)
  (* First-order values.                                                *)
  (* ---------------------------------------------------------------- *)

  Lemma eq_gnd φ : eq_ground (Σ := Σ) (sem_ty_gnd φ) φ.
  Proof.
    intros vl vr. split=> d. rewrite monPred_at_pure eq_lift_at.
    destruct d; rewrite /pick /sem_ty_gnd /=; iSplit; iPureIntro; naive_solver.
  Qed.

  Lemma eq_lift_int vl vr :
    eq_lift (Σ := Σ) sem_ty_int vl vr ⊣⊢ ∃ z : Z, ⌜vl = #z ∧ vr = #z⌝.
  Proof.
    split=> d. rewrite monPred_at_exist eq_lift_at. setoid_rewrite monPred_at_pure.
    destruct d; rewrite /pick /sem_ty_int /=; iSplit; iIntros "[%z %Hz]"; iExists z;
      iPureIntro; naive_solver.
  Qed.

  Lemma eq_int (z : Z) : ⊢@{iPropD Σ} ⟪ (ℤ : sem_ty Σ) ⟫ #z #z.
  Proof. iEval (rewrite eq_lift_int). by iExists z. Qed.

  Lemma eq_bytes b : bytes_ok b → ⊢@{iPropD Σ} ⟪ Bytes ⟫ b b.
  Proof. intros Hb. by iEval (rewrite (eq_gnd bytes_ok)). Qed.

  Lemma eq_msg (m : Msg) : ⊢@{iPropD Σ} ⟪ MsgT ⟫ (msg_val m) (msg_val m).
  Proof.
    destruct m as [[[a b] x] y]. rewrite /MsgT /=.
    iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
    iSplitL; last by iApply eq_group_val.
    iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
    iSplitL; last by iApply eq_group_val.
    iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
    iSplitL; iApply eq_int.
  Qed.

  Lemma eq_lift_msg vl vr : ⟪ MsgT (Σ:=Σ) ⟫ vl vr ⊢ ∃ m : Msg, ⌜vl = msg_val m ∧ vr = msg_val m⌝.
  Proof.
    rewrite /MsgT. iIntros "H".
    iEval (rewrite eq_lift_prod) in "H". iDestruct "H" as (?? yl yr) "(-> & -> & H & Hy)".
    iEval (rewrite eq_lift_prod) in "H". iDestruct "H" as (?? xl xr) "(-> & -> & H & Hx)".
    iEval (rewrite eq_lift_prod) in "H". iDestruct "H" as (?? ?? ) "(-> & -> & Ha & Hb)".
    iEval (rewrite eq_lift_int) in "Ha". iDestruct "Ha" as %(a & -> & ->).
    iEval (rewrite eq_lift_int) in "Hb". iDestruct "Hb" as %(b & -> & ->).
    iEval (rewrite eq_lift_group) in "Hx". iDestruct "Hx" as %(x & -> & ->).
    iEval (rewrite eq_lift_group) in "Hy". iDestruct "Hy" as %(y & -> & ->).
    by iExists (a, b, x, y).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The marshalling library.                                           *)
  (* ---------------------------------------------------------------- *)

  Lemma eq_opt_val {A} (f : A → val) (τ : sem_ty Σ) (o : option A) :
    (∀ a, ⊢@{iPropD Σ} ⟪ τ ⟫ (f a) (f a)) → ⊢@{iPropD Σ} ⟪ Option τ ⟫ (opt_val f o) (opt_val f o).
  Proof.
    intros Hf. iEval (rewrite eq_lift_option). destruct o as [a|]; simpl.
    - iRight. iExists _, _. iSplit; first done. iApply Hf.
    - by iLeft.
  Qed.

  Lemma marshal_msg1_typed : ⊢@{iPropD Σ} ⟪ 𝔾 → Bytes ⟫ marshal_msg1 marshal_msg1.
  Proof.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hw".
    iEval (rewrite eq_lift_group) in "Hw". iDestruct "Hw" as %(x & -> & ->).
    iApply (marshal_msg1_eq x _ [] []). iApply eq_value. iModIntro.
    by iApply eq_bytes; apply enc_msg1_ok.
  Qed.

  Lemma unmarshal_msg1_typed : ⊢@{iPropD Σ} ⟪ Bytes → Option 𝔾 ⟫ unmarshal_msg1 unmarshal_msg1.
  Proof.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hw".
    iEval (rewrite (eq_gnd bytes_ok)) in "Hw". iDestruct "Hw" as %[<- Hb].
    iApply (unmarshal_msg1_eq wl _ [] []); first done. iApply eq_value. iModIntro.
    iApply eq_opt_val. intros x. by iApply eq_group_val.
  Qed.

  Lemma marshal_msg2_typed : ⊢@{iPropD Σ} ⟪ MsgT → Bytes ⟫ marshal_msg2 marshal_msg2.
  Proof.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hw".
    iDestruct (eq_lift_msg with "Hw") as %(m & -> & ->).
    iApply (marshal_msg2_eq m _ [] []). iApply eq_value. iModIntro.
    by iApply eq_bytes; apply enc_msg2_ok.
  Qed.

  Lemma unmarshal_msg2_typed : ⊢@{iPropD Σ} ⟪ Bytes → Option MsgT ⟫ unmarshal_msg2 unmarshal_msg2.
  Proof.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hw".
    iEval (rewrite (eq_gnd bytes_ok)) in "Hw". iDestruct "Hw" as %[<- Hb].
    iApply (unmarshal_msg2_eq wl _ [] []); first done. iApply eq_value. iModIntro.
    iApply eq_opt_val. apply eq_msg.
  Qed.

  Lemma marshal_msg3_typed : ⊢@{iPropD Σ} ⟪ MsgT → Bytes ⟫ marshal_msg3 marshal_msg3.
  Proof.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hw".
    iDestruct (eq_lift_msg with "Hw") as %(m & -> & ->).
    iApply (marshal_msg3_eq m _ [] []). iApply eq_value. iModIntro.
    by iApply eq_bytes; apply enc_msg3_ok.
  Qed.

  Lemma unmarshal_msg3_typed : ⊢@{iPropD Σ} ⟪ Bytes → Option MsgT ⟫ unmarshal_msg3 unmarshal_msg3.
  Proof.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hw".
    iEval (rewrite (eq_gnd bytes_ok)) in "Hw". iDestruct "Hw" as %[<- Hb].
    iApply (unmarshal_msg3_eq wl _ [] []); first done. iApply eq_value. iModIntro.
    iApply eq_opt_val. apply eq_msg.
  Qed.

  Lemma eq_msg_lib :
    ⊢@{iPropD Σ} ⟪ MsgLib ⟫
        (marshal_msg1, unmarshal_msg1, marshal_msg2, unmarshal_msg2, marshal_msg3, unmarshal_msg3)%V
        (marshal_msg1, unmarshal_msg1, marshal_msg2, unmarshal_msg2, marshal_msg3, unmarshal_msg3)%V.
  Proof.
    rewrite /MsgLib.
    let fld := first [ iApply marshal_msg1_typed | iApply unmarshal_msg1_typed
                     | iApply marshal_msg2_typed | iApply unmarshal_msg2_typed
                     | iApply marshal_msg3_typed | iApply unmarshal_msg3_typed ] in
    do 5 (iEval (rewrite eq_lift_prod); iExists _, _, _, _; do 2 (iSplit; first done);
          iSplitL; [|fld]);
    fld.
  Qed.

  Lemma MSG_LIB_eq : ⊢@{iPropD Σ} ⟪ Mod NoAdv MsgLibs ⟫ MSG_LIB MSG_LIB.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /MSG_LIB. eq_pures'.
    iApply eq_value. iModIntro. rewrite /MsgLibs. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitL; iApply eq_msg_lib.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The DH library.                                                    *)
  (* ---------------------------------------------------------------- *)

  Lemma eq_nonce (k : nat) : ⊢@{iPropD Σ} ⟪ Nonce ⟫ #k #k.
  Proof. iEval (rewrite (eq_gnd _)). iPureIntro. eauto. Qed.

  (* crypto.ml's functions. *)
  Lemma eq_dh_fns :
    ⊢@{iPropD Σ} ⟪ DHLib ⟫ (λ: <>, rand #n, λ: "x", g^"x", λ: "x" "h", "h"^"x")%V
                           (λ: <>, rand #n, λ: "x", g^"x", λ: "x" "h", "h"^"x")%V.
  Proof.
    rewrite /DHLib.
    iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplitL.
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplitL.
      - (* create_nonce *)
        iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hw".
        iEval (rewrite eq_lift_unit) in "Hw". iDestruct "Hw" as %[-> ->]. eq_pures'.
        eq_couple_rand_rand. iIntros (k Hk). iApply eq_value. iModIntro. iApply eq_nonce.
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

  Lemma DH_LIB_real_eq : ⊢@{iPropD Σ} ⟪ Mod NoAdv DHLibs ⟫ DH_LIB_real DH_LIB_real.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /DH_LIB_real. eq_pures'.
    iApply eq_value. iModIntro. rewrite /DHLibs. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitL; iApply eq_dh_fns.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The ideal functionality and the simulator's dummy parties.         *)
  (* ---------------------------------------------------------------- *)

  Definition NKE : namespace := nroot .@ "ke_opt".
  Definition gelt (v : val) : Prop := ∃ x : vgG, v = vgval x.

  Lemma F_KE_OPT_eq : ⊢@{iPropD Σ} ⟪ Mod KEAdv KEPorts ⟫ F_KE_OPT F_KE_OPT.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /KEAdv. iEval (rewrite eq_lift_prod) in "Hadv".
    iDestruct "Hadv" as (ral rar rbl rbr) "(-> & -> & Hra & Hrb)".
    rewrite /F_KE_OPT. eq_pures_l. eq_alloc_l kr as "Hkr". eq_pures_l.
    eq_pures_r. eq_alloc_r kr' as "Hkr'". eq_pures_r.
    iApply (eq_na_alloc (box_rel_gen gelt kr kr') NKE).
    iSplitL "Hkr Hkr'"; first (iNext; iLeft; iFrame). iIntros "#Hinv".
    iAssert (⎡(¡ θ)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hρ"; first by iApply row_le_refl.
    iApply eq_value. iModIntro. rewrite /KEPorts /IProd. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitL "Hra".
    - (* the initiator: samples and stores the key, then runs [run_a] *)
      rewrite /KEPort. iApply eq_lift_arr. iIntros (ul ur) "Hu".
      iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->]. eq_pures'.
      eq_couple_rand_rand. iIntros (k Hk). eq_pures'.
      eq_reshape_l (Store _ _). eq_reshape_r (Store _ _).
      iApply (eq_na_store_box with "Hinv"); first by eexists. eq_pures'.
      eq_reshape_l (ral _). eq_reshape_r (rar _).
      iApply (eq_call_frame_aff θ (¡ θ)%R 𝟙%T 𝔹%T emp%I with "Hρ Hra [] []");
        try (intros; apply _); [by iEval (rewrite eq_lift_unit)|done|].
      iIntros "!>" (bl br) "Hb _". iEval (rewrite eq_lift_bool) in "Hb".
      iDestruct "Hb" as %(b & -> & ->).
      destruct b; eq_pures'; iApply eq_value; iModIntro; iEval (rewrite eq_lift_option).
      + iRight. iExists _, _. iSplit; first done. by iApply eq_group_val.
      + by iLeft.
    - (* the responder: runs [run_b], then reads the key *)
      rewrite /KEPort. iApply eq_lift_arr. iIntros (ul ur) "Hu".
      iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->]. eq_pures'.
      eq_reshape_l (rbl _). eq_reshape_r (rbr _).
      iApply (eq_call_frame_aff θ (¡ θ)%R 𝟙%T 𝔹%T emp%I with "Hρ Hrb [] []");
        try (intros; apply _); [by iEval (rewrite eq_lift_unit)|done|].
      iIntros "!>" (bl br) "Hb _". iEval (rewrite eq_lift_bool) in "Hb".
      iDestruct "Hb" as %(b & -> & ->).
      destruct b; eq_pures'.
      + eq_reshape_l (Load _). eq_reshape_r (Load _).
        iApply (eq_na_load_box with "Hinv"). iIntros (w) "%Hw".
        iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
        destruct Hw as [->|(x & (y & ->) & ->)].
        * by iLeft.
        * iRight. iExists _, _. iSplit; first done. by iApply eq_group_val.
      + iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). by iLeft.
  Qed.

  Lemma DUMMY_KE_eq : ⊢@{iPropD Σ} ⟪ Mod KEPorts KEAdv ⟫ DUMMY_KE DUMMY_KE.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (pl pr) "Hp".
    rewrite /KEPorts /IProd. iEval (rewrite eq_lift_prod) in "Hp".
    iDestruct "Hp" as (al ar bl br) "(-> & -> & Ha & Hb)".
    rewrite /DUMMY_KE. eq_pures'.
    iAssert (⎡(¡ θ)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hρ"; first by iApply row_le_refl.
    iApply eq_value. iModIntro. rewrite /KEAdv. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done).
    iSplitL "Ha"; [iRename "Ha" into "Hp"|iRename "Hb" into "Hp"];
      iApply eq_lift_arr; iIntros (ul ur) "Hu";
      iEval (rewrite eq_lift_unit) in "Hu"; iDestruct "Hu" as %[-> ->]; eq_pures';
      rewrite /KEPort.
    - eq_reshape_l (al _). eq_reshape_r (ar _).
      iApply (eq_call_frame_aff θ (¡ θ)%R 𝟙%T (Option 𝔾)%T emp%I with "Hρ Hp [] []");
        try (intros; apply _); [by iEval (rewrite eq_lift_unit)|done|].
      iIntros "!>" (ol or) "Ho _". iEval (rewrite eq_lift_option) in "Ho".
      iDestruct "Ho" as "[[-> ->]|(% & % & [-> ->] & _)]"; eq_pures';
        iApply eq_value; iModIntro; iApply eq_bool.
    - eq_reshape_l (bl _). eq_reshape_r (br _).
      iApply (eq_call_frame_aff θ (¡ θ)%R 𝟙%T (Option 𝔾)%T emp%I with "Hρ Hp [] []");
        try (intros; apply _); [by iEval (rewrite eq_lift_unit)|done|].
      iIntros "!>" (ol or) "Ho _". iEval (rewrite eq_lift_option) in "Ho".
      iDestruct "Ho" as "[[-> ->]|(% & % & [-> ->] & _)]"; eq_pures';
        iApply eq_value; iModIntro; iApply eq_bool.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Calls and existentials.                                            *)
  (* ---------------------------------------------------------------- *)

  (* Calling a function of the empty row, from the empty row. *)
  Lemma eq_call0 (A B : sem_ty Σ) (P : iPropD Σ) (fl fr wl wr : val) Kl Kr R :
    (∀ l1s, NeutralEctx l1s Kl) → (∀ l2s, NeutralEctx l2s Kr) →
    ⊢ ⟪ A → B ⟫ fl fr -∗ ⟪ A ⟫ wl wr -∗ P -∗
      □ (∀ vl vr, ⟪ B ⟫ vl vr -∗ P -∗
           EQ fill Kl (Val vl) ≈ fill Kr (Val vr) <|iLblSig_to_iLblThy ⟨⟩|> {{ R }}) -∗
      EQ fill Kl (fl wl) ≈ fill Kr (fr wr) <|iLblSig_to_iLblThy ⟨⟩|> {{ R }}.
  Proof.
    intros ??. iIntros "Hf Hw HP Hc".
    iApply (eq_call_frame ⟨⟩%R ⟨⟩%R with "[] Hf Hw HP Hc"); try done.
    iApply row_le_mfbang_elim_nil.
  Qed.

  Lemma eq_lift_exists (C : sem_ty Σ → sem_ty Σ) vl vr :
    ⟪ ∃ₜ α, C α ⟫ vl vr ⊣⊢ ∃ α, ⟪ C α ⟫ vl vr.
  Proof.
    split=> d. rewrite monPred_at_exist eq_lift_at /sem_ty_exists /=.
    iSplit; iIntros "[%α H]"; iExists α; by rewrite eq_lift_at.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The wiring.                                                        *)
  (* ---------------------------------------------------------------- *)

  Lemma WIRING_eq :
    ⊢@{iPropD Σ} ⟪ Mod (IProd (IProd DHLibs (IProd SigLibs MsgLibs)) (IProd NetP NetP))
                       (IProd PLibE PLibE) ⟫ WIRING WIRING.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (xl xr) "Hx".
    rewrite /IProd /DHLibs /SigLibs /MsgLibs /NetP.
    iEval (rewrite eq_lift_prod) in "Hx". iDestruct "Hx" as (?? ??) "(-> & -> & Hl & Hn)".
    iEval (rewrite eq_lift_prod) in "Hl". iDestruct "Hl" as (?? ??) "(-> & -> & Hd & Hr)".
    iEval (rewrite eq_lift_prod) in "Hr". iDestruct "Hr" as (?? ??) "(-> & -> & Hs & Hm)".
    iEval (rewrite eq_lift_prod) in "Hd". iDestruct "Hd" as (?? ??) "(-> & -> & HdA & HdB)".
    iEval (rewrite eq_lift_exists) in "Hs". iDestruct "Hs" as (SK) "Hs".
    iEval (rewrite eq_lift_prod) in "Hs". iDestruct "Hs" as (?? ??) "(-> & -> & HsA & HsB)".
    iEval (rewrite eq_lift_prod) in "Hm". iDestruct "Hm" as (?? ??) "(-> & -> & HmA & HmB)".
    iEval (rewrite eq_lift_prod) in "Hn". iDestruct "Hn" as (?? ??) "(-> & -> & HnA & HnB)".
    iEval (rewrite eq_lift_prod) in "HnA". iDestruct "HnA" as (?? ??) "(-> & -> & HsdA & HrcA)".
    iEval (rewrite eq_lift_prod) in "HnB". iDestruct "HnB" as (?? ??) "(-> & -> & HsdB & HrcB)".
    rewrite /WIRING. eq_pures'.
    iApply eq_value. iModIntro. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done).
    let party d s m sd rc :=
      rewrite /PLibE /PLib; iEval (rewrite eq_lift_exists); iExists SK;
      iEval (rewrite eq_lift_prod); iExists _, _, _, _; do 2 (iSplit; first done);
      iSplitR rc; last iFrame rc;
      iEval (rewrite eq_lift_prod); iExists _, _, _, _; do 2 (iSplit; first done);
      iSplitR sd; last iFrame sd;
      iEval (rewrite eq_lift_prod); iExists _, _, _, _; do 2 (iSplit; first done);
      iSplitR m; last iFrame m;
      iEval (rewrite eq_lift_prod); iExists _, _, _, _; do 2 (iSplit; first done);
      iSplitL d; [iFrame d|iFrame s] in
    iSplitL "HdA HsA HmA HsdA HrcA";
      [party "HdA" "HsA" "HmA" "HsdA" "HrcA"|party "HdB" "HsB" "HmB" "HsdB" "HrcB"].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The signature modules.                                             *)
  (* ---------------------------------------------------------------- *)

  (* Verification: the public algorithm. *)
  Lemma eq_verify_fn :
    ⊢@{iPropD Σ} ⟪ VKm → MSGm → SGm → 𝔹 ⟫ (λ: "vk'" "m" "s", sigm_verify "vk'" "m" "s")%V
                                          (λ: "vk'" "m" "s", sigm_verify "vk'" "m" "s")%V.
  Proof.
    iPoseProof (val_typed_eq _ _ sigm_verify_typed) as "#Hvf".
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (kl kr) "Hk". iEval (rewrite (eq_gnd _)) in "Hk". iDestruct "Hk" as %[<- Hk].
    eq_pures'. iApply eq_value. iModIntro.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (ml mr) "Hm". iEval (rewrite (eq_gnd _)) in "Hm". iDestruct "Hm" as %[<- Hm].
    eq_pures'. iApply eq_value. iModIntro.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (sl sr) "Hs". iEval (rewrite (eq_gnd _)) in "Hs". iDestruct "Hs" as %[<- Hs].
    eq_pures'.
    eq_reshape_l (sigm_verify _). eq_reshape_r (sigm_verify _).
    iApply (eq_call0 VKm (MSGm → SGm → 𝔹)%T emp%I with "Hvf [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (f1l f1r) "#Hf1 _". simpl.
    eq_reshape_l (f1l _). eq_reshape_r (f1r _).
    iApply (eq_call0 MSGm (SGm → 𝔹)%T emp%I with "Hf1 [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (f2l f2r) "#Hf2 _". simpl.
    iApply (eq_call0 SGm 𝔹 emp%I _ _ _ _ [] [] with "Hf2 [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (bl br) "Hb _". by iApply eq_value.
  Qed.

  Lemma SIGM_real_eq : ⊢@{iPropD Σ} ⟪ Mod NoAdv SigMPorts ⟫ SIGM_real SIGM_real.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    iPoseProof (val_typed_eq _ _ sigm_keygen_typed) as "#Hkg".
    iPoseProof (val_typed_eq _ _ sigm_sign_typed) as "#Hsg".
    rewrite /SIGM_real. eq_pures'.
    eq_reshape_l (sigm_keygen _). eq_reshape_r (sigm_keygen _).
    iApply (eq_call0 𝟙%T (VKm × SKm)%T emp%I with "Hkg [] [//]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (pl pr) "Hp _". iEval (rewrite eq_lift_prod) in "Hp".
    iDestruct "Hp" as (vkl vkr skl skr) "(-> & -> & Hvk & Hsk)".
    iEval (rewrite (eq_gnd _)) in "Hvk". iDestruct "Hvk" as %[<- Hvk].
    iEval (rewrite (eq_gnd _)) in "Hsk". iDestruct "Hsk" as %[<- Hsk].
    simpl. eq_pures'.
    iApply eq_value. iModIntro. rewrite /SigMPorts. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitR; last iApply eq_verify_fn.
    iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
    { by iEval (rewrite (eq_gnd _)). }
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (ml mr) "Hm". iEval (rewrite (eq_gnd _)) in "Hm". iDestruct "Hm" as %[<- Hm].
    eq_pures'.
    eq_reshape_l (sigm_sign _). eq_reshape_r (sigm_sign _).
    iApply (eq_call0 SKm (MSGm → SGm)%T emp%I with "Hsg [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (fl fr) "#Hf _". simpl.
    iApply (eq_call0 MSGm SGm emp%I _ _ _ _ [] [] with "Hf [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (sl sr) "Hs _". by iApply eq_value.
  Qed.

  (* The ideal module's set of signed messages, as the membership test it
     builds. *)
  Fixpoint memfn (ms : list val) : val :=
    match ms with
    | [] => (λ: <>, #false)%V
    | m :: ms => (λ: "m'", (sigm_msg_eq "m'" m) || (memfn ms "m'"))%V
    end.

  Lemma eq_memfn ms m E X R :
    sigm_msg_ok m → Forall sigm_msg_ok ms →
    EQ #(bool_decide (m ∈ ms)) ≈ #(bool_decide (m ∈ ms)) @ E <|X|> {{ R }} ⊢
    EQ memfn ms m ≈ memfn ms m @ E <|X|> {{ R }}.
  Proof.
    intros Hm. induction ms as [|a ms IH]; intros Hms.
    - rewrite bool_decide_eq_false_2; last by apply not_elem_of_nil.
      iIntros "H". simpl. eq_pures'. done.
    - apply Forall_cons in Hms as [Ha Hms].
      destruct (decide (m = a)) as [->|Hne].
      + rewrite (bool_decide_eq_true_2 (a ∈ a :: ms)); last by left.
        iIntros "H". cbn [memfn]. eq_pures'.
        eq_reshape_l (sigm_msg_eq _ _). eq_reshape_r (sigm_msg_eq _ _).
        iApply sigm_msg_eq_dec; [done|done|].
        rewrite (bool_decide_eq_true_2 (a = a)) //. simpl. eq_pures'. done.
      + rewrite (bool_decide_ext (m ∈ a :: ms) (m ∈ ms)); last (rewrite elem_of_cons; naive_solver).
        iIntros "H". cbn [memfn]. eq_pures'.
        eq_reshape_l (sigm_msg_eq _ _). eq_reshape_r (sigm_msg_eq _ _).
        iApply sigm_msg_eq_dec; [done|done|].
        rewrite (bool_decide_eq_false_2 (m = a)); [|done]. simpl. eq_pures'. by iApply IH.
  Qed.

  Definition NSM : namespace := nroot .@ "sigm_ideal".

  Definition signed_inv (l l' : loc) : iPropD Σ :=
    ∃ ms, ⌜Forall sigm_msg_ok ms⌝ ∗ l ↦ₗ memfn ms ∗ l' ↦ᵣ memfn ms.

  Lemma SIGM_ideal_eq : ⊢@{iPropD Σ} ⟪ Mod NoAdv SigMPorts ⟫ SIGM_ideal SIGM_ideal.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    iPoseProof (val_typed_eq _ _ sigm_keygen_typed) as "#Hkg".
    iPoseProof (val_typed_eq _ _ sigm_sign_typed) as "#Hsg".
    iPoseProof (val_typed_eq _ _ sigm_verify_typed) as "#Hvf".
    iPoseProof (val_typed_eq _ _ sigm_vk_eq_typed) as "#Hveq".
    rewrite /SIGM_ideal. eq_pures'.
    eq_reshape_l (sigm_keygen _). eq_reshape_r (sigm_keygen _).
    iApply (eq_call0 𝟙%T (VKm × SKm)%T emp%I with "Hkg [] [//]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (pl pr) "Hp _". iEval (rewrite eq_lift_prod) in "Hp".
    iDestruct "Hp" as (vkl vkr skl skr) "(-> & -> & Hvk & Hsk)".
    iEval (rewrite (eq_gnd _)) in "Hvk". iDestruct "Hvk" as %[<- Hvk].
    iEval (rewrite (eq_gnd _)) in "Hsk". iDestruct "Hsk" as %[<- Hsk].
    simpl. eq_pures'.
    eq_alloc_l sl as "Hsl". eq_alloc_r sr as "Hsr". eq_pures'.
    iApply (eq_na_alloc (signed_inv sl sr) NSM).
    iSplitL "Hsl Hsr"; first (iNext; iExists []; by iFrame). iIntros "#Hinv".
    iApply eq_value. iModIntro. rewrite /SigMPorts. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
    - iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
      { by iEval (rewrite (eq_gnd _)). }
      (* the signer: adds the message to the set, then signs *)
      iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (ml mr) "Hm".
      iEval (rewrite (eq_gnd _)) in "Hm". iDestruct "Hm" as %[<- Hm].
      eq_pures'.
      iApply (eq_na_open _ _ NSM); first done. iFrame "Hinv". iIntros "[>H Hclose]".
      iDestruct "H" as (ms Hms) "[Hl Hl']".
      eq_load_l. eq_load_r. eq_pures'. eq_store_l. eq_store_r.
      iApply eq_na_close_rule. iFrame "Hclose".
      iSplitL "Hl Hl'".
      { iNext. iExists (ml :: ms). iFrame. iPureIntro. by constructor. }
      eq_pures'.
      eq_reshape_l (sigm_sign _). eq_reshape_r (sigm_sign _).
      iApply (eq_call0 SKm (MSGm → SGm)%T emp%I with "Hsg [] [//]"); try (intros; apply _).
      { by iEval (rewrite (eq_gnd _)). }
      iIntros "!>" (fl fr) "#Hf _". simpl.
      iApply (eq_call0 MSGm SGm emp%I _ _ _ _ [] [] with "Hf [] [//]"); try (intros; apply _).
      { by iEval (rewrite (eq_gnd _)). }
      iIntros "!>" (wl wr) "Hs _". by iApply eq_value.
    - (* verification: under its own key, only signed messages *)
      iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (kl kr) "Hk". iEval (rewrite (eq_gnd _)) in "Hk". iDestruct "Hk" as %[<- Hk].
      eq_pures'. iApply eq_value. iModIntro.
      iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (ml mr) "Hm". iEval (rewrite (eq_gnd _)) in "Hm". iDestruct "Hm" as %[<- Hm].
      eq_pures'. iApply eq_value. iModIntro.
      iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hs". iEval (rewrite (eq_gnd _)) in "Hs". iDestruct "Hs" as %[<- Hs].
      eq_pures'.
      eq_reshape_l (sigm_verify _). eq_reshape_r (sigm_verify _).
      iApply (eq_call0 VKm (MSGm → SGm → 𝔹)%T emp%I with "Hvf [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
      iIntros "!>" (f1l f1r) "#Hf1 _". simpl.
      eq_reshape_l (f1l _). eq_reshape_r (f1r _).
      iApply (eq_call0 MSGm (SGm → 𝔹)%T emp%I with "Hf1 [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
      iIntros "!>" (f2l f2r) "#Hf2 _". simpl.
      eq_reshape_l (f2l _). eq_reshape_r (f2r _).
      iApply (eq_call0 SGm 𝔹 emp%I with "Hf2 [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
      iIntros "!>" (bl br) "Hb _". iEval (rewrite eq_lift_bool) in "Hb".
      iDestruct "Hb" as %(b & -> & ->). simpl.
      destruct b; eq_pures'; last (iApply eq_value; iModIntro; iApply eq_bool).
      eq_reshape_l (sigm_vk_eq _). eq_reshape_r (sigm_vk_eq _).
      iApply (eq_call0 VKm (VKm → 𝔹)%T emp%I with "Hveq [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
      iIntros "!>" (e1l e1r) "#He1 _". simpl.
      eq_reshape_l (e1l _). eq_reshape_r (e1r _).
      iApply (eq_call0 VKm 𝔹 emp%I with "He1 [] [//]"); try (intros; apply _).
      { by iEval (rewrite (eq_gnd _)). }
      iIntros "!>" (bl br) "Hb _". iEval (rewrite eq_lift_bool) in "Hb".
      iDestruct "Hb" as %(b & -> & ->). simpl.
      destruct b; eq_pures'; last (iApply eq_value; iModIntro; iApply eq_bool).
      iApply (eq_na_open _ _ NSM); first done. iFrame "Hinv". iIntros "[>H Hclose]".
      iDestruct "H" as (ms Hms) "[Hl Hl']".
      eq_load_l. eq_load_r.
      iApply eq_na_close_rule. iFrame "Hclose".
      iSplitL "Hl Hl'"; first (iNext; iExists ms; by iFrame).
      iApply eq_memfn; [done|done|].
      iApply eq_value. iModIntro. iApply eq_bool.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The signature libraries.                                           *)
  (* ---------------------------------------------------------------- *)

  (* main's setup: the ids, the own secret key, the peer's verification
     key. *)
  Lemma eq_setup_fn (SK : sem_ty Σ) (skl skr vk : val) :
    sigm_vk_ok vk →
    ⊢ □ ⟪ SK ⟫ skl skr -∗
      ⟪ 𝟙 → (((ℤ × ℤ) × SK) × VKm) ⟫ (λ: <>, (#0, #1, skl, vk))%V (λ: <>, (#0, #1, skr, vk))%V.
  Proof.
    iIntros (Hvk) "#Hsk".
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->]. eq_pures'.
    iApply eq_value. iModIntro.
    iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
    iSplitL; last by iEval (rewrite (eq_gnd _)).
    iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
    iSplitL; last done.
    iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
    iSplitL; iApply eq_int.
  Qed.

  (* signature.ml's open_, verifying with [vf]. *)
  Lemma eq_open_fn (vfl vfr : val) :
    ⊢ ⟪ VKm → MSGm → SGm → 𝔹 ⟫ vfl vfr -∗
      ⟪ Bytes → VKm → Option Bytes ⟫
        (λ: "signed" "pk",
           let:m "sd" := detach "signed" in
           let, ("signature", "data") := "sd" in
           if: vfl "pk" "data" "signature" then SOME "data" else NONE)%V
        (λ: "signed" "pk",
           let:m "sd" := detach "signed" in
           let, ("signature", "data") := "sd" in
           if: vfr "pk" "data" "signature" then SOME "data" else NONE)%V.
  Proof.
    iIntros "#Hv".
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (bl br) "Hb".
    iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb].
    eq_pures'. iApply eq_value. iModIntro.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (kl kr) "Hk".
    iEval (rewrite (eq_gnd _)) in "Hk". iDestruct "Hk" as %[<- Hk].
    eq_pures'.
    eq_reshape_l (detach _). eq_reshape_r (detach _).
    iApply detach_eq; first done.
    destruct (dec_signed bl) as [[sg d]|] eqn:Hdec; simpl.
    - destruct (dec_signed_ok _ _ _ Hdec) as [Hsg Hd]. eq_pures'.
      eq_reshape_l (vfl _). eq_reshape_r (vfr _).
      iApply (eq_call0 VKm (MSGm → SGm → 𝔹)%T emp%I with "Hv [] [//]"); try (intros; apply _).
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

  (* signature.ml's sign, with the module's signer as the secret key. *)
  Lemma eq_sign_mod_fn :
    ⊢@{iPropD Σ} ⟪ Bytes → (MSGm → SGm) → Bytes ⟫
        (λ: "data" "sk", attach ("sk" "data") "data")%V
        (λ: "data" "sk", attach ("sk" "data") "data")%V.
  Proof.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (dl dr) "Hd".
    iEval (rewrite (eq_gnd _)) in "Hd". iDestruct "Hd" as %[<- Hd].
    eq_pures'. iApply eq_value. iModIntro.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (skl skr) "#Hsk".
    eq_pures'.
    eq_reshape_l (skl _). eq_reshape_r (skr _).
    iApply (eq_call0 MSGm SGm emp%I with "Hsk [] [//]"); try (intros; apply _).
    { iEval (rewrite (eq_gnd _)). iPureIntro. split; first done. by apply bytes_msg_ok. }
    iIntros "!>" (sl sr) "Hs _". iEval (rewrite (eq_gnd _)) in "Hs". iDestruct "Hs" as %[<- Hs].
    simpl. iApply (attach_eq sl dl _ [] []); [done|done|].
    iApply eq_value. iModIntro. iApply eq_bytes. by apply enc_signed_ok.
  Qed.

  (* signature.ml's sign, with a raw secret key. *)
  Lemma eq_sign_real_fn :
    ⊢@{iPropD Σ} ⟪ Bytes → SKm → Bytes ⟫
        (λ: "data" "sk", attach (sigm_sign "sk" "data") "data")%V
        (λ: "data" "sk", attach (sigm_sign "sk" "data") "data")%V.
  Proof.
    iPoseProof (val_typed_eq _ _ sigm_sign_typed) as "#Hsg".
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (dl dr) "Hd".
    iEval (rewrite (eq_gnd _)) in "Hd". iDestruct "Hd" as %[<- Hd].
    eq_pures'. iApply eq_value. iModIntro.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (skl skr) "Hsk".
    iEval (rewrite (eq_gnd _)) in "Hsk". iDestruct "Hsk" as %[<- Hsk].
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
    iApply eq_value. iModIntro. iApply eq_bytes. by apply enc_signed_ok.
  Qed.

  (* The library over two signature modules, for any modules at the
     ports of [SIGM_real] and [SIGM_ideal]. *)
  Lemma SIG_LIB_eq (sA sB : val) :
    (⊢@{iPropD Σ} ⟪ Mod NoAdv SigMPorts ⟫ sA sA) →
    (⊢@{iPropD Σ} ⟪ Mod NoAdv SigMPorts ⟫ sB sB) →
    ⊢@{iPropD Σ} ⟪ Mod VKPub SigLibs ⟫ (SIG_LIB sA sB) (SIG_LIB sA sB).
  Proof.
    intros HA HB. iPoseProof HA as "HA". iPoseProof HB as "HB".
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall) in "HA". iEval (rewrite eq_lift_forall) in "HB".
    iEval (rewrite eq_lift_forall). iIntros (θ).
    iSpecialize ("HA" $! θ). iSpecialize ("HB" $! θ).
    iDestruct "HA" as "#HA". iDestruct "HB" as "#HB".
    iModIntro. iApply eq_lift_arr. iIntros (pl pr) "#Hp".
    rewrite /SIG_LIB /SIG_LIB_body. eq_pures'.
    (* A's module *)
    eq_reshape_l (sA _). eq_reshape_r (sA _).
    iApply (eq_call0 (NoAdv θ) (SigMPorts θ) emp%I with "HA [] [//]"); try (intros; apply _).
    { rewrite /NoAdv. by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (al ar) "HsA _". rewrite /SigMPorts.
    iEval (rewrite eq_lift_prod) in "HsA". iDestruct "HsA" as (?? vfAl vfAr) "(-> & -> & HsgA & #HvfA)".
    iEval (rewrite eq_lift_prod) in "HsgA". iDestruct "HsgA" as (?? snAl snAr) "(-> & -> & HvkA & #HsnA)".
    iEval (rewrite (eq_gnd _)) in "HvkA". iDestruct "HvkA" as %[<- HvkA].
    eq_pures'.
    (* B's module *)
    eq_reshape_l (sB _). eq_reshape_r (sB _).
    iApply (eq_call0 (NoAdv θ) (SigMPorts θ) emp%I with "HB [] [//]"); try (intros; apply _).
    { rewrite /NoAdv. by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (bl br) "HsB _".
    iEval (rewrite eq_lift_prod) in "HsB". iDestruct "HsB" as (?? vfBl vfBr) "(-> & -> & HsgB & #HvfB)".
    iEval (rewrite eq_lift_prod) in "HsgB". iDestruct "HsgB" as (?? snBl snBr) "(-> & -> & HvkB & #HsnB)".
    iEval (rewrite (eq_gnd _)) in "HvkB". iDestruct "HvkB" as %[<- HvkB].
    eq_pures'.
    (* publishing the keys *)
    eq_reshape_l (pl _). eq_reshape_r (pr _).
    iApply (eq_call0 (VKm × VKm)%T 𝟙%T emp%I with "Hp [] [//]"); try (intros; apply _).
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
      iSplitL; by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    eq_pures'.
    iApply eq_value. iModIntro. rewrite /SigLibs. iEval (rewrite eq_lift_exists).
    iExists (MSGm → SGm)%T.
    iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
    rewrite /SigLib.
    iSplitL; iEval (rewrite eq_lift_prod); iExists _, _, _, _; do 2 (iSplit; first done);
      (iSplitL; [iEval (rewrite eq_lift_prod); iExists _, _, _, _; do 2 (iSplit; first done);
                 iSplitL; [|iApply eq_sign_mod_fn] |]).
    - by iApply (eq_setup_fn _ _ _ _ HvkB with "HsnA").
    - by iApply eq_open_fn.
    - by iApply (eq_setup_fn _ _ _ _ HvkA with "HsnB").
    - by iApply eq_open_fn.
  Qed.

  Lemma SIG_LIB_real_eq : ⊢@{iPropD Σ} ⟪ Mod VKPub SigLibs ⟫ SIG_LIB_real SIG_LIB_real.
  Proof.
    iPoseProof (val_typed_eq _ _ sigm_keygen_typed) as "#Hkg".
    iPoseProof (val_typed_eq _ _ sigm_verify_typed) as "#Hvf".
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (pl pr) "#Hp".
    rewrite /SIG_LIB_real. eq_pures'.
    eq_reshape_l (sigm_keygen _). eq_reshape_r (sigm_keygen _).
    iApply (eq_call0 𝟙%T (VKm × SKm)%T emp%I with "Hkg [] [//]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (al ar) "Ha _". iEval (rewrite eq_lift_prod) in "Ha".
    iDestruct "Ha" as (?? ??) "(-> & -> & HvkA & HskA)".
    iEval (rewrite (eq_gnd _)) in "HvkA". iDestruct "HvkA" as %[<- HvkA].
    iEval (rewrite (eq_gnd _)) in "HskA". iDestruct "HskA" as %[<- HskA].
    eq_pures'.
    eq_reshape_l (sigm_keygen _). eq_reshape_r (sigm_keygen _).
    iApply (eq_call0 𝟙%T (VKm × SKm)%T emp%I with "Hkg [] [//]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (kbl kbr) "Hb _". iEval (rewrite eq_lift_prod) in "Hb".
    iDestruct "Hb" as (?? ??) "(-> & -> & HvkB & HskB)".
    iEval (rewrite (eq_gnd _)) in "HvkB". iDestruct "HvkB" as %[<- HvkB].
    iEval (rewrite (eq_gnd _)) in "HskB". iDestruct "HskB" as %[<- HskB].
    eq_pures'.
    eq_reshape_l (pl _). eq_reshape_r (pr _).
    iApply (eq_call0 (VKm × VKm)%T 𝟙%T emp%I with "Hp [] [//]"); try (intros; apply _).
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
      iSplitL; by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    eq_pures'.
    iApply eq_value. iModIntro. rewrite /SigLibs. iEval (rewrite eq_lift_exists).
    iExists SKm.
    iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
    rewrite /SigLib.
    iSplitL; iEval (rewrite eq_lift_prod); iExists _, _, _, _; do 2 (iSplit; first done);
      (iSplitL; [iEval (rewrite eq_lift_prod); iExists _, _, _, _; do 2 (iSplit; first done);
                 iSplitL; [|iApply eq_sign_real_fn] |]).
    - iApply eq_setup_fn; first done. iModIntro. by iEval (rewrite (eq_gnd _)).
    - by iApply eq_open_fn.
    - iApply eq_setup_fn; first done. iModIntro. by iEval (rewrite (eq_gnd _)).
    - by iApply eq_open_fn.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The roles.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* Calling a library function (empty row) from a port (row [¡ θ]). *)
  Lemma eq_call_lib θ (A B : sem_ty Σ) (P : iPropD Σ) (fl fr wl wr : val) Kl Kr R :
    (∀ l1s, NeutralEctx l1s Kl) → (∀ l2s, NeutralEctx l2s Kr) →
    ⊢ ⟪ A → B ⟫ fl fr -∗ ⟪ A ⟫ wl wr -∗ P -∗
      □ (∀ vl vr, ⟪ B ⟫ vl vr -∗ P -∗
           EQ fill Kl (Val vl) ≈ fill Kr (Val vr) <|iLblSig_to_iLblThy (¡ θ)|> {{ R }}) -∗
      EQ fill Kl (fl wl) ≈ fill Kr (fr wr) <|iLblSig_to_iLblThy (¡ θ)|> {{ R }}.
  Proof.
    intros ??. iIntros "Hf Hw HP Hc".
    iApply (eq_call_frame ⟨⟩%R (¡ θ)%R with "[] Hf Hw HP Hc"); try done.
    iApply row_le_nil_flip.
  Qed.

  (* Calling the adversary's network from a port. *)
  Lemma eq_call_net θ (A B : sem_ty Σ) (P : iPropD Σ) (fl fr wl wr : val) Kl Kr R :
    (∀ l1s, NeutralEctx l1s Kl) → (∀ l2s, NeutralEctx l2s Kr) →
    ⊢ ⟪ A -{ θ }-> B ⟫ fl fr -∗ ⟪ A ⟫ wl wr -∗ P -∗
      □ (∀ vl vr, ⟪ B ⟫ vl vr -∗ P -∗
           EQ fill Kl (Val vl) ≈ fill Kr (Val vr) <|iLblSig_to_iLblThy (¡ θ)|> {{ R }}) -∗
      EQ fill Kl (fl wl) ≈ fill Kr (fr wr) <|iLblSig_to_iLblThy (¡ θ)|> {{ R }}.
  Proof.
    intros ??. iIntros "Hf Hw HP Hc".
    iApply (eq_call_frame θ (¡ θ)%R with "[] Hf Hw HP Hc"); try done.
    iApply row_le_refl.
  Qed.

  Ltac port_none :=
    iApply eq_value; iModIntro; iEval (rewrite eq_lift_option); by iLeft.

  (* A party's library, taken apart. *)
  Ltac open_plib H :=
    rewrite /PLibE /PLib /DHLib /SigLib /MsgLib;
    iEval (rewrite eq_lift_exists) in H; iDestruct H as (SK) H;
    iEval (rewrite eq_lift_prod) in H; iDestruct H as (?? rcl rcr) "(-> & -> & Hlib & #Hrecv)";
    iEval (rewrite eq_lift_prod) in "Hlib"; iDestruct "Hlib" as (?? sdl sdr) "(-> & -> & Hlib & #Hsend)";
    iEval (rewrite eq_lift_prod) in "Hlib"; iDestruct "Hlib" as (?? ??) "(-> & -> & Hlib & Hmsg)";
    iEval (rewrite eq_lift_prod) in "Hlib"; iDestruct "Hlib" as (?? ??) "(-> & -> & Hdh & Hsig)";
    iEval (rewrite eq_lift_prod) in "Hdh"; iDestruct "Hdh" as (?? ssl ssr) "(-> & -> & Hdh & #Hss)";
    iEval (rewrite eq_lift_prod) in "Hdh"; iDestruct "Hdh" as (cnl cnr exl exr) "(-> & -> & #Hcn & #Hex)";
    iEval (rewrite eq_lift_prod) in "Hsig"; iDestruct "Hsig" as (?? opl opr) "(-> & -> & Hsig & #Hop)";
    iEval (rewrite eq_lift_prod) in "Hsig"; iDestruct "Hsig" as (stl str sgl sgr) "(-> & -> & #Hst & #Hsg)";
    iEval (rewrite eq_lift_prod) in "Hmsg"; iDestruct "Hmsg" as (?? u3l u3r) "(-> & -> & Hmsg & #Hu3)";
    iEval (rewrite eq_lift_prod) in "Hmsg"; iDestruct "Hmsg" as (?? m3l m3r) "(-> & -> & Hmsg & #Hm3)";
    iEval (rewrite eq_lift_prod) in "Hmsg"; iDestruct "Hmsg" as (?? u2l u2r) "(-> & -> & Hmsg & #Hu2)";
    iEval (rewrite eq_lift_prod) in "Hmsg"; iDestruct "Hmsg" as (?? m2l m2r) "(-> & -> & Hmsg & #Hm2)";
    iEval (rewrite eq_lift_prod) in "Hmsg"; iDestruct "Hmsg" as (m1l m1r u1l u1r) "(-> & -> & #Hm1 & #Hu1)".

  (* main's setup, taken apart: the ids, the secret key, the peer's key. *)
  Ltac call_setup stl str :=
    eq_reshape_l (stl _); eq_reshape_r (str _);
    iApply (eq_call_lib _ 𝟙%T (((ℤ × ℤ) × _) × VKm)%T emp%I with "Hst [] [//]");
      try (intros; apply _); [by iEval (rewrite eq_lift_unit)|];
    iIntros "!>" (??) "Hs _";
    iEval (rewrite eq_lift_prod) in "Hs"; iDestruct "Hs" as (?? vkl vkr) "(-> & -> & Hs & Hvk)";
    iEval (rewrite (eq_gnd _)) in "Hvk"; iDestruct "Hvk" as %[<- Hvk];
    iEval (rewrite eq_lift_prod) in "Hs"; iDestruct "Hs" as (?? skl skr) "(-> & -> & Hid & Hsk)";
    iEval (rewrite eq_lift_prod) in "Hid"; iDestruct "Hid" as (?? ??) "(-> & -> & Ha & Hb)";
    iEval (rewrite eq_lift_int) in "Ha"; iDestruct "Ha" as %(za & -> & ->);
    iEval (rewrite eq_lift_int) in "Hb"; iDestruct "Hb" as %(zb & -> & ->).

  Lemma INITIATOR_eq : ⊢@{iPropD Σ} ⟪ Mod PLibE KEPort ⟫ INITIATOR INITIATOR.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (libl libr) "Hlib".
    open_plib "Hlib".
    rewrite /INITIATOR. eq_pures'.
    iApply eq_value. iModIntro.
    rewrite /KEPort. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->]. eq_pures'.
    call_setup stl str. eq_pures'.
    (* x = create_nonce (); x_half = dh_exp x *)
    eq_reshape_l (cnl _). eq_reshape_r (cnr _).
    iApply (eq_call_lib θ 𝟙%T Nonce (⟪ SK ⟫ skl skr) with "Hcn [] Hsk"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hk Hsk". iEval (rewrite (eq_gnd _)) in "Hk". iDestruct "Hk" as %[<- [k ->]].
    eq_pures'.
    eq_reshape_l (exl _). eq_reshape_r (exr _).
    iApply (eq_call_lib θ Nonce 𝔾 (⟪ SK ⟫ skl skr) with "Hex [] Hsk"); try (intros; apply _).
    { iApply eq_nonce. }
    iIntros "!>" (??) "Hx Hsk". iEval (rewrite eq_lift_group) in "Hx". iDestruct "Hx" as %(x & -> & ->).
    eq_pures'.
    (* send_msg1 *)
    eq_reshape_l (m1l _). eq_reshape_r (m1r _).
    iApply (eq_call_lib θ 𝔾 Bytes (⟪ SK ⟫ skl skr) with "Hm1 [] Hsk"); try (intros; apply _).
    { by iApply eq_group_val. }
    iIntros "!>" (??) "Hb Hsk". iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb1].
    eq_pures'.
    eq_reshape_l (sdl _). eq_reshape_r (sdr _).
    iApply (eq_call_net θ Bytes 𝟙%T (⟪ SK ⟫ skl skr) with "Hsend [] Hsk"); try (intros; apply _).
    { by iApply eq_bytes. }
    iIntros "!>" (??) "Hu Hsk". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    eq_pures'.
    (* recv_msg2 *)
    eq_reshape_l (rcl _). eq_reshape_r (rcr _).
    iApply (eq_call_net θ 𝟙%T Bytes (⟪ SK ⟫ skl skr) with "Hrecv [] Hsk"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hb Hsk". iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb2].
    eq_pures'.
    eq_reshape_l (opl _). eq_reshape_r (opr _).
    iApply (eq_call_lib θ Bytes (VKm → Option Bytes)%T (⟪ SK ⟫ skl skr) with "Hop [] Hsk");
      try (intros; apply _).
    { by iApply eq_bytes. }
    iIntros "!>" (fl fr) "#Hf Hsk". simpl.
    eq_reshape_l (fl _). eq_reshape_r (fr _).
    iApply (eq_call_lib θ VKm (Option Bytes) (⟪ SK ⟫ skl skr) with "Hf [] Hsk"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (??) "Ho Hsk". iEval (rewrite eq_lift_option) in "Ho".
    iDestruct "Ho" as "[[-> ->]|(%dl & %dr & [-> ->] & Hd)]".
    { eq_pures'. port_none. }
    iEval (rewrite (eq_gnd _)) in "Hd". iDestruct "Hd" as %[<- Hd]. eq_pures'.
    eq_reshape_l (u2l _). eq_reshape_r (u2r _).
    iApply (eq_call_lib θ Bytes (Option MsgT) (⟪ SK ⟫ skl skr) with "Hu2 [] Hsk"); try (intros; apply _).
    { by iApply eq_bytes. }
    iIntros "!>" (??) "Ho Hsk". iEval (rewrite eq_lift_option) in "Ho".
    iDestruct "Ho" as "[[-> ->]|(%ml & %mr & [-> ->] & Hm)]".
    { eq_pures'. port_none. }
    iDestruct (eq_lift_msg with "Hm") as %([[[a b] x'] y] & -> & ->). simpl. eq_pures'.
    (* "IDs in msg2 do not match" *)
    case_bool_decide; eq_pures'; last port_none.
    case_bool_decide; eq_pures'; last port_none.
    (* "Received X does not match" *)
    case_bool_decide; eq_pures'; last port_none.
    (* shared_secret = dh_shared_secret x y_half *)
    eq_reshape_l (ssl _). eq_reshape_r (ssr _).
    iApply (eq_call_lib θ Nonce (𝔾 → 𝔾)%T (⟪ SK ⟫ skl skr) with "Hss [] Hsk"); try (intros; apply _).
    { iApply eq_nonce. }
    iIntros "!>" (gl gr) "#Hg Hsk". simpl.
    eq_reshape_l (gl _). eq_reshape_r (gr _).
    iApply (eq_call_lib θ 𝔾 𝔾 (⟪ SK ⟫ skl skr) with "Hg [] Hsk"); try (intros; apply _).
    { by iApply eq_group_val. }
    iIntros "!>" (??) "Hkey Hsk". iEval (rewrite eq_lift_group) in "Hkey".
    iDestruct "Hkey" as %(key & -> & ->). eq_pures'.
    (* send_msg3 *)
    eq_reshape_l (m3l _). eq_reshape_r (m3r _).
    iApply (eq_call_lib θ MsgT Bytes (⟪ SK ⟫ skl skr) with "Hm3 [] Hsk"); try (intros; apply _).
    { iApply (eq_msg (za, zb, x, y)). }
    iIntros "!>" (??) "Hb Hsk". iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb3].
    eq_pures'.
    eq_reshape_l (sgl _). eq_reshape_r (sgr _).
    iApply (eq_call_lib θ Bytes (SK → Bytes)%T (⟪ SK ⟫ skl skr) with "Hsg [] Hsk");
      try (intros; apply _).
    { by iApply eq_bytes. }
    iIntros "!>" (hl hr) "#Hh Hsk". simpl.
    eq_reshape_l (hl _). eq_reshape_r (hr _).
    iApply (eq_call_lib θ SK Bytes emp%I with "Hh Hsk [//]"); try (intros; apply _).
    iIntros "!>" (??) "Hb _". iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb4].
    eq_pures'.
    eq_reshape_l (sdl _). eq_reshape_r (sdr _).
    iApply (eq_call_net θ Bytes 𝟙%T emp%I with "Hsend [] [//]"); try (intros; apply _).
    { by iApply eq_bytes. }
    iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    eq_pures'.
    iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
    iRight. iExists _, _. iSplit; first done. by iApply eq_group_val.
  Qed.

  Lemma RESPONDER_eq : ⊢@{iPropD Σ} ⟪ Mod PLibE KEPort ⟫ RESPONDER RESPONDER.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (libl libr) "Hlib".
    open_plib "Hlib".
    rewrite /RESPONDER. eq_pures'.
    iApply eq_value. iModIntro.
    rewrite /KEPort. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->]. eq_pures'.
    call_setup stl str. eq_pures'.
    (* recv_msg1 *)
    eq_reshape_l (rcl _). eq_reshape_r (rcr _).
    iApply (eq_call_net θ 𝟙%T Bytes (⟪ SK ⟫ skl skr) with "Hrecv [] Hsk"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hb Hsk". iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb1].
    eq_pures'.
    eq_reshape_l (u1l _). eq_reshape_r (u1r _).
    iApply (eq_call_lib θ Bytes (Option 𝔾) (⟪ SK ⟫ skl skr) with "Hu1 [] Hsk"); try (intros; apply _).
    { by iApply eq_bytes. }
    iIntros "!>" (??) "Ho Hsk". iEval (rewrite eq_lift_option) in "Ho".
    iDestruct "Ho" as "[[-> ->]|(%xl & %xr & [-> ->] & Hx)]".
    { eq_pures'. port_none. }
    iEval (rewrite eq_lift_group) in "Hx". iDestruct "Hx" as %(x & -> & ->). eq_pures'.
    (* y = create_nonce (); y_half = dh_exp y; shared_secret *)
    eq_reshape_l (cnl _). eq_reshape_r (cnr _).
    iApply (eq_call_lib θ 𝟙%T Nonce (⟪ SK ⟫ skl skr) with "Hcn [] Hsk"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hk Hsk". iEval (rewrite (eq_gnd _)) in "Hk". iDestruct "Hk" as %[<- [k ->]].
    eq_pures'.
    eq_reshape_l (exl _). eq_reshape_r (exr _).
    iApply (eq_call_lib θ Nonce 𝔾 (⟪ SK ⟫ skl skr) with "Hex [] Hsk"); try (intros; apply _).
    { iApply eq_nonce. }
    iIntros "!>" (??) "Hy Hsk". iEval (rewrite eq_lift_group) in "Hy". iDestruct "Hy" as %(y & -> & ->).
    eq_pures'.
    eq_reshape_l (ssl _). eq_reshape_r (ssr _).
    iApply (eq_call_lib θ Nonce (𝔾 → 𝔾)%T (⟪ SK ⟫ skl skr) with "Hss [] Hsk"); try (intros; apply _).
    { iApply eq_nonce. }
    iIntros "!>" (gl gr) "#Hg Hsk". simpl.
    eq_reshape_l (gl _). eq_reshape_r (gr _).
    iApply (eq_call_lib θ 𝔾 𝔾 (⟪ SK ⟫ skl skr) with "Hg [] Hsk"); try (intros; apply _).
    { by iApply eq_group_val. }
    iIntros "!>" (??) "Hkey Hsk". iEval (rewrite eq_lift_group) in "Hkey".
    iDestruct "Hkey" as %(key & -> & ->). eq_pures'.
    (* send_msg2 *)
    eq_reshape_l (m2l _). eq_reshape_r (m2r _).
    iApply (eq_call_lib θ MsgT Bytes (⟪ SK ⟫ skl skr) with "Hm2 [] Hsk"); try (intros; apply _).
    { iApply (eq_msg (za, zb, x, y)). }
    iIntros "!>" (??) "Hb Hsk". iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb2].
    eq_pures'.
    eq_reshape_l (sgl _). eq_reshape_r (sgr _).
    iApply (eq_call_lib θ Bytes (SK → Bytes)%T (⟪ SK ⟫ skl skr) with "Hsg [] Hsk");
      try (intros; apply _).
    { by iApply eq_bytes. }
    iIntros "!>" (hl hr) "#Hh Hsk". simpl.
    eq_reshape_l (hl _). eq_reshape_r (hr _).
    iApply (eq_call_lib θ SK Bytes emp%I with "Hh Hsk [//]"); try (intros; apply _).
    iIntros "!>" (??) "Hb _". iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb3].
    eq_pures'.
    eq_reshape_l (sdl _). eq_reshape_r (sdr _).
    iApply (eq_call_net θ Bytes 𝟙%T emp%I with "Hsend [] [//]"); try (intros; apply _).
    { by iApply eq_bytes. }
    iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    eq_pures'.
    (* recv_msg3 *)
    eq_reshape_l (rcl _). eq_reshape_r (rcr _).
    iApply (eq_call_net θ 𝟙%T Bytes emp%I with "Hrecv [] [//]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hb _". iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb4].
    eq_pures'.
    eq_reshape_l (opl _). eq_reshape_r (opr _).
    iApply (eq_call_lib θ Bytes (VKm → Option Bytes)%T emp%I with "Hop [] [//]");
      try (intros; apply _).
    { by iApply eq_bytes. }
    iIntros "!>" (fl fr) "#Hf _". simpl.
    eq_reshape_l (fl _). eq_reshape_r (fr _).
    iApply (eq_call_lib θ VKm (Option Bytes) emp%I with "Hf [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (??) "Ho _". iEval (rewrite eq_lift_option) in "Ho".
    iDestruct "Ho" as "[[-> ->]|(%dl & %dr & [-> ->] & Hd)]".
    { eq_pures'. port_none. }
    iEval (rewrite (eq_gnd _)) in "Hd". iDestruct "Hd" as %[<- Hd]. eq_pures'.
    eq_reshape_l (u3l _). eq_reshape_r (u3r _).
    iApply (eq_call_lib θ Bytes (Option MsgT) emp%I with "Hu3 [] [//]"); try (intros; apply _).
    { by iApply eq_bytes. }
    iIntros "!>" (??) "Ho _". iEval (rewrite eq_lift_option) in "Ho".
    iDestruct "Ho" as "[[-> ->]|(%ml & %mr & [-> ->] & Hm)]".
    { eq_pures'. port_none. }
    iDestruct (eq_lift_msg with "Hm") as %([[[a b] x'] y'] & -> & ->). simpl. eq_pures'.
    (* "IDs in msg3 do not match" *)
    case_bool_decide; eq_pures'; last port_none.
    case_bool_decide; eq_pures'; last port_none.
    (* "Received X does not match", "Received Y does not match" *)
    case_bool_decide; eq_pures'; last port_none.
    case_bool_decide; eq_pures'; last port_none.
    iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
    iRight. iExists _, _. iSplit; first done. by iApply eq_group_val.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The worlds.                                                        *)
  (* ---------------------------------------------------------------- *)

  (* A world over typed libraries, e.g. any of the proof's hybrids. *)
  Lemma WORLD_typed (dh sg : val) :
    (⊢@{iPropD Σ} ⟪ Mod NoAdv DHLibs ⟫ dh dh) →
    (⊢@{iPropD Σ} ⟪ Mod VKPub SigLibs ⟫ sg sg) →
    ⊢ ⊨ᵥ WORLD dh sg ≤ WORLD dh sg : Mod SDHNet KEPorts.
  Proof.
    intros Hdh Hsg. rewrite /WORLD /SDHNet /KEPorts.
    iApply comp_op_typed.
    { iApply tens_op_typed; iApply eq_val_typed; [iApply INITIATOR_eq|iApply RESPONDER_eq]. }
    iApply comp_op_typed; first by iApply eq_val_typed; iApply WIRING_eq.
    iApply tens_op_typed; last iApply id_mod_typed.
    iApply tens_op_typed; first by iApply eq_val_typed.
    iApply tens_op_typed; first by iApply eq_val_typed.
    iApply eq_val_typed. iApply MSG_LIB_eq.
  Qed.

  Lemma REAL_SDH_typed : ⊢ ⊨ᵥ REAL_SDH ≤ REAL_SDH : Mod SDHNet KEPorts.
  Proof. iApply WORLD_typed; [apply DH_LIB_real_eq|apply SIG_LIB_real_eq]. Qed.

  Lemma S_WORLD_typed : ⊢ ⊨ᵥ S_WORLD ≤ S_WORLD : Mod SDHNet KEPorts.
  Proof.
    iApply WORLD_typed; first apply DH_LIB_real_eq.
    apply SIG_LIB_eq; apply SIGM_ideal_eq.
  Qed.

  Lemma S_SDH_typed : ⊢ ⊨ᵥ S_SDH ≤ S_SDH : Mod SDHNet KEAdv.
  Proof.
    iApply comp_op_typed; [iApply eq_val_typed; iApply DUMMY_KE_eq|iApply S_WORLD_typed].
  Qed.

  Lemma IDEAL_SDH_typed : ⊢ ⊨ᵥ IDEAL_SDH ≤ IDEAL_SDH : Mod SDHNet KEPorts.
  Proof.
    iApply comp_op_typed; [iApply eq_val_typed; iApply F_KE_OPT_eq|iApply S_SDH_typed].
  Qed.

End sdhke_typing.
