(* The typings of the many-session signed DHKE's components
   (sdhke_multi.v), as self-equivalences in the logic of [eq/]: the
   wiring, the roles' sessions, the session counters, the ideal
   functionality and the simulator, and the worlds built from them.  The
   libraries and the roles are typed in sdhke_typing.v. *)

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
From clutch.prob_eff_lang.probblaze.examples.dhke Require Import dhke_def.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules sig sigm sdhke sdhke_typing sdhke_multi.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".

Section sdhke_multi_typing.
  Context `{!probblazeRGS Σ} `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.
  Context `{!WIRE_model} {WS : WIRE_spec} {SS : SIGM_spec}.
  #[local] Notation n := (S n'').
  #[local] Open Scope bi_scope.

  (* ---------------------------------------------------------------- *)
  (* Persistence, cells and calls.                                      *)
  (* ---------------------------------------------------------------- *)

  Global Instance eq_lift_int_persistent vl vr : Persistent (⟪ (ℤ : sem_ty Σ) ⟫ vl vr).
  Proof. rewrite eq_lift_int. apply _. Qed.

  Global Instance eq_lift_prod_persistent (τ κ : sem_ty Σ) vl vr :
    (∀ a b, Persistent (⟪ τ ⟫ a b)) → (∀ a b, Persistent (⟪ κ ⟫ a b)) →
    Persistent (⟪ τ × κ ⟫ vl vr).
  Proof. intros. rewrite eq_lift_prod. apply _. Qed.

  (* A cell holding related values of a type whose relation is
     persistent: a counter, or a table kept as a closure. *)
  Definition cell_rel (τ : sem_ty Σ) (l l' : loc) : iPropD Σ :=
    ∃ v v', l ↦ₗ v ∗ l' ↦ᵣ v' ∗ ⟪ τ ⟫ v v'.

  (* The value read is related only later: the next pure step of both
     programs ([eq_pures_lr]) removes the later. *)
  Lemma eq_na_load_cell N τ l l' Kl Kr X R :
    (∀ a b, Persistent (⟪ τ ⟫ a b)) →
    ⊢ eq_na_inv N (cell_rel τ l l') -∗
    (∀ v v', ▷ ⟪ τ ⟫ v v' -∗ EQ fill Kl v ≈ fill Kr v' <|X|> {{ R }}) -∗
    EQ fill Kl (! #l) ≈ fill Kr (! #l') <|X|> {{ R }}.
  Proof.
    iIntros (Hp) "#Hinv H". iApply (eq_na_open _ _ N); first done. iFrame "Hinv".
    iIntros "[Hc Hclose]". iDestruct "Hc" as (v v') "(>Hl & >Hl' & #Hv)".
    iApply eq_load_l. iFrame "Hl". iIntros "Hl". iApply eq_load_r. iFrame "Hl'". iIntros "Hl'".
    iApply eq_na_close_rule. iFrame "Hclose".
    iSplitL "Hl Hl'"; first (iNext; iExists v, v'; iFrame "∗ #").
    by iApply "H".
  Qed.

  Lemma eq_na_store_cell N τ l l' w w' Kl Kr X R :
    ⊢ eq_na_inv N (cell_rel τ l l') -∗ ⟪ τ ⟫ w w' -∗
    EQ fill Kl #()%V ≈ fill Kr #()%V <|X|> {{ R }} -∗
    EQ fill Kl (#l <- w) ≈ fill Kr (#l' <- w') <|X|> {{ R }}.
  Proof.
    iIntros "#Hinv Hw H". iApply (eq_na_open _ _ N); first done. iFrame "Hinv".
    iIntros "[Hc Hclose]". iDestruct "Hc" as (v v') "(>Hl & >Hl' & _)".
    iApply eq_store_l. iFrame "Hl". iIntros "Hl". iApply eq_store_r. iFrame "Hl'". iIntros "Hl'".
    iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hl Hl' Hw"; first (iNext; iExists w, w'; iFrame).
    iApply "H".
  Qed.

  (* Calling a function of the empty row from an operation at row [θ]. *)
  Lemma eq_call_lib_net (θ : sem_row Σ) (A B : sem_ty Σ) (P : iPropD Σ) (fl fr wl wr : val) Kl Kr R :
    (∀ l1s, NeutralEctx l1s Kl) → (∀ l2s, NeutralEctx l2s Kr) →
    ⊢ ⟪ A → B ⟫ fl fr -∗ ⟪ A ⟫ wl wr -∗ P -∗
      □ (∀ vl vr, ⟪ B ⟫ vl vr -∗ P -∗
           EQ fill Kl (Val vl) ≈ fill Kr (Val vr) <|iLblSig_to_iLblThy θ|> {{ R }}) -∗
      EQ fill Kl (fl wl) ≈ fill Kr (fr wr) <|iLblSig_to_iLblThy θ|> {{ R }}.
  Proof.
    intros ??. iIntros "Hf Hw HP Hc".
    iApply (eq_call_frame ⟨⟩%R θ with "[] Hf Hw HP Hc"); try done.
    iApply (row_le_trans _ ⟨⟩%R); [iApply row_le_mfbang_elim_nil|iApply row_le_nil].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The wiring and the roles' sessions.                                *)
  (* ---------------------------------------------------------------- *)

  (* A party's library for a session over a given connection. *)
  Definition LibFn (θ : sem_row Σ) : sem_ty Σ := (NetP θ → PLibE θ)%T.

  Lemma WIRING_M_eq :
    ⊢@{iPropD Σ} ⟪ Mod (IProd DHLibs (IProd SigLibs MsgLibs)) (IProd LibFn LibFn) ⟫
                   WIRING_M WIRING_M.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (xl xr) "Hx".
    rewrite /IProd /DHLibs /SigLibs /MsgLibs.
    iEval (rewrite eq_lift_prod) in "Hx". iDestruct "Hx" as (?? ??) "(-> & -> & Hd & Hr)".
    iEval (rewrite eq_lift_prod) in "Hr". iDestruct "Hr" as (?? ??) "(-> & -> & Hs & Hm)".
    iEval (rewrite eq_lift_prod) in "Hd". iDestruct "Hd" as (?? ??) "(-> & -> & #HdA & #HdB)".
    iEval (rewrite eq_lift_exists) in "Hs". iDestruct "Hs" as (SK) "Hs".
    iEval (rewrite eq_lift_prod) in "Hs". iDestruct "Hs" as (?? ??) "(-> & -> & #HsA & #HsB)".
    iEval (rewrite eq_lift_prod) in "Hm". iDestruct "Hm" as (?? ??) "(-> & -> & #HmA & #HmB)".
    rewrite /WIRING_M. eq_pures'.
    iApply eq_value. iModIntro. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done).
    let party d s m :=
      rewrite /LibFn; iEval (rewrite eq_lift_mbang /=); iModIntro;
      iApply eq_lift_arr; iIntros (nl nr) "Hn"; rewrite /NetP;
      iEval (rewrite eq_lift_prod) in "Hn";
      iDestruct "Hn" as (sdl sdr rcl rcr) "(-> & -> & #Hsd & #Hrc)";
      eq_pures'; iApply eq_value; iModIntro;
      rewrite /PLibE /PLib; iEval (rewrite eq_lift_exists); iExists SK;
      iEval (rewrite eq_lift_prod); iExists _, _, _, _; do 2 (iSplit; first done);
      iSplit; [|iApply "Hrc"];
      iEval (rewrite eq_lift_prod); iExists _, _, _, _; do 2 (iSplit; first done);
      iSplit; [|iApply "Hsd"];
      iEval (rewrite eq_lift_prod); iExists _, _, _, _; do 2 (iSplit; first done);
      iSplit; [|iApply m];
      iEval (rewrite eq_lift_prod); iExists _, _, _, _; do 2 (iSplit; first done);
      iSplit; [iApply d|iApply s] in
    iSplit; [party "HdA" "HsA" "HmA"|party "HdB" "HsB" "HmB"].
  Qed.

  Lemma ROLES_M_eq : ⊢@{iPropD Σ} ⟪ Mod (IProd LibFn LibFn) KEPortsM ⟫ ROLES_M ROLES_M.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (xl xr) "Hx".
    rewrite /IProd. iEval (rewrite eq_lift_prod) in "Hx".
    iDestruct "Hx" as (lAl lAr lBl lBr) "(-> & -> & #HlA & #HlB)".
    iPoseProof INITIATOR_eq as "HI". iPoseProof RESPONDER_eq as "HR".
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall) in "HI". iEval (rewrite eq_lift_forall) in "HR".
    iDestruct ("HI" $! θ) as "#HIθ". iDestruct ("HR" $! θ) as "#HRθ".
    iAssert (⎡(¡ θ)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hρ"; first by iApply row_le_refl.
    rewrite /ROLES_M. eq_pures'.
    iApply eq_value. iModIntro. rewrite /KEPortsM /IProd. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done).
    let role lib R ll lr f :=
      iRename R into "Hrole";
      rewrite /KEPortM; iEval (rewrite eq_lift_mbang /=); iModIntro;
      iApply eq_lift_arr; iIntros (nl nr) "#Hn"; eq_pures';
      eq_reshape_l (ll _); eq_reshape_r (lr _);
      iApply (eq_call_lib θ (NetP θ) (PLibE θ) emp%I with lib);
      try (intros; apply _); [ iApply "Hn" | done |];
      iIntros "!>" (pl pr) "Hp _"; simpl;
      eq_reshape_l (f pl); eq_reshape_r (f pr);
      iApply (eq_call_lib θ (PLibE θ) (KEPort θ) emp%I with "Hrole Hp [//]");
      try (intros; apply _);
      iIntros "!>" (ql qr) "Hq _"; simpl; rewrite /KEPort;
      iApply (eq_call_frame_aff θ (¡ θ)%R 𝟙%T (Option 𝔾)%T emp%I _ _ _ _ [] [] with "Hρ Hq [] []");
      try (intros; apply _); [ by iEval (rewrite eq_lift_unit) | done
      | iIntros "!>" (??) "Ho _"; by iApply eq_value ] in
    iSplit; [role "HlA" "HIθ" lAl lAr INITIATOR|role "HlB" "HRθ" lBl lBr RESPONDER].
  Qed.

  Lemma eq_zero : ⊢@{iPropD Σ} ⟪ (ℤ : sem_ty Σ) ⟫ #0 #0.
  Proof. iApply eq_int. Qed.

  (* A session's number and connection. *)
  Lemma eq_session (z : Z) (nl nr : val) θ :
    ⟪ NetP θ ⟫ nl nr ⊢@{iPropD Σ} ⟪ ℤ × NetP θ ⟫ (#z, nl)%V (#z, nr)%V.
  Proof.
    iIntros "Hn". iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
    iFrame "Hn". iApply eq_int.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Tables kept as closures.                                           *)
  (* ---------------------------------------------------------------- *)

  Lemma eq_set_empty : ⊢@{iPropD Σ} ⟪ ℤ → 𝔹 ⟫ (λ: <>, #false)%V (λ: <>, #false)%V.
  Proof.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (jl jr) "_".
    eq_pures'. iApply eq_value. iModIntro. iApply eq_bool.
  Qed.

  Lemma eq_opt_empty (τ : sem_ty Σ) : ⊢@{iPropD Σ} ⟪ ℤ → Option τ ⟫ (λ: <>, NONE)%V (λ: <>, NONE)%V.
  Proof.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (jl jr) "_".
    eq_pures'. iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). by iLeft.
  Qed.

  Lemma eq_gopt_empty (τ : sem_ty Σ) : ⊢@{iPropD Σ} ⟪ 𝔾 → Option τ ⟫ (λ: <>, NONE)%V (λ: <>, NONE)%V.
  Proof.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (jl jr) "_".
    eq_pures'. iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). by iLeft.
  Qed.

  (* A set of sessions with one more element. *)
  Lemma eq_set_add (f f' : val) (z : Z) :
    ⟪ ℤ → 𝔹 ⟫ f f' ⊢@{iPropD Σ}
      ⟪ ℤ → 𝔹 ⟫ (λ: "i'", ("i'" = #z) || (f "i'"))%V (λ: "i'", ("i'" = #z) || (f' "i'"))%V.
  Proof.
    iIntros "#Hf". iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr.
    iIntros (jl jr) "Hj". iEval (rewrite eq_lift_int) in "Hj". iDestruct "Hj" as %(j & -> & ->).
    eq_pures'. case_bool_decide; eq_pures'; first (iApply eq_value; iModIntro; iApply eq_bool).
    iApply (eq_call0 ℤ 𝔹 emp%I _ _ _ _ [] [] with "Hf [] [//]"); try (intros; apply _).
    { iApply eq_int. }
    iIntros "!>" (??) "Hb _". by iApply eq_value.
  Qed.

  (* Calling a table or a set, from a port or an operation. *)
  Ltac call_tbl ρ H :=
    iApply (eq_call_frame ⟨⟩%R ρ _ _ emp%I _ _ _ _ _ _ with "[] [] [] [//]");
      try (intros; apply _);
      [ iApply (row_le_trans _ ⟨⟩%R); [iApply row_le_mfbang_elim_nil|iApply row_le_nil]
      | iApply H | | ].

  (* ---------------------------------------------------------------- *)
  (* The ideal functionality.                                           *)
  (* ---------------------------------------------------------------- *)

  Definition NFA : namespace := nroot .@ "ke_multi_a".
  Definition NFB : namespace := nroot .@ "ke_multi_b".
  Definition NFK : namespace := nroot .@ "ke_multi_keys".
  Definition NFU : namespace := nroot .@ "ke_multi_used".

  Lemma F_KE_MULTI_eq : ⊢@{iPropD Σ} ⟪ Mod KEAdvM KEPortsM ⟫ F_KE_MULTI F_KE_MULTI.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /KEAdvM. iEval (rewrite eq_lift_prod) in "Hadv".
    iDestruct "Hadv" as (ral rar rbl rbr) "(-> & -> & #Hra & #Hrb)".
    rewrite /F_KE_MULTI. eq_pures'.
    eq_alloc_l cA as "HcA". eq_alloc_r cA' as "HcA'". eq_pures'.
    eq_alloc_l cB as "HcB". eq_alloc_r cB' as "HcB'". eq_pures'.
    eq_alloc_l ks as "Hks". eq_alloc_r ks' as "Hks'". eq_pures'.
    eq_alloc_l us as "Hus". eq_alloc_r us' as "Hus'". eq_pures'.
    iApply (eq_na_alloc (cell_rel ℤ cA cA') NFA).
    iSplitL "HcA HcA'"; first (iNext; iExists _, _; iFrame; iApply eq_zero). iIntros "#HinvA".
    iApply (eq_na_alloc (cell_rel ℤ cB cB') NFB).
    iSplitL "HcB HcB'"; first (iNext; iExists _, _; iFrame; iApply eq_zero). iIntros "#HinvB".
    iApply (eq_na_alloc (cell_rel (ℤ → Option 𝔾)%T ks ks') NFK).
    iSplitL "Hks Hks'"; first (iNext; iExists _, _; iFrame; iApply eq_opt_empty). iIntros "#HinvK".
    iApply (eq_na_alloc (cell_rel (ℤ → 𝔹)%T us us') NFU).
    iSplitL "Hus Hus'"; first (iNext; iExists _, _; iFrame; iApply eq_set_empty). iIntros "#HinvU".
    iApply eq_value. iModIntro. rewrite /KEPortsM /IProd. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplit.
    - (* the initiator: a fresh session, its key stored, then [run_a] *)
      rewrite /KEPortM. iEval (rewrite eq_lift_mbang /=). iModIntro.
      iApply eq_lift_arr. iIntros (nl nr) "#Hn". eq_pures'.
      eq_reshape_l (Load _). eq_reshape_r (Load _).
      iApply (eq_na_load_cell with "HinvA"); try (intros; apply _).
      iIntros (vl vr) "Hz". eq_pures_lr. iEval (rewrite eq_lift_int) in "Hz".
      iDestruct "Hz" as %(z & -> & ->). eq_pures'.
      eq_reshape_l (Store _ _). eq_reshape_r (Store _ _).
      iApply (eq_na_store_cell with "HinvA"); [iApply eq_int|]. eq_pures'.
      eq_couple_rand_rand. iIntros (k Hk). eq_pures'.
      eq_reshape_l (Load _). eq_reshape_r (Load _).
      iApply (eq_na_load_cell with "HinvK"); try (intros; apply _).
      iIntros (fl fr) "Hf". eq_pures_lr. iDestruct "Hf" as "#Hf". eq_pures'.
      eq_reshape_l (Store _ _). eq_reshape_r (Store _ _).
      iApply (eq_na_store_cell with "HinvK").
      { iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr.
        iIntros (jl jr) "Hj". iEval (rewrite eq_lift_int) in "Hj". iDestruct "Hj" as %(j & -> & ->).
        eq_pures'. case_bool_decide; eq_pures'.
        - iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). iRight.
          iExists _, _. iSplit; first done. by iApply eq_group_val.
        - iApply (eq_call0 ℤ (Option 𝔾) emp%I _ _ _ _ [] [] with "Hf [] [//]");
            try (intros; apply _); first iApply eq_int.
          iIntros "!>" (??) "Ho _". by iApply eq_value. }
      eq_pures'.
      eq_reshape_l (ral _). eq_reshape_r (rar _).
      iApply (eq_call MS (¡ θ)%R (ℤ × NetP θ)%T 𝔹 with "Hra []"); try (intros; apply _);
        first by iApply eq_session.
      iIntros "!>" (bl br) "Hb". iEval (rewrite eq_lift_bool) in "Hb".
      iDestruct "Hb" as %(b & -> & ->).
      destruct b; eq_pures'; iApply eq_value; iModIntro; iEval (rewrite eq_lift_option).
      + iRight. iExists _, _. iSplit; first done. by iApply eq_group_val.
      + by iLeft.
    - (* the responder: a fresh session; the partner's key, once *)
      rewrite /KEPortM. iEval (rewrite eq_lift_mbang /=). iModIntro.
      iApply eq_lift_arr. iIntros (nl nr) "#Hn". eq_pures'.
      eq_reshape_l (Load _). eq_reshape_r (Load _).
      iApply (eq_na_load_cell with "HinvB"); try (intros; apply _).
      iIntros (vl vr) "Hz". eq_pures_lr. iEval (rewrite eq_lift_int) in "Hz".
      iDestruct "Hz" as %(z & -> & ->). eq_pures'.
      eq_reshape_l (Store _ _). eq_reshape_r (Store _ _).
      iApply (eq_na_store_cell with "HinvB"); [iApply eq_int|]. eq_pures'.
      eq_reshape_l (rbl _). eq_reshape_r (rbr _).
      iApply (eq_call MS (¡ θ)%R (ℤ × NetP θ)%T (Option ℤ) with "Hrb []"); try (intros; apply _);
        first by iApply eq_session.
      iIntros "!>" (ol or) "Ho". iEval (rewrite eq_lift_option) in "Ho".
      iDestruct "Ho" as "[[-> ->]|(%il & %ir & [-> ->] & Hi)]".
      { eq_pures'. iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). by iLeft. }
      iEval (rewrite eq_lift_int) in "Hi". iDestruct "Hi" as %(i & -> & ->). eq_pures'.
      eq_reshape_l (Load _). eq_reshape_r (Load _).
      iApply (eq_na_load_cell with "HinvU"); try (intros; apply _).
      iIntros (sl sr) "Hs". eq_pures_lr. iDestruct "Hs" as "#Hs". eq_pures'.
      eq_reshape_l (sl _). eq_reshape_r (sr _).
      call_tbl (¡ θ)%R "Hs"; first iApply eq_int.
      iIntros "!>" (bl br) "Hb _". iEval (rewrite eq_lift_bool) in "Hb".
      iDestruct "Hb" as %(b & -> & ->).
      destruct b; eq_pures'.
      { iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). by iLeft. }
      eq_reshape_l (Store _ _). eq_reshape_r (Store _ _).
      iApply (eq_na_store_cell with "HinvU"); first by iApply eq_set_add. eq_pures'.
      eq_reshape_l (Load _). eq_reshape_r (Load _).
      iApply (eq_na_load_cell with "HinvK"); try (intros; apply _).
      iIntros (fl fr) "Hf". eq_pures_lr. iDestruct "Hf" as "#Hf". eq_pures'.
      eq_reshape_l (fl _). eq_reshape_r (fr _).
      call_tbl (¡ θ)%R "Hf"; first iApply eq_int.
      iIntros "!>" (??) "Ho _". by iApply eq_value.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The worlds.                                                        *)
  (* ---------------------------------------------------------------- *)

  (* A world over typed libraries. *)
  Lemma WORLD_M_typed (dh sg : val) :
    (⊢@{iPropD Σ} ⟪ Mod NoAdv DHLibs ⟫ dh dh) →
    (⊢@{iPropD Σ} ⟪ Mod VKPub SigLibs ⟫ sg sg) →
    ⊢ ⊨ᵥ WORLD_M dh sg ≤ WORLD_M dh sg : Mod SDHAdvM KEPortsM.
  Proof.
    intros Hdh Hsg. rewrite /WORLD_M /SDHAdvM.
    iApply comp_op_typed; first by iApply eq_val_typed; iApply ROLES_M_eq.
    iApply comp_op_typed; first by iApply eq_val_typed; iApply WIRING_M_eq.
    iApply tens_op_typed; first by iApply eq_val_typed.
    iApply tens_op_typed; first by iApply eq_val_typed.
    iApply eq_val_typed. iApply MSG_LIB_eq.
  Qed.

  Lemma REAL_SDH_M_typed : ⊢ ⊨ᵥ REAL_SDH_M ≤ REAL_SDH_M : Mod SDHAdvM KEPortsM.
  Proof. iApply WORLD_M_typed; [apply DH_LIB_real_eq|apply SIG_LIB_real_eq]. Qed.

  Lemma S_WORLD_M_typed : ⊢ ⊨ᵥ S_WORLD_M ≤ S_WORLD_M : Mod SDHAdvM KEPortsM.
  Proof.
    iApply WORLD_M_typed; first apply DH_LIB_real_eq.
    apply SIG_LIB_eq; apply SIGM_ideal_eq.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The simulator.                                                     *)
  (* ---------------------------------------------------------------- *)

  Definition NSO : namespace := nroot .@ "sim_owner".
  Definition NSF : namespace := nroot .@ "sim_first".
  Definition NSG : namespace := nroot .@ "sim_got".
  Definition NSH : namespace := nroot .@ "sim_half".

  (* The owners of the initiator's half keys with one more session. *)
  Lemma eq_owner_add (o o' : val) (x : vgG) (i : Z) :
    ⊢@{iPropD Σ} ⟪ 𝔾 → Option ℤ ⟫ o o' -∗
    ⟪ 𝔾 → Option ℤ ⟫ (λ: "x'", if: veq "x'" (vgval x) then SOME #i else o "x'")%V
                     (λ: "x'", if: veq "x'" (vgval x) then SOME #i else o' "x'")%V.
  Proof.
    iIntros "#Ho". iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr.
    iIntros (yl yr) "Hy". iEval (rewrite eq_lift_group) in "Hy". iDestruct "Hy" as %(y & -> & ->).
    eq_pures'. case_bool_decide; eq_pures'.
    - iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). iRight.
      iExists _, _. iSplit; first done. iApply eq_int.
    - iApply (eq_call0 𝔾 (Option ℤ) emp%I _ _ _ _ [] [] with "Ho [] [//]"); try (intros; apply _).
      { by iApply eq_group_val. }
      iIntros "!>" (??) "Hr _". by iApply eq_value.
  Qed.

  (* The session's message, passed on to its connection. *)
  Ltac send_net :=
    iApply (eq_call MS _ Bytes 𝟙%T _ _ _ _ [] [] with "Hsd []"); try (intros; apply _);
    [ by iApply eq_bytes | iIntros "!>" (??) "Hu"; by iApply eq_value ].

  Lemma S_SDH_M_eq : ⊢@{iPropD Σ} ⟪ Mod SDHAdvM KEAdvM ⟫ S_SDH_M S_SDH_M.
  Proof.
    iPoseProof (val_typed_eq _ _ S_WORLD_M_typed) as "HW".
    iPoseProof unmarshal_msg1_typed as "#Hum".
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall) in "HW". iEval (rewrite eq_lift_forall).
    iIntros (θ). iDestruct ("HW" $! θ) as "#HWθ".
    iModIntro. iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /S_SDH_M. eq_pures'.
    eq_reshape_l (S_WORLD_M _). eq_reshape_r (S_WORLD_M _).
    iApply (eq_call0 (SDHAdvM θ) (KEPortsM θ) emp%I with "HWθ Hadv [//]"); try (intros; apply _).
    iIntros "!>" (pl pr) "Hp _".
    rewrite /KEPortsM /IProd /KEPortM. iEval (rewrite eq_lift_prod) in "Hp".
    iDestruct "Hp" as (pAl pAr pBl pBr) "(-> & -> & #HpA & #HpB)".
    eq_pures'.
    eq_alloc_l ow as "How". eq_alloc_r ow' as "How'". eq_pures'.
    iApply (eq_na_alloc (cell_rel (𝔾 → Option ℤ)%T ow ow') NSO).
    iSplitL "How How'"; first (iNext; iExists _, _; iFrame; iApply eq_gopt_empty). iIntros "#HinvO".
    iApply eq_value. iModIntro. rewrite /KEAdvM. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplit.
    - (* run_a: an initiator session over its watched connection *)
      iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (xl xr) "Hx".
      iEval (rewrite eq_lift_prod) in "Hx". iDestruct "Hx" as (il ir nl nr) "(-> & -> & Hi & Hn)".
      iEval (rewrite eq_lift_int) in "Hi". iDestruct "Hi" as %(i & -> & ->).
      rewrite /NetP. iEval (rewrite eq_lift_prod) in "Hn".
      iDestruct "Hn" as (sdl sdr rcl rcr) "(-> & -> & #Hsd & #Hrc)".
      eq_pures'.
      eq_alloc_l fl as "Hf". eq_alloc_r fr as "Hf'". eq_pures'.
      iApply (eq_na_alloc (bool_ref fl fr) NSF).
      iSplitL "Hf Hf'"; first (iNext; iExists true; iFrame). iIntros "#HinvF".
      eq_reshape_l (pAl _). eq_reshape_r (pAr _).
      iApply (eq_call MS (¡ θ)%R (NetP θ) (Option 𝔾) _ _ _ _ _ _ with "HpA []");
        try (intros; apply _).
      + rewrite /NetP. iEval (rewrite eq_lift_prod). iExists _, _, _, _.
        do 2 (iSplit; first done). iSplit; last iApply "Hrc".
        (* send': the first message gives the session's half key *)
        iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (bl br) "Hb".
        iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb].
        eq_pures'.
        eq_reshape_l (Load _). eq_reshape_r (Load _).
        iApply (eq_na_load_bool with "HinvF"). iIntros (c).
        destruct c; eq_pures'; last send_net.
        eq_reshape_l (Store _ _). eq_reshape_r (Store _ _).
        iApply (eq_na_store_bool with "HinvF"). eq_pures'.
        eq_reshape_l (unmarshal_msg1 _). eq_reshape_r (unmarshal_msg1 _).
        iApply (eq_call_lib_net θ Bytes (Option 𝔾) emp%I with "Hum [] [//]");
          try (intros; apply _); first by iApply eq_bytes.
        iIntros "!>" (ol or) "Ho _". iEval (rewrite eq_lift_option) in "Ho".
        iDestruct "Ho" as "[[-> ->]|(%yl & %yr & [-> ->] & Hy)]".
        { eq_pures'. send_net. }
        iEval (rewrite eq_lift_group) in "Hy". iDestruct "Hy" as %(x & -> & ->).
        eq_pures'.
        eq_reshape_l (Load _). eq_reshape_r (Load _).
        iApply (eq_na_load_cell with "HinvO"); try (intros; apply _).
        iIntros (ofl ofr) "Hof". eq_pures_lr. iDestruct "Hof" as "#Hof". eq_pures'.
        eq_reshape_l (Store _ _). eq_reshape_r (Store _ _).
        iApply (eq_na_store_cell with "HinvO"); first by iApply eq_owner_add.
        eq_pures'. send_net.
      + iIntros "!>" (ol or) "Ho". iEval (rewrite eq_lift_option) in "Ho".
        iDestruct "Ho" as "[[-> ->]|(% & % & [-> ->] & _)]"; eq_pures';
          iApply eq_value; iModIntro; iApply eq_bool.
    - (* run_b: a responder session over its watched connection *)
      iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (xl xr) "Hx".
      iEval (rewrite eq_lift_prod) in "Hx". iDestruct "Hx" as (jl jr nl nr) "(-> & -> & Hj & Hn)".
      iEval (rewrite eq_lift_int) in "Hj". iDestruct "Hj" as %(j & -> & ->).
      rewrite /NetP. iEval (rewrite eq_lift_prod) in "Hn".
      iDestruct "Hn" as (sdl sdr rcl rcr) "(-> & -> & #Hsd & #Hrc)".
      eq_pures'.
      eq_alloc_l gl as "Hg". eq_alloc_r gr as "Hg'". eq_pures'.
      eq_alloc_l hl as "Hh". eq_alloc_r hr as "Hh'". eq_pures'.
      iApply (eq_na_alloc (bool_ref gl gr) NSG).
      iSplitL "Hg Hg'"; first (iNext; iExists false; iFrame). iIntros "#HinvG".
      iApply (eq_na_alloc (box_rel_gen gelt hl hr) NSH).
      iSplitL "Hh Hh'"; first (iNext; iLeft; iFrame). iIntros "#HinvH".
      eq_reshape_l (pBl _). eq_reshape_r (pBr _).
      iApply (eq_call MS (¡ θ)%R (NetP θ) (Option 𝔾) _ _ _ _ _ _ with "HpB []");
        try (intros; apply _).
      + rewrite /NetP. iEval (rewrite eq_lift_prod). iExists _, _, _, _.
        do 2 (iSplit; first done). iSplit; first iApply "Hsd".
        (* recv': the first message gives the half key the session uses *)
        iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
        iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
        eq_pures'.
        eq_reshape_l (rcl _). eq_reshape_r (rcr _).
        iApply (eq_call MS θ 𝟙%T Bytes _ _ _ _ _ _ with "Hrc []"); try (intros; apply _).
        { by iEval (rewrite eq_lift_unit). }
        iIntros "!>" (bl br) "Hb". iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb].
        eq_pures'.
        eq_reshape_l (Load _). eq_reshape_r (Load _).
        iApply (eq_na_load_bool with "HinvG"). iIntros (c).
        destruct c; eq_pures'.
        { iApply eq_value. iModIntro. by iApply eq_bytes. }
        eq_reshape_l (Store _ _). eq_reshape_r (Store _ _).
        iApply (eq_na_store_bool with "HinvG"). eq_pures'.
        eq_reshape_l (unmarshal_msg1 _). eq_reshape_r (unmarshal_msg1 _).
        iApply (eq_call_lib_net θ Bytes (Option 𝔾) emp%I with "Hum [] [//]");
          try (intros; apply _); first by iApply eq_bytes.
        iIntros "!>" (ol or) "Ho _". iEval (rewrite eq_lift_option) in "Ho".
        iDestruct "Ho" as "[[-> ->]|(%yl & %yr & [-> ->] & Hy)]".
        { eq_pures'. iApply eq_value. iModIntro. by iApply eq_bytes. }
        iEval (rewrite eq_lift_group) in "Hy". iDestruct "Hy" as %(x & -> & ->).
        eq_pures'.
        eq_reshape_l (Store _ _). eq_reshape_r (Store _ _).
        iApply (eq_na_store_box with "HinvH"); first by eexists.
        eq_pures'. iApply eq_value. iModIntro. by iApply eq_bytes.
      + iIntros "!>" (ol or) "Ho". iEval (rewrite eq_lift_option) in "Ho".
        iDestruct "Ho" as "[[-> ->]|(% & % & [-> ->] & _)]".
        { eq_pures'. iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). by iLeft. }
        eq_pures'.
        eq_reshape_l (Load _). eq_reshape_r (Load _).
        iApply (eq_na_load_box with "HinvH"). iIntros (w) "%Hw".
        destruct Hw as [->|(? & (x & ->) & ->)].
        { eq_pures'. iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). by iLeft. }
        eq_pures'.
        eq_reshape_l (Load _). eq_reshape_r (Load _).
        iApply (eq_na_load_cell with "HinvO"); try (intros; apply _).
        iIntros (ofl ofr) "Hof". eq_pures_lr. iDestruct "Hof" as "#Hof". eq_pures'.
        eq_reshape_l (ofl _). eq_reshape_r (ofr _).
        call_tbl (¡ θ)%R "Hof"; first by iApply eq_group_val.
        iIntros "!>" (??) "Ho _". by iApply eq_value.
  Qed.

  Lemma S_SDH_M_typed : ⊢ ⊨ᵥ S_SDH_M ≤ S_SDH_M : Mod SDHAdvM KEAdvM.
  Proof. iApply eq_val_typed. iApply S_SDH_M_eq. Qed.

  Lemma IDEAL_SDH_M_typed : ⊢ ⊨ᵥ IDEAL_SDH_M ≤ IDEAL_SDH_M : Mod SDHAdvM KEPortsM.
  Proof.
    iApply comp_op_typed; [iApply eq_val_typed; iApply F_KE_MULTI_eq|iApply S_SDH_M_typed].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* At most q sessions.                                                *)
  (* ---------------------------------------------------------------- *)

  Definition NQB : namespace := nroot .@ "qb".

  Lemma QB_eq (q : nat) : ⊢@{iPropD Σ} ⟪ Mod KEPortsM KEPortsM ⟫ (QB q) (QB q).
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (xl xr) "Hx".
    rewrite /KEPortsM /IProd /KEPortM. iEval (rewrite eq_lift_prod) in "Hx".
    iDestruct "Hx" as (pAl pAr pBl pBr) "(-> & -> & #HpA & #HpB)".
    rewrite /QB. eq_pures'.
    eq_alloc_l u as "Hu". eq_alloc_r u' as "Hu'". eq_pures'.
    iApply (eq_na_alloc (cell_rel ℤ u u') NQB).
    iSplitL "Hu Hu'"; first (iNext; iExists _, _; iFrame; iApply eq_zero). iIntros "#Hinv".
    iApply eq_value. iModIntro. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done).
    let port p :=
      iEval (rewrite eq_lift_mbang /=); iModIntro;
      iApply eq_lift_arr; iIntros (nl nr) "#Hn"; eq_pures';
      eq_reshape_l (Load _); eq_reshape_r (Load _);
      iApply (eq_na_load_cell with "Hinv"); try (intros; apply _);
      iIntros (vl vr) "Hz"; eq_pures_lr; iEval (rewrite eq_lift_int) in "Hz";
      iDestruct "Hz" as %(z & -> & ->); eq_pures';
      case_bool_decide; eq_pures';
      [ eq_reshape_l (Store _ _); eq_reshape_r (Store _ _);
        iApply (eq_na_store_cell with "Hinv"); [iApply eq_int|]; eq_pures';
        iApply (eq_call MS (¡ θ)%R (NetP θ) (Option 𝔾) _ _ _ _ [] [] with p);
        try (intros; apply _);
        [ iApply "Hn" | iIntros "!>" (??) "Ho"; by iApply eq_value ]
      | iApply eq_value; iModIntro; iEval (rewrite eq_lift_option); by iLeft ] in
    iSplit; [port "HpA"|port "HpB"].
  Qed.

  Lemma REAL_SDH_Q_typed (q : nat) : ⊢ ⊨ᵥ REAL_SDH_Q q ≤ REAL_SDH_Q q : Mod SDHAdvM KEPortsM.
  Proof.
    iApply comp_op_typed; [iApply eq_val_typed; iApply QB_eq|iApply REAL_SDH_M_typed].
  Qed.

  Lemma IDEAL_SDH_Q_typed (q : nat) : ⊢ ⊨ᵥ IDEAL_SDH_Q q ≤ IDEAL_SDH_Q q : Mod SDHAdvM KEPortsM.
  Proof.
    iApply comp_op_typed; [iApply eq_val_typed; iApply QB_eq|iApply IDEAL_SDH_M_typed].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The DH library on one DDH triple.                                  *)
  (* ---------------------------------------------------------------- *)

  Lemma eq_lift_nonce vl vr : ⟪ Nonce ⟫ vl vr ⊣⊢@{iPropD Σ} ∃ k : nat, ⌜vl = #k ∧ vr = #k⌝.
  Proof.
    rewrite (eq_gnd _). iSplit.
    - iIntros "[-> [%k ->]]". by iExists k.
    - iIntros "[%k [-> ->]]". iPureIntro. eauto.
  Qed.

  Global Instance eq_lift_nonce_persistent vl vr : Persistent (⟪ Nonce (Σ := Σ) ⟫ vl vr).
  Proof. rewrite eq_lift_nonce. apply _. Qed.

  Lemma eq_nonce_pair (a b : nat) : ⊢@{iPropD Σ} ⟪ Nonce × Nonce ⟫ (#a, #b)%V (#a, #b)%V.
  Proof.
    iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
    iSplitL; iApply eq_nonce.
  Qed.

  Lemma eq_lift_nonce_pair vl vr :
    ⟪ Nonce × Nonce ⟫ vl vr ⊢@{iPropD Σ} ∃ a b : nat, ⌜vl = (#a, #b)%V ∧ vr = (#a, #b)%V⌝.
  Proof.
    iIntros "H". iEval (rewrite eq_lift_prod) in "H".
    iDestruct "H" as (?? ??) "(-> & -> & Ha & Hb)".
    iEval (rewrite eq_lift_nonce) in "Ha". iDestruct "Ha" as %(a & -> & ->).
    iEval (rewrite eq_lift_nonce) in "Hb". iDestruct "Hb" as %(b & -> & ->).
    by iExists a, b.
  Qed.

  Lemma eq_nonce_succ (k : nat) :
    ⊢@{iPropD Σ} ⟪ Nonce ⟫ #(Z.of_nat k + 1)%Z #(Z.of_nat k + 1)%Z.
  Proof.
    iEval (rewrite eq_lift_nonce). iExists (S k). iPureIntro. split; do 2 f_equal; lia.
  Qed.

  (* A product of nonces as an exponent. *)
  Lemma int_mul_nat (a b : nat) : (Z.of_nat a * Z.of_nat b)%Z = Z.of_nat (a * b).
  Proof. lia. Qed.

  (* The DDH samplers. *)
  Definition DDHT : sem_ty Σ := (𝟙 → (𝔾 × 𝔾) × 𝔾)%T.

  Lemma eq_triple (x y z : vgG) :
    ⊢@{iPropD Σ} ⟪ (𝔾 × 𝔾) × 𝔾 ⟫ (vgval x, vgval y, vgval z)%V (vgval x, vgval y, vgval z)%V.
  Proof.
    iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
    iSplitL; last by iApply eq_group_val.
    iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
    iSplitL; by iApply eq_group_val.
  Qed.

  Lemma DH_real_eq : ⊢@{iPropD Σ} ⟪ DDHT ⟫ DH_real DH_real.
  Proof.
    rewrite /DDHT. iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr.
    iIntros (ul ur) "Hu". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /DH_real /sample. eq_pures'.
    eq_couple_rand_rand. iIntros (a Ha). eq_pures'.
    eq_couple_rand_rand. iIntros (b Hb). eq_pures'.
    rewrite int_mul_nat. eq_pures'.
    iApply eq_value. iModIntro. iApply eq_triple.
  Qed.

  Lemma DH_rand_eq : ⊢@{iPropD Σ} ⟪ DDHT ⟫ DH_rand DH_rand.
  Proof.
    rewrite /DDHT. iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr.
    iIntros (ul ur) "Hu". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /DH_rand /sample. eq_pures'.
    eq_couple_rand_rand. iIntros (a Ha). eq_pures'.
    eq_couple_rand_rand. iIntros (b Hb). eq_pures'.
    eq_couple_rand_rand. iIntros (c Hc). eq_pures'.
    iApply eq_value. iModIntro. iApply eq_triple.
  Qed.

  Definition NRC : namespace := nroot .@ "rr_count".
  Definition NRN : namespace := nroot .@ "rr_nonces".
  Definition NRH : namespace := nroot .@ "rr_halves".

  Lemma eq_nonce_tbl_empty :
    ⊢@{iPropD Σ} ⟪ Nonce → Option (Nonce × Nonce) ⟫ (λ: <>, NONE)%V (λ: <>, NONE)%V.
  Proof.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (??) "_".
    eq_pures'. iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). by iLeft.
  Qed.

  (* A session's two exponents, added to its role's table. *)
  Lemma eq_nonce_tbl_add (f f' : val) (k a b : nat) :
    ⊢@{iPropD Σ} ⟪ Nonce → Option (Nonce × Nonce) ⟫ f f' -∗
    ⟪ Nonce → Option (Nonce × Nonce) ⟫
      (λ: "i'", if: "i'" = #k then SOME (#a, #b) else f "i'")%V
      (λ: "i'", if: "i'" = #k then SOME (#a, #b) else f' "i'")%V.
  Proof.
    iIntros "#Hf". iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr.
    iIntros (jl jr) "Hj". iEval (rewrite eq_lift_nonce) in "Hj". iDestruct "Hj" as %(j & -> & ->).
    eq_pures'. case_bool_decide; eq_pures'.
    - iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). iRight.
      iExists _, _. iSplit; first done. iApply eq_nonce_pair.
    - iApply (eq_call0 Nonce (Option (Nonce × Nonce)) emp%I _ _ _ _ [] [] with "Hf [] [//]");
        try (intros; apply _); first iApply eq_nonce.
      iIntros "!>" (??) "Ho _". by iApply eq_value.
  Qed.

  Lemma eq_half_tbl_empty :
    ⊢@{iPropD Σ} ⟪ 𝔾 → Option (Nonce × Nonce) ⟫ (λ: <>, NONE)%V (λ: <>, NONE)%V.
  Proof.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (??) "_".
    eq_pures'. iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). by iLeft.
  Qed.

  (* A half key and its session's exponents, added to its role's table. *)
  Lemma eq_half_tbl_add (f f' : val) (x : vgG) (a b : nat) :
    ⊢@{iPropD Σ} ⟪ 𝔾 → Option (Nonce × Nonce) ⟫ f f' -∗
    ⟪ 𝔾 → Option (Nonce × Nonce) ⟫
      (λ: "x'", if: veq "x'" (vgval x) then SOME (#a, #b)%V else f "x'")%V
      (λ: "x'", if: veq "x'" (vgval x) then SOME (#a, #b)%V else f' "x'")%V.
  Proof.
    iIntros "#Hf". iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr.
    iIntros (yl yr) "Hy". iEval (rewrite eq_lift_group) in "Hy". iDestruct "Hy" as %(y & -> & ->).
    eq_pures'. case_bool_decide; eq_pures'.
    - iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). iRight.
      iExists _, _. iSplit; first done. iApply eq_nonce_pair.
    - iApply (eq_call0 𝔾 (Option (Nonce × Nonce)) emp%I _ _ _ _ [] [] with "Hf [] [//]");
        try (intros; apply _); first by iApply eq_group_val.
      iIntros "!>" (??) "Ho _". by iApply eq_value.
  Qed.

  (* One role's library: [create_nonce] from the counter [c] and the
     exponent table [n]; [dh_exp] registers the half key in [h]; the
     shared secret looks the other half up in [h']. *)
  Ltac rr_party invC invN invH invH' :=
    iEval (rewrite eq_lift_prod); iExists _, _, _, _; do 2 (iSplit; first done); iSplit;
    [ iEval (rewrite eq_lift_prod); iExists _, _, _, _; do 2 (iSplit; first done); iSplit;
      [ (* create_nonce *)
        iEval (rewrite eq_lift_mbang /=); iModIntro; iApply eq_lift_arr;
        iIntros (ul ur) "Hu"; iEval (rewrite eq_lift_unit) in "Hu"; iDestruct "Hu" as %[-> ->];
        eq_pures';
        eq_reshape_l (Load _); eq_reshape_r (Load _);
        iApply (eq_na_load_cell with invC); try (intros; apply _);
        iIntros (vl vr) "Hk"; eq_pures_lr; iEval (rewrite eq_lift_nonce) in "Hk";
        iDestruct "Hk" as %(k & -> & ->); eq_pures';
        eq_reshape_l (Store _ _); eq_reshape_r (Store _ _);
        iApply (eq_na_store_cell with invC);
        [ iApply eq_nonce_succ |];
        eq_pures';
        eq_couple_rand_rand; iIntros (a Ha); eq_pures';
        eq_couple_rand_rand; iIntros (b Hb); eq_pures';
        eq_reshape_l (Load _); eq_reshape_r (Load _);
        iApply (eq_na_load_cell with invN); try (intros; apply _);
        iIntros (fl fr) "Hf"; eq_pures_lr; iDestruct "Hf" as "#Hf"; eq_pures';
        eq_reshape_l (Store _ _); eq_reshape_r (Store _ _);
        iApply (eq_na_store_cell with invN); [by iApply eq_nonce_tbl_add|];
        eq_pures'; iApply eq_value; iModIntro; iApply eq_nonce
      | (* dh_exp *)
        iEval (rewrite eq_lift_mbang /=); iModIntro; iApply eq_lift_arr;
        iIntros (il ir) "Hi"; iEval (rewrite eq_lift_nonce) in "Hi"; iDestruct "Hi" as %(i & -> & ->);
        eq_pures';
        eq_reshape_l (Load _); eq_reshape_r (Load _);
        iApply (eq_na_load_cell with invN); try (intros; apply _);
        iIntros (fl fr) "Hf"; eq_pures_lr; iDestruct "Hf" as "#Hf"; eq_pures';
        eq_reshape_l (App (Val _) (Val _)); eq_reshape_r (App (Val _) (Val _));
        iApply (eq_call0 Nonce (Option (Nonce × Nonce)) emp%I with "Hf [] [//]");
        try (intros; apply _); [iApply eq_nonce|];
        iIntros "!>" (ol or) "Ho _"; iEval (rewrite eq_lift_option) in "Ho";
        iDestruct "Ho" as "[[-> ->]|(%pl & %pr & [-> ->] & Hp)]";
        [ eq_pures'; iApply eq_value; iModIntro; by iApply eq_group_val |];
        iDestruct (eq_lift_nonce_pair with "Hp") as %(a & b & -> & ->);
        eq_pures';
        eq_reshape_l (Load _); eq_reshape_r (Load _);
        iApply (eq_na_load_cell with invH); try (intros; apply _);
        iIntros (hl hr) "Hh"; eq_pures_lr; iDestruct "Hh" as "#Hh"; eq_pures';
        eq_reshape_l (Store _ _); eq_reshape_r (Store _ _);
        iApply (eq_na_store_cell with invH); [by iApply eq_half_tbl_add|];
        eq_pures'; iApply eq_value; iModIntro; by iApply eq_group_val ]
    | (* dh_shared_secret *)
      iEval (rewrite eq_lift_mbang /=); iModIntro; iApply eq_lift_arr;
      iIntros (il ir) "Hi"; iEval (rewrite eq_lift_nonce) in "Hi"; iDestruct "Hi" as %(i & -> & ->);
      eq_pures'; iApply eq_value; iModIntro;
      iEval (rewrite eq_lift_mbang /=); iModIntro; iApply eq_lift_arr;
      iIntros (yl yr) "Hy"; iEval (rewrite eq_lift_group) in "Hy"; iDestruct "Hy" as %(y & -> & ->);
      eq_pures';
      eq_reshape_l (Load _); eq_reshape_r (Load _);
      iApply (eq_na_load_cell with invN); try (intros; apply _);
      iIntros (fl fr) "Hf"; eq_pures_lr; iDestruct "Hf" as "#Hf"; eq_pures';
      eq_reshape_l (Load _); eq_reshape_r (Load _);
      iApply (eq_na_load_cell with invH'); try (intros; apply _);
      iIntros (hl hr) "Hh"; eq_pures_lr; iDestruct "Hh" as "#Hh"; eq_pures';
      eq_reshape_l (App (Val _) (Val _)); eq_reshape_r (App (Val _) (Val _));
      iApply (eq_call0 Nonce (Option (Nonce × Nonce)) emp%I with "Hf [] [//]");
      try (intros; apply _); [iApply eq_nonce|];
      iIntros "!>" (ol or) "Ho _"; iEval (rewrite eq_lift_option) in "Ho";
      iDestruct "Ho" as "[[-> ->]|(%pl & %pr & [-> ->] & Hp)]";
      [ eq_pures'; iApply eq_value; iModIntro; by iApply eq_group_val |];
      iDestruct (eq_lift_nonce_pair with "Hp") as %(a & b & -> & ->);
      eq_pures';
      eq_reshape_l (App (Val _) (Val _)); eq_reshape_r (App (Val _) (Val _));
      iApply (eq_call0 𝔾 (Option (Nonce × Nonce)) emp%I with "Hh [] [//]");
      try (intros; apply _); [by iApply eq_group_val|];
      iIntros "!>" (ol or) "Ho _"; iEval (rewrite eq_lift_option) in "Ho";
      iDestruct "Ho" as "[[-> ->]|(%pl & %pr & [-> ->] & Hp)]";
      [ eq_pures'; iApply eq_value; iModIntro; by iApply eq_group_val |];
      iDestruct (eq_lift_nonce_pair with "Hp") as %(c & e & -> & ->);
      eq_pures';
      do 4 (rewrite ?int_mul_nat; eq_pures');
      iApply eq_value; iModIntro; by iApply eq_group_val ].

  Lemma DH_LIB_rr_eq (d : val) :
    (⊢@{iPropD Σ} ⟪ DDHT ⟫ d d) → ⊢@{iPropD Σ} ⟪ Mod NoAdv DHLibs ⟫ (DH_LIB_rr d) (DH_LIB_rr d).
  Proof.
    intros Hd. iPoseProof Hd as "#Hd".
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /DH_LIB_rr /DH_LIB_rr_body. eq_pures'.
    eq_reshape_l (d _). eq_reshape_r (d _).
    iApply (eq_call0 𝟙%T ((𝔾 × 𝔾) × 𝔾)%T emp%I with "Hd [] [//]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (tl tr) "Ht _".
    iEval (rewrite eq_lift_prod) in "Ht". iDestruct "Ht" as (?? ??) "(-> & -> & Ht & Hc)".
    iEval (rewrite eq_lift_prod) in "Ht". iDestruct "Ht" as (?? ??) "(-> & -> & Ha & Hb)".
    iEval (rewrite eq_lift_group) in "Ha". iDestruct "Ha" as %(ga & -> & ->).
    iEval (rewrite eq_lift_group) in "Hb". iDestruct "Hb" as %(gb & -> & ->).
    iEval (rewrite eq_lift_group) in "Hc". iDestruct "Hc" as %(gc & -> & ->).
    eq_pures'.
    eq_alloc_l cA as "HcA". eq_alloc_r cA' as "HcA'". eq_pures'.
    eq_alloc_l cB as "HcB". eq_alloc_r cB' as "HcB'". eq_pures'.
    eq_alloc_l nA as "HnA". eq_alloc_r nA' as "HnA'". eq_pures'.
    eq_alloc_l nB as "HnB". eq_alloc_r nB' as "HnB'". eq_pures'.
    eq_alloc_l hA as "HhA". eq_alloc_r hA' as "HhA'". eq_pures'.
    eq_alloc_l hB as "HhB". eq_alloc_r hB' as "HhB'". eq_pures'.
    iApply (eq_na_alloc (cell_rel Nonce cA cA') (NRC .@ "A")).
    iSplitL "HcA HcA'"; first (iNext; iExists _, _; iFrame; iApply (eq_nonce 0)). iIntros "#HinvCA".
    iApply (eq_na_alloc (cell_rel Nonce cB cB') (NRC .@ "B")).
    iSplitL "HcB HcB'"; first (iNext; iExists _, _; iFrame; iApply (eq_nonce 0)). iIntros "#HinvCB".
    iApply (eq_na_alloc (cell_rel (Nonce → Option (Nonce × Nonce))%T nA nA') (NRN .@ "A")).
    iSplitL "HnA HnA'"; first (iNext; iExists _, _; iFrame; iApply eq_nonce_tbl_empty).
    iIntros "#HinvNA".
    iApply (eq_na_alloc (cell_rel (Nonce → Option (Nonce × Nonce))%T nB nB') (NRN .@ "B")).
    iSplitL "HnB HnB'"; first (iNext; iExists _, _; iFrame; iApply eq_nonce_tbl_empty).
    iIntros "#HinvNB".
    iApply (eq_na_alloc (cell_rel (𝔾 → Option (Nonce × Nonce))%T hA hA') (NRH .@ "A")).
    iSplitL "HhA HhA'"; first (iNext; iExists _, _; iFrame; iApply eq_half_tbl_empty).
    iIntros "#HinvHA".
    iApply (eq_na_alloc (cell_rel (𝔾 → Option (Nonce × Nonce))%T hB hB') (NRH .@ "B")).
    iSplitL "HhB HhB'"; first (iNext; iExists _, _; iFrame; iApply eq_half_tbl_empty).
    iIntros "#HinvHB".
    iApply eq_value. iModIntro. rewrite /DHLibs /DHLib. iEval (rewrite eq_lift_prod).
    rewrite /rr_fresh /rr_half /rr_secret /rr_key.
    iExists _, _, _, _. do 2 (iSplit; first done). iSplit.
    - rr_party "HinvCA" "HinvNA" "HinvHA" "HinvHB".
    - rr_party "HinvCB" "HinvNB" "HinvHB" "HinvHA".
  Qed.

  Lemma DH_LIB_rr_real_eq : ⊢@{iPropD Σ} ⟪ Mod NoAdv DHLibs ⟫ (DH_LIB_rr DH_real) (DH_LIB_rr DH_real).
  Proof. apply DH_LIB_rr_eq, DH_real_eq. Qed.

  Lemma DH_LIB_rr_rand_eq : ⊢@{iPropD Σ} ⟪ Mod NoAdv DHLibs ⟫ (DH_LIB_rr DH_rand) (DH_LIB_rr DH_rand).
  Proof. apply DH_LIB_rr_eq, DH_rand_eq. Qed.

  (* The bounded world over typed libraries, e.g. the DDH hybrids'. *)
  Lemma WORLD_Q_typed (q : nat) (dh sg : val) :
    (⊢@{iPropD Σ} ⟪ Mod NoAdv DHLibs ⟫ dh dh) →
    (⊢@{iPropD Σ} ⟪ Mod VKPub SigLibs ⟫ sg sg) →
    ⊢ ⊨ᵥ (QB q ⊳ WORLD_M dh sg)%md ≤ (QB q ⊳ WORLD_M dh sg)%md
       : Mod SDHAdvM KEPortsM.
  Proof.
    intros Hdh Hsg.
    iApply comp_op_typed; first by iApply eq_val_typed; iApply QB_eq.
    by iApply WORLD_M_typed.
  Qed.

  Lemma WORLD_Q_rr_typed (q : nat) (d : val) :
    (⊢@{iPropD Σ} ⟪ DDHT ⟫ d d) →
    ⊢ ⊨ᵥ (QB q ⊳ WORLD_M (DH_LIB_rr d) (SIG_LIB SIGM_ideal SIGM_ideal))%md
       ≤ (QB q ⊳ WORLD_M (DH_LIB_rr d) (SIG_LIB SIGM_ideal SIGM_ideal))%md
       : Mod SDHAdvM KEPortsM.
  Proof.
    intros Hd. iApply WORLD_Q_typed; first by apply DH_LIB_rr_eq.
    apply SIG_LIB_eq; apply SIGM_ideal_eq.
  Qed.

End sdhke_multi_typing.
