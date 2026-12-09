(* The functionality with late keys ([F_KE_LZ], sdhke_multi_lazy.v) is
   [F_KE_MULTI]: an initiator's key, sampled when its session starts, is
   the value of its tape, read when the key is first output.  Hence

     IL_Q q ≈ IDEAL_SDH_Q q

   exactly ([step_lazy_ideal_M]). *)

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
From clutch.prob_eff_lang.probblaze.uc Require Import advantage.
From clutch.prob_eff_lang.probblaze.examples.dhke Require Import dhke_def.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules sig sigm sdhke sdhke_typing
  sdhke_lib_steps sdhke_multi sdhke_multi_typing sdhke_multi_lazy.
From Stdlib Require Import Reals Lra.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".

Section lazy_ideal.
  Context `{!probblazeRGS Σ} `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.
  Context `{!WIRE_model} {WS : WIRE_spec} {SS : SIGM_spec}.
  #[local] Notation n := (S n'').

  (* An initiator's key [g^k] on the left; on the right its tape [β] and
     cell [kc]: the tape holds [k] until the key is read. *)
  Definition kstate (k : nat) (β kc : loc) : iPropD Σ :=
    (kc ↦ᵣ NONEV ∗ β ↪ᵣN (n; [k])) ∨ (kc ↦ᵣ SOMEV (vgval (g ^+ k)%g) ∗ β ↪ᵣN (n; [])).

  Definition NKey : namespace := nroot .@ "lz_key".
  Definition NKT : namespace := nroot .@ "lz_ktbl".

  (* The key tables, the newest entry first: entries (session, k, β, kc). *)
  Fixpoint ktl (L : list (Z * nat * loc * loc)) : val :=
    match L with
    | [] => (λ: <>, NONE)%V
    | (z, k, β, kc) :: L' =>
        (λ: "i'", if: "i'" = #z then SOME (vgval (g ^+ k)%g) else (ktl L') "i'")%V
    end.
  Fixpoint ktr (L : list (Z * nat * loc * loc)) : val :=
    match L with
    | [] => (λ: <>, NONE)%V
    | (z, k, β, kc) :: L' =>
        (λ: "i'", if: "i'" = #z then SOME (#lbl:β, #kc) else (ktr L') "i'")%V
    end.
  Fixpoint klookup (L : list (Z * nat * loc * loc)) (i : Z) : option (nat * loc * loc) :=
    match L with
    | [] => None
    | (z, k, β, kc) :: L' =>
        match decide (i = z) with left _ => Some (k, β, kc) | right _ => klookup L' i end
    end.

  Definition kinvs (L : list (Z * nat * loc * loc)) : iPropD Σ :=
    [∗ list] e ∈ L, (let '(_, k, β, kc) := e in eq_na_inv NKey (kstate k β kc)).

  #[global] Instance kinvs_persistent L : Persistent (kinvs L).
  Proof. rewrite /kinvs. apply big_sepL_persistent. intros ? [[[??]?]?]. apply _. Qed.

  Definition ktinv (ks ks' : loc) : iPropD Σ :=
    ∃ L, ks ↦ₗ ktl L ∗ ks' ↦ᵣ ktr L ∗ kinvs L.

  Lemma klookup_inv L i k β kc :
    klookup L i = Some (k, β, kc) → kinvs L ⊢ eq_na_inv NKey (kstate k β kc).
  Proof.
    induction L as [|[[[z k'] β'] kc'] L IH]; simpl; first done.
    rewrite /kinvs big_sepL_cons. destruct (decide (i = z)).
    - intros [= -> -> ->]. iIntros "[$ _]".
    - intros Hl. iIntros "[_ H]". by iApply IH.
  Qed.

  Lemma eq_ktbl L (i : Z) Kl Kr E X R :
    (match klookup L i with
     | None => EQ fill Kl NONEV ≈ fill Kr NONEV @ E <|X|> {{ R }}
     | Some (k, β, kc) =>
         EQ fill Kl (SOMEV (vgval (g ^+ k)%g)) ≈ fill Kr (SOMEV (#lbl:β, #kc)%V) @ E <|X|> {{ R }}
     end) ⊢
    EQ fill Kl (ktl L #i) ≈ fill Kr (ktr L #i) @ E <|X|> {{ R }}.
  Proof.
    induction L as [|[[[z k] β] kc] L IH]; iIntros "H"; simpl.
    - eq_pures'. done.
    - eq_pures'. destruct (decide (i = z)) as [->|Hiz].
      + rewrite bool_decide_eq_true_2 //. eq_pures'. done.
      + rewrite bool_decide_eq_false_2; last (intros [=]; done). eq_pures'. by iApply IH.
  Qed.

  (* Reading a key on the right, from its invariant "Hk": leaves the
     goal with [vgval (g ^+ k)] in place of the read. *)
  Ltac getkey_r :=
    rewrite /getkey; eq_pures';
    iApply (eq_na_open _ _ NKey); [done|]; iFrame "Hk"; iIntros "[>Hkst Hclose]";
    iDestruct "Hkst" as "[[Hkc Hβ]|[Hkc Hβ]]";
    [ eq_load_r; eq_pures'; eq_reshape_r (rand(_) _)%E; iApply eq_rand_r; iFrame "Hβ";
      iIntros "Hβ %Hk'"; eq_pures'; eq_store_r; eq_pures';
      iApply eq_na_close_rule; iFrame "Hclose"; iSplitL "Hkc Hβ"; [iNext; iRight; iFrame|]
    | eq_load_r; eq_pures';
      iApply eq_na_close_rule; iFrame "Hclose"; iSplitL "Hkc Hβ"; [iNext; iRight; iFrame|] ].

  (* Calling a table or a set (as in sdhke_multi_typing.v). *)
  Ltac call_tbl ρ H :=
    iApply (eq_call_frame ⟨⟩%R ρ _ _ emp%I _ _ _ _ _ _ with "[] [] [] [//]");
      try (intros; apply _);
      [ iApply (row_le_trans _ ⟨⟩%R); [iApply row_le_mfbang_elim_nil|iApply row_le_nil]
      | iApply H | | ].

  Lemma F_KE_LZ_eq : ⊢@{iPropD Σ} ⟪ Mod KEAdvM KEPortsM ⟫ F_KE_MULTI F_KE_LZ.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /KEAdvM. iEval (rewrite eq_lift_prod) in "Hadv".
    iDestruct "Hadv" as (ral rar rbl rbr) "(-> & -> & #Hra & #Hrb)".
    rewrite /F_KE_MULTI /F_KE_LZ. eq_pures'.
    eq_alloc_l cA as "HcA". eq_alloc_r cA' as "HcA'". eq_pures'.
    eq_alloc_l cB as "HcB". eq_alloc_r cB' as "HcB'". eq_pures'.
    eq_alloc_l ks as "Hks". eq_alloc_r ks' as "Hks'". eq_pures'.
    eq_alloc_l us as "Hus". eq_alloc_r us' as "Hus'". eq_pures'.
    iApply (eq_na_alloc (cell_rel ℤ cA cA') NFA).
    iSplitL "HcA HcA'"; first (iNext; iExists _, _; iFrame; iApply eq_zero). iIntros "#HinvA".
    iApply (eq_na_alloc (cell_rel ℤ cB cB') NFB).
    iSplitL "HcB HcB'"; first (iNext; iExists _, _; iFrame; iApply eq_zero). iIntros "#HinvB".
    iApply (eq_na_alloc (ktinv ks ks') NKT).
    iSplitL "Hks Hks'".
    { iNext. iExists []. iFrame. by rewrite /kinvs. }
    iIntros "#HinvK".
    iApply (eq_na_alloc (cell_rel (ℤ → 𝔹)%T us us') NFU).
    iSplitL "Hus Hus'"; first (iNext; iExists _, _; iFrame; iApply eq_set_empty). iIntros "#HinvU".
    iApply eq_value. iModIntro. rewrite /KEPortsM /IProd. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplit.
    - (* the initiator: the key's sample is the next value of its tape *)
      rewrite /KEPortM. iEval (rewrite eq_lift_mbang /=). iModIntro.
      iApply eq_lift_arr. iIntros (nl nr) "#Hn". eq_pures'.
      eq_reshape_l (Load _). eq_reshape_r (Load _).
      iApply (eq_na_load_cell with "HinvA"); try (intros; apply _).
      iIntros (vl vr) "Hz". eq_pures_lr. iEval (rewrite eq_lift_int) in "Hz".
      iDestruct "Hz" as %(z & -> & ->). eq_pures'.
      eq_reshape_l (Store _ _). eq_reshape_r (Store _ _).
      iApply (eq_na_store_cell with "HinvA"); [iApply eq_int|]. eq_pures'.
      eq_reshape_r (alloc _)%E. iApply eq_alloctape_r. iIntros (β) "Hβ". eq_pures_r.
      eq_alloc_r kc as "Hkc". eq_pures_r.
      eq_reshape_l (rand _)%E. iApply (eq_couple_rand_tape _ _ _ β); first done.
      iFrame "Hβ". iIntros (k Hk) "Hβ". simpl. eq_pures'.
      iApply (eq_na_alloc (kstate k β kc) NKey).
      iSplitL "Hkc Hβ"; first (iNext; iLeft; iFrame). iIntros "#Hk".
      iApply (eq_na_open _ _ NKT); first done. iFrame "HinvK". iIntros "[Hi Hclose]".
      iDestruct "Hi" as (L) "(>Hks & >Hks' & #HL)".
      eq_load_l. eq_load_r. eq_pures'. eq_store_l. eq_store_r. eq_pures'.
      iApply eq_na_close_rule. iFrame "Hclose".
      iSplitL "Hks Hks'".
      { iNext. iExists ((z, k, β, kc) :: L). simpl. iFrame. rewrite /kinvs big_sepL_cons.
        iFrame "#". }
      eq_reshape_l (ral _). eq_reshape_r (rar _).
      iApply (eq_call MS (¡ θ)%R (ℤ × NetP θ)%T 𝔹 with "Hra []"); try (intros; apply _);
        first by iApply eq_session.
      iIntros "!>" (bl br) "Hb". iEval (rewrite eq_lift_bool) in "Hb".
      iDestruct "Hb" as %(b & -> & ->).
      destruct b; eq_pures'.
      + getkey_r.
        all: iApply eq_value; iModIntro; iEval (rewrite eq_lift_option);
          iRight; iExists _, _; iSplit; [done|by iApply eq_group_val].
      + iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). by iLeft.
    - (* the responder: the partner's key, once *)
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
      iApply (eq_na_open _ _ NKT); first done. iFrame "HinvK". iIntros "[Hi Hclose]".
      iDestruct "Hi" as (L) "(>Hks & >Hks' & #HL)".
      eq_load_l. eq_load_r.
      iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hks Hks'".
      { iNext. iExists L. iFrame "∗ #". }
      eq_pures_lr. iDestruct "HL" as "#HL'". eq_pures'.
      eq_reshape_l (ktl _ _). eq_reshape_r (ktr _ _). iApply eq_ktbl.
      destruct (klookup L i) as [[[k β] kc]|] eqn:Hlk.
      + eq_pures'. iPoseProof (klookup_inv with "HL'") as "Hk"; first done.
        getkey_r.
        all: iApply eq_value; iModIntro; iEval (rewrite eq_lift_option);
          iRight; iExists _, _; iSplit; [done|by iApply eq_group_val].
      + eq_pures'. iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). by iLeft.
  Qed.

  Lemma IL_IDEAL_typed (q : nat) :
    (⊢ ⊨ᵥ IDEAL_SDH_Q q ≤ IL_Q q : Mod SDHAdvM KEPortsM) ∧
    (⊢ ⊨ᵥ IL_Q q ≤ IDEAL_SDH_Q q : Mod SDHAdvM KEPortsM).
  Proof.
    destruct (eq_val_typed_both _ _ _ F_KE_LZ_eq) as [HF1 HF2].
    rewrite /IDEAL_SDH_Q /IL_Q /IDEAL_SDH_M.
    split; (iApply comp_op_typed; first by iApply eq_val_typed; iApply QB_eq);
      iApply comp_op_typed; [iApply HF1|iApply S_SDH_M_typed|iApply HF2|iApply S_SDH_M_typed].
  Qed.
End lazy_ideal.
