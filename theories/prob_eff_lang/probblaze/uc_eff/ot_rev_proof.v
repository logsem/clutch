(* Oblivious transfer reversal with both parties honest is perfect.

   The simulator runs the real parties on dummy inputs, so the real world
   [HYB_TO_H] and the ideal one [IDEAL_TO_H = F_TO_H ⊳ (DUMMY_TO ⊳ HYB_TO_H)]
   run the same party code against the same OT and channel, with Alice's
   bits and Bob's choice replaced on the right.  Bob's mask [r] has to be
   coupled with the dummy Bob's [ρ] along [ρ = r ⊕ x0 ⊕ (s ∧ c)], so that
   the dummy Alice's message is Alice's; but Bob flips [r] before he
   calls the OT, which stores his messages before it runs him, and
   Alice's bits are known only once she has chosen.  So the proof goes
   through the proof-only world [HYB1_TO_H], in which the OT ([F_OT_H1])
   takes Bob's choice and draws his mask lazily, from a tape, the first
   time it is needed: when Alice reads her message after her run, or when
   Bob resumes after his run with Alice's choice made.  At either point
   Alice has given her bits.

   - [hyb_hyb1_TO_H_EQ]: [HYB_TO_H ≈ HYB1_TO_H] (eager against lazy).
     Bob's flip is coupled with the empty tape, which is kept, with the
     drawn mask, in the invariant of the OT's messages ([inv_mm_lazy]);
     whoever draws first reads the tape ([eq_mask_lazy]).  Otherwise both
     sides run the same code on the same state.
   - [hyb1_dummy_TO_H_EQ]: [HYB1_TO_H ≈ F_TO_H ⊳ (DUMMY_TO ⊳ HYB1_TO_H)].
     Both sides draw at the same point, and the two tapes are coupled
     along the bijection above ([eq_mask_dummy]).  One invariant for each
     location written once.
   - [hyb_hyb1_TO_H_EQ] again, under the functionality and the dummy
     inputs ([under_dummy_to_adv], for the environment [DENV_TO_H A]).

   [to_h_security] chains them by the triangle inequality. *)

From iris.proofmode Require Import base proofmode classes.
From iris.bi Require Import monpred.
From iris.proofmode Require Import monpred.
From clutch Require Import stdpp_ext.
From iris.base_logic.lib Require Import na_invariants.
From clutch.prob_eff_lang.probblaze Require Import primitive_laws proofmode.
From clutch.prob_eff_lang.probblaze Require Import spec_rules spec_ra class_instances tactics.
From clutch.prob_eff_lang.probblaze Require Import notation metatheory semantics logic adequacy mode.
From clutch.prob_eff_lang.probblaze Require Import sem_def sem_types sem_row sem_sig sem_env sem_judgement compatibility.
From clutch.prob_eff_lang.probblaze.eq Require Import eq_logic eq_valgroup eq_compat.
From clutch.prob_eff_lang.probblaze.uc Require Import advantage uc_advantage.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules auth ot ot_rev
  ot_rev_typing.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".

Section ot_rev_hyb.
  Context {vg : val_group}.
  Context {cg : clutch_group_struct}.
  Context {vgg : @val_group_generator vg}.

  (* Proof-only (not part of the protocol or of a simulator): the draw of
     Bob's mask, from the tape [α], kept in [rr] once drawn. *)
  Definition mask_body (α rr : loc) : expr :=
    match: ! #rr with
      NONE => let: "r" := (rand(#lbl:α) #1) = #1 in #rr <- SOME "r";; "r"
    | SOME "r" => "r"
    end.

  (* Proof-only intermediate world (not part of the protocol or of a
     simulator): [F_OT_H] whose sender port takes Bob's choice [c] and
     returns his mask [r], drawn lazily at the first of: Alice reading her
     message after [run_r]; Bob resuming after [run_s] with [ch] set.
     Alice gets [gbit (r ⊕ c)] or [gbit r], as from Bob's messages
     [(gbit r, gbit (r ⊕ c))] in [F_OT_H]. *)
  Definition F_OT_H1 : val :=
    λ: "adv",
      let, ("run_s", "run_r") := "adv" in
      let: "ch" := ref #false in
      let: "mm" := ref NONE in
      let: "α" := alloc #1 in
      let: "rr" := ref NONE in
      let: "mask" :=
        (λ: <>,
           match: !"rr" with
             NONE => let: "r" := (rand("α") #1) = #1 in "rr" <- SOME "r";; "r"
           | SOME "r" => "r"
           end) in
      (λ: "c",
         "mm" <- SOME "c";;
         "run_s" #()%V;;
         if: !"ch" then "mask" #()%V else loop #()%V,
       λ: "b",
         "ch" <- #true;;
         "run_r" #()%V;;
         match: !"mm" with
           NONE => loop #()%V
         | SOME "c" =>
             let: "r" := "mask" #()%V in
             if: "b" then gbit (bxor "r" "c") else gbit "r"
         end).

  (* Bob on [F_OT_H1] (proof-only): the mask comes from the OT. *)
  Definition TO_R1 : val :=
    λ: "res",
      let, ("sport", "recv") := "res" in
      λ: "c",
        let: "r" := "sport" "c" in
        let: "m" := "recv" #()%V in
        bxor "m" "r".

  Definition PARTIES_TO1 : val :=
    λ: "res",
      let, ("ot", "ab") := "res" in
      let, ("sport", "rport") := "ot" in
      let, ("send", "recv") := "ab" in
      (TO_S ("rport", "send"), TO_R1 ("sport", "recv")).

  Definition HYB1_TO_H : val := (PARTIES_TO1 ⊳ (F_OT_H1 ⊗ F_OAUTH))%md.

  (* The environment with the functionality and the dummy inputs in front
     (as [DENV_OT_H] in ot.v). *)
  Definition DENV_TO_H (A : val) : val :=
    λ: "v", (λ: "v", A (comp_app F_TO_H "v"))%V (comp_app DUMMY_TO "v").

End ot_rev_hyb.

Section ot_rev_eq.
  Context `{!probblazeRGS Σ}.
  Context {vg : val_group}.
  Context {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)}.
  Context {vgg : @val_group_generator vg}.
  #[local] Open Scope bi_scope.

  Definition NT : namespace := nroot .@ "to".

  Definition gb (b : bool) : vgG := if b then g else 1%g.

  Lemma bd_gg : bool_decide ((g : vgG) = g) = true.
  Proof. by apply bool_decide_eq_true_2. Qed.
  Lemma bd_1g : bool_decide ((1%g : vgG) = g) = false.
  Proof.
    apply bool_decide_eq_false_2. intros H.
    have Hg := @g_nontriv _ vgg. rewrite -H order1 in Hg. done.
  Qed.
  Lemma bd_gb b : bool_decide (gb b = g) = b.
  Proof. destruct b; [apply bd_gg|apply bd_1g]. Qed.

  Lemma gb_val_inj a b : vgval (gb a) = vgval (gb b) → a = b.
  Proof. intros H%vgval_inj. rewrite -(bd_gb a) -(bd_gb b) H //. Qed.

  Lemma gb_true : g = gb true.
  Proof. done. Qed.
  Lemma gbv_false : vgval 1 = vgval (gb false).
  Proof. done. Qed.

  (* A bit, as kept in the channel. *)
  Definition bitv (v : val) : Prop := ∃ b : bool, v = #b.

  (* ---------------------------------------------------------------- *)
  (* Step 1: the eager mask against the lazy one.                       *)
  (* ---------------------------------------------------------------- *)

  (* Bob's OT messages [(v0, v1) = (gbit r, gbit (r ⊕ c))] for his choice
     [c] and his mask [r], which is [n] on the tape and [w] once drawn. *)
  Definition mm_lazy_ok (c : bool) (n : nat) (v0 v1 w : val) : Prop :=
    (∃ r : bool, n = Nat.b2n r ∧ w = #r ∧ v0 = vgval (gb r) ∧ v1 = vgval (gb (xorb r c)))%type.

  Ltac solve_lazy_ok :=
    rewrite /mm_lazy_ok;
    first [ exists true; split_and!; done | exists false; split_and!; done ].

  (* The OT's messages: [mm] of [F_OT_H] holds Bob's messages, [mm'] of
     [F_OT_H1] his choice.  Before Bob's call, Bob holds the other half of
     [mm'] as his token, and the tape and [rr] of [F_OT_H1].  After it,
     the mask that Bob flipped is on the tape, until the first draw moves
     it to [rr].  The invariant quantifies over the values in the heap,
     with a pure condition on them. *)
  Definition inv_mm_lazy (mm mm' α rr : loc) : iPropD Σ :=
    (mm ↦ₗ NONEV ∗ mm' ↦ᵣ{DfracOwn (1/2)} NONEV) ∨
    (∃ (c : bool) (n : nat) (v0 v1 w : val), mm ↦ₗ□ SOMEV (v0, v1)%V ∗ mm' ↦ᵣ□ SOMEV #c ∗
       ((α ↪ᵣN (1; [n]) ∗ rr ↦ᵣ NONEV) ∨ rr ↦ᵣ□ SOMEV w) ∗
       ⌜mm_lazy_ok c n v0 v1 w⌝).

  (* The draw of the mask on the right, after Bob's call: it is the mask
     of Bob's messages on the left. *)
  Lemma eq_mask_lazy mm mm' α rr (c : bool) v0 v1 K el X R :
    ⊢ eq_na_inv (NT .@ "mm") (inv_mm_lazy mm mm' α rr) -∗
    mm ↦ₗ□ SOMEV (v0, v1)%V -∗ mm' ↦ᵣ□ SOMEV #c -∗
    (∀ r : bool, ⌜v0 = vgval (gb r) ∧ v1 = vgval (gb (xorb r c))⌝ -∗
       EQ el ≈ fill K #r <|X|> {{ R }}) -∗
    EQ el ≈ fill K (mask_body α rr) <|X|> {{ R }}.
  Proof.
    iIntros "#Imm #Hmm #Hmm' Hk". rewrite /mask_body.
    iApply (eq_na_open _ _ (NT .@ "mm")); first done. iFrame "Imm". iIntros "[>H Hclose]".
    iDestruct "H" as "[[_ Hmm'0] | (%c' & %n & %v0' & %v1' & %w & #Hmmi & #Hmm'i & Hrr & %Hok)]".
    { by iDestruct (eq_pt_r_agree with "Hmm' Hmm'0") as %?. }
    iDestruct (eq_pt_l_agree with "Hmm Hmmi") as %?.
    iDestruct (eq_pt_r_agree with "Hmm' Hmm'i") as %?. simplify_eq.
    destruct Hok as (r & -> & -> & Hv0 & Hv1).
    iDestruct "Hrr" as "[[Hα Hrr] | #Hrr]".
    - (* the first draw: the tape *)
      eq_load_r. rewrite fill_app /=. eq_pures_r. eq_rand_r as "_".
      destruct r; rewrite fill_app /=; eq_pures_r; eq_store_r; rewrite fill_app /=; iMod (eq_pt_r_persist with "Hrr") as "#Hrr";
        iApply eq_na_close_rule; iFrame "Hclose";
        (iSplitR; [iNext; iRight; iExists _, _, _, _, _; iFrame "Hmmi Hmm'i";
                   iSplit; [by iRight|iPureIntro; solve_lazy_ok]|]);
        eq_pures_r; by iApply "Hk".
    - (* already drawn *)
      eq_load_r. rewrite fill_app /=. iApply eq_na_close_rule. iFrame "Hclose".
      iSplitR.
      { iNext. iRight. iExists _, (Nat.b2n r), _, _, _. iFrame "Hmmi Hmm'i".
        iSplit; [by iRight|iPureIntro; by exists r]. }
      eq_pures_r. by iApply "Hk".
  Qed.

  (* Bob's flip on the left is coupled with the empty tape of [F_OT_H1],
     kept in [inv_mm_lazy] from Bob's call on; the first draw reads it
     ([eq_mask_lazy]).  Otherwise both sides run the same code on the same
     state: [ch] and [box] hold the same value on both sides. *)
  Lemma hyb_hyb1_TO_H_EQ :
    ⊢ EQ HYB_TO_H ≈ HYB1_TO_H <|iLblSig_to_iLblThy (⊥ : sem_row Σ)|>
        {{ ⟪ Mod TOHNet TPorts ⟫ }}.
  Proof.
    iApply eq_value. iModIntro. rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /TOHNet /OTHAdv /LNet. iEval (rewrite eq_lift_prod) in "Hadv".
    iDestruct "Hadv" as (otl otr nl nr) "(-> & -> & Hot & Hnet)".
    iEval (rewrite eq_lift_prod) in "Hnet".
    iDestruct "Hnet" as (lkl lkr dll dlr) "(-> & -> & #Hleak & #Hdeliver)".
    iEval (rewrite eq_lift_prod) in "Hot".
    iDestruct "Hot" as (ysl ysr yrl yrr) "(-> & -> & Hrun_s & Hrun_r)".
    rewrite /HYB1_TO_H /HYB_TO_H /comp_op /tens_op /PARTIES_TO /PARTIES_TO1 /F_OT_H /F_OT_H1
      /F_OAUTH /TO_S /TO_R /TO_R1 /bxor /ungbit /gbit /ot_rev.flip is_unit.
    eq_pures_l. eq_alloc_l ch as "Hch". eq_pures_l. eq_alloc_l mm as "Hmm". eq_pures_l.
    eq_alloc_l box as "Hbox". eq_pures_l.
    eq_pures_r. eq_alloc_r ch' as "Hch'". eq_pures_r. eq_alloc_r mm' as "Hmm'". eq_pures_r.
    eq_alloctape_r α as "Hα". eq_pures_r. eq_alloc_r rr as "Hrr". eq_pures_r.
    eq_alloc_r box' as "Hbox'". eq_pures_r.
    iDestruct (eq_pt_r_half with "Hmm'") as "[Hmm' HmmB]".
    iApply (eq_na_alloc (bool_ref ch ch') (NT .@ "ch")).
    iSplitL "Hch Hch'"; first (iNext; iExists _; iFrame). iIntros "#Ich".
    iApply (eq_na_alloc (inv_mm_lazy mm mm' α rr) (NT .@ "mm")).
    iSplitL "Hmm Hmm'"; first (iNext; iLeft; iFrame). iIntros "#Imm".
    iApply (eq_na_alloc (box_rel_gen bitv box box') (NT .@ "box")).
    iSplitL "Hbox Hbox'"; first (iNext; iLeft; iFrame). iIntros "#Ibox".
    iApply eq_value. iModIntro. rewrite /TPorts /TSPort /TPort. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done).
    iAssert (⎡(¡ θ)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hρ"; first by iApply row_le_refl.
    iSplitL "Hrun_r".
    - (* Alice *)
      iApply eq_lift_arr. iIntros (xl xr) "Hx".
      iEval (rewrite eq_lift_prod) in "Hx".
      iDestruct "Hx" as (x0l x0r x1l x1r) "(-> & -> & Hx0 & Hx1)".
      iEval (rewrite eq_lift_bool) in "Hx0". iDestruct "Hx0" as %(x0 & -> & ->).
      iEval (rewrite eq_lift_bool) in "Hx1". iDestruct "Hx1" as %(x1 & -> & ->).
      destruct x0, x1; eq_pures';
        eq_reshape_l (Store _ _); eq_reshape_r (Store _ _);
        iApply (eq_na_store_bool with "Ich"); eq_pures';
        eq_reshape_l (yrl _); eq_reshape_r (yrr _);
        (iApply (eq_call_frame_aff θ (¡ θ)%R 𝟙%T 𝟙%T emp%I with "Hρ Hrun_r [] []");
           try (intros; apply _); [by iEval (rewrite eq_lift_unit)|done|]);
        iIntros "!>" (??) "Hu _"; iEval (rewrite eq_lift_unit) in "Hu"; iDestruct "Hu" as %[-> ->];
        eq_pures';
        (* her message from the OT *)
        iApply (eq_na_open _ _ (NT .@ "mm")); try done; iFrame "Imm"; iIntros "[>H Hclose]";
        (iDestruct "H" as "[[Hmm Hmm'] | (%c & %n & %v0 & %v1 & %w & #Hmm & #Hmm' & Hrr & %Hok)]";
        [ (* Bob has not called: both diverge *)
          eq_load_l; eq_load_r; iApply eq_na_close_rule; iFrame "Hclose";
          iSplitL "Hmm Hmm'"; [iNext; iLeft; iFrame|];
          eq_pures'; eq_reshape_l (loop _); eq_reshape_r (loop _); iApply eq_loop_ctx
        | eq_load_l; eq_load_r; iApply eq_na_close_rule; iFrame "Hclose";
          iSplitL "Hrr"; [iNext; iRight; iExists _, _, _, _, _; by iFrame "Hmm Hmm' Hrr"|];
          eq_pures'; eq_reshape_r (mask_body _ _);
          iApply (eq_mask_lazy with "Imm Hmm Hmm'"); iIntros (r [-> ->]);
          destruct r, c; eq_pures';
          eq_reshape_l (Store _ _); eq_reshape_r (Store _ _);
          (iApply (eq_na_store_box with "Ibox"); first by eexists); eq_pures';
          eq_reshape_l (lkl _); eq_reshape_r (lkr _);
          (iApply (eq_call_frame θ (¡ θ)%R 𝔹%T 𝟙%T emp%I with "Hρ Hleak [] []");
             try (intros; apply _); [iApply eq_bool|done|]);
          iIntros "!>" (??) "Hu _"; by iApply eq_value ]).
    - (* Bob: his flip on the left, the tape on the right *)
      iApply eq_lift_arr. iIntros (cvl cvr) "Hc".
      iEval (rewrite eq_lift_bool) in "Hc". iDestruct "Hc" as %(c & -> & ->).
      eq_pures'. eq_focus_l (rand #_)%E. iApply eq_couple_rand_tape; first done.
      iFrame "Hα". iIntros (n Hn) "Hα".
      destruct c, n as [|[|n]]; try lia; eq_pures';
        (* his call: the OT stores his messages, the tape goes into the invariant *)
        iApply (eq_na_open _ _ (NT .@ "mm")); try done; iFrame "Imm"; iIntros "[>H Hclose]";
        (iDestruct "H" as "[[Hmm Hmm'] | (% & % & % & % & % & _ & #Hmm' & _)]";
           [|by iDestruct (eq_pt_r_agree with "HmmB Hmm'") as %?]);
        iDestruct (eq_pt_r_half with "[$Hmm' $HmmB]") as "Hmm'";
        eq_store_l; eq_store_r;
        iMod (eq_pt_l_persist with "Hmm") as "#Hmm"; iMod (eq_pt_r_persist with "Hmm'") as "#Hmm'";
        iApply eq_na_close_rule; iFrame "Hclose";
        (iSplitL "Hα Hrr";
           [iNext; iRight; iExists _, _, _, _, _; iFrame "Hmm Hmm'";
            iSplitL; [iLeft; iFrame|iPureIntro; solve_lazy_ok]|]);
        eq_pures';
        eq_reshape_l (ysl _); eq_reshape_r (ysr _);
        (iApply (eq_call_frame_aff θ (¡ θ)%R 𝟙%T 𝟙%T emp%I with "Hρ Hrun_s [] []");
           try (intros; apply _); [by iEval (rewrite eq_lift_unit)|done|]);
        iIntros "!>" (??) "Hu _"; iEval (rewrite eq_lift_unit) in "Hu"; iDestruct "Hu" as %[-> ->];
        eq_pures';
        eq_reshape_l (Load _); eq_reshape_r (Load _);
        iApply (eq_na_load_bool with "Ich");
        (iIntros ([]); eq_pures'; [|eq_reshape_l (loop _); eq_reshape_r (loop _); iApply eq_loop_ctx]);
        (* the draw: Bob's flip *)
        eq_reshape_r (mask_body _ _);
        iApply (eq_mask_lazy with "Imm Hmm Hmm'"); iIntros (r [Hr _]);
        rewrite ?gbv_false ?gb_true in Hr; apply gb_val_inj in Hr; subst r;
        eq_pures';
        (* Alice's message *)
        iLöb as "IH";
        eq_reshape_l (dll _); eq_reshape_r (dlr _);
        (iApply (eq_call_frame θ (¡ θ)%R 𝟙%T 𝟙%T emp%I with "Hρ Hdeliver [] []");
           try (intros; apply _); [by iEval (rewrite eq_lift_unit)|done|]);
        iIntros "!>" (??) "Hu _"; iEval (rewrite eq_lift_unit) in "Hu"; iDestruct "Hu" as %[-> ->];
        eq_pures';
        eq_reshape_l (Load _); eq_reshape_r (Load _);
        iApply (eq_na_load_box with "Ibox"); iIntros (w) "%Hw";
        (destruct Hw as [->|(? & ([] & ->) & ->)];
           [eq_pures_lr; iApply "IH"|eq_pures'; iApply eq_value; iModIntro; iApply eq_bool..]).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Step 2: the coupling with the dummy run.                           *)
  (* ---------------------------------------------------------------- *)

  (* Alice's message, [x0 ⊕ r ⊕ (s ∧ c)] for [s = x0 ⊕ x1]: the
     channel's content on both sides, and the dummy Bob's mask. *)
  Definition tmsg (x0 x1 r c : bool) : bool := xorb x0 (xorb r (xorb x0 x1 && c)).

  (* The invariants: one for each location that one party writes once
     (the OT's [ch] and [mm], the channel's [box]) and one for the mask,
     either not yet written on both sides or written with related values.
     The writer proves it has not written yet with half of the right-hand
     points-to ([eq_pt_r_half]). *)

  (* Alice has chosen in the OT; then her bits are recorded. *)
  Definition inv_ch (ch ch' xs : loc) : iPropD Σ :=
    (ch ↦ₗ #false ∗ ch' ↦ᵣ{DfracOwn (1/2)} #false) ∨
    (ch ↦ₗ□ #true ∗ ch' ↦ᵣ□ #true ∗ ∃ x0 x1 : bool, xs ↦ᵣ□ SOMEV (#x0, #x1)%V).

  (* Bob has called the OT, with his choice [c]; the dummy Bob's is
     [false]. *)
  Definition inv_mm (mm mm' : loc) : iPropD Σ :=
    (mm ↦ₗ NONEV ∗ mm' ↦ᵣ{DfracOwn (1/2)} NONEV) ∨
    (∃ c : bool, mm ↦ₗ□ SOMEV #c ∗ mm' ↦ᵣ□ SOMEV #false).

  (* The masks: not yet drawn, with both tapes empty, or drawn, Bob's [r]
     and the dummy Bob's [ρ = tmsg x0 x1 r c]. *)
  Definition inv_mask (α α' rr rr' mm xs : loc) : iPropD Σ :=
    (rr ↦ₗ NONEV ∗ rr' ↦ᵣ NONEV ∗ α ↪ₗN (1; []) ∗ α' ↪ᵣN (1; [])) ∨
    (∃ x0 x1 c r ρ : bool, xs ↦ᵣ□ SOMEV (#x0, #x1)%V ∗ mm ↦ₗ□ SOMEV #c ∗
       rr ↦ₗ□ SOMEV #r ∗ rr' ↦ᵣ□ SOMEV #ρ ∗ ⌜ρ = tmsg x0 x1 r c⌝).

  (* Alice's message [m], the same on both sides. *)
  Definition inv_box (box box' xs mm rr : loc) : iPropD Σ :=
    (box ↦ₗ NONEV ∗ box' ↦ᵣ{DfracOwn (1/2)} NONEV) ∨
    (∃ x0 x1 c r m : bool, xs ↦ᵣ□ SOMEV (#x0, #x1)%V ∗ mm ↦ₗ□ SOMEV #c ∗
       rr ↦ₗ□ SOMEV #r ∗ box ↦ₗ□ SOMEV #m ∗ box' ↦ᵣ□ SOMEV #m ∗ ⌜m = tmsg x0 x1 r c⌝).

  (* The draw of both masks, at the same point on both sides, once
     Alice's bits and Bob's choice are known: the tapes are coupled along
     [ρ = r ⊕ x0 ⊕ (s ∧ c)]. *)
  Lemma eq_mask_dummy α α' rr rr' mm xs (x0 x1 c : bool) Kl Kr X R :
    ⊢ eq_na_inv (NT .@ "rr") (inv_mask α α' rr rr' mm xs) -∗
    xs ↦ᵣ□ SOMEV (#x0, #x1)%V -∗ mm ↦ₗ□ SOMEV #c -∗
    (∀ r : bool, rr ↦ₗ□ SOMEV #r -∗ EQ fill Kl #r ≈ fill Kr #(tmsg x0 x1 r c) <|X|> {{ R }}) -∗
    EQ fill Kl (mask_body α rr) ≈ fill Kr (mask_body α' rr') <|X|> {{ R }}.
  Proof.
    iIntros "#Imask #Hxs #Hmm Hk". rewrite /mask_body.
    iApply (eq_na_open _ _ (NT .@ "rr")); first done. iFrame "Imask". iIntros "[>H Hclose]".
    iDestruct "H" as "[(Hrr & Hrr' & Hα & Hα') |
                        (%y0 & %y1 & %c' & %r & %ρ & #Hxs' & #Hmm' & #Hrr & #Hrr' & %Hρ)]".
    - (* the first draw *)
      eq_load_l. eq_load_r. rewrite !fill_app /=. eq_pures'.
      iApply (eq_couple_tapes_bij _ _ (bmask (xorb x0 (xorb x0 x1 && c)))); first by apply bmask_lt.
      iFrame "Hα Hα'". iIntros (k Hk) "[Hα Hα']".
      eq_rand_l as "_". eq_rand_r as "_".
      assert (k = 0%nat ∨ k = 1%nat)%type as [-> | ->] by lia; destruct x0, x1, c;
        (simpl; rewrite !fill_app /=; eq_pures'; eq_store_l; eq_store_r; rewrite !fill_app /=;
         iMod (eq_pt_l_persist with "Hrr") as "#Hrr"; iMod (eq_pt_r_persist with "Hrr'") as "#Hrr'";
         iApply eq_na_close_rule; iFrame "Hclose";
         (iSplitR; [iNext; iRight; iExists _, _, _, _, _; by iFrame "Hxs Hmm Hrr Hrr'"|]);
         eq_pures'; by iApply "Hk").
    - (* already drawn *)
      iDestruct (eq_pt_r_agree with "Hxs Hxs'") as %?.
      iDestruct (eq_pt_l_agree with "Hmm Hmm'") as %?. simplify_eq.
      eq_load_l. eq_load_r. rewrite !fill_app /=. iApply eq_na_close_rule. iFrame "Hclose".
      iSplitR.
      { iNext. iRight. iExists _, _, _, _, _. by iFrame "Hxs Hmm Hrr Hrr'". }
      eq_pures'. by iApply "Hk".
  Qed.

  (* Both sides draw their masks at the same point ([eq_mask_dummy]):
     Alice reading her OT message, or Bob resuming with Alice's choice
     made.  Then the dummy Alice sends Alice's message, and Bob's output
     is the functionality's. *)
  Lemma hyb1_dummy_TO_H_EQ :
    ⊢ EQ HYB1_TO_H ≈ (F_TO_H ⊳ (DUMMY_TO ⊳ HYB1_TO_H))%md
        <|iLblSig_to_iLblThy (⊥ : sem_row Σ)|> {{ ⟪ Mod TOHNet TPorts ⟫ }}.
  Proof.
    iApply eq_value. iModIntro. rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /TOHNet /OTHAdv /LNet. iEval (rewrite eq_lift_prod) in "Hadv".
    iDestruct "Hadv" as (otl otr nl nr) "(-> & -> & Hot & Hnet)".
    iEval (rewrite eq_lift_prod) in "Hnet".
    iDestruct "Hnet" as (lkl lkr dll dlr) "(-> & -> & #Hleak & #Hdeliver)".
    iEval (rewrite eq_lift_prod) in "Hot".
    iDestruct "Hot" as (ysl ysr yrl yrr) "(-> & -> & Hrun_s & Hrun_r)".
    rewrite /HYB1_TO_H /comp_op /tens_op /PARTIES_TO1 /F_OT_H1 /F_OAUTH
      /F_TO_H /DUMMY_TO /TO_S /TO_R1 /bxor /ungbit /gbit is_unit.
    eq_pures_l. eq_alloc_l ch as "Hch". eq_pures_l. eq_alloc_l mm as "Hmm". eq_pures_l.
    eq_alloctape_l α as "Hα". eq_pures_l. eq_alloc_l rr as "Hrr". eq_pures_l.
    eq_alloc_l box as "Hbox". eq_pures_l.
    eq_pures_r. eq_alloc_r ch' as "Hch'". eq_pures_r. eq_alloc_r mm' as "Hmm'". eq_pures_r.
    eq_alloctape_r α' as "Hα'". eq_pures_r. eq_alloc_r rr' as "Hrr'". eq_pures_r.
    eq_alloc_r box' as "Hbox'". eq_pures_r. eq_alloc_r xs as "Hxs". eq_pures_r.
    iDestruct (eq_pt_r_half with "Hch'") as "[Hch' HchA]".
    iDestruct (eq_pt_r_half with "Hmm'") as "[Hmm' HmmB]".
    iDestruct (eq_pt_r_half with "Hbox'") as "[Hbox' HboxA]".
    iApply (eq_na_alloc (inv_ch ch ch' xs) (NT .@ "ch")).
    iSplitL "Hch Hch'"; first (iNext; iLeft; iFrame). iIntros "#Ich".
    iApply (eq_na_alloc (inv_mm mm mm') (NT .@ "mm")).
    iSplitL "Hmm Hmm'"; first (iNext; iLeft; iFrame). iIntros "#Imm".
    iApply (eq_na_alloc (inv_mask α α' rr rr' mm xs) (NT .@ "rr")).
    iSplitL "Hrr Hrr' Hα Hα'"; first (iNext; iLeft; iFrame). iIntros "#Imask".
    iApply (eq_na_alloc (inv_box box box' xs mm rr) (NT .@ "box")).
    iSplitL "Hbox Hbox'"; first (iNext; iLeft; iFrame). iIntros "#Ibox".
    iApply eq_value. iModIntro. rewrite /TPorts /TSPort /TPort. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done).
    iAssert (⎡(¡ θ)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hρ"; first by iApply row_le_refl.
    iSplitL "HchA HboxA Hxs Hrun_r".
    - (* Alice: her bits; the dummy Alice's are [(false, false)] *)
      iApply eq_lift_arr. iIntros (xl xr) "Hx".
      iEval (rewrite eq_lift_prod) in "Hx".
      iDestruct "Hx" as (x0l x0r x1l x1r) "(-> & -> & Hx0 & Hx1)".
      iEval (rewrite eq_lift_bool) in "Hx0". iDestruct "Hx0" as %(x0 & -> & ->).
      iEval (rewrite eq_lift_bool) in "Hx1". iDestruct "Hx1" as %(x1 & -> & ->).
      destruct x0, x1; (eq_pures';
        (* the functionality records her bits *)
        eq_store_r; iMod (eq_pt_r_persist with "Hxs") as "#Hxs"; eq_pures';
        (* her OT choice *)
        iApply (eq_na_open _ _ (NT .@ "ch")); try done; iFrame "Ich"; iIntros "[>H Hclose]";
        (iDestruct "H" as "[[Hch Hch'] | (_ & #Hch' & _)]";
           [|by iDestruct (eq_pt_r_agree with "HchA Hch'") as %?]);
        iDestruct (eq_pt_r_half with "[$Hch' $HchA]") as "Hch'";
        eq_store_l; eq_store_r;
        iMod (eq_pt_l_persist with "Hch") as "#Hch"; iMod (eq_pt_r_persist with "Hch'") as "#Hch'";
        iApply eq_na_close_rule; iFrame "Hclose";
        (iSplitR; [iNext; iRight; iFrame "Hch Hch'"; iExists _, _; iFrame "Hxs"|]);
        eq_pures';
        (* the OT runs her *)
        eq_reshape_l (yrl _); eq_reshape_r (yrr _);
        (iApply (eq_call_frame_aff θ (¡ θ)%R 𝟙%T 𝟙%T (box' ↦ᵣ{DfracOwn (1/2)} NONEV)%I
                   with "Hρ Hrun_r [] HboxA");
           try (intros; apply _); [by iEval (rewrite eq_lift_unit)|]);
        iIntros "!>" (??) "Hu HboxA"; iEval (rewrite eq_lift_unit) in "Hu";
        iDestruct "Hu" as %[-> ->];
        eq_pures';
        (* her OT message *)
        iApply (eq_na_open _ _ (NT .@ "mm")); try done; iFrame "Imm"; iIntros "[>H Hclose]";
        (iDestruct "H" as "[[Hmm Hmm'] | (%c & #Hmm & #Hmm')]";
        [ (* Bob has not called: both diverge *)
          eq_load_l; eq_load_r; iApply eq_na_close_rule; iFrame "Hclose";
          iSplitL "Hmm Hmm'"; [iNext; iLeft; iFrame|];
          eq_pures'; eq_reshape_l (loop _); eq_reshape_r (loop _); iApply eq_loop_ctx
        | eq_load_l; eq_load_r; iApply eq_na_close_rule; iFrame "Hclose";
          iSplitR; [iNext; iRight; iExists _; by iFrame "Hmm Hmm'"|];
          eq_pures';
          (* the draw *)
          eq_reshape_l (mask_body _ _); eq_reshape_r (mask_body _ _);
          iApply (eq_mask_dummy with "Imask Hxs Hmm"); iIntros (r) "#Hrr";
          destruct r, c; cbn [tmsg xorb andb negb]; eq_pures'; rewrite ?bd_gg ?bd_1g;
          (* her message *)
          iApply (eq_na_open _ _ (NT .@ "box")); try done; iFrame "Ibox"; iIntros "[>H Hclose]";
          (iDestruct "H" as "[[Hbox Hbox'] | (% & % & % & % & % & _ & _ & _ & _ & #Hbox' & _)]";
             [|by iDestruct (eq_pt_r_agree with "HboxA Hbox'") as %?]);
          iDestruct (eq_pt_r_half with "[$Hbox' $HboxA]") as "Hbox'";
          eq_store_l; eq_store_r;
          iMod (eq_pt_l_persist with "Hbox") as "#Hbox"; iMod (eq_pt_r_persist with "Hbox'") as "#Hbox'";
          iApply eq_na_close_rule; iFrame "Hclose";
          (iSplitR; [iNext; iRight; iExists _, _, _, _, _; by iFrame "Hxs Hmm Hrr Hbox Hbox'"|]);
          eq_pures';
          eq_reshape_l (lkl _); eq_reshape_r (lkr _);
          (iApply (eq_call_frame θ (¡ θ)%R 𝔹%T 𝟙%T emp%I with "Hρ Hleak [] []");
             try (intros; apply _); [iApply eq_bool|done|]);
          iIntros "!>" (??) "Hu _"; by iApply eq_value ])).
    - (* Bob: his choice; the dummy Bob's is [false] *)
      iApply eq_lift_arr. iIntros (cvl cvr) "Hc".
      iEval (rewrite eq_lift_bool) in "Hc". iDestruct "Hc" as %(c & -> & ->).
      eq_pures'.
      (* his call: the OT records his choice *)
      iApply (eq_na_open _ _ (NT .@ "mm")); first done. iFrame "Imm". iIntros "[>H Hclose]".
      iDestruct "H" as "[[Hmm Hmm'] | (% & _ & #Hmm')]";
        last by iDestruct (eq_pt_r_agree with "HmmB Hmm'") as %?.
      iDestruct (eq_pt_r_half with "[$Hmm' $HmmB]") as "Hmm'".
      eq_store_l. eq_store_r.
      iMod (eq_pt_l_persist with "Hmm") as "#Hmm". iMod (eq_pt_r_persist with "Hmm'") as "#Hmm'".
      iApply eq_na_close_rule. iFrame "Hclose".
      iSplitR; first (iNext; iRight; iExists _; iFrame "Hmm Hmm'").
      eq_pures'.
      (* the OT runs him *)
      eq_reshape_l (ysl _). eq_reshape_r (ysr _).
      iApply (eq_call_frame_aff θ (¡ θ)%R 𝟙%T 𝟙%T emp%I with "Hρ Hrun_s [] []");
        try (intros; apply _); [by iEval (rewrite eq_lift_unit)|done|].
      iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
      eq_pures'.
      iApply (eq_na_open _ _ (NT .@ "ch")); first done. iFrame "Ich". iIntros "[>H Hclose]".
      iDestruct "H" as "[[Hch Hch'] | (#Hch & #Hch' & %x0 & %x1 & #Hxs)]".
      { (* Alice has not chosen: both diverge *)
        eq_load_l. eq_load_r. iApply eq_na_close_rule. iFrame "Hclose".
        iSplitL "Hch Hch'"; first (iNext; iLeft; iFrame).
        eq_pures'. eq_reshape_l (loop _). eq_reshape_r (loop _). iApply eq_loop_ctx. }
      eq_load_l. eq_load_r. iApply eq_na_close_rule. iFrame "Hclose".
      iSplitR; first (iNext; iRight; iFrame "Hch Hch'"; iExists _, _; iFrame "Hxs").
      eq_pures'.
      (* the draw *)
      eq_reshape_l (mask_body _ _). eq_reshape_r (mask_body _ _).
      iApply (eq_mask_dummy with "Imask Hxs Hmm"). iIntros (r) "#Hrr".
      eq_pures'.
      (* Alice's message *)
      iLöb as "IH".
      eq_reshape_l (dll _). eq_reshape_r (dlr _).
      iApply (eq_call_frame θ (¡ θ)%R 𝟙%T 𝟙%T emp%I with "Hρ Hdeliver [] []");
        try (intros; apply _); [by iEval (rewrite eq_lift_unit)|done|].
      iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
      eq_pures'.
      iApply (eq_na_open _ _ (NT .@ "box")); first done. iFrame "Ibox". iIntros "[>H Hclose]".
      iDestruct "H" as "[[Hbox Hbox'] |
                          (%y0 & %y1 & %c' & %r' & %m & #Hxs2 & #Hmm2 & #Hrr2 & #Hbox & #Hbox' & %Hm)]".
      + (* not yet *)
        eq_load_l. eq_load_r. iApply eq_na_close_rule. iFrame "Hclose".
        iSplitL "Hbox Hbox'"; first (iNext; iLeft; iFrame).
        eq_pures_lr. try (try eq_pures_l). try (try eq_pures_r). iApply "IH".
      + (* Bob unmasks her message *)
        iDestruct (eq_pt_r_agree with "Hxs Hxs2") as %?.
        iDestruct (eq_pt_l_agree with "Hmm Hmm2") as %?.
        iDestruct (eq_pt_l_agree with "Hrr Hrr2") as %?. simplify_eq.
        eq_load_l. eq_load_r. iApply eq_na_close_rule. iFrame "Hclose".
        iSplitR.
        { iNext. iRight. iExists _, _, _, _, _. by iFrame "Hxs2 Hmm2 Hrr2 Hbox Hbox'". }
        destruct y0, y1, c', r'; cbn [tmsg xorb andb negb]; eq_pures'; eq_load_r; eq_pures';
          iApply eq_value; iModIntro; iApply eq_bool.
  Qed.

End ot_rev_eq.

Section ot_rev_security.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  Context `{Hpre : probblazeRGpreS Σ}.
  Context {G : ∀ `{!probblazeRGS Σ}, clutch_group}.

  (* Under the functionality and the dummy inputs. *)
  Lemma under_dummy_to_adv (A e e' : val) :
    (advantage A (F_TO_H ⊳ (DUMMY_TO ⊳ e))%md (F_TO_H ⊳ (DUMMY_TO ⊳ e'))%md #true
       <= advantage (DENV_TO_H A) e e' #true)%R.
  Proof.
    etrans; first apply (advantage_pure_l_rev _ [] (comp_app F_TO_H (DUMMY_TO ⊳ e)%md) _ _);
      [done|apply comp_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [] _ (comp_app F_TO_H (DUMMY_TO ⊳ e')%md) _);
      [done|apply comp_app_pure|].
    etrans; first apply (advantage_reduction_ctx A [AppRCtx (comp_app F_TO_H)]).
    { done. }
    { intros vs w Hw. simpl. by rewrite Hw. }
    etrans; first apply (advantage_pure_l_rev _ [] (comp_app DUMMY_TO e) _ _);
      [done|apply comp_app_pure|].
    etrans; first apply (advantage_pure_r_rev _ [] _ (comp_app DUMMY_TO e') _);
      [done|apply comp_app_pure|].
    etrans; first apply (advantage_reduction_ctx _ [AppRCtx (comp_app DUMMY_TO)]).
    { done. }
    { intros vs w Hw. simpl. by rewrite Hw. }
    apply Rle_refl.
  Qed.

  (* [HYB_TO_H] to [HYB1_TO_H] (eager against lazy mask), to
     [F_TO_H ⊳ (DUMMY_TO ⊳ HYB1_TO_H)] (the coupling), and back to
     [IDEAL_TO_H = F_TO_H ⊳ (DUMMY_TO ⊳ HYB_TO_H)] by the first step again,
     under the functionality and the dummy inputs. *)
  Theorem to_h_security : to_h_secure.
  Proof.
    intros A HA.
    assert (∀ `{probblazeRGS Σ},
              ⊢ sem_val_typed (DENV_TO_H A) (DENV_TO_H A) (Mod TOHNet TPorts → 𝔹)%T) as HAd.
    { intros HRGS. rewrite /DENV_TO_H.
      iApply env_under_typed; [iApply env_under_typed; [iApply HA|]|].
      - iApply F_TO_H_typed.
      - iApply DUMMY_TO_typed. }
    rewrite /IDEAL_TO_H /S_TO_H.
    apply (advantage_triangle _ _ HYB1_TO_H _ _ 0 0); last lra.
    { apply (advantage_zero _ _ _ _ (λ H : probblazeRGS Σ, Mod TOHNet TPorts)); [done|..];
        intros HRGS; [apply (EQ_sem_typed _ _ ⊥ _ hyb_hyb1_TO_H_EQ Fwd)
                     |apply (EQ_sem_typed _ _ ⊥ _ hyb_hyb1_TO_H_EQ Bwd)]. }
    apply (advantage_triangle _ _ (F_TO_H ⊳ (DUMMY_TO ⊳ HYB1_TO_H))%md _ _ 0 0); last lra.
    { apply (advantage_zero _ _ _ _ (λ H : probblazeRGS Σ, Mod TOHNet TPorts)); [done|..];
        intros HRGS; [apply (EQ_sem_typed _ _ ⊥ _ hyb1_dummy_TO_H_EQ Fwd)
                     |apply (EQ_sem_typed _ _ ⊥ _ hyb1_dummy_TO_H_EQ Bwd)]. }
    etrans; first apply under_dummy_to_adv.
    rewrite (advantage.advantage_sym (DENV_TO_H A)).
    apply (advantage_zero _ _ _ _ (λ H : probblazeRGS Σ, Mod TOHNet TPorts)); [done|..];
      intros HRGS; [apply (EQ_sem_typed _ _ ⊥ _ hyb_hyb1_TO_H_EQ Fwd)
                   |apply (EQ_sem_typed _ _ ⊥ _ hyb_hyb1_TO_H_EQ Bwd)].
  Qed.

End ot_rev_security.
