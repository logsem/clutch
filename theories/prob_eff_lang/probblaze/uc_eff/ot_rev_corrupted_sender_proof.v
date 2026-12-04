(* Oblivious transfer reversal with the sender (Alice) corrupted is
   perfect.

   Bob on the ideal OT, [HYB_TO_S = TO_R ⊳ (F_OT_R ⊗ id)], is related to
   the ideal transfer with the simulator, [IDEAL_TO_S = F_TO_S ⊳ S_TO_S],
   in two steps, through the proof-only world [HYB1_TO_S]:

   - [hyb_hyb1_TO_S_EQ]: Bob samples his mask [r] before the OT asks
     Alice for her choice [s]; [HYB1_TO_S] reads [r] from a tape after
     [choose].  The sample is coupled with the tape and the tape carried
     across the one-shot call [choose].
   - [hyb1_ideal_TO_S_EQ]: [HYB1_TO_S] and the simulator, which runs Bob on
     the choice [false] after [choose], line up call for call.  The tape
     is coupled with the dummy Bob's mask [ρ] along [ρ = r ⊕ (s ∧ c)],
     now that [s] is known.

   One step cannot do both: the bijection depends on [s], unknown when
   Bob samples in [HYB_TO_S].  [to_s_security] chains the two by the
   triangle inequality. *)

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
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules auth ot ot_corrupted_receiver ot_rev ot_rev_corrupted_sender.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".

Section ot_rev_corrupted_sender_hyb.
  Context {vg : val_group}.
  Context {cg : clutch_group_struct}.
  Context {vgg : @val_group_generator vg}.

  (* Proof-only intermediate world: [HYB_TO_S] with Bob's mask [r] read
     from a tape after the OT has asked Alice for her choice [s], and the
     OT's sender port fused into Bob. *)
  Definition HYB1_TO_S : val :=
    λ: "adv",
      let, ("ot", "recv") := "adv" in
      let, ("choose", "output") := "ot" in
      λ: "c",
        let: "α" := alloc #1 in
        let: "s" := "choose" #()%V in
        let: "r" := (rand("α") #1) = #1 in
        "output" (if: "s" then gbit (bxor "r" "c") else gbit "r");;
        let: "m" := "recv" #()%V in
        bxor "m" "r".

End ot_rev_corrupted_sender_hyb.

Section ot_rev_corrupted_sender_eq.
  Context `{!probblazeRGS Σ}.
  Context {vg : val_group}.
  Context {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)}.
  Context {vgg : @val_group_generator vg}.
  #[local] Open Scope bi_scope.

  (* The common tail of both steps: Alice's OT output (a group element
     whose value is concrete), her message [m], and Bob's output. *)
  Local Ltac output_recv θ ol or rl rr :=
    eq_reshape_l (ol _); eq_reshape_r (or _);
    (iApply (eq_call_frame_aff θ (¡ θ)%R 𝔾%T 𝟙%T emp%I with "Hρ Houtput [] []");
       try (intros; apply _); [by iApply eq_group_val|done|]);
    iIntros "!>" (??) "Hu _"; iEval (rewrite eq_lift_unit) in "Hu"; iDestruct "Hu" as %[-> ->];
    eq_pures'; eq_reshape_l (rl _); eq_reshape_r (rr _);
    (iApply (eq_call_frame θ (¡ θ)%R 𝟙%T 𝔹%T emp%I with "Hρ Hrecv [] []");
       try (intros; apply _); [by iEval (rewrite eq_lift_unit)|done|]);
    iIntros "!>" (??) "Hm _"; iEval (rewrite eq_lift_bool) in "Hm";
    iDestruct "Hm" as %([] & -> & ->);
    eq_pures'; iApply eq_value; iApply eq_bool.

  (* Bob's sample moves past [choose]: it is coupled with the tape [α] of
     [HYB1_TO_S], which is carried across the one-shot call in the
     frame. *)
  Lemma hyb_hyb1_TO_S_EQ :
    ⊢ EQ HYB_TO_S ≈ HYB1_TO_S <|iLblSig_to_iLblThy (⊥ : sem_row Σ)|>
        {{ ⟪ Mod (IProd OTAdv ARecv) TPort ⟫ }}.
  Proof.
    iApply eq_value. iModIntro. rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /IProd /OTAdv /ARecv. iEval (rewrite eq_lift_prod) in "Hadv".
    iDestruct "Hadv" as (otl otr rl rr) "(-> & -> & Hot & #Hrecv)".
    iEval (rewrite eq_lift_prod) in "Hot".
    iDestruct "Hot" as (cl cr ol or) "(-> & -> & Hchoose & Houtput)".
    rewrite /HYB1_TO_S /HYB_TO_S /comp_op /tens_op /id_mod /TO_R /F_OT_R
      /ot_rev.flip /bxor /gbit is_unit.
    eq_pures_l. eq_pures_r.

    (* Bob's port. *)
    iApply eq_value. iModIntro. rewrite /TPort. iApply eq_lift_arr. iIntros (cvl cvr) "Hc".
    iEval (rewrite eq_lift_bool) in "Hc". iDestruct "Hc" as %(c & -> & ->).
    iAssert (⎡(¡ θ)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hρ"; first by iApply row_le_refl.
    eq_pures_l. eq_pures_r.

    (* Bob's mask [r] on the left, the tape on the right. *)
    eq_alloctape_r α as "Hα". eq_pures_r.
    eq_focus_l (rand #_)%E. iApply eq_couple_rand_tape; first done.
    iFrame "Hα". iIntros (n Hn) "Hα".
    (* Alice's OT choice [s], with the tape in the frame; then the tape is
       read. *)
    destruct c, n as [|[|n]]; try lia; eq_pures'; eq_reshape_l (cl _); eq_reshape_r (cr _);
      (iApply (eq_call_frame_aff θ (¡ θ)%R 𝟙%T 𝔹%T (⟪ 𝔾 -{ ¡ θ }-∘ 𝟙 ⟫ ol or ∗ α ↪ᵣN (1; [_]))%I
                with "Hρ Hchoose [] [$Houtput $Hα]");
         try (intros; apply _); first by iEval (rewrite eq_lift_unit));
      iIntros "!>" (svl svr) "Hs [Houtput Hα]";
      iEval (rewrite eq_lift_bool) in "Hs"; iDestruct "Hs" as %(s & -> & ->);
      eq_pures'; eq_rand_r as "_"; destruct s; eq_pures';
      output_recv θ ol or rl rr.
  Qed.

  (* With Alice's choice [s] known, the tape is coupled with the dummy
     Bob's mask [ρ] along [ρ = r ⊕ (s ∧ c)]. *)
  Lemma hyb1_ideal_TO_S_EQ :
    ⊢ EQ HYB1_TO_S ≈ IDEAL_TO_S <|iLblSig_to_iLblThy (⊥ : sem_row Σ)|>
        {{ ⟪ Mod (IProd OTAdv ARecv) TPort ⟫ }}.
  Proof.
    iApply eq_value. iModIntro. rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /IProd /OTAdv /ARecv. iEval (rewrite eq_lift_prod) in "Hadv".
    iDestruct "Hadv" as (otl otr rl rr) "(-> & -> & Hot & #Hrecv)".
    iEval (rewrite eq_lift_prod) in "Hot".
    iDestruct "Hot" as (cl cr ol or) "(-> & -> & Hchoose & Houtput)".
    rewrite /HYB1_TO_S /IDEAL_TO_S /F_TO_S /S_TO_S /HYB_TO_S /comp_op /tens_op /id_mod /TO_R
      /F_OT_R /ot_rev.flip /bxor /gbit is_unit.
    eq_pures_l. eq_pures_r.

    (* Bob's port. *)
    iApply eq_value. iModIntro. rewrite /TPort. iApply eq_lift_arr. iIntros (cvl cvr) "Hc".
    iEval (rewrite eq_lift_bool) in "Hc". iDestruct "Hc" as %(c & -> & ->).
    iAssert (⎡(¡ θ)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hρ"; first by iApply row_le_refl.
    eq_pures_l. eq_pures_r.

    (* Alice's OT choice [s], with the empty tape in the frame; on the
       right the simulator replays it to the dummy Bob's OT. *)
    eq_alloctape_l α as "Hα". eq_pures'. eq_reshape_l (cl _). eq_reshape_r (cr _).
    iApply (eq_call_frame_aff θ (¡ θ)%R 𝟙%T 𝔹%T (⟪ 𝔾 -{ ¡ θ }-∘ 𝟙 ⟫ ol or ∗ α ↪ₗN (1; []))%I
              with "Hρ Hchoose [] [$Houtput $Hα]");
      try (intros; apply _); first by iEval (rewrite eq_lift_unit).
    iIntros "!>" (svl svr) "Hs [Houtput Hα]".
    iEval (rewrite eq_lift_bool) in "Hs". iDestruct "Hs" as %(s & -> & ->).
    eq_pures'.

    (* The tape against the dummy Bob's [ρ]. *)
    eq_focus_r (rand #_)%E.
    iApply (eq_couple_tape_rand_bij _ _ (bmask (s && c))); [by apply bmask_lt|done|].
    iFrame "Hα". iIntros (k Hk) "Hα". eq_rand_l as "_".
    destruct s, c, k as [|[|k]]; try lia; eq_pures'; output_recv θ ol or rl rr.
  Qed.

End ot_rev_corrupted_sender_eq.

Section ot_rev_corrupted_sender_security.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  Context `{Hpre : probblazeRGpreS Σ}.
  Context {G : ∀ `{!probblazeRGS Σ}, clutch_group}.

  Theorem to_s_security : to_s_secure.
  Proof.
    intros A HA.
    apply (advantage_triangle _ _ HYB1_TO_S _ _ 0 0); last lra;
      (apply (advantage_zero _ _ _ _ (λ H : probblazeRGS Σ, Mod (IProd OTAdv ARecv) TPort));
       [done|..]); intros HRGS.
    - apply (EQ_sem_typed _ _ ⊥ _ hyb_hyb1_TO_S_EQ Fwd).
    - apply (EQ_sem_typed _ _ ⊥ _ hyb_hyb1_TO_S_EQ Bwd).
    - apply (EQ_sem_typed _ _ ⊥ _ hyb1_ideal_TO_S_EQ Fwd).
    - apply (EQ_sem_typed _ _ ⊥ _ hyb1_ideal_TO_S_EQ Bwd).
  Qed.

End ot_rev_corrupted_sender_security.
