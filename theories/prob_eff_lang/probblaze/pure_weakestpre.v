From clutch.prob_eff_lang.probblaze Require Import primitive_laws.
From iris.proofmode Require Import base proofmode.
From clutch.prob_eff_lang.probblaze Require Import syntax semantics notation class_instances logic.

(** * Determinism of pure reduction *)

Lemma pure_step_det_val (e a b : expr) :
  pure_step e a → pure_step e b → a = b.
Proof.
  intros Ha Hb.
  set (σ := @inhabitant state state_inhabited).
  pose proof (pure_step_det _ _ Ha σ) as H1.
  pose proof (pure_step_det _ _ Hb σ) as H2.
  destruct (decide (a = b)) as [Heq | Hne]; first done.
  exfalso.
  assert ((a, σ) ≠ (b, σ)) as Hpair.
  { intros Hcontra. apply Hne. by inversion Hcontra. }
  pose proof (pmf_1_not_eq (language.prim_step e σ)
                (a, σ) (b, σ) Hpair H1) as H0.
  rewrite H0 in H2. lra.
Qed.

Lemma val_no_pure_step (w : val) (y : expr) : pure_step (of_val w) y → False.
Proof.
  intros Hstep.
  pose proof (pure_step_det _ _ Hstep (@inhabitant state state_inhabited))
    as Hp.
  assert (language.prim_step (of_val w) (@inhabitant state state_inhabited)
            (y, @inhabitant state state_inhabited) > 0) as Hgt.
  { rewrite Hp. lra. }
  pose proof (val_prim_stuck _ _ _ Hgt) as Hnone.
  rewrite to_of_val in Hnone. done.
Qed.

Lemma nsteps_pure_step_det (n m : nat) (e : expr) (v v' : val) :
  nsteps pure_step n e (of_val v) → nsteps pure_step m e (of_val v') →
  v = v'.
Proof.
  revert m e v v'.
  induction n as [|n IHn]; intros m e v v' Hn Hm.
  - inversion Hn; subst.
    destruct m as [|m].
    + inversion Hm; subst. by apply (inj of_val).
    + inversion Hm as [|m' x y z Hstep Hrest]; subst.
      exfalso. by eapply val_no_pure_step.
  - inversion Hn as [|n0 x0 y0 z0 Hstep1 Hrest1]; subst.
    destruct m as [|m].
    + inversion Hm; subst.
      exfalso. by eapply val_no_pure_step.
    + inversion Hm as [|m0 x1 y1 z1 Hstep2 Hrest2]; subst.
      pose proof (pure_step_det_val _ _ _ Hstep1 Hstep2) as Heq; subst.
      by eapply IHn.
Qed.

(* The number of steps to a value is determined as well. *)
Lemma nsteps_det_count (n m : nat) (e : expr) (v v' : val) :
  nsteps pure_step n e (of_val v) → nsteps pure_step m e (of_val v') → n = m.
Proof.
  revert m e v v'.
  induction n as [|n IHn]; intros m e v v' Hn Hm.
  - inversion Hn; subst.
    destruct m as [|m]; first done.
    inversion Hm as [|m' x y z Hstep Hrest]; subst.
    exfalso. by eapply val_no_pure_step.
  - inversion Hn as [|n0 x0 y0 z0 Hstep1 Hrest1]; subst.
    destruct m as [|m].
    + inversion Hm; subst. exfalso. by eapply val_no_pure_step.
    + inversion Hm as [|m0 x1 y1 z1 Hstep2 Hrest2]; subst.
      pose proof (pure_step_det_val _ _ _ Hstep1 Hstep2) as Heq; subst.
      f_equal. by eapply IHn.
Qed.

(* A value only reduces to itself, in zero steps. *)
Lemma nsteps_val_inv n (v w : val) :
  nsteps pure_step n (of_val v) (of_val w) → n = 0%nat ∧ v = w.
Proof.
  intros H.
  assert (H0 : nsteps pure_step 0 (of_val v) (of_val v)) by apply nsteps_O.
  split; [symmetry; by eapply nsteps_det_count|by eapply nsteps_pure_step_det].
Qed.

(** * Pure reductions of the constructs the pure typing judgment allows *)

Lemma pair_nsteps e1 e2 (a b : val) na nb :
  nsteps pure_step na e1 (of_val a) → nsteps pure_step nb e2 (of_val b) →
  nsteps pure_step (nb + (na + 1)) (Pair e1 e2) (of_val (PairV a b)).
Proof.
  intros Ha Hb.
  eapply nsteps_trans; [eapply (pure_step_nsteps_ctx [PairRCtx e1]); exact Hb|].
  eapply nsteps_trans; [eapply (pure_step_nsteps_ctx [PairLCtx b]); exact Ha|].
  exact (pure_pairc a b I).
Qed.

Lemma injl_nsteps e (a : val) n :
  nsteps pure_step n e (of_val a) →
  nsteps pure_step (n + 1) (InjL e) (of_val (InjLV a)).
Proof.
  intros Ha.
  eapply nsteps_trans; [eapply (pure_step_nsteps_ctx [InjLCtx]); exact Ha|].
  exact (pure_injlc a I).
Qed.

Lemma injr_nsteps e (a : val) n :
  nsteps pure_step n e (of_val a) →
  nsteps pure_step (n + 1) (InjR e) (of_val (InjRV a)).
Proof.
  intros Ha.
  eapply nsteps_trans; [eapply (pure_step_nsteps_ctx [InjRCtx]); exact Ha|].
  exact (pure_injrc a I).
Qed.

(* [unpack E (λ: x, e)] reduces to the body once [E] reduces to a value. *)
Lemma unpack_nsteps (E : expr) (v : val) k (x : binder) (e : expr) :
  nsteps pure_step k E (of_val v) →
  nsteps pure_step (S (k + 4)) (unpack E (Lam x e)) (val_subst' x v e).
Proof.
  intros Hs. unfold unpack.
  refine (nsteps_trans 1 _ _ _ _ _ _).
  { eapply (pure_step_nsteps_ctx [AppRCtx _]).
    apply pure_exec; done. }
  refine (nsteps_trans k _ _ _ _ _ _).
  { eapply (pure_step_nsteps_ctx [AppLCtx _; AppRCtx _]). exact Hs. }
  refine (nsteps_trans 1 _ _ _ _ _ _).
  { eapply (pure_step_nsteps_ctx [AppLCtx _]).
    apply pure_exec; done. }
  cbn [fill val_subst' val_subst].
  simpl.
  refine (nsteps_trans 1 _ _ _ _ _ _).
  { eapply (pure_step_nsteps_ctx [AppLCtx _]).
    apply pure_exec; done. }
  cbn [fill].
  refine (nsteps_trans 1 _ _ _ _ _ _).
  { apply pure_exec; done. }
  cbn.
  case_decide as Hy; [|exfalso; apply Hy; reflexivity].
  assert (Hb : nsteps pure_step 1 (App (Val (RecV BAnon x e)) (Val v))
    (val_subst' x v (val_subst' BAnon (RecV BAnon x e) e))) by (apply pure_exec; done).
  exact Hb.
Qed.

(* [rec_unfold E] reduces to [v], one step after [E] does. *)
Lemma rec_unfold_nsteps (E : expr) (v : val) k :
  nsteps pure_step k E (of_val v) →
  nsteps pure_step (k + 1) (rec_unfold E) (of_val v).
Proof.
  intros Hs. unfold rec_unfold.
  refine (nsteps_trans k 1 _ _ _ _ _).
  { eapply (pure_step_nsteps_ctx [AppRCtx _]). exact Hs. }
  cbn [fill].
  assert (Hb : nsteps pure_step 1 (App (Val (RecV BAnon "x" (Var "x"))) (Val v))
    (val_subst' "x" v (val_subst' BAnon (RecV BAnon "x" (Var "x")) (Var "x")))).
  { apply pure_exec; done. }
  cbn in Hb. case_decide as Hy; [|exfalso; apply Hy; reflexivity].
  exact Hb.
Qed.

(** * The pure relation *)

(* [prel e1 e2 Φ]: both sides reduce by pure steps to values related by [Φ].
   [Φ] only has to hold one later per step the LEFT side takes ([▷^n1 Φ]).
   These are exactly the laters [brel] grants for those steps
   ([brel_pure_step_later]), and they let a step pay for a later inside [Φ],
   as needed to unfold a recursive type ([rec_unfold]).  When the left side
   is already a value no later is involved. *)
Definition prel `{Σ : gFunctors} (e1 e2 : expr) (Φ : val → val → iProp Σ) : iProp Σ :=
  match (to_val e1), (to_val e2) with
  | Some v1, Some v2 => Φ v1 v2
  | Some v1, None => ∃ (v2 : val), (∃ n2, ⌜nsteps pure_step n2 e2 v2⌝) ∗ Φ v1 v2
  | None, Some v2 => ∃ (v1 : val) n1, ⌜nsteps pure_step n1 e1 v1⌝ ∗ ▷^n1 Φ v1 v2
  | None, None => ∃ (v1 v2 : val) n1 n2,
      ⌜nsteps pure_step n1 e1 v1 ∧ nsteps pure_step n2 e2 v2⌝ ∗ ▷^n1 Φ v1 v2
  end.

Notation "'PREL' e1 ≤ e2 '[{' Φ '}]'" := (prel e1%E e2%E Φ)
                                           (at level 20, e1, e2, Φ at next level, only parsing) : bi_scope.
Notation "'PREL' e1 ≤ e2 '[{' v1 ; v2 , Φ '}]'" := (prel e1%E e2%E (λ v1 v2, Φ)%I)
                                                   (at level 20, v1 ident, v2 ident, e1, e2, Φ at next level) : bi_scope.

(* Each side of a [prel] reduces to a value satisfying [Φ], [n1] laters later. *)
Lemma prel_steps_to_val `{Σ : gFunctors} e1 e2 Φ :
  @prel Σ e1 e2 Φ -∗ ∃ v1 v2 n1 n2,
    ⌜nsteps pure_step n1 e1 (of_val v1)⌝ ∗
    ⌜nsteps pure_step n2 e2 (of_val v2)⌝ ∗ ▷^n1 Φ v1 v2.
Proof.
  iIntros "He". rewrite /prel.
  destruct (to_val e1) eqn:Heq1, (to_val e2) eqn:Heq2.
  - apply of_to_val in Heq1; apply of_to_val in Heq2; subst.
    iExists v, v0, 0%nat, 0%nat. simpl. iFrame.
    iPureIntro; split; apply nsteps_O.
  - apply of_to_val in Heq1; subst.
    iDestruct "He" as (w) "[(%n & %Hs) HΦ]".
    iExists v, w, 0%nat, n. simpl. iFrame.
    iPureIntro; split; [apply nsteps_O | done].
  - apply of_to_val in Heq2; subst.
    iDestruct "He" as (w n) "[%Hs HΦ]".
    iExists w, v, n, 0%nat. iFrame.
    iPureIntro; split; [done | apply nsteps_O].
  - iDestruct "He" as (w1 w2 m1 m2) "[(%Hs1 & %Hs2) HΦ]".
    iExists w1, w2, m1, m2. iFrame. iPureIntro; split; done.
Qed.

(* Conversely, a [prel] follows from pure reductions of both sides to values
   related by [Φ], with at most as many laters as left steps. *)
Lemma prel_of_steps `{Σ : gFunctors} e1 e2 (v1 v2 : val) (n1 n2 k : nat)
  (Φ : val → val → iProp Σ) :
  nsteps pure_step n1 e1 (of_val v1) → nsteps pure_step n2 e2 (of_val v2) →
  (k ≤ n1)%nat →
  ▷^k Φ v1 v2 ⊢ prel e1 e2 Φ.
Proof.
  intros H1 H2 Hk. rewrite /prel.
  destruct (to_val e1) eqn:E1, (to_val e2) eqn:E2.
  - apply of_to_val in E1, E2; subst.
    destruct (nsteps_val_inv _ _ _ H1) as [-> ->].
    destruct (nsteps_val_inv _ _ _ H2) as [_ ->].
    assert (k = 0%nat) as -> by lia. simpl. iIntros "$".
  - apply of_to_val in E1; subst.
    destruct (nsteps_val_inv _ _ _ H1) as [-> ->].
    assert (k = 0%nat) as -> by lia. simpl.
    iIntros "H". iExists v2. iFrame. iExists n2. by iPureIntro.
  - apply of_to_val in E2; subst.
    destruct (nsteps_val_inv _ _ _ H2) as [_ ->].
    iIntros "H". iExists v1, n1. iSplit; first done.
    iApply (bi.laterN_le k n1 with "H"). done.
  - iIntros "H". iExists v1, v2, n1, n2. iSplit; first done.
    iApply (bi.laterN_le k n1 with "H"). done.
Qed.

Lemma prel_brel `{!probblazeRGS Σ} e1 e2 Φ :
  prel e1 e2 Φ -∗ brel ⊤ e1 e2 ⊥ Φ.
Proof.
  iIntros "He".
  iDestruct (prel_steps_to_val with "He") as (w1 w2 m1 m2) "(%Hs1 & %Hs2 & HΦ)".
  iApply (brel_pure_step_r _ _ _ w2 True m2 _ _ (λ _, Hs2) I).
  iApply (brel_pure_step_later _ _ w1 _ True m1 _ _ (λ _, Hs1) I).
  iApply (bi.laterN_wand with "[] HΦ"). iApply bi.laterN_intro.
  iIntros "HΦ". iApply brel_value. by iIntros "$ !>".
Qed.

Lemma prel_mono `{Σ : gFunctors} e1 e2 Φ Ψ :
  (∀ v1 v2, Φ v1 v2 -∗ Ψ v1 v2) -∗
  PREL e1 ≤ e2 [{ v1; v2, Φ v1 v2}] -∗ @prel Σ e1 e2 Ψ.
Proof.
  iIntros "Hvv Hprel".
  iDestruct (prel_steps_to_val with "Hprel") as (v1 v2 n1 n2) "(%Hs1 & %Hs2 & HΦ)".
  iApply (prel_of_steps _ _ v1 v2 n1 n2 n1); [done|done|lia|].
  iApply (bi.laterN_wand with "[Hvv] HΦ"). iApply bi.laterN_intro.
  iApply "Hvv".
Qed.

Lemma prel_intuitionistically `{Σ : gFunctors} e1 e2 Φ :
  (□ prel e1 e2 Φ) -∗ @prel Σ e1 e2 (λ v1 v2, □ (Φ v1 v2)).
Proof.
  iIntros "#Hrel".
  iAssert (□ ∃ v1 v2 n1 n2, ⌜nsteps pure_step n1 e1 (of_val v1)⌝ ∗
             ⌜nsteps pure_step n2 e2 (of_val v2)⌝ ∗ ▷^n1 Φ v1 v2)%I as "#H".
  { iModIntro. iApply (prel_steps_to_val with "Hrel"). }
  iDestruct "H" as (v1 v2 n1 n2) "(%Hs1 & %Hs2 & #HΦ)".
  iApply (prel_of_steps _ _ v1 v2 n1 n2 n1); [done|done|lia|].
  iApply bi.laterN_intuitionistically_2. iModIntro. iExact "HΦ".
Qed.

Lemma prel_forall `{!Inhabited A} `{Σ : gFunctors} e1 e2 (Φ : A → val → val → iProp Σ) :
  (∀ x, PREL e1 ≤ e2 [{ (Φ x) }]) -∗ PREL e1 ≤ e2 [{ v1; v2, (∀ x, Φ x v1 v2) }].
Proof.
  iIntros "Hprel".
  iAssert (⌜∃ (v1 v2 : val) (n1 n2 : nat), nsteps pure_step n1 e1 (of_val v1) ∧
             nsteps pure_step n2 e2 (of_val v2)⌝)%I
    as %(v1 & v2 & n1 & n2 & Hs1 & Hs2).
  { iSpecialize ("Hprel" $! inhabitant).
    iDestruct (prel_steps_to_val with "Hprel") as (v1 v2 n1 n2) "(%Hs1 & %Hs2 & _)".
    iPureIntro. eauto 10. }
  iApply (prel_of_steps _ _ v1 v2 n1 n2 n1); [done|done|lia|].
  iApply bi.laterN_forall. iIntros (x).
  iSpecialize ("Hprel" $! x).
  iDestruct (prel_steps_to_val with "Hprel") as (w1 w2 k1 k2) "(%Hk1 & %Hk2 & HΦ)".
  pose proof (nsteps_pure_step_det _ _ _ _ _ Hk1 Hs1) as ->.
  pose proof (nsteps_det_count _ _ _ _ _ Hk1 Hs1) as ->.
  pose proof (nsteps_pure_step_det _ _ _ _ _ Hk2 Hs2) as ->.
  iExact "HΦ".
Qed.

(* Build a [prel] for a pair from [prel]s for its components, reducing
   each component through the pair evaluation context. *)
Lemma prel_pair `{Σ : gFunctors} e1 e1' e2 e2'
  (Φ Ψ : val → val → iProp Σ) :
  prel e1 e1' Φ -∗ prel e2 e2' Ψ -∗
  prel (Pair e1 e2) (Pair e1' e2')
    (λ w1 w2, ∃ a1 a2 b1 b2, ⌜w1 = (a1, b1)%V⌝ ∗
       ⌜w2 = (a2, b2)%V⌝ ∗ Φ a1 a2 ∗ Ψ b1 b2)%I.
Proof.
  iIntros "H1 H2".
  iDestruct (prel_steps_to_val with "H1")
    as (a1 a2 na1 na2) "(%Ha1 & %Ha2 & HΦ)".
  iDestruct (prel_steps_to_val with "H2")
    as (b1 b2 nb1 nb2) "(%Hb1 & %Hb2 & HΨ)".
  iApply (prel_of_steps _ _ _ _ _ _ (na1 + nb1)%nat _
            (pair_nsteps _ _ _ _ _ _ Ha1 Hb1) (pair_nsteps _ _ _ _ _ _ Ha2 Hb2));
    first lia.
  iDestruct (bi.laterN_le na1 (na1 + nb1)%nat with "HΦ") as "HΦ"; first lia.
  iDestruct (bi.laterN_le nb1 (na1 + nb1)%nat with "HΨ") as "HΨ"; first lia.
  iNext. iExists a1, a2, b1, b2. by iFrame.
Qed.

(* Build a [prel] for a left injection from a [prel] for its argument. *)
Lemma prel_injl `{Σ : gFunctors} e e' (Φ : val → val → iProp Σ) :
  prel e e' Φ -∗
  prel (InjL e) (InjL e')
    (λ w1 w2, ∃ a1 a2, ⌜w1 = InjLV a1⌝ ∗ ⌜w2 = InjLV a2⌝ ∗ Φ a1 a2)%I.
Proof.
  iIntros "H".
  iDestruct (prel_steps_to_val with "H")
    as (a1 a2 n1 n2) "(%Ha1 & %Ha2 & HΦ)".
  iApply (prel_of_steps _ _ _ _ _ _ n1 _
            (injl_nsteps _ _ _ Ha1) (injl_nsteps _ _ _ Ha2)); first lia.
  iApply (bi.laterN_wand with "[] HΦ"). iApply bi.laterN_intro.
  iIntros "HΦ". iExists a1, a2. by iFrame.
Qed.

(* Build a [prel] for a right injection from a [prel] for its argument. *)
Lemma prel_injr `{Σ : gFunctors} e e' (Φ : val → val → iProp Σ) :
  prel e e' Φ -∗
  prel (InjR e) (InjR e')
    (λ w1 w2, ∃ a1 a2, ⌜w1 = InjRV a1⌝ ∗ ⌜w2 = InjRV a2⌝ ∗ Φ a1 a2)%I.
Proof.
  iIntros "H".
  iDestruct (prel_steps_to_val with "H")
    as (a1 a2 n1 n2) "(%Ha1 & %Ha2 & HΦ)".
  iApply (prel_of_steps _ _ _ _ _ _ n1 _
            (injr_nsteps _ _ _ Ha1) (injr_nsteps _ _ _ Ha2)); first lia.
  iApply (bi.laterN_wand with "[] HΦ"). iApply bi.laterN_intro.
  iIntros "HΦ". iExists a1, a2. by iFrame.
Qed.

(* Continuing after a value.  The continuation [f1 v1]/[f2 v2] needs [Φ v1 v2]
   now, but [prel] only provides it [n1] laters from now.  This is fine when
   the continuation is known to terminate for EVERY value (true of pure terms,
   independently of types): then its step counts are known outside the
   later, and determinism lines them up with the ones inside. *)
Lemma prel_continue `{Σ : gFunctors} e1 e2 (Φ Ψ : val → val → iProp Σ)
  (f1 f2 : val → expr) :
  (∀ v, ∃ (w : val) m, nsteps pure_step m (f1 v) (of_val w)) →
  (∀ v, ∃ (w : val) m, nsteps pure_step m (f2 v) (of_val w)) →
  prel e1 e2 Φ -∗ (∀ v1 v2, Φ v1 v2 -∗ prel (f1 v1) (f2 v2) Ψ) -∗
  ∃ (v1 v2 w1 w2 : val) n1 n2 m1 m2,
    ⌜nsteps pure_step n1 e1 (of_val v1)⌝ ∗ ⌜nsteps pure_step n2 e2 (of_val v2)⌝ ∗
    ⌜nsteps pure_step m1 (f1 v1) (of_val w1)⌝ ∗
    ⌜nsteps pure_step m2 (f2 v2) (of_val w2)⌝ ∗
    ▷^(n1 + m1) Ψ w1 w2.
Proof.
  intros T1 T2. iIntros "H K".
  iDestruct (prel_steps_to_val with "H") as (v1 v2 n1 n2) "(%Hs1 & %Hs2 & HΦ)".
  destruct (T1 v1) as (w1 & m1 & Hm1).
  destruct (T2 v2) as (w2 & m2 & Hm2).
  iExists v1, v2, w1, w2, n1, n2, m1, m2.
  do 4 (iSplit; first done).
  rewrite bi.laterN_add.
  iApply (bi.laterN_wand with "[K] HΦ").
  iApply bi.laterN_intro. iIntros "HΦ".
  iDestruct ("K" $! v1 v2 with "HΦ") as "Hp".
  iDestruct (prel_steps_to_val with "Hp") as (u1 u2 k1 k2) "(%Hk1 & %Hk2 & HΨ)".
  pose proof (nsteps_pure_step_det _ _ _ _ _ Hk1 Hm1) as ->.
  pose proof (nsteps_det_count _ _ _ _ _ Hk1 Hm1) as ->.
  pose proof (nsteps_pure_step_det _ _ _ _ _ Hk2 Hm2) as ->.
  iExact "HΨ".
Qed.
