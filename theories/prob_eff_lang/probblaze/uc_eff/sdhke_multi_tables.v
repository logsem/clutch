(* Closure tables of the multi-session DH libraries, newest entry first:
   [itbl f l] maps a session index to [SOME (f a)], [gtbl f l] a half key.
   [f] gives the stored payload in the syntax the libraries store it. *)

From iris.proofmode Require Import base proofmode classes.
From iris.bi Require Import monpred.
From iris.proofmode Require Import monpred.
From clutch.prob_eff_lang.probblaze Require Import primitive_laws proofmode.
From clutch.prob_eff_lang.probblaze Require Import notation metatheory semantics logic mode.
From clutch.prob_eff_lang.probblaze.eq Require Import eq_logic eq_valgroup.
From clutch.prob_eff_lang.probblaze Require Import valgroup.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".

Section tables.
  Context `{!probblazeRGS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.

  Fixpoint itbl {A} (f : A → expr) (l : list (nat * A)) : val :=
    match l with
    | [] => (λ: <>, NONE)%V
    | (k, a) :: l' => (λ: "i'", if: "i'" = #k then SOME (f a) else (itbl f l') "i'")%V
    end.
  Fixpoint ilookup {A} (l : list (nat * A)) (i : nat) : option A :=
    match l with
    | [] => None
    | (k, a) :: l' => match decide (i = k) with left _ => Some a | right _ => ilookup l' i end
    end.

  Fixpoint gtbl {A} (f : A → expr) (l : list (vgG * A)) : val :=
    match l with
    | [] => (λ: <>, NONE)%V
    | (x, a) :: l' => (λ: "x'", if: veq "x'" (vgval x) then SOME (f a) else (gtbl f l') "x'")%V
    end.
  Fixpoint glookup {A} (l : list (vgG * A)) (y : vgG) : option A :=
    match l with
    | [] => None
    | (x, a) :: l' => match decide (y = x) with left _ => Some a | right _ => glookup l' y end
    end.

  Definition opt_e {A} (f : A → expr) (o : option A) : expr :=
    match o with None => NONEV | Some a => SOME (f a) end.

  (* A payload that no substitution changes, as one built from values. *)
  Definition closed_pl {A} (f : A → expr) : Prop := ∀ a x v, val_subst x v (f a) = f a.

  Lemma fill_if K e0 e1 e2 :
    semantics.fill K (If e0 e1 e2) = semantics.fill (K ++ [IfCtx e1 e2]) e0.
  Proof. by rewrite semantics.fill_app. Qed.

  Lemma eq_itbl_r {A} f (l : list (nat * A)) (i : nat) el Kr E X R :
    closed_pl f →
    EQ el ≈ fill Kr (opt_e f (ilookup l i)) @ E <|X|> {{ R }} ⊢
    EQ el ≈ fill Kr (itbl f l #i) @ E <|X|> {{ R }}.
  Proof.
    intros Hcl. induction l as [|[k a] l IH]; iIntros "H"; simpl.
    - eq_pures_r. done.
    - eq_pures_r. destruct (decide (i = k)) as [->|Hik]; simpl.
      + rewrite bool_decide_eq_true_2 //. eq_pures_r. by rewrite Hcl.
      + rewrite bool_decide_eq_false_2; last (intros [=]; lia). eq_pures_r. by iApply IH.
  Qed.

  Lemma eq_itbl_l {A} f (l : list (nat * A)) (i : nat) er Kl E X R :
    closed_pl f →
    EQ fill Kl (opt_e f (ilookup l i)) ≈ er @ E <|X|> {{ R }} ⊢
    EQ fill Kl (itbl f l #i) ≈ er @ E <|X|> {{ R }}.
  Proof.
    intros Hcl. induction l as [|[k a] l IH]; iIntros "H"; simpl.
    - eq_pures_l. done.
    - eq_pures_l. destruct (decide (i = k)) as [->|Hik]; simpl.
      + rewrite bool_decide_eq_true_2 //. eq_pures_l. by rewrite Hcl.
      + rewrite bool_decide_eq_false_2; last (intros [=]; lia). eq_pures_l. by iApply IH.
  Qed.

  Lemma eq_gtbl_r {A} f (l : list (vgG * A)) (y : vgG) el Kr E X R :
    closed_pl f →
    EQ el ≈ fill Kr (opt_e f (glookup l y)) @ E <|X|> {{ R }} ⊢
    EQ el ≈ fill Kr (gtbl f l (vgval y)) @ E <|X|> {{ R }}.
  Proof.
    intros Hcl. induction l as [|[x a] l IH]; iIntros "H"; simpl.
    - eq_pures_r. done.
    - eq_pures'. rewrite -fill_if.
      destruct (decide (y = x)) as [->|Hyx]; simpl.
      + rewrite bool_decide_eq_true_2 //. eq_pures_r. by rewrite Hcl.
      + rewrite bool_decide_eq_false_2 //. eq_pures_r. by iApply IH.
  Qed.

  Lemma eq_gtbl_l {A} f (l : list (vgG * A)) (y : vgG) er Kl E X R :
    closed_pl f →
    EQ fill Kl (opt_e f (glookup l y)) ≈ er @ E <|X|> {{ R }} ⊢
    EQ fill Kl (gtbl f l (vgval y)) ≈ er @ E <|X|> {{ R }}.
  Proof.
    intros Hcl. induction l as [|[x a] l IH]; iIntros "H"; simpl.
    - eq_pures_l. done.
    - eq_pures'. rewrite -fill_if.
      destruct (decide (y = x)) as [->|Hyx]; simpl.
      + rewrite bool_decide_eq_true_2 //. eq_pures_l. by rewrite Hcl.
      + rewrite bool_decide_eq_false_2 //. eq_pures_l. by iApply IH.
  Qed.

  Lemma ilookup_in {A} (l : list (nat * A)) i a : ilookup l i = Some a → (i, a) ∈ l.
  Proof.
    induction l as [|[k a'] l IH]; simpl; first done.
    case_decide; intros Hl.
    - simplify_eq. by left.
    - right. by apply IH.
  Qed.

  Lemma glookup_in {A} (l : list (vgG * A)) y a : glookup l y = Some a → (y, a) ∈ l.
  Proof.
    induction l as [|[x a'] l IH]; simpl; first done.
    case_decide; intros Hl.
    - simplify_eq. by left.
    - right. by apply IH.
  Qed.

  Lemma glookup_none {A} (l : list (vgG * A)) y : glookup l y = None → y ∉ l.*1.
  Proof.
    induction l as [|[x a'] l IH]; simpl; first by intros _ ?%elem_of_nil.
    case_decide; first done. intros Hl Hin%elem_of_cons. destruct Hin; [done|by apply IH].
  Qed.

  Lemma glookup_some {A} (l : list (vgG * A)) y : y ∈ l.*1 → ∃ a, glookup l y = Some a.
  Proof.
    induction l as [|[x a'] l IH]; simpl; first by intros ?%elem_of_nil.
    case_decide; first by eauto. intros Hin%elem_of_cons. destruct Hin; [done|by apply IH].
  Qed.

  Lemma ilookup_none {A} (l : list (nat * A)) i : (∀ k, k ∈ l.*1 → k < i)%nat → ilookup l i = None.
  Proof.
    induction l as [|[k a] l IH]; simpl; first done. intros Hlt.
    case_decide as Hik.
    - subst. exfalso. assert (k < k)%nat by (apply Hlt; by left). lia.
    - apply IH. intros k' Hk'. apply Hlt. by right.
  Qed.
End tables.
