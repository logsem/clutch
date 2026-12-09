(* The middle hybrid step of the last step of [sdh_multi_secure]
   (sdhke_multi_lazy.v):

     H1_Q q ≤ IL_Q q      up to (2q² + q + 1) / N, for a prime N

   On the left, the DH library with late responder exponents [DH_LIB_lz]
   under ideal signatures; on the right, the functionality with late keys
   [F_KE_LZ] and the simulator, whose world runs the real DH library.

   * Initiator i's exponent x is the simulator's, and avoids the half keys
     of earlier initiators and the half keys in [Gs] (below); its r avoids
     0.  Responder j's y is the simulator's and avoids earlier responders'
     half keys.  d avoids 0.
   * When initiator i accepts a msg2 that responder j signed, the two are
     partners: (i, j) joins [P].  The ideal signatures make the partners
     unique: j signs one msg2, i one msg3, and half keys do not collide.
   * The key of a pair is read when it is first output, by either side:
     the left's t_j from its tape, the right's κ_i from its tape, coupled
     along t ↦ x y + d r t, a bijection since d r ≠ 0 in a field.
   * A responder that computes its secret on a half key no initiator has
     made puts it in [Gs], and later initiators avoid it; so it never
     finishes, as an initiator would have to sign that half key.

   The simulator snoops msg1 with [unmarshal_msg1] on the right alone: a
   one-sided rule for it ([WIRE_spec_r]) is assumed. *)

From iris.proofmode Require Import base proofmode classes.
From iris.base_logic.lib Require Import na_invariants ghost_map.
From iris.bi Require Import monpred.
From iris.proofmode Require Import monpred.
From clutch Require Import stdpp_ext.
From clutch.prelude Require Import fin.
From clutch.prob_eff_lang.probblaze Require Import primitive_laws proofmode.
From clutch.prob_eff_lang.probblaze Require Import spec_rules spec_ra class_instances tactics.
From clutch.prob_eff_lang.probblaze Require Import notation metatheory semantics logic adequacy mode.
From clutch.prob_eff_lang.probblaze Require Import sem_def sem_types sem_row sem_sig sem_env sem_judgement compatibility.
From clutch.prob_eff_lang.probblaze.eq Require Import eq_logic eq_valgroup eq_compat.
From clutch.prob_eff_lang.probblaze.examples.dhke Require Import dhke_def.
From clutch.prob_eff_lang.probblaze.examples.secure_add Require Import secure_add_bijection.
From clutch.prob_eff_lang.probblaze.uc Require Import advantage.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules sig sigm sdhke sdhke_typing
  sdhke_lib_steps sdhke_world_steps sdhke_multi sdhke_multi_typing sdhke_multi_proof
  sdhke_multi_rr_step sdhke_multi_tables sdhke_multi_lazy sdhke_multi_lazy_left ot_arith.
From Stdlib Require Import Reals Lra.
From mathcomp Require ssralg.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".

(* The simulator's decoding of msg1 on the right alone. *)
Class WIRE_spec_r `{!probblazeRGS Σ} `{WIRE} `{SIGM_scheme} {vg : val_group} `{!WIRE_model} := {
  unmarshal_msg1_r b el E Kr (X : eqThy Σ) (R : val → val → iPropD Σ) : bytes_ok b →
    EQ el ≈ fill Kr (opt_val vgval (dec_msg1 b)) @ E <|X|> {{ R }} ⊢
    EQ el ≈ fill Kr (unmarshal_msg1 b) @ E <|X|> {{ R }};
}.

(* ------------------------------------------------------------------ *)
(* Exponent arithmetic in a group of prime order.                      *)
(* ------------------------------------------------------------------ *)

Module field_nz.
  From mathcomp Require Import ssreflect ssrbool eqtype choice fintype.
  From mathcomp Require ssrnat div prime zmodp ssralg.
  Import zmodp.
  Import ssralg.
  Import GRing.Theory.
  Import fingroup.fingroup.
  Section field_nz.
    Context {vg : val_group} {vgg : @val_group_generator vg}.
    Context (n_prime : is_true (prime.prime (S (S n'')))).

    Lemma expF_mul_nz (d r : nat) :
      (0 < d ≤ S n'')%nat → (0 < r ≤ S n'')%nat → is_true (expF (Nat.mul d r) != 0%R).
    Proof.
      move=> Hd Hr.
      have -> : expF (Nat.mul d r) = (expF d * expF r)%R by apply: (expF_mul n_prime).
      apply: mulf_neq0; apply: (expF_nz n_prime); lia.
    Qed.

    Lemma gexp_kmap (d r x y t : nat) :
      gexp (expF (Nat.mul d r) * expF t + expF (Nat.mul x y))%R
      = (g ^+ (Nat.add (Nat.mul x y) (Nat.mul (Nat.mul d r) t)))%g.
    Proof.
      rewrite -(expF_mul n_prime) -(expF_add n_prime) -(gexp_nat n_prime).
      f_equal. lia.
    Qed.
  End field_nz.
End field_nz.

Section prime_group.
  #[local] Open Scope group_scope.
  Context `{!probblazeRGS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.
  Context (n_prime : is_true (prime.prime (S (S n'')))).

  (* The key of a pair, from the initiator's r, x, the responder's y and
     the responder's t. *)
  Definition keyg (d r x y t : nat) : vgG := g ^+ (x * y) * ((g ^+ d) ^+ r) ^+ t.

  (* The coupling of t with the exponent of the key. *)
  Definition kmap (d r x y : nat) : nat → nat := aff (expF (d * r)) (expF (x * y)).

  Lemma kmap_bij d r x y :
    (0 < d ≤ S n'')%nat → (0 < r ≤ S n'')%nat → Bij (kmap d r x y).
  Proof.
    intros Hd Hr. apply (aff_bij n_prime). by apply (field_nz.expF_mul_nz n_prime).
  Qed.

  Lemma kmap_lt d r x y t : (t < S (S n''))%nat → (kmap d r x y t < S (S n''))%nat.
  Proof. apply (aff_lt n_prime). Qed.

  Lemma kmap_g d r x y t : (t < S (S n''))%nat → g ^+ kmap d r x y t = keyg d r x y t.
  Proof.
    intros Ht. rewrite /kmap (gexp_aff n_prime) // (field_nz.gexp_kmap n_prime).
    rewrite /keyg !expg_g_nat mul_g_nat. try (f_equal; lia).
  Qed.
End prime_group.

(* ------------------------------------------------------------------ *)
(* Lists and tables.                                                   *)
(* ------------------------------------------------------------------ *)

Section lists.
  Context `{!probblazeRGS Σ} {vg : val_group}.

  #[global] Instance id_nat_bij : Bij (λ x : nat, x).
  Proof. split; [by intros ??|intros y; by exists y]. Qed.

  (* Updating one element of a big separating conjunction, to a value
     chosen later. *)
  Lemma big_sepL_upd {A C} (Φ : A → iPropD Σ) (Ψ : C → A → iPropD Σ) (l : list A) (x : A) :
    x ∈ l → NoDup l → (∀ c y, y ∈ l → y ≠ x → Φ y ⊣⊢ Ψ c y) →
    ([∗ list] y ∈ l, Φ y) ⊢ Φ x ∗ (∀ c, Ψ c x -∗ [∗ list] y ∈ l, Ψ c y).
  Proof.
    intros Hx Hnd Heq. apply list_elem_of_split in Hx as (l1 & l2 & ->).
    apply NoDup_app in Hnd as (Hnd1 & Hdis & Hnd2).
    apply NoDup_cons in Hnd2 as [Hx2 Hnd2].
    rewrite !big_sepL_app !big_sepL_cons.
    iIntros "(H1 & Hx & H2)". iFrame "Hx". iIntros (c) "Hx". iFrame "Hx".
    iSplitL "H1".
    - iApply (big_sepL_impl with "H1"). iIntros "!>" (k y Hy) "H".
      rewrite -(Heq c) //.
      + apply elem_of_app. left. by eapply list_elem_of_lookup_2.
      + intros ->. apply (Hdis x); [by eapply list_elem_of_lookup_2|by left].
    - iApply (big_sepL_impl with "H2"). iIntros "!>" (k y Hy) "H".
      rewrite -(Heq c) //.
      + apply elem_of_app. right. right. by eapply list_elem_of_lookup_2.
      + intros ->. apply Hx2. by eapply list_elem_of_lookup_2.
  Qed.

  Lemma nodup_fst_inj {A B} (l : list (A * B)) a b b' :
    NoDup l.*1 → (a, b) ∈ l → (a, b') ∈ l → b = b'.
  Proof.
    induction l as [|[a1 b1] l IH]; simpl; first by intros _ ?%elem_of_nil.
    intros [Ha1 Hnd]%NoDup_cons Hb Hb'.
    apply elem_of_cons in Hb as [Hb|Hb]; apply elem_of_cons in Hb' as [Hb'|Hb'].
    - by simplify_eq.
    - simplify_eq. exfalso. apply Ha1. apply list_elem_of_fmap. by exists (a1, b').
    - simplify_eq. exfalso. apply Ha1. apply list_elem_of_fmap. by exists (a1, b).
    - by apply IH.
  Qed.

  Lemma ilookup_of_in {A} (l : list (nat * A)) i a :
    NoDup l.*1 → (i, a) ∈ l → ilookup l i = Some a.
  Proof.
    induction l as [|[k a'] l IH]; simpl; first by intros _ ?%elem_of_nil.
    intros [Hk Hnd]%NoDup_cons [[= -> ->]|Hin]%elem_of_cons.
    - by rewrite decide_True.
    - rewrite decide_False; first by apply IH.
      intros ->. apply Hk. apply list_elem_of_fmap. by exists (k, a).
  Qed.

  Lemma glookup_of_in {A} (l : list (vgG * A)) y a :
    NoDup l.*1 → (y, a) ∈ l → glookup l y = Some a.
  Proof.
    induction l as [|[x a'] l IH]; simpl; first by intros _ ?%elem_of_nil.
    intros [Hx Hnd]%NoDup_cons [[= -> ->]|Hin]%elem_of_cons.
    - by rewrite decide_True.
    - rewrite decide_False; first by apply IH.
      intros ->. apply Hx. apply list_elem_of_fmap. by exists (x, a).
  Qed.
End lists.

(* F's set of used initiators, as the closure it builds. *)
Fixpoint usedfn (U : list nat) : val :=
  match U with
  | [] => (λ: <>, #false)%V
  | i :: U' => (λ: "i'", ("i'" = #i) || (usedfn U' "i'"))%V
  end.

Section usedfn.
  Context `{!probblazeRGS Σ}.

  Lemma eq_usedfn_r U (i : nat) el Kr E X R :
    EQ el ≈ fill Kr #(bool_decide (i ∈ U)) @ E <|X|> {{ R }} ⊢
    EQ el ≈ fill Kr (usedfn U #i) @ E <|X|> {{ R }}.
  Proof.
    induction U as [|k U IH]; iIntros "H"; cbn [usedfn].
    - eq_pures_r. done.
    - eq_pures_r. destruct (decide (i = k)) as [->|Hik].
      + rewrite (bool_decide_eq_true_2 (@eq val #k #k)) //.
        rewrite (bool_decide_eq_true_2 (k ∈ k :: U)); last by left. eq_pures_r. done.
      + rewrite (bool_decide_eq_false_2 (@eq val #i #k)); last (intros [=]; lia).
        eq_pures_r. iApply IH.
        rewrite (bool_decide_ext (i ∈ k :: U) (i ∈ U)) //.
        rewrite elem_of_cons. split; last by right.
        intros [->|?]; done.
  Qed.
End usedfn.

(* ------------------------------------------------------------------ *)
(* The step.                                                           *)
(* ------------------------------------------------------------------ *)

Section ideal_step.
  #[local] Open Scope group_scope.
  Context `{!probblazeRGS Σ} `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.
  Context `{!WIRE_model} {WS : WIRE_spec} {WSR : WIRE_spec_r} {SS : SIGM_spec}.
  Context (n_prime : is_true (prime.prime (S (S n'')))).
  #[local] Notation n := (S n'').
  #[local] Existing Instance rr_ghost_mapG.

  (* The entries: an initiator's (r, x, β, kc), a responder's (y, α, tc). *)
  Definition eA2 : Type := nat * nat * loc * loc.
  Definition eB2 : Type := nat * loc * loc.
  Definition fAl2 (e : eA2) : expr := let '(r, x, _, _) := e in (#r, #x)%E.
  Definition fK2 (e : eA2) : expr := let '(_, _, β, kc) := e in (#lbl:β, #kc)%E.
  Definition gAl2 (e : nat * nat * nat) : expr := let '(r, x, _) := e in Val (#r, #x)%V.
  Definition gO2 (e : nat * nat * nat) : expr := let '(_, _, i) := e in Val #i.
  Definition fBl2 (e : eB2) : expr := let '(y, α, tc) := e in ((#lbl:α, #tc), #y)%E.
  Definition gBl2 (p : eB2 * nat) : expr := let '((y, α, tc), _) := p in Val ((#lbl:α, #tc), #y)%V.

  Lemma closed_fAl2 : closed_pl fAl2. Proof. by intros [[[??]?]?] ??. Qed.
  Lemma closed_fK2 : closed_pl fK2. Proof. by intros [[[??]?]?] ??. Qed.
  Lemma closed_gAl2 : closed_pl gAl2. Proof. by intros [[??]?] ??. Qed.
  Lemma closed_gO2 : closed_pl gO2. Proof. by intros [[??]?] ??. Qed.
  Lemma closed_fBl2 : closed_pl fBl2. Proof. by intros [[??]?] ??. Qed.
  Lemma closed_gBl2 : closed_pl gBl2. Proof. by intros [[[??]?]?] ??. Qed.

  (* The half keys, as the keys of the half-key tables, with the session's
     index. *)
  Definition xA2 (e : eA2) : vgG := let '(_, x, _, _) := e in g ^+ x.
  Definition yB2 (e : eB2) : vgG := let '(y, _, _) := e in g ^+ y.
  Definition mA2 (LA : list (nat * eA2)) : list (vgG * (nat * nat * nat)) :=
    (λ ie : nat * eA2, let '(i, (r, x, _, _)) := ie in (g ^+ x, (r, x, i))) <$> LA.
  Definition mB2 (LB : list (nat * eB2)) : list (vgG * (eB2 * nat)) :=
    (λ je : nat * eB2, let '(j, e) := je in (yB2 e, (e, j))) <$> LB.

  Lemma mA2_cons LA i r x β kc :
    mA2 ((i, (r, x, β, kc)) :: LA) = (g ^+ x, (r, x, i)) :: mA2 LA.
  Proof. done. Qed.
  Lemma mB2_cons LB j e : mB2 ((j, e) :: LB) = (yB2 e, (e, j)) :: mB2 LB.
  Proof. done. Qed.

  Lemma mA2_in LA i r x β kc : (i, (r, x, β, kc)) ∈ LA → (g ^+ x, (r, x, i)) ∈ mA2 LA.
  Proof. intros. apply list_elem_of_fmap. by exists (i, (r, x, β, kc)). Qed.
  Lemma mA2_in_inv LA X (r x i : nat) :
    (X, (r, x, i)) ∈ mA2 LA → (∃ β kc : loc, X = g ^+ x ∧ (i, (r, x, β, kc)) ∈ LA)%type.
  Proof.
    intros (ie & Heq & Hin)%list_elem_of_fmap. destruct ie as [i' [[[r' x'] β] kc]].
    simplify_eq/=. eauto.
  Qed.
  Lemma mA2_fst_in LA i e : (i, e) ∈ LA → xA2 e ∈ (mA2 LA).*1.
  Proof.
    destruct e as [[[r x] β] kc]. intros Hin. apply list_elem_of_fmap.
    exists (g ^+ x, (r, x, i)). split; first done. by eapply mA2_in.
  Qed.
  Lemma mA2_fst_inv LA X : X ∈ (mA2 LA).*1 → (∃ i e, (i, e) ∈ LA ∧ X = xA2 e)%type.
  Proof.
    intros ([X' [[r x] i]] & -> & Hin)%list_elem_of_fmap. simpl.
    destruct (mA2_in_inv _ _ _ _ _ Hin) as (β & kc & -> & HA). by exists i, (r, x, β, kc).
  Qed.
  Lemma mB2_in LB j e : (j, e) ∈ LB → (yB2 e, (e, j)) ∈ mB2 LB.
  Proof. intros. apply list_elem_of_fmap. by exists (j, e). Qed.
  Lemma mB2_in_inv LB Y e j : (Y, (e, j)) ∈ mB2 LB → Y = yB2 e ∧ (j, e) ∈ LB.
  Proof. intros ([j' e'] & Heq & Hin)%list_elem_of_fmap. by simplify_eq/=. Qed.
  Lemma mB2_fst_in LB j e : (j, e) ∈ LB → yB2 e ∈ (mB2 LB).*1.
  Proof.
    intros Hin. apply list_elem_of_fmap. exists (yB2 e, (e, j)). split; first done. by apply mB2_in.
  Qed.
  Lemma length_mA2 LA : length (mA2 LA) = length LA.
  Proof. apply length_fmap. Qed.
  Lemma length_mB2 LB : length (mB2 LB) = length LB.
  Proof. apply length_fmap. Qed.

  Lemma xA2_inj LA i i' e e' :
    NoDup (mA2 LA).*1 → NoDup LA.*1 → (i, e) ∈ LA → (i', e') ∈ LA → xA2 e = xA2 e' →
    i = i' ∧ e = e'.
  Proof.
    destruct e as [[[r x] β] kc], e' as [[[r' x'] β'] kc']. simpl.
    intros HndX HndA HA HA' Hx. apply mA2_in in HA as HmA. apply mA2_in in HA' as HmA'.
    rewrite -Hx in HmA'. pose proof (nodup_fst_inj _ _ _ _ HndX HmA HmA') as Heq.
    simplify_eq. split; first done. eapply nodup_fst_inj; eauto.
  Qed.

  Lemma yB2_inj LB j j' e e' :
    NoDup (mB2 LB).*1 → (j, e) ∈ LB → (j', e') ∈ LB → yB2 e = yB2 e' → j = j' ∧ e = e'.
  Proof.
    intros HndY HB HB' Hy. apply mB2_in in HB as HmB. apply mB2_in in HB' as HmB'.
    rewrite -Hy in HmB'. pose proof (nodup_fst_inj _ _ _ _ HndY HmB HmB') as Heq.
    by simplify_eq.
  Qed.

  Lemma pair_snd_inj {A B} (l : list (A * B)) a a' b :
    NoDup l.*2 → (a, b) ∈ l → (a', b) ∈ l → a = a'.
  Proof.
    induction l as [|[a1 b1] l IH]; simpl; first by intros _ ?%elem_of_nil.
    intros [Hb1 Hnd]%NoDup_cons Ha Ha'.
    apply elem_of_cons in Ha as [Ha|Ha]; apply elem_of_cons in Ha' as [Ha'|Ha'].
    - by simplify_eq.
    - simplify_eq. exfalso. apply Hb1. apply list_elem_of_fmap. by exists (a', b1).
    - simplify_eq. exfalso. apply Hb1. apply list_elem_of_fmap. by exists (a, b1).
    - by apply IH.
  Qed.

  (* The cells of the late keys: the right's κ, the left's t. *)
  Definition kcv (o : option nat) : val :=
    match o with None => NONEV | Some κ => SOMEV (vgval (g ^+ κ)) end.
  Definition tcv (o : option nat) : val :=
    match o with None => NONEV | Some t => SOMEV #t end.
  Definition stA (KO : gmap nat nat) (ie : nat * eA2) : iPropD Σ :=
    let '(i, (_, _, β, kc)) := ie in β ↪ᵣN (n; []) ∗ kc ↦ᵣ kcv (KO !! i).
  Definition stB (TO : gmap nat nat) (je : nat * eB2) : iPropD Σ :=
    let '(j, (_, α, tc)) := je in α ↪ₗN (n; []) ∗ tc ↦ₗ tcv (TO !! j).

  #[global] Instance stA_timeless KO ie : Timeless (stA KO ie).
  Proof. destruct ie as [? [[[??]?]?]]. rewrite /stA. apply _. Qed.
  #[global] Instance stB_timeless TO je : Timeless (stB TO je).
  Proof. destruct je as [? [[??]?]]. rewrite /stB. apply _. Qed.

  Lemma stA_upd KO (LA : list (nat * eA2)) i e :
    NoDup LA.*1 → (i, e) ∈ LA →
    ([∗ list] ie ∈ LA, stA KO ie) ⊢
    stA KO (i, e) ∗ (∀ κ, stA (<[i:=κ]> KO) (i, e) -∗ [∗ list] ie ∈ LA, stA (<[i:=κ]> KO) ie).
  Proof.
    intros Hnd Hin. apply (big_sepL_upd (stA KO) (λ κ, stA (<[i:=κ]> KO)));
      [done|by eapply NoDup_fmap_1|].
    intros κ [i' e'] Hin' Hne. destruct e' as [[[r x] β] kc]. rewrite /stA.
    rewrite lookup_insert_ne; first done. intros ->. apply Hne. f_equal.
    eapply nodup_fst_inj; eauto.
  Qed.
  Lemma stB_upd TO (LB : list (nat * eB2)) j e :
    NoDup LB.*1 → (j, e) ∈ LB →
    ([∗ list] je ∈ LB, stB TO je) ⊢
    stB TO (j, e) ∗ (∀ t, stB (<[j:=t]> TO) (j, e) -∗ [∗ list] je ∈ LB, stB (<[j:=t]> TO) je).
  Proof.
    intros Hnd Hin. apply (big_sepL_upd (stB TO) (λ t, stB (<[j:=t]> TO)));
      [done|by eapply NoDup_fmap_1|].
    intros t [j' e'] Hin' Hne. destruct e' as [[y α] tc]. rewrite /stB.
    rewrite lookup_insert_ne; first done. intros ->. apply Hne. f_equal.
    eapply nodup_fst_inj; eauto.
  Qed.

  (* The entries as values, for their ghost fragments. *)
  Definition venA (e : eA2) : val := let '(r, x, β, kc) := e in (#r, #x, #lbl:β, #kc)%V.
  Definition venB (e : eB2) : val := let '(y, α, tc) := e in (#y, #lbl:α, #tc)%V.

  Lemma venA_inj e e' : venA e = venA e' → e = e'.
  Proof.
    destruct e as [[[r x] β] kc], e' as [[[r' x'] β'] kc']. simpl.
    intros [= Hr Hx -> ->]. assert (r = r') as -> by lia. by assert (x = x') as -> by lia.
  Qed.
  Lemma venB_inj e e' : venB e = venB e' → e = e'.
  Proof.
    destruct e as [[y α] tc], e' as [[y' α'] tc']. simpl.
    intros [= Hy -> ->]. by assert (y = y') as -> by lia.
  Qed.

  (* What holds of the state.  [mP] holds an initiator's pairing: unit
     until it accepts a msg2, then its partner; [mD] whether a responder
     has output its key; [mS] the responders' slots between the bound and
     their entry. *)
  Record p2_facts (d q k : nat) (msA msB : list val) (LA : list (nat * eA2)) (LB : list (nat * eB2))
      (P : list (nat * nat)) (U : list nat) (KO TO : gmap nat nat) (Gs : list vgG)
      (mEA mEB mP mD mS : gmap loc val) : Prop := {
    f_kq : (k ≤ q)%nat;
    f_len : (length LA + length LB + size mS ≤ k)%nat;
    f_okA : Forall sigm_msg_ok msA;
    f_okB : Forall sigm_msg_ok msB;
    f_idxA : ∀ i e, (i, e) ∈ LA → (i < length LA)%nat;
    f_ndA : NoDup LA.*1;
    f_idxB : ∀ j e, (j, e) ∈ LB → (j < length LB)%nat;
    f_ndB : NoDup LB.*1;
    f_ndX : NoDup (mA2 LA).*1;
    f_ndY : NoDup (mB2 LB).*1;
    f_Gs : ∀ X, X ∈ Gs → X ∉ (mA2 LA).*1;
    f_ndG : NoDup Gs;
    f_bndA : ∀ i r x β kc, (i, (r, x, β, kc)) ∈ LA → (0 < r ≤ S n'')%nat ∧ (x ≤ S n'')%nat;
    f_bndB : ∀ j y α tc, (j, (y, α, tc)) ∈ LB → (y ≤ S n'')%nat;
    f_msB : (∀ m, m ∈ msB → ∃ X j e, m = enc_msg2 (0%Z, 1%Z, X, yB2 e) ∧ (j, e) ∈ LB ∧
              (X ∈ (mA2 LA).*1 ∨ X ∈ Gs))%type;
    f_msB_uniq : ∀ X X' Y, enc_msg2 (0%Z, 1%Z, X, Y) ∈ msB → enc_msg2 (0%Z, 1%Z, X', Y) ∈ msB → X = X';
    f_msA : (∀ m, m ∈ msA → ∃ i j eA eB, m = enc_msg3 (0%Z, 1%Z, xA2 eA, yB2 eB) ∧
              (i, j) ∈ P ∧ (i, eA) ∈ LA ∧ (j, eB) ∈ LB)%type;
    f_P : (∀ i j, (i, j) ∈ P → ∃ eA eB, (i, eA) ∈ LA ∧ (j, eB) ∈ LB ∧
              enc_msg2 (0%Z, 1%Z, xA2 eA, yB2 eB) ∈ msB)%type;
    f_ndP1 : NoDup P.*1;
    f_ndP2 : NoDup P.*2;
    f_KO : (∀ i κ, KO !! i = Some κ → ∃ j r x β kc y α tc t, (i, j) ∈ P ∧
              (i, (r, x, β, kc)) ∈ LA ∧ (j, (y, α, tc)) ∈ LB ∧ TO !! j = Some t ∧
              g ^+ κ = keyg d r x y t)%type;
    f_TO : (∀ j t, TO !! j = Some t → ∃ i, (i, j) ∈ P ∧ is_Some (KO !! i))%type;
    f_U : (∀ i, i ∈ U → ∃ j, (i, j) ∈ P ∧ mD !! nkey j = Some #true)%type;
    f_mEA : (∀ l v, mEA !! l = Some v → ∃ i e, l = nkey i ∧ v = venA e ∧ (i, e) ∈ LA)%type;
    f_mEB : (∀ l v, mEB !! l = Some v → ∃ j e, l = nkey j ∧ v = venB e ∧ (j, e) ∈ LB)%type;
    f_mP : (∀ l v, mP !! l = Some v → ∃ i, l = nkey i ∧ (i < length LA)%nat ∧
              ((v = LitV LitUnit ∧ i ∉ P.*1) ∨ ∃ j : nat, v = LitV (LitInt (Z.of_nat j)) ∧ (i, j) ∈ P))%type;
    f_mD : (∀ l v, mD !! l = Some v → ∃ j, l = nkey j ∧ (j < length LB)%nat)%type;
    f_mS : (∀ l v, mS !! l = Some v → ∃ k', l = nkey k' ∧ (k' < k)%nat)%type;
  }.

  Arguments f_kq {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_len {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_okA {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_okB {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_idxA {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_ndA {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_idxB {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_ndB {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_ndX {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_ndY {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_Gs {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_ndG {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_bndA {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_bndB {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_msB {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_msB_uniq {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_msA {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_P {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_ndP1 {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_ndP2 {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_KO {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_TO {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_U {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_mEA {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_mEB {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_mP {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_mD {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
  Arguments f_mS {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.

  Ltac destr_f Hf :=
    pose proof Hf as [Hkq Hlen HokA HokB HidxA HndA HidxB HndB HndX HndY HGs HndG HbndA HbndB
                      HmsB HmsBu HmsA HP HndP1 HndP2 HKO HTO HU HmEA HmEB HmP HmD HmS].

  Lemma enc_msg2_inj m m' : enc_msg2 m = enc_msg2 m' → m = m'.
  Proof.
    intros Heq. pose proof (dec_enc_msg2 m) as Hd. rewrite Heq dec_enc_msg2 in Hd. by simplify_eq.
  Qed.

  Section facts.
    Context (d q k : nat) (msA msB : list val) (LA : list (nat * eA2)) (LB : list (nat * eB2))
      (P : list (nat * nat)) (U : list nat) (KO TO : gmap nat nat) (Gs : list vgG)
      (mEA mEB mP mD mS : gmap loc val).
    Context (Hf : p2_facts d q k msA msB LA LB P U KO TO Gs mEA mEB mP mD mS).

    Lemma P_fst_lt i : i ∈ P.*1 → (i < length LA)%nat.
    Proof.
      destr_f Hf. intros ([i' j] & -> & Hin)%list_elem_of_fmap.
      destruct (HP _ _ Hin) as (eA & eB & HA & _). by eapply HidxA.
    Qed.

    Lemma KO_fresh : KO !! length LA = None.
    Proof.
      destr_f Hf. apply eq_None_not_Some. intros [κ Hκ].
      destruct (HKO _ _ Hκ) as (j & r & x & β & kc & y & α & tc & t & _ & HA & _).
      apply HidxA in HA. lia.
    Qed.

    Lemma TO_fresh : TO !! length LB = None.
    Proof.
      destr_f Hf. apply eq_None_not_Some. intros [t Ht].
      destruct (HTO _ _ Ht) as (i & Hin & _). destruct (HP _ _ Hin) as (eA & eB & _ & HB & _).
      apply HidxB in HB. lia.
    Qed.

    Lemma mEA_fresh : mEA !! nkey (length LA) = None.
    Proof.
      destr_f Hf. apply eq_None_not_Some. intros [v Hv].
      destruct (HmEA _ _ Hv) as (i & e & Hi & _ & Hin). apply nkey_inj in Hi. subst.
      apply HidxA in Hin. lia.
    Qed.
    Lemma mP_fresh : mP !! nkey (length LA) = None.
    Proof.
      destr_f Hf. apply eq_None_not_Some. intros [v Hv].
      destruct (HmP _ _ Hv) as (i & Hi & Hlt & _). apply nkey_inj in Hi. lia.
    Qed.
    Lemma mEB_fresh : mEB !! nkey (length LB) = None.
    Proof.
      destr_f Hf. apply eq_None_not_Some. intros [v Hv].
      destruct (HmEB _ _ Hv) as (j & e & Hj & _ & Hin). apply nkey_inj in Hj. subst.
      apply HidxB in Hin. lia.
    Qed.
    Lemma mD_fresh : mD !! nkey (length LB) = None.
    Proof.
      destr_f Hf. apply eq_None_not_Some. intros [v Hv].
      destruct (HmD _ _ Hv) as (j & Hj & Hlt). apply nkey_inj in Hj. lia.
    Qed.
    Lemma mS_fresh : mS !! nkey k = None.
    Proof.
      destr_f Hf. apply eq_None_not_Some. intros [v Hv].
      destruct (HmS _ _ Hv) as (k' & Hk & Hlt). apply nkey_inj in Hk. lia.
    Qed.

    Lemma KO_TO_none i j : (i, j) ∈ P → KO !! i = None → TO !! j = None.
    Proof.
      destr_f Hf. intros Hij HK. apply eq_None_not_Some. intros [t Ht].
      destruct (HTO _ _ Ht) as (i' & Hin & Hs).
      rewrite (pair_snd_inj _ _ _ _ HndP2 Hin Hij) HK in Hs. by destruct Hs.
    Qed.

    Lemma KO_some i j r x β kc y α tc κ :
      (i, j) ∈ P → (i, (r, x, β, kc)) ∈ LA → (j, (y, α, tc)) ∈ LB → KO !! i = Some κ →
      (∃ t, TO !! j = Some t ∧ g ^+ κ = keyg d r x y t)%type.
    Proof.
      destr_f Hf. intros Hij HA HB HK.
      destruct (HKO _ _ HK) as (j' & r' & x' & β' & kc' & y' & α' & tc' & t & Hij' & HA' & HB' & HT & Heq).
      assert (j' = j) as -> by (eapply nodup_fst_inj; eauto).
      pose proof (nodup_fst_inj _ _ _ _ HndA HA HA') as HeA.
      pose proof (nodup_fst_inj _ _ _ _ HndB HB HB') as HeB.
      simplify_eq. eauto.
    Qed.

    Lemma U_fresh i j : (i, j) ∈ P → mD !! nkey j = Some #false → i ∉ U.
    Proof.
      destr_f Hf. intros Hij HD Hi. destruct (HU _ Hi) as (j' & Hij' & HD').
      assert (j' = j) as -> by (eapply nodup_fst_inj; eauto). by rewrite HD in HD'.
    Qed.

    (* A new initiator session, past the bound. *)
    Lemma facts_freshA r x β kc :
      (k < q)%nat → (0 < r ≤ S n'')%nat → (x ≤ S n'')%nat →
      g ^+ x ∉ (mA2 LA).*1 → g ^+ x ∉ Gs →
      p2_facts d q (S k) msA msB ((length LA, (r, x, β, kc)) :: LA) LB P U KO TO Gs
        (<[nkey (length LA) := venA (r, x, β, kc)]> mEA) mEB
        (<[nkey (length LA) := LitV LitUnit]> mP) mD mS.
    Proof.
      intros Hk Hr Hx HxA HxG. pose proof P_fst_lt as HPlt. destr_f Hf.
      constructor; rewrite ?mA2_cons /=.
      - lia.
      - simpl in Hlen. lia.
      - done.
      - done.
      - intros i e [[= -> ->]|Hin]%elem_of_cons; [lia|]. apply HidxA in Hin. lia.
      - constructor; last done. intros ([i e] & Heq & Hin)%list_elem_of_fmap. simpl in Heq. subst.
        apply HidxA in Hin. lia.
      - done.
      - done.
      - by constructor.
      - done.
      - intros X HX [->|Hin]%elem_of_cons; [done|by eapply HGs].
      - done.
      - intros i r' x' β' kc' [[= -> -> -> -> ->]|Hin]%elem_of_cons; [lia|by eapply HbndA].
      - done.
      - intros m Hm. destruct (HmsB m Hm) as (X & j & e & -> & Hj & HX). exists X, j, e.
        split_and!; try done. destruct HX as [HX|HX]; [left; by right|by right].
      - done.
      - intros m Hm. destruct (HmsA m Hm) as (i & j & eA & eB & -> & Hij & HiA & HjB).
        exists i, j, eA, eB. split_and!; try done. by right.
      - intros i j Hij. destruct (HP i j Hij) as (eA & eB & HA & HB & Hm).
        exists eA, eB. split_and!; try done. by right.
      - done.
      - done.
      - intros i κ Hκ.
        destruct (HKO i κ Hκ) as (j & r' & x' & β' & kc' & y & α & tc & t & Hij & HA & HB & HT & Heq).
        exists j, r', x', β', kc', y, α, tc, t. split_and!; try done. by right.
      - done.
      - done.
      - intros l v Hl. destruct (decide (l = nkey (length LA))) as [->|Hne].
        + rewrite lookup_insert_eq in Hl. simplify_eq. exists (length LA), (r, x, β, kc).
          split_and!; [done|done|by left].
        + rewrite lookup_insert_ne in Hl; last congruence.
          destruct (HmEA l v Hl) as (i & e & -> & -> & Hin). exists i, e. split_and!; [done|done|by right].
      - done.
      - intros l v Hl. destruct (decide (l = nkey (length LA))) as [->|Hne].
        + rewrite lookup_insert_eq in Hl. simplify_eq. exists (length LA). split_and!; [done|lia|].
          left. split; first done. intros Hin. apply HPlt in Hin. lia.
        + rewrite lookup_insert_ne in Hl; last congruence.
          destruct (HmP l v Hl) as (i & -> & Hi & Hv). exists i. split_and!; [done|lia|done].
      - done.
      - intros l v Hl. destruct (HmS l v Hl) as (k' & -> & Hk'). exists k'. split; [done|lia].
    Qed.

    (* Initiator [i] accepts responder [j]'s msg2 and signs msg3. *)
    Lemma facts_pair i j eA eB :
      (i, eA) ∈ LA → (j, eB) ∈ LB → enc_msg2 (0%Z, 1%Z, xA2 eA, yB2 eB) ∈ msB →
      mP !! nkey i = Some (LitV LitUnit) →
      p2_facts d q k (enc_msg3 (0%Z, 1%Z, xA2 eA, yB2 eB) :: msA) msB LA LB ((i, j) :: P) U KO TO Gs
        mEA mEB (<[nkey i := LitV (LitInt (Z.of_nat j))]> mP) mD mS.
    Proof.
      intros HA HB Hm HmPi. destr_f Hf.
      assert (i ∉ P.*1) as HiP.
      { destruct (HmP _ _ HmPi) as (i' & Hi' & _ & [[_ ?]|(j' & Heq & _)]).
        - apply nkey_inj in Hi'. by subst.
        - done. }
      assert (j ∉ P.*2) as HjP.
      { intros ([i' j'] & Heq & Hin)%list_elem_of_fmap. simpl in Heq. subst j'.
        destruct (HP _ _ Hin) as (eA' & eB' & HA' & HB' & Hm').
        assert (eB' = eB) as -> by (eapply nodup_fst_inj; eauto).
        pose proof (HmsBu _ _ _ Hm Hm') as HX.
        destruct (xA2_inj _ _ _ _ _ HndX HndA HA HA' HX) as [<- _].
        apply HiP. apply list_elem_of_fmap. by exists (i, j). }
      constructor; simpl; try done.
      - constructor; [apply bytes_msg_ok, enc_msg3_ok|done].
      - intros m [->|Hm2]%elem_of_cons.
        + exists i, j, eA, eB. split_and!; [done|by left|done|done].
        + destruct (HmsA m Hm2) as (i' & j' & eA' & eB' & -> & Hij & HiA & HjB).
          exists i', j', eA', eB'. split_and!; try done. by right.
      - intros i' j' [[= -> ->]|Hin]%elem_of_cons; [by exists eA, eB|by apply HP].
      - by constructor.
      - by constructor.
      - intros i' κ Hκ.
        destruct (HKO i' κ Hκ) as (j' & r' & x' & β' & kc' & y & α & tc & t & Hij & HA' & HB' & HT & Heq).
        exists j', r', x', β', kc', y, α, tc, t. split_and!; try done. by right.
      - intros j' t Ht. destruct (HTO _ _ Ht) as (i' & Hin & Hs). exists i'. split; [by right|done].
      - intros i' Hi'. destruct (HU _ Hi') as (j' & Hin & Hd). exists j'. split; [by right|done].
      - intros l v Hl. destruct (decide (l = nkey i)) as [->|Hne].
        + rewrite lookup_insert_eq in Hl. simplify_eq. exists i. split_and!; [done|by eapply HidxA|].
          right. exists j. split; [done|by left].
        + rewrite lookup_insert_ne in Hl; last congruence.
          destruct (HmP _ _ Hl) as (i' & -> & Hi' & Hv). exists i'. split_and!; [done|done|].
          destruct Hv as [[-> Hn]|(j' & -> & Hin)].
          * left. split; first done. intros [Heq|Hin]%elem_of_cons; [by subst|done].
          * right. exists j'. split; [done|by right].
    Qed.

    (* The key of a pair, first output. *)
    Lemma facts_key i j r x β kc y α tc t κ :
      (i, j) ∈ P → (i, (r, x, β, kc)) ∈ LA → (j, (y, α, tc)) ∈ LB → g ^+ κ = keyg d r x y t →
      p2_facts d q k msA msB LA LB P U (<[i:=κ]> KO) (<[j:=t]> TO) Gs mEA mEB mP mD mS.
    Proof.
      intros Hij HA HB Hκ. destr_f Hf. constructor; try done.
      - intros i' κ' Hκ'. destruct (decide (i' = i)) as [->|Hne].
        + rewrite lookup_insert_eq in Hκ'. simplify_eq.
          exists j, r, x, β, kc, y, α, tc, t. split_and!; try done. by rewrite lookup_insert_eq.
        + rewrite lookup_insert_ne in Hκ'; last congruence.
          destruct (HKO _ _ Hκ') as (j' & r' & x' & β' & kc' & y' & α' & tc' & t' & Hij' & HA' & HB' & HT & Heq).
          exists j', r', x', β', kc', y', α', tc', t'. split_and!; try done.
          rewrite lookup_insert_ne; first done. intros <-. apply Hne. eapply pair_snd_inj; eauto.
      - intros j' t' Ht'. destruct (decide (j' = j)) as [->|Hne].
        + exists i. split; first done. rewrite lookup_insert_eq. by eexists.
        + rewrite lookup_insert_ne in Ht'; last congruence.
          destruct (HTO _ _ Ht') as (i' & Hin & [κ' Hκ']). exists i'. split; first done.
          destruct (decide (i' = i)) as [->|Hne'].
          * rewrite lookup_insert_eq. by eexists.
          * rewrite lookup_insert_ne; [by eexists|congruence].
    Qed.
    (* A responder session past the bound takes a slot. *)
    Lemma facts_start_slot :
      (k < q)%nat →
      p2_facts d q (S k) msA msB LA LB P U KO TO Gs mEA mEB mP mD
        (<[nkey k := LitV LitUnit]> mS).
    Proof.
      intros Hk. pose proof mS_fresh as Hfr. destr_f Hf. constructor; try done; try lia.
      - rewrite map_size_insert_None //. lia.
      - intros l v Hl. destruct (decide (l = nkey k)) as [->|Hne].
        + exists k. split; [done|lia].
        + rewrite lookup_insert_ne in Hl; last congruence.
          destruct (HmS l v Hl) as (k' & -> & Hk'). exists k'. split; [done|lia].
    Qed.

    (* A half key that no initiator has made, kept. *)
    Lemma facts_garbage X :
      X ∉ (mA2 LA).*1 → X ∉ Gs →
      p2_facts d q k msA msB LA LB P U KO TO (X :: Gs) mEA mEB mP mD mS.
    Proof.
      intros HXA HXG. destr_f Hf. constructor; try done.
      - intros Z [->|HZ]%elem_of_cons; [done|by apply HGs].
      - by constructor.
      - intros m Hm. destruct (HmsB m Hm) as (X' & j & e & -> & Hj & HX'). exists X', j, e.
        split_and!; try done. destruct HX' as [HX'|HX']; [by left|right; by right].
    Qed.

    (* A responder's entry, made with its slot, and its signed msg2. *)
    Lemma facts_respond X y α tc k0 v :
      (y ≤ S n'')%nat → g ^+ y ∉ (mB2 LB).*1 → (X ∈ (mA2 LA).*1 ∨ X ∈ Gs) →
      mS !! nkey k0 = Some v →
      p2_facts d q k msA (enc_msg2 (0%Z, 1%Z, X, g ^+ y) :: msB) LA
        ((length LB, (y, α, tc)) :: LB) P U KO TO Gs mEA
        (<[nkey (length LB) := venB (y, α, tc)]> mEB) mP
        (<[nkey (length LB) := LitV (LitBool false)]> mD) (delete (nkey k0) mS).
    Proof.
      intros Hy HyB HX Hk0. destr_f Hf.
      assert (size mS ≠ 0%nat) by (eapply map_size_ne_0_lookup_2; eauto).
      constructor; rewrite ?mB2_cons /=.
      - done.
      - rewrite map_size_delete_Some; last by eexists. simpl in *. lia.
      - done.
      - constructor; [apply bytes_msg_ok, enc_msg2_ok|done].
      - done.
      - done.
      - intros j e [[= -> ->]|Hin]%elem_of_cons; [lia|]. apply HidxB in Hin. lia.
      - constructor; last done. intros ([j e] & Heq & Hin)%list_elem_of_fmap. simpl in Heq. subst.
        apply HidxB in Hin. lia.
      - done.
      - by constructor.
      - done.
      - done.
      - done.
      - intros j y' α' tc' [[= -> -> -> ->]|Hin]%elem_of_cons; [lia|by eapply HbndB].
      - intros m [->|Hm]%elem_of_cons.
        + exists X, (length LB), (y, α, tc). split_and!; [done|by left|done].
        + destruct (HmsB m Hm) as (X' & j & e & -> & Hj & HX'). exists X', j, e.
          split_and!; [done|by right|done].
      - intros X1 X2 Y Hm1 Hm2.
        assert (∀ X3, enc_msg2 (0%Z, 1%Z, X3, Y) ∈ msB → Y ≠ g ^+ y) as Hold.
        { intros X3 Hm3 HY. destruct (HmsB _ Hm3) as (X4 & j & e & Heq & Hj & _).
          apply enc_msg2_inj in Heq. injection Heq as HX34 HYe. apply HyB.
          rewrite -HY HYe. by eapply mB2_fst_in. }
        apply elem_of_cons in Hm1 as [Hm1|Hm1]; apply elem_of_cons in Hm2 as [Hm2|Hm2].
        + apply enc_msg2_inj in Hm1, Hm2. by simplify_eq.
        + apply enc_msg2_inj in Hm1. simplify_eq. by destruct (Hold _ Hm2).
        + apply enc_msg2_inj in Hm2. simplify_eq. by destruct (Hold _ Hm1).
        + by eapply HmsBu.
      - intros m Hm. destruct (HmsA m Hm) as (i & j & eA & eB & -> & Hij & HiA & HjB).
        exists i, j, eA, eB. split_and!; try done. by right.
      - intros i j Hij. destruct (HP i j Hij) as (eA & eB & HA & HB & Hm).
        exists eA, eB. split_and!; try done; by right.
      - done.
      - done.
      - intros i κ Hκ.
        destruct (HKO i κ Hκ) as (j & r' & x' & β' & kc' & y' & α' & tc' & t & Hij & HA & HB & HT & Heq).
        exists j, r', x', β', kc', y', α', tc', t. split_and!; try done. by right.
      - done.
      - intros i Hi. destruct (HU i Hi) as (j & Hij & HD). exists j. split; first done.
        rewrite lookup_insert_ne; first done. intros Heq. apply nkey_inj in Heq.
        destruct (HmD _ _ HD) as (j' & Hj' & Hlt). apply nkey_inj in Hj'. lia.
      - done.
      - intros l v' Hl. destruct (decide (l = nkey (length LB))) as [->|Hne].
        + rewrite lookup_insert_eq in Hl. simplify_eq. exists (length LB), (y, α, tc).
          split_and!; [done|done|by left].
        + rewrite lookup_insert_ne in Hl; last congruence.
          destruct (HmEB l v' Hl) as (j & e & -> & -> & Hin). exists j, e. split_and!; [done|done|by right].
      - done.
      - intros l v' Hl. destruct (decide (l = nkey (length LB))) as [->|Hne].
        + exists (length LB). split; [done|lia].
        + rewrite lookup_insert_ne in Hl; last congruence.
          destruct (HmD l v' Hl) as (j & -> & Hj). exists j. split; [done|lia].
      - intros l v' Hl. apply lookup_delete_Some in Hl as [_ Hl]. by apply HmS in Hl.
    Qed.

    (* A responder outputs its partner's key. *)
    Lemma facts_done i j :
      (i, j) ∈ P → mD !! nkey j = Some (LitV (LitBool false)) →
      p2_facts d q k msA msB LA LB P (i :: U) KO TO Gs mEA mEB mP
        (<[nkey j := LitV (LitBool true)]> mD) mS.
    Proof.
      intros Hij HD. destr_f Hf. constructor; try done.
      - intros i' [->|Hi']%elem_of_cons.
        + exists j. split; first done. by rewrite lookup_insert_eq.
        + destruct (HU _ Hi') as (j' & Hij' & HD'). exists j'. split; first done.
          destruct (decide (j' = j)) as [->|Hne]; first by rewrite lookup_insert_eq.
          rewrite lookup_insert_ne //. intros Heq. apply nkey_inj in Heq. congruence.
      - intros l v Hl. destruct (decide (l = nkey j)) as [->|Hne].
        + destruct (HmD _ _ HD) as (j' & Hj' & Hlt). apply nkey_inj in Hj'. subst j'.
          exists j. split; [done|lia].
        + rewrite lookup_insert_ne in Hl; last congruence. by eapply HmD.
    Qed.
  End facts.

  Definition p2_inv (d q : nat)
      (uL uR lA lA' lB lB' cA nA hA cB nB hB ow cAF cBF ks us : loc)
      (γEA γEB γP γD γS γG : gname) : iPropD Σ :=
    ∃ (k nF : nat) (msA msB : list val) (LA : list (nat * eA2)) (LB : list (nat * eB2))
      (P : list (nat * nat)) (U : list nat) (KO TO : gmap nat nat) (Gs : list vgG)
      (mEA mEB mP mD mS : gmap loc val),
      uL ↦ₗ #k ∗ uR ↦ᵣ #k ∗
      lA ↦ₗ memfn msA ∗ lA' ↦ᵣ memfn msA ∗ lB ↦ₗ memfn msB ∗ lB' ↦ᵣ memfn msB ∗
      cA ↦ₗ #(length LA) ∗ cAF ↦ᵣ #(length LA) ∗ nA ↦ₗ itbl fAl2 LA ∗ ks ↦ᵣ itbl fK2 LA ∗
      hA ↦ₗ gtbl gAl2 (mA2 LA) ∗ ow ↦ᵣ gtbl gO2 (mA2 LA) ∗
      cB ↦ₗ #(length LB) ∗ cBF ↦ᵣ #nF ∗ nB ↦ₗ itbl fBl2 LB ∗ hB ↦ₗ gtbl gBl2 (mB2 LB) ∗
      us ↦ᵣ usedfn U ∗
      ([∗ list] ie ∈ LA, stA KO ie) ∗ ([∗ list] je ∈ LB, stB TO je) ∗
      ⎡↯ (INR ((q - k) * (2 * q + 1)) / Nr)⎤ ∗ ⎡↯ (INR (length Gs * (q - length LA)) / Nr)⎤ ∗
      ⎡ghost_map_auth γEA 1 mEA⎤ ∗ ⎡ghost_map_auth γEB 1 mEB⎤ ∗
      ⎡ghost_map_auth γP 1 mP⎤ ∗ ⎡ghost_map_auth γD 1 mD⎤ ∗ ⎡ghost_map_auth γS 1 mS⎤ ∗
      ⎡ghost_map_auth γG 1 (gs_map Gs)⎤ ∗
      ⎡[∗ list] x ∈ Gs, gkey x ↪[γG]□ LitV LitUnit⎤ ∗
      ⎡[∗ list] ie ∈ LA, nkey ie.1 ↪[γEA]□ venA ie.2⎤ ∗
      ⎡[∗ list] je ∈ LB, nkey je.1 ↪[γEB]□ venB je.2⎤ ∗
      ⌜p2_facts d q k msA msB LA LB P U KO TO Gs mEA mEB mP mD mS⌝.

  (* Ghost maps with exclusive fragments, in the logic over directions. *)
  Lemma gm_insert_ex_D γ (m : gmap loc val) k v :
    m !! k = None →
    ⎡ghost_map_auth γ 1 m⎤ ⊢@{iPropD Σ} |==> ⎡ghost_map_auth γ 1 (<[k:=v]> m)⎤ ∗ ⎡k ↪[γ] v⎤.
  Proof.
    intros. rewrite -embed_sep -embed_bupd. apply embed_mono. iIntros "H".
    by iApply (ghost_map_insert with "H").
  Qed.
  Lemma gm_lookup_ex_D γ (m : gmap loc val) k v :
    ⎡ghost_map_auth γ 1 m⎤ ∗ ⎡k ↪[γ] v⎤ ⊢@{iPropD Σ} ⌜m !! k = Some v⌝.
  Proof.
    rewrite -embed_sep -embed_pure. apply embed_mono. iIntros "[H1 H2]".
    iApply (ghost_map_lookup with "H1 H2").
  Qed.
  Lemma gm_update_D γ (m : gmap loc val) k v w :
    ⎡ghost_map_auth γ 1 m⎤ ∗ ⎡k ↪[γ] v⎤ ⊢@{iPropD Σ} |==> ⎡ghost_map_auth γ 1 (<[k:=w]> m)⎤ ∗ ⎡k ↪[γ] w⎤.
  Proof.
    rewrite -embed_sep -embed_sep -embed_bupd. apply embed_mono. iIntros "[H1 H2]".
    iApply (ghost_map_update with "H1 H2").
  Qed.
  Lemma gm_persist_D γ (k : loc) (v : val) :
    ⎡k ↪[γ] v⎤ ⊢@{iPropD Σ} |==> ⎡k ↪[γ]□ v⎤.
  Proof.
    rewrite -embed_bupd. apply embed_mono. iIntros "H". iApply (ghost_map_elem_persist with "H").
  Qed.
  Lemma gm_delete_D γ (m : gmap loc val) k v :
    ⎡ghost_map_auth γ 1 m⎤ ∗ ⎡k ↪[γ] v⎤ ⊢@{iPropD Σ} |==> ⎡ghost_map_auth γ 1 (delete k m)⎤.
  Proof.
    rewrite -embed_sep -embed_bupd. apply embed_mono. iIntros "[H1 H2]".
    iApply (ghost_map_delete with "H1 H2").
  Qed.

  (* An entry's fragment, from the invariant's list. *)
  Lemma frag_A γ (LA : list (nat * eA2)) i e :
    (i, e) ∈ LA →
    ⎡[∗ list] ie ∈ LA, nkey ie.1 ↪[γ]□ venA ie.2⎤ ⊢@{iPropD Σ} ⎡nkey i ↪[γ]□ venA e⎤.
  Proof. intros Hin. apply embed_mono. iIntros "H". by iApply (big_sepL_elem_of _ _ _ Hin with "H"). Qed.
  Lemma frag_B γ (LB : list (nat * eB2)) j e :
    (j, e) ∈ LB →
    ⎡[∗ list] je ∈ LB, nkey je.1 ↪[γ]□ venB je.2⎤ ⊢@{iPropD Σ} ⎡nkey j ↪[γ]□ venB e⎤.
  Proof. intros Hin. apply embed_mono. iIntros "H". by iApply (big_sepL_elem_of _ _ _ Hin with "H"). Qed.

  Ltac merge_fill := rewrite ?fill_app /=.

  (* The first output of a pair's key: the left's t, read from the
     responder's tape, against the right's κ, read from the initiator's,
     coupled along [kmap]. *)
  Lemma eq_force_getkey Kl Kr E X R d r x y (α tc β kc : loc) (ot oκ : option nat) :
    (0 < d ≤ S n'')%nat → (0 < r ≤ S n'')%nat →
    (ot = None ↔ oκ = None) →
    (∀ t κ, ot = Some t → oκ = Some κ → g ^+ κ = keyg d r x y t) →
    α ↪ₗN (n; []) ∗ tc ↦ₗ tcv ot ∗ β ↪ᵣN (n; []) ∗ kc ↦ᵣ kcv oκ ∗
    (∀ t κ, ⌜g ^+ κ = keyg d r x y t⌝ -∗
       ⌜(ot = None ∧ oκ = None) ∨ (ot = Some t ∧ oκ = Some κ)⌝ -∗
       α ↪ₗN (n; []) -∗ tc ↦ₗ tcv (Some t) -∗ β ↪ᵣN (n; []) -∗ kc ↦ᵣ kcv (Some κ) -∗
       EQ fill Kl #t ≈ fill Kr (vgval (g ^+ κ)) @ E <|X|> {{ R }})
    ⊢ EQ fill Kl (lz_force #lbl:α #tc) ≈ fill Kr (getkey (#lbl:β, #kc)%V) @ E <|X|> {{ R }}.
  Proof.
    intros Hd Hr Hiff Hsome. iIntros "(Hα & Htc & Hβ & Hkc & H)". rewrite /lz_force /getkey.
    eq_pures'.
    destruct ot as [t|], oκ as [κ|]; simpl.
    - eq_load_l. eq_load_r. merge_fill. eq_pures'.
      iApply ("H" with "[] [] Hα Htc Hβ Hkc"); iPureIntro; [by apply Hsome|by right].
    - exfalso. destruct Hiff as [_ H2]. by specialize (H2 eq_refl).
    - exfalso. destruct Hiff as [H2 _]. by specialize (H2 eq_refl).
    - eq_load_l. eq_load_r. merge_fill. eq_pures'.
      pose proof (kmap_bij n_prime d r x y Hd Hr) as Hbij.
      iApply (eq_couple_tapes_bij _ (S n'') (kmap d r x y)).
      { intros. by apply kmap_lt. }
      iFrame "Hα Hβ". iIntros (t Ht) "[Hα Hβ]". simpl.
      eq_rand_l as "%". merge_fill. eq_rand_r as "%". merge_fill. eq_pures'.
      eq_store_l. merge_fill. eq_pures'. eq_store_r. merge_fill. eq_pures'.
      iApply ("H" $! t (kmap d r x y t) with "[] [] Hα Htc Hβ Hkc").
      + iPureIntro. apply (kmap_g n_prime). lia.
      + iPureIntro. by left.
  Qed.

  Definition NP2 : namespace := nroot .@ "sdhke_p2".

  Ltac open_p2 k nF msA msB LA LB P U KO TO Gs mEA mEB mP mD mS Hf :=
    iApply (eq_na_open _ _ NP2); first done; iFrame "Hinv"; iIntros "[>Hi Hclose]";
    iDestruct "Hi" as (k nF msA msB LA LB P U KO TO Gs mEA mEB mP mD mS)
      "(HuL & HuR & HlA & HlA' & HlB & HlB' & HcA & HcAF & HnA & Hks & HhA & How & HcB & HcBF & HnB & HhB & Hus & HstA & HstB & Hpool & Hgp & HγEA & HγEB & HγP & HγD & HγS & HγG & #HGs & #HEA & #HEB & %Hfacts_tmp)";
    rename Hfacts_tmp into Hf.

  Ltac close_p2 :=
    iApply eq_na_close_rule; iFrame "Hclose";
    iSplitL "HuL HuR HlA HlA' HlB HlB' HcA HcAF HnA Hks HhA How HcB HcBF HnB HhB Hus HstA HstB Hpool Hgp HγEA HγEB HγP HγD HγS HγG";
    [iNext; iExists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _; iFrame "∗ #"; by iPureIntro|].

  Ltac port_none :=
    iApply eq_value; iModIntro; iEval (rewrite eq_lift_option); by iLeft.


  (* The credits. *)
  Lemma p2_pool_split (q k : nat) :
    (k < q)%nat →
    (INR ((q - k) * (2 * q + 1))%nat / Nr
     = INR (2 * q + 1)%nat / Nr + INR ((q - S k) * (2 * q + 1))%nat / Nr)%R.
  Proof.
    intros. assert ((q - k) * (2 * q + 1) = (2 * q + 1) + (q - S k) * (2 * q + 1))%nat as -> by nia.
    rewrite plus_INR /Rdiv Rmult_plus_distr_r //.
  Qed.

  Lemma cred_le (a b : nat) : (a ≤ b)%nat → (0 <= INR a / Nr <= INR b / Nr)%R.
  Proof.
    intros. split; first apply cred_nonneg.
    apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat, Nr_pos|apply le_INR; lia].
  Qed.

  Lemma cred_add (a b : nat) : (INR a / Nr + INR b / Nr = INR (a + b)%nat / Nr)%R.
  Proof. rewrite plus_INR /Rdiv Rmult_plus_distr_r //. Qed.

  Lemma Z_succ_nat' (k : nat) : (Z.of_nat k + 1)%Z = Z.of_nat (S k).
  Proof. lia. Qed.


  (* The ports of the functionality and of the simulator, as the creation
     of [IL_Q] makes them. *)
  Definition fA_v (cA ks : loc) (run_a : val) : val :=
    (λ: "net",
       let: "i" := !#cA in
       #cA <- "i" + #1;;
       let: "β" := alloc #n in
       let: "kc" := ref NONE in
       let: "ks" := !#ks in
       #ks <- (λ: "i'", if: "i'" = "i" then SOME ("β", "kc") else "ks" "i'");;
       if: run_a ("i", "net") then SOME (getkey ("β", "kc")) else NONE)%V.
  Definition fB_v (cB us ks : loc) (run_b : val) : val :=
    (λ: "net",
       let: "j" := !#cB in
       #cB <- "j" + #1;;
       match: run_b ("j", "net") with
         NONE => NONE
       | SOME "i" =>
           let: "us" := !#us in
           if: "us" "i" then NONE
           else
             #us <- (λ: "i'", ("i'" = "i") || ("us" "i'"));;
             let: "ks" := !#ks in
             match: "ks" "i" with
               NONE => NONE
             | SOME "e" => SOME (getkey "e")
             end
       end)%V.
  Definition sA_v (ow : loc) (pA : val) : val :=
    (λ: "in",
       let, ("i", "net") := "in" in
       let, ("send", "recv") := "net" in
       let: "first" := ref #true in
       let: "send'" := λ: "b",
         (if: !"first" then
            "first" <- #false;;
            match: unmarshal_msg1 "b" with
              NONE => #()%V
            | SOME "x" =>
                let: "o" := !#ow in
                #ow <- (λ: "x'", if: veq "x'" "x" then SOME "i" else "o" "x'")
            end
          else #()%V);;
         "send" "b" in
       match: pA ("send'", "recv") with NONE => #false | SOME <> => #true end)%V.
  Definition sB_v (ow : loc) (pB : val) : val :=
    (λ: "in",
       let, ("j", "net") := "in" in
       let, ("send", "recv") := "net" in
       let: "got" := ref #false in
       let: "half" := ref NONE in
       let: "recv'" := λ: <>,
         let: "b" := "recv" #()%V in
         (if: !"got" then #()%V
          else
            "got" <- #true;;
            match: unmarshal_msg1 "b" with
              NONE => #()%V
            | SOME "x" => "half" <- SOME "x"
            end);;
         "b" in
       match: pB ("send", "recv'") with
         NONE => NONE
       | SOME <> =>
           match: !"half" with
             NONE => NONE
           | SOME "x" => let: "o" := !#ow in "o" "x"
           end
       end)%V.

  Lemma portA_p2 θ (q d : nat) (uL uR lA lA' lB lB' cA nA hA cB nB hB ow cAF cBF ks us : loc)
      (γEA γEB γP γD γS γG : gname) (skA vkB : val) :
    sigm_sk_ok skA → sigm_vk_ok vkB → d ≠ 0%nat → (d ≤ n)%nat →
    ⊢ eq_na_inv NP2 (p2_inv d q uL uR lA lA' lB lB' cA nA hA cB nB hB ow cAF cBF ks us γEA γEB γP γD γS γG) -∗
      ⟪ KEPortM θ ⟫
        (port_startF uL q (roleA_port (lib_fn
           (lz_libv (vgval (g ^+ d)) lz_freshA cA nA hA hB true) (sig_part lA lB skA vkB) msg_part)))
        (port_start uR q (fA_v cAF ks (sA_v ow
           (roleA_port (lib_fn dh_real_v (sig_part lA' lB' skA vkB) msg_part))))).
  Proof.
    intros HskA HvkB Hd0 Hd. iIntros "#Hinv".
    iPoseProof (val_typed_eq _ _ sigm_verify_typed) as "#Hvf".
    iPoseProof (val_typed_eq _ _ sigm_sign_typed) as "#Hsg".
    rewrite /port_startF /port_start /fA_v /fB_v /sA_v /sB_v /roleA_port /roleB_port /lib_fn
      /lz_libv /dh_real_v /sig_part /msg_part /sign_fn /open_fn /signI /verifyI.
      rewrite /KEPortM. iEval (rewrite eq_lift_mbang /=). iModIntro.
      iApply eq_lift_arr. iIntros (nl nr) "Hn".
      rewrite /NetP. iEval (rewrite eq_lift_prod) in "Hn".
      iDestruct "Hn" as (sAl sAr rAl rAr) "(-> & -> & #HsA & #HrA)".
      eq_pures'.
      open_p2 k nF msA msB LA LB P U KO TO Gs mEA mEB mP mD mS Hf.
      eq_load_l. eq_load_r. eq_pures'.
      destruct (decide (k < q)%nat) as [Hkq|Hkq]; last first.
      { rewrite bool_decide_eq_false_2; last lia. eq_pures'. close_p2. port_none. }
      rewrite bool_decide_eq_true_2; last lia. eq_pures'.
      eq_store_l. eq_store_r. eq_pures'.
      rewrite /INITIATOR /lz_freshA /lz_half /lz_secret /lz_key. eq_pures'.
      (* F: the session's index, its tape and its cell *)
      eq_load_r. eq_pures'. eq_store_r. eq_pures'.
      eq_alloctape_r β as "Hβ". eq_pures'.
      eq_alloc_r kc as "Hkc". eq_pures'.
      eq_load_r. eq_pures'. eq_store_r. eq_pures'.
      eq_alloc_r fst as "Hfst". eq_pures'.
      (* the session's budget: 1/N for r, |LA|/N and |Gs|/N for x *)
      pose proof (f_len Hf) as Hlen.
      rewrite (p2_pool_split q k); last done.
      iDestruct (ec_split_D with "Hpool") as "[Hbud Hpool]"; [apply cred_nonneg|apply cred_nonneg|].
      iDestruct (ec_weaken_D _ (INR (1 + length LA) / Nr) with "Hbud") as "Hbud".
      { apply cred_le. lia. }
      rewrite -cred_add.
      iDestruct (ec_split_D with "Hbud") as "[H1 HbA]"; [apply cred_nonneg|apply cred_nonneg|].
      (* the left's index and r *)
      eq_load_l. eq_pures'. eq_store_l. eq_pures'.
      eq_reshape_l (rand _)%E. iApply (eq_rand_avoid_l _ _ _ _ 0).
      iSplitL "H1". { rewrite /Nr. iExact "H1". }
      iIntros (r Hr0 Hr). simpl. eq_pures'.
      (* x, coupled, avoiding the earlier initiators' half keys and Gs *)
      rewrite (gp_split (length Gs) (length LA) q); last lia.
      iDestruct (ec_split_D with "Hgp") as "[HbG Hgp]"; [apply cred_nonneg|apply cred_nonneg|].
      iDestruct (ec_combine_D with "[$HbA $HbG]") as "Hav". rewrite cred_add.
      eq_reshape_l (rand _)%E. eq_reshape_r (rand _)%E.
      iApply (eq_couple_rand_rand_avoid_list _ _ (glogs ((mA2 LA).*1 ++ Gs)) (λ x, x)).
      { done. }
      { apply glogs_nodup. apply NoDup_app. split_and!.
        - exact (f_ndX Hf).
        - intros X HX HG. by apply (f_Gs Hf X HG).
        - exact (f_ndG Hf). }
      { apply glogs_bound. }
      rewrite glogs_length length_app length_fmap length_mA2 /Nr. iFrame "Hav".
      iIntros (x Hx Hxl). simpl. eq_pures'.
      assert (g ^+ x ∉ (mA2 LA).*1 ++ Gs) as HxAG by (apply glogs_avoid; [lia|done]).
      apply not_elem_of_app in HxAG as [HxA HxG].
      eq_load_l. eq_pures'. eq_store_l. eq_pures'.
      (* dh_exp: the half key, registered on the left *)
      eq_load_l. eq_pures'. rewrite bool_decide_true //. eq_pures'.
      eq_load_l. eq_pures'. eq_store_l. eq_pures'.
      (* send_msg1; the simulator records the owner *)
      eq_reshape_l (marshal_msg1 _). eq_reshape_r (marshal_msg1 _). iApply marshal_msg1_eq. eq_pures'.
      eq_load_r. eq_pures'. eq_store_r. eq_pures'.
      eq_reshape_r (unmarshal_msg1 _). iApply unmarshal_msg1_r; first apply enc_msg1_ok.
      rewrite dec_enc_msg1 /=. eq_pures'.
      eq_load_r. eq_pures'. eq_store_r. eq_pures'.
      (* the new entry *)
      iEval (rewrite Nat2Z.id) in "Hβ".
      iMod (gm_insert_D γEA mEA (nkey (length LA)) (venA (r, x, β, kc)) with "HγEA") as "[HγEA #HeA]".
      { exact (mEA_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf). }
      iMod (gm_insert_ex_D γP mP (nkey (length LA)) (LitV LitUnit) with "HγP") as "[HγP HtokP]".
      { exact (mP_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf). }
      pose proof (facts_freshA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf r x β kc Hkq
                    ltac:(lia) ltac:(lia) HxA HxG) as Hf'.
      iAssert (⎡[∗ list] ie ∈ ((length LA, (r, x, β, kc)) :: LA), nkey ie.1 ↪[γEA]□ venA ie.2⎤)%I
        as "#HEA'".
      { rewrite big_sepL_cons embed_sep. iFrame "HeA HEA". }
      iAssert ([∗ list] ie ∈ ((length LA, (r, x, β, kc)) :: LA), stA KO ie)%I
        with "[Hβ Hkc HstA]" as "HstA".
      { rewrite big_sepL_cons. iFrame "HstA".
        rewrite /stA /= (KO_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf). iFrame. }
      iApply eq_na_close_rule. iFrame "Hclose".
      iSplitL "HuL HuR HlA HlA' HlB HlB' HcA HcAF HnA Hks HhA How HcB HcBF HnB HhB Hus HstA HstB Hpool Hgp HγEA HγEB HγP HγD HγS HγG".
      { iNext. iExists (S k), nF, msA, msB, ((length LA, (r, x, β, kc)) :: LA), LB, P, U, KO, TO, Gs,
          (<[nkey (length LA) := venA (r, x, β, kc)]> mEA), mEB,
          (<[nkey (length LA) := LitV LitUnit]> mP), mD, mS.
        rewrite !Z_succ_nat'. simpl. iFrame "∗ #". by iPureIntro. }
      clear Hf'. iClear "HGs HEA HEB HEA'".
      eq_reshape_l (sAl _). eq_reshape_r (sAr _).
      iApply (eq_call_net θ Bytes 𝟙%T (fst ↦ᵣ #false ∗ ⎡nkey (length LA) ↪[γP] LitV LitUnit⎤)%I
                with "HsA [] [$Hfst $HtokP]"); try (intros; apply _).
      { iApply eq_bytes. apply enc_msg1_ok. }
      iIntros "!>" (??) "Hu [Hfst HtokP]". iEval (rewrite eq_lift_unit) in "Hu".
      iDestruct "Hu" as %[-> ->]. eq_pures'.
      (* recv_msg2 *)
      eq_reshape_l (rAl _). eq_reshape_r (rAr _).
      iApply (eq_call_net θ 𝟙%T Bytes (fst ↦ᵣ #false ∗ ⎡nkey (length LA) ↪[γP] LitV LitUnit⎤)%I
                with "HrA [] [$Hfst $HtokP]"); try (intros; apply _).
      { by iEval (rewrite eq_lift_unit). }
      iIntros "!>" (??) "Hb [Hfst HtokP]". iEval (rewrite (eq_gnd _)) in "Hb".
      iDestruct "Hb" as %[<- Hb2]. eq_pures'.
      eq_reshape_l (detach _). eq_reshape_r (detach _). iApply detach_eq; first done.
      destruct (dec_signed _) as [[sg dt]|] eqn:Hdec; simpl; last first.
      { eq_pures'. port_none. }
      destruct (dec_signed_ok _ _ _ Hdec) as [Hsg' Hdt]. eq_pures'.
      (* open: B's ideal verification *)
      eq_reshape_l (sigm_verify _). eq_reshape_r (sigm_verify _).
      iApply (eq_call_lib θ VKm (MSGm → SGm → 𝔹)%T (fst ↦ᵣ #false ∗ ⎡nkey (length LA) ↪[γP] LitV LitUnit⎤)%I
                with "Hvf [] [$Hfst $HtokP]"); try (intros; apply _).
      { by iEval (rewrite (eq_gnd _)). }
      iIntros "!>" (f1l f1r) "#Hf1 [Hfst HtokP]". simpl.
      eq_reshape_l (f1l _). eq_reshape_r (f1r _).
      iApply (eq_call_lib θ MSGm (SGm → 𝔹)%T (fst ↦ᵣ #false ∗ ⎡nkey (length LA) ↪[γP] LitV LitUnit⎤)%I
                with "Hf1 [] [$Hfst $HtokP]"); try (intros; apply _).
      { iEval (rewrite (eq_gnd _)). iPureIntro. split; first done. by apply bytes_msg_ok. }
      iIntros "!>" (f2l f2r) "#Hf2 [Hfst HtokP]". simpl.
      eq_reshape_l (f2l _). eq_reshape_r (f2r _).
      iApply (eq_call_lib θ SGm 𝔹 (fst ↦ᵣ #false ∗ ⎡nkey (length LA) ↪[γP] LitV LitUnit⎤)%I
                with "Hf2 [] [$Hfst $HtokP]"); try (intros; apply _).
      { by iEval (rewrite (eq_gnd _)). }
      iIntros "!>" (cl cr) "Hc [Hfst HtokP]". iEval (rewrite eq_lift_bool) in "Hc".
      iDestruct "Hc" as %(cb & -> & ->). simpl.
      destruct cb; eq_pures'; last port_none.
      eq_reshape_l (sigm_vk_eq _ _). eq_reshape_r (sigm_vk_eq _ _).
      iApply sigm_vk_eq_refl; first done. eq_pures'.
      (* the invariant stays open until A has signed msg3 *)
      open_p2 k1 nF1 msA1 msB1 LA1 LB1 P1 U1 KO1 TO1 Gs1 mEA1 mEB1 mP1 mD1 mS1 Hf1.
      eq_load_l. eq_load_r.
      eq_reshape_l (memfn _ _). eq_reshape_r (memfn _ _).
      iApply eq_memfn_ctx; [by apply bytes_msg_ok|exact (f_okB Hf1)|].
      simpl. case_bool_decide as Hin; eq_pures'; last (close_p2; port_none).
      (* B signed it: a msg2 of responder j *)
      destruct (f_msB Hf1 _ Hin) as (X' & j & eB & -> & HjB & HX').
      eq_reshape_l (unmarshal_msg2 _). eq_reshape_r (unmarshal_msg2 _).
      iApply unmarshal_msg2_eq; first done. rewrite dec_enc_msg2. simpl. eq_pures'.
      case_bool_decide as Hxx; eq_pures'; last (close_p2; port_none).
      subst X'.
      (* the shared secret: our entry, and j's from the half key *)
      iDestruct (gm_lookup_D with "[$HγEA $HeA]") as %HeA1.
      destruct (f_mEA Hf1 _ _ HeA1) as (i' & eA' & Hi' & HveA & HiA).
      apply nkey_inj in Hi'. subst i'.
      assert ((r, x, β, kc) = eA') as <- by (apply venA_inj; exact HveA).
      eq_load_l. eq_pures'. eq_load_l. eq_pures'.
      eq_reshape_l (itbl _ _ _). iApply eq_itbl_l; first apply closed_fAl2.
      rewrite (ilookup_of_in _ _ _ (f_ndA Hf1) HiA) /=. eq_pures'.
      eq_reshape_l (gtbl _ _ _). iApply eq_gtbl_l; first apply closed_gBl2.
      rewrite (glookup_of_in _ _ _ (f_ndY Hf1) (mB2_in _ _ _ HjB)).
      destruct eB as [[y α] tc]. simpl. eq_pures'.
      (* send_msg3, signed into A's set; i and j become partners *)
      eq_reshape_l (marshal_msg3 _). eq_reshape_r (marshal_msg3 _).
      iApply (marshal_msg3_eq (0%Z, 1%Z, g ^+ x, g ^+ y)%g). simpl. eq_pures'.
      eq_load_l. eq_load_r. eq_pures'. eq_store_l. eq_store_r.
      iDestruct (gm_lookup_ex_D with "[$HγP $HtokP]") as %HmPi.
      iMod (gm_update_D γP mP1 _ _ (LitV (LitInt (Z.of_nat j))) with "[$HγP $HtokP]")
        as "[HγP HtokP]".
      iMod (gm_persist_D with "HtokP") as "#HpP".
      iPoseProof (frag_B γEB LB1 j (y, α, tc) HjB with "HEB") as "#HeB".
      pose proof (facts_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf1 (length LA) j (r, x, β, kc) (y, α, tc)
                    HiA HjB Hin HmPi) as Hf1'.
      iApply eq_na_close_rule. iFrame "Hclose".
      iSplitL "HuL HuR HlA HlA' HlB HlB' HcA HcAF HnA Hks HhA How HcB HcBF HnB HhB Hus HstA HstB Hpool Hgp HγEA HγEB HγP HγD HγS HγG".
      { iNext. iExists k1, nF1, (enc_msg3 (0%Z, 1%Z, g ^+ x, g ^+ y)%g :: msA1), msB1, LA1, LB1,
          ((length LA, j) :: P1), U1, KO1, TO1, Gs1, mEA1, mEB1,
          (<[nkey (length LA) := LitV (LitInt (Z.of_nat j))]> mP1), mD1, mS1.
        iFrame "∗ #". by iPureIntro. }
      clear Hf1'. iClear "HGs HEA HEB".
      eq_pures'.
      eq_reshape_l (sigm_sign _). eq_reshape_r (sigm_sign _).
      iApply (eq_call_lib θ SKm (MSGm → SGm)%T (fst ↦ᵣ #false)%I with "Hsg [] Hfst");
        try (intros; apply _).
      { by iEval (rewrite (eq_gnd _)). }
      iIntros "!>" (fl fr) "#Hf Hfst". simpl.
      eq_reshape_l (fl _). eq_reshape_r (fr _).
      iApply (eq_call_lib θ MSGm SGm (fst ↦ᵣ #false)%I with "Hf [] Hfst"); try (intros; apply _).
      { iEval (rewrite (eq_gnd _)). iPureIntro. split; first done. apply bytes_msg_ok, enc_msg3_ok. }
      iIntros "!>" (sl sr) "Hs Hfst". iEval (rewrite (eq_gnd _)) in "Hs".
      iDestruct "Hs" as %[<- Hsig3]. simpl.
      eq_reshape_l (attach _ _). eq_reshape_r (attach _ _).
      iApply attach_eq; [done|apply enc_msg3_ok|]. eq_pures'.
      eq_load_r. eq_pures'.
      eq_reshape_l (sAl _). eq_reshape_r (sAr _).
      iApply (eq_call_net θ Bytes 𝟙%T emp%I with "HsA [] [//]"); try (intros; apply _).
      { iApply eq_bytes. apply enc_signed_ok; [done|apply enc_msg3_ok]. }
      iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
      eq_pures'.
      (* the output: the left forces j's t, the right reads i's κ *)
      open_p2 k2 nF2 msA2 msB2 LA2 LB2 P2 U2 KO2 TO2 Gs2 mEA2 mEB2 mP2 mD2 mS2 Hf2.
      iDestruct (gm_lookup_D with "[$HγEA $HeA]") as %HeA2.
      destruct (f_mEA Hf2 _ _ HeA2) as (i' & eA' & Hi' & HveA2 & HiA2).
      apply nkey_inj in Hi'. subst i'.
      assert ((r, x, β, kc) = eA') as <- by (apply venA_inj; exact HveA2).
      iDestruct (gm_lookup_D with "[$HγEB $HeB]") as %HeB2.
      destruct (f_mEB Hf2 _ _ HeB2) as (j' & eB' & Hj' & HveB2 & HjB2).
      apply nkey_inj in Hj'. subst j'.
      assert ((y, α, tc) = eB') as <- by (apply venB_inj; exact HveB2).
      iDestruct (gm_lookup_D with "[$HγP $HpP]") as %HpP2.
      destruct (f_mP Hf2 _ _ HpP2) as (i' & Hi' & _ & [[Heqv _]|(j' & Hj' & Hij2)]);
        first by inversion Heqv.
      apply nkey_inj in Hi'. subst i'. assert (j' = j) as -> by (injection Hj'; lia).
      pose proof (f_bndA Hf2 _ _ _ _ _ HiA2) as [Hr2 _].
      iDestruct (stA_upd KO2 LA2 _ _ (f_ndA Hf2) HiA2 with "HstA") as "[HsI HstA]".
      iDestruct (stB_upd TO2 LB2 _ _ (f_ndB Hf2) HjB2 with "HstB") as "[HsJ HstB]".
      iEval (rewrite /stA /=) in "HsI". iEval (rewrite /stB /=) in "HsJ".
      iDestruct "HsI" as "[Hβ Hkc]". iDestruct "HsJ" as "[Hα Htc]".
      eq_reshape_l (lz_force _ _). eq_reshape_r (getkey _).
      iApply (eq_force_getkey _ _ _ _ _ d r x y α tc β kc (TO2 !! j) (KO2 !! length LA)).
      { lia. }
      { done. }
      { split.
        - intros HT. destruct (KO2 !! length LA) as [κ|] eqn:HK; last done.
          destruct (KO_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf2 (length LA) j r x β kc y α tc κ
                      Hij2 HiA2 HjB2 HK) as (t & HT' & _).
          by rewrite HT in HT'.
        - intros HK. exact (KO_TO_none _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf2 _ _ Hij2 HK). }
      { intros t κ HT HK.
        destruct (KO_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf2 (length LA) j r x β kc y α tc κ
                    Hij2 HiA2 HjB2 HK) as (t' & HT' & Heqk).
        rewrite HT in HT'. by simplify_eq. }
      iFrame "Hα Htc Hβ Hkc". iIntros (t κ Hκ Hcase) "Hα Htc Hβ Hkc".
      do 4 (rewrite ?int_mul_nat; try eq_pures').
      iDestruct ("HstA" $! κ with "[Hβ Hkc]") as "HstA".
      { rewrite /stA /= lookup_insert_eq. iFrame. }
      iDestruct ("HstB" $! t with "[Hα Htc]") as "HstB".
      { rewrite /stB /= lookup_insert_eq. iFrame. }
      pose proof (facts_key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf2 (length LA) j r x β kc y α tc t κ
                    Hij2 HiA2 HjB2 Hκ) as Hf2'.
      iApply eq_na_close_rule. iFrame "Hclose".
      iSplitL "HuL HuR HlA HlA' HlB HlB' HcA HcAF HnA Hks HhA How HcB HcBF HnB HhB Hus HstA HstB Hpool Hgp HγEA HγEB HγP HγD HγS HγG".
      { iNext. iExists k2, nF2, msA2, msB2, LA2, LB2, P2, U2, (<[length LA := κ]> KO2),
          (<[j := t]> TO2), Gs2, mEA2, mEB2, mP2, mD2, mS2.
        iFrame "∗ #". by iPureIntro. }
      iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
      iRight. iExists _, _. iSplit; first done. iApply eq_group_val.
      by rewrite Hκ /keyg.
  Qed.

  Lemma portB_p2 θ (q d : nat) (uL uR lA lA' lB lB' cA nA hA cB nB hB ow cAF cBF ks us : loc)
      (γEA γEB γP γD γS γG : gname) (skB vkA : val) :
    sigm_sk_ok skB → sigm_vk_ok vkA → d ≠ 0%nat → (d ≤ n)%nat →
    ⊢ eq_na_inv NP2 (p2_inv d q uL uR lA lA' lB lB' cA nA hA cB nB hB ow cAF cBF ks us γEA γEB γP γD γS γG) -∗
      ⟪ KEPortM θ ⟫
        (port_startF uL q (roleB_port (lib_fn
           (lz_libv (vgval (g ^+ d)) lz_freshB cB nB hB hA false) (sig_part lB lA skB vkA) msg_part)))
        (port_start uR q (fB_v cBF us ks (sB_v ow
           (roleB_port (lib_fn dh_real_v (sig_part lB' lA' skB vkA) msg_part))))).
  Proof.
    intros HskB HvkA Hd0 Hd. iIntros "#Hinv".
    iPoseProof (val_typed_eq _ _ sigm_verify_typed) as "#Hvf".
    iPoseProof (val_typed_eq _ _ sigm_sign_typed) as "#Hsg".
    rewrite /port_startF /port_start /fA_v /fB_v /sA_v /sB_v /roleA_port /roleB_port /lib_fn
      /lz_libv /dh_real_v /sig_part /msg_part /sign_fn /open_fn /signI /verifyI.
      rewrite /KEPortM. iEval (rewrite eq_lift_mbang /=). iModIntro.
      iApply eq_lift_arr. iIntros (nl nr) "Hn".
      rewrite /NetP. iEval (rewrite eq_lift_prod) in "Hn".
      iDestruct "Hn" as (sBl sBr rBl rBr) "(-> & -> & #HsB & #HrB)".
      eq_pures'.
      open_p2 k nF msA msB LA LB P U KO TO Gs mEA mEB mP mD mS Hf.
      eq_load_l. eq_load_r. eq_pures'.
      destruct (decide (k < q)%nat) as [Hkq|Hkq]; last first.
      { rewrite bool_decide_eq_false_2; last lia. eq_pures'. close_p2. port_none. }
      rewrite bool_decide_eq_true_2; last lia. eq_pures'.
      eq_store_l. eq_store_r. eq_pures'.
      rewrite /RESPONDER /lz_freshB /lz_half /lz_secret /lz_key. eq_pures'.
      (* F's index; the session's budget and slot *)
      eq_load_r. eq_pures'. eq_store_r. eq_pures'.
      eq_alloc_r got as "Hgot". eq_pures'.
      eq_alloc_r hf as "Hhf". eq_pures'.
      rewrite (p2_pool_split q k); last done.
      iDestruct (ec_split_D with "Hpool") as "[Hbud Hpool]"; [apply cred_nonneg|apply cred_nonneg|].
      iMod (gm_insert_ex_D γS mS (nkey k) (LitV LitUnit) with "HγS") as "[HγS Hslot]".
      { exact (mS_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf). }
      pose proof (facts_start_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf Hkq) as Hf'.
      iApply eq_na_close_rule. iFrame "Hclose".
      iSplitL "HuL HuR HlA HlA' HlB HlB' HcA HcAF HnA Hks HhA How HcB HcBF HnB HhB Hus HstA HstB Hpool Hgp HγEA HγEB HγP HγD HγS HγG".
      { iNext. iExists (S k), (S nF), msA, msB, LA, LB, P, U, KO, TO, Gs, mEA, mEB, mP, mD,
          (<[nkey k := LitV LitUnit]> mS).
        rewrite !Z_succ_nat'. iFrame "∗ #". by iPureIntro. }
      clear Hf'. iClear "HGs HEA HEB".
      (* recv_msg1, through the simulator's recv' on the right *)
      eq_reshape_l (rBl _). eq_reshape_r (rBr _).
      iApply (eq_call_net θ 𝟙%T Bytes (⎡↯ (INR (2 * q + 1) / Nr)⎤ ∗ ⎡nkey k ↪[γS] LitV LitUnit⎤ ∗
                got ↦ᵣ #false ∗ hf ↦ᵣ NONEV)%I with "HrB [] [$Hbud $Hslot $Hgot $Hhf]");
        try (intros; apply _).
      { by iEval (rewrite eq_lift_unit). }
      iIntros "!>" (??) "Hb (Hbud & Hslot & Hgot & Hhf)". iEval (rewrite (eq_gnd _)) in "Hb".
      iDestruct "Hb" as %[<- Hb1]. eq_pures'.
      eq_load_r. eq_pures'. eq_store_r. eq_pures'.
      eq_reshape_r (unmarshal_msg1 _). iApply unmarshal_msg1_r; first done.
      destruct (dec_msg1 _) as [X|] eqn:Hdm1; simpl; eq_pures'; [eq_store_r; eq_pures'|].
      all: eq_reshape_l (unmarshal_msg1 _); eq_reshape_r (unmarshal_msg1 _).
      all: iApply unmarshal_msg1_eq; [done|]; rewrite Hdm1 /=; eq_pures'.
      2: port_none.
      (* create_nonce: the left's index, tape and cell; y coupled *)
      open_p2 k1 nF1 msA1 msB1 LA1 LB1 P1 U1 KO1 TO1 Gs1 mEA1 mEB1 mP1 mD1 mS1 Hf1.
      iDestruct (gm_lookup_ex_D with "[$HγS $Hslot]") as %Hslot1.
      pose proof (f_len Hf1) as Hlen1. pose proof (f_kq Hf1) as Hkq1.
      eq_load_l. eq_pures'. eq_store_l. eq_pures'.
      eq_alloctape_l α as "Hα". eq_pures'.
      eq_alloc_l tc as "Htc". eq_pures'.
      iDestruct (ec_weaken_D _ (INR (length LB1 + q) / Nr) with "Hbud") as "Hbud".
      { apply cred_le. lia. }
      rewrite -cred_add.
      iDestruct (ec_split_D with "Hbud") as "[HbY Hres]"; [apply cred_nonneg|apply cred_nonneg|].
      eq_reshape_l (rand _)%E. eq_reshape_r (rand _)%E.
      iApply (eq_couple_rand_rand_avoid_list _ _ (glogs (mB2 LB1).*1) (λ x, x)).
      { done. }
      { apply glogs_nodup. exact (f_ndY Hf1). }
      { apply glogs_bound. }
      rewrite glogs_length length_fmap length_mB2 /Nr. iFrame "HbY".
      iIntros (y Hy Hyl). simpl. eq_pures'.
      assert (g ^+ y ∉ (mB2 LB1).*1) as HyB by (apply glogs_avoid; [lia|done]).
      eq_load_l. eq_pures'. eq_store_l. eq_pures'.
      (* dh_exp: the half key, registered on the left *)
      eq_load_l. eq_pures'. rewrite bool_decide_true //. eq_pures'.
      eq_load_l. eq_pures'. eq_store_l. eq_pures'.
      (* the secret: the left looks up the half key's initiator *)
      eq_load_l. eq_pures'. eq_load_l. eq_pures'. rewrite bool_decide_true //. eq_pures'.
      eq_reshape_l (gtbl _ _ _). iApply eq_gtbl_l; first apply closed_gAl2.
      destruct (glookup (mA2 LA1) X) as [[[r x] i]|] eqn:HlkX; simpl; eq_pures'.
      (* registered: an initiator's entry *)
      1: destruct (mA2_in_inv _ _ _ _ _ (glookup_in _ _ _ HlkX)) as (β & kc & HXx & HiA).
      1: iPoseProof (frag_A γEA LA1 i (r, x, β, kc) HiA with "HEA") as "#HeI".
      1: assert (X ∈ (mA2 LA1).*1 ∨ X ∈ Gs1) as HXs
           by (left; rewrite HXx; exact (mA2_fst_in _ i (r, x, β, kc) HiA)).
      1: set (Gs2 := Gs1).
      (* a half key that no initiator has made: kept in Gs *)
      2: apply glookup_none in HlkX.
      2: destruct (decide (X ∈ Gs1)) as [HXG|HXG].
      2: iPoseProof (gs_elem_D γG Gs1 X HXG with "HGs") as "#HgX".
      2: assert (X ∈ (mA2 LA1).*1 ∨ X ∈ Gs1) as HXs by (by right).
      2: set (Gs2 := Gs1).
      3: iDestruct (ec_weaken_D _ (INR (q - length LA1) / Nr) with "Hres") as "Hdep";
           [apply cred_le; lia|].
      3: iDestruct (ec_combine_D with "[$Hgp $Hdep]") as "Hgp".
      3: iEval (rewrite gp_add) in "Hgp".
      3: iMod (gm_insert_D γG (gs_map Gs1) (gkey X) (LitV LitUnit) with "HγG") as "[HγG #HgX]";
           [by apply gs_map_none|].
      3: iEval (rewrite -gs_map_cons) in "HγG".
      3: iAssert (⎡[∗ list] z ∈ (X :: Gs1), gkey z ↪[γG]□ LitV LitUnit⎤)%I as "#HGs'";
           [rewrite big_sepL_cons embed_sep; iFrame "HgX HGs"|].
      3: iClear "HGs".
      3: iRename "HGs'" into "HGs".
      3: pose proof (facts_garbage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf1 X HlkX HXG) as Hf1g.
      3: clear Hf1; rename Hf1g into Hf1.
      3: assert (X ∈ (mA2 LA1).*1 ∨ X ∈ (X :: Gs1)) as HXs by (right; by left).
      3: set (Gs2 := X :: Gs1).
      (* alike in the three cases: the entry, msg2, msg3 *)
      all: (
      iMod (gm_insert_D γEB mEB1 (nkey (length LB1)) (venB (y, α, tc)) with "HγEB") as "[HγEB #HeJ]";
      [exact (mEB_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf1)|];
      iMod (gm_insert_ex_D γD mD1 (nkey (length LB1)) (LitV (LitBool false)) with "HγD")
        as "[HγD HtokD]";
      [exact (mD_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf1)|];
      iMod (gm_delete_D γS mS1 (nkey k) (LitV LitUnit) with "[$HγS $Hslot]") as "HγS";
      eq_reshape_l (marshal_msg2 _); eq_reshape_r (marshal_msg2 _);
      iApply (marshal_msg2_eq (0%Z, 1%Z, X, g ^+ y)%g); simpl; eq_pures';
      eq_load_l; eq_load_r; eq_pures'; eq_store_l; eq_store_r;
      pose proof (facts_respond _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf1 X y α tc k (LitV LitUnit)
                    ltac:(lia) HyB HXs Hslot1) as Hf1';
      iEval (rewrite Nat2Z.id) in "Hα";
      iAssert ([∗ list] je ∈ ((length LB1, (y, α, tc)) :: LB1), stB TO1 je)%I
        with "[Hα Htc HstB]" as "HstB";
      [rewrite big_sepL_cons; iFrame "HstB";
       rewrite /stB /= (TO_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf1); iFrame|];
      iAssert (⎡[∗ list] je ∈ ((length LB1, (y, α, tc)) :: LB1), nkey je.1 ↪[γEB]□ venB je.2⎤)%I
        as "#HEB'";
      [rewrite big_sepL_cons embed_sep; iFrame "HeJ HEB"|];
      iApply eq_na_close_rule; iFrame "Hclose";
      iSplitL "HuL HuR HlA HlA' HlB HlB' HcA HcAF HnA Hks HhA How HcB HcBF HnB HhB Hus HstA HstB Hpool Hgp HγEA HγEB HγP HγD HγS HγG";
      [iNext; iExists k1, nF1, msA1, (enc_msg2 (0%Z, 1%Z, X, g ^+ y)%g :: msB1), LA1,
         ((length LB1, (y, α, tc)) :: LB1), P1, U1, KO1, TO1, Gs2, mEA1,
         (<[nkey (length LB1) := venB (y, α, tc)]> mEB1), mP1,
         (<[nkey (length LB1) := LitV (LitBool false)]> mD1), (delete (nkey k) mS1);
       rewrite !Z_succ_nat'; simpl; iFrame "∗ #"; by iPureIntro|];
      clear Hf1'; iClear "HGs HEA HEB HEB'";
      eq_pures';
      eq_reshape_l (sigm_sign _); eq_reshape_r (sigm_sign _);
      iApply (eq_call_lib θ SKm (MSGm → SGm)%T (got ↦ᵣ #true ∗ hf ↦ᵣ SOMEV (vgval X) ∗ ⎡nkey (length LB1) ↪[γD] LitV (LitBool false)⎤)%I with "Hsg [] [$Hgot $Hhf $HtokD]");
        try (intros; apply _);
      [by iEval (rewrite (eq_gnd _))|];
      iIntros "!>" (fl fr) "#Hf (Hgot & Hhf & HtokD)"; simpl;
      eq_reshape_l (fl _); eq_reshape_r (fr _);
      iApply (eq_call_lib θ MSGm SGm (got ↦ᵣ #true ∗ hf ↦ᵣ SOMEV (vgval X) ∗ ⎡nkey (length LB1) ↪[γD] LitV (LitBool false)⎤)%I with "Hf [] [$Hgot $Hhf $HtokD]"); try (intros; apply _);
      [iEval (rewrite (eq_gnd _)); iPureIntro; split; [done|apply bytes_msg_ok, enc_msg2_ok]|];
      iIntros "!>" (sl sr) "Hs (Hgot & Hhf & HtokD)"; iEval (rewrite (eq_gnd _)) in "Hs";
      iDestruct "Hs" as %[<- Hsig2]; simpl;
      eq_reshape_l (attach _ _); eq_reshape_r (attach _ _);
      iApply attach_eq; [done|apply enc_msg2_ok|]; eq_pures';
      eq_reshape_l (sBl _); eq_reshape_r (sBr _);
      iApply (eq_call_net θ Bytes 𝟙%T (got ↦ᵣ #true ∗ hf ↦ᵣ SOMEV (vgval X) ∗ ⎡nkey (length LB1) ↪[γD] LitV (LitBool false)⎤)%I with "HsB [] [$Hgot $Hhf $HtokD]"); try (intros; apply _);
      [iApply eq_bytes; apply enc_signed_ok; [done|apply enc_msg2_ok]|];
      iIntros "!>" (??) "Hu (Hgot & Hhf & HtokD)"; iEval (rewrite eq_lift_unit) in "Hu";
      iDestruct "Hu" as %[-> ->]; eq_pures';
      (* recv_msg3 *)
      eq_reshape_l (rBl _); eq_reshape_r (rBr _);
      iApply (eq_call_net θ 𝟙%T Bytes (got ↦ᵣ #true ∗ hf ↦ᵣ SOMEV (vgval X) ∗ ⎡nkey (length LB1) ↪[γD] LitV (LitBool false)⎤)%I with "HrB [] [$Hgot $Hhf $HtokD]"); try (intros; apply _);
      [by iEval (rewrite eq_lift_unit)|];
      iIntros "!>" (??) "Hb (Hgot & Hhf & HtokD)"; iEval (rewrite (eq_gnd _)) in "Hb";
      iDestruct "Hb" as %[<- Hb3];
      eq_pures'; eq_load_r; eq_pures';
      eq_reshape_l (detach _); eq_reshape_r (detach _); iApply detach_eq; [done|];
      destruct (dec_signed _) as [[sg dt]|] eqn:Hdec; simpl; [|eq_pures'; port_none];
      destruct (dec_signed_ok _ _ _ Hdec) as [Hsg' Hdt]; eq_pures';
      (* open: A's ideal verification *)
      eq_reshape_l (sigm_verify _); eq_reshape_r (sigm_verify _);
      iApply (eq_call_lib θ VKm (MSGm → SGm → 𝔹)%T (got ↦ᵣ #true ∗ hf ↦ᵣ SOMEV (vgval X) ∗ ⎡nkey (length LB1) ↪[γD] LitV (LitBool false)⎤)%I with "Hvf [] [$Hgot $Hhf $HtokD]");
        try (intros; apply _);
      [by iEval (rewrite (eq_gnd _))|];
      iIntros "!>" (f1l f1r) "#Hf1 (Hgot & Hhf & HtokD)"; simpl;
      eq_reshape_l (f1l _); eq_reshape_r (f1r _);
      iApply (eq_call_lib θ MSGm (SGm → 𝔹)%T (got ↦ᵣ #true ∗ hf ↦ᵣ SOMEV (vgval X) ∗ ⎡nkey (length LB1) ↪[γD] LitV (LitBool false)⎤)%I with "Hf1 [] [$Hgot $Hhf $HtokD]");
        try (intros; apply _);
      [iEval (rewrite (eq_gnd _)); iPureIntro; split; [done|by apply bytes_msg_ok]|];
      iIntros "!>" (f2l f2r) "#Hf2 (Hgot & Hhf & HtokD)"; simpl;
      eq_reshape_l (f2l _); eq_reshape_r (f2r _);
      iApply (eq_call_lib θ SGm 𝔹 (got ↦ᵣ #true ∗ hf ↦ᵣ SOMEV (vgval X) ∗ ⎡nkey (length LB1) ↪[γD] LitV (LitBool false)⎤)%I with "Hf2 [] [$Hgot $Hhf $HtokD]"); try (intros; apply _);
      [by iEval (rewrite (eq_gnd _))|];
      iIntros "!>" (cl cr) "Hc (Hgot & Hhf & HtokD)"; iEval (rewrite eq_lift_bool) in "Hc";
      iDestruct "Hc" as %(cb & -> & ->); simpl;
      destruct cb; eq_pures'; [|port_none];
      eq_reshape_l (sigm_vk_eq _ _); eq_reshape_r (sigm_vk_eq _ _);
      iApply sigm_vk_eq_refl; [done|]; eq_pures';
      (* A's set *)
      open_p2 k2 nF2 msA2 msB2 LA2 LB2 P2 U2 KO2 TO2 GsE mEA2 mEB2 mP2 mD2 mS2 Hf2;
      eq_load_l; eq_load_r;
      eq_reshape_l (memfn _ _); eq_reshape_r (memfn _ _);
      iApply eq_memfn_ctx; [by apply bytes_msg_ok|exact (f_okA Hf2)|];
      simpl; case_bool_decide as Hin; eq_pures'; [|close_p2; port_none];
      destruct (f_msA Hf2 _ Hin) as (i2 & j2 & eA & eB & -> & Hij2 & HiA2 & HjB2);
      eq_reshape_l (unmarshal_msg3 _); eq_reshape_r (unmarshal_msg3 _);
      iApply unmarshal_msg3_eq; [done|]; rewrite dec_enc_msg3; simpl; eq_pures';
      case_bool_decide as Hxa; eq_pures'; [|close_p2; port_none];
      case_bool_decide as Hya; eq_pures'; [|close_p2; port_none]).
      (* registered: the msg3 is the pair's; F gives the initiator's key *)
      1: subst X.
      1: iDestruct (gm_lookup_D with "[$HγEA $HeI]") as %HeI2.
      1: destruct (f_mEA Hf2 _ _ HeI2) as (i' & eA' & Hi' & HveA2 & HiA2').
      1: apply nkey_inj in Hi'; subst i'.
      1: assert ((r, x, β, kc) = eA') as <- by (apply venA_inj; exact HveA2).
      1: iDestruct (gm_lookup_D with "[$HγEB $HeJ]") as %HeJ2.
      1: destruct (f_mEB Hf2 _ _ HeJ2) as (j' & eB' & Hj' & HveB2 & HjB2').
      1: apply nkey_inj in Hj'; subst j'.
      1: assert ((y, α, tc) = eB') as <- by (apply venB_inj; exact HveB2).
      1: destruct (yB2_inj _ _ _ _ _ (f_ndY Hf2) HjB2 HjB2' ltac:(simpl; congruence)) as [-> ->].
      1: destruct (xA2_inj _ _ _ _ _ (f_ndX Hf2) (f_ndA Hf2) HiA2 HiA2' ltac:(simpl; congruence))
           as [-> ->].
      2-3: iDestruct (gm_lookup_D with "[$HγG $HgX]") as %HgX2.
      2-3: apply gs_map_lookup in HgX2.
      2-3: exfalso; apply (f_Gs Hf2 X HgX2).
      2-3: replace X with (xA2 eA) by congruence; exact (mA2_fst_in _ _ _ HiA2).
      eq_load_r. eq_pures'. eq_load_r. eq_pures'.
      eq_reshape_r (gtbl _ _ _). iApply eq_gtbl_r; first apply closed_gO2.
      rewrite (glookup_of_in _ _ _ (f_ndX Hf2) (mA2_in _ _ _ _ _ _ HiA2')) /=. eq_pures'.
      (* F's check that the initiator has not been a partner *)
      iDestruct (gm_lookup_ex_D with "[$HγD $HtokD]") as %HD2.
      eq_load_r. eq_pures'.
      eq_reshape_r (usedfn _ _). iApply eq_usedfn_r.
      rewrite bool_decide_eq_false_2;
        last exact (U_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf2 i (length LB1) Hij2 HD2).
      eq_pures'. eq_store_r. eq_pures'. eq_load_r. eq_pures'.
      eq_reshape_r (itbl _ _ _). iApply eq_itbl_r; first apply closed_fK2.
      rewrite (ilookup_of_in _ _ _ (f_ndA Hf2) HiA2') /=. eq_pures'.
      iMod (gm_update_D γD mD2 _ _ (LitV (LitBool true)) with "[$HγD $HtokD]") as "[HγD _]".
      pose proof (facts_done _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf2 i (length LB1) Hij2 HD2) as Hf2d.
      (* the output: the left forces its own t, the right reads the initiator's κ *)
      pose proof (f_bndA Hf2 _ _ _ _ _ HiA2') as [Hr2 _].
      iDestruct (stA_upd KO2 LA2 _ _ (f_ndA Hf2) HiA2' with "HstA") as "[HsI HstA]".
      iDestruct (stB_upd TO2 LB2 _ _ (f_ndB Hf2) HjB2' with "HstB") as "[HsJ HstB]".
      iEval (rewrite /stA /=) in "HsI". iEval (rewrite /stB /=) in "HsJ".
      iDestruct "HsI" as "[Hβ Hkc]". iDestruct "HsJ" as "[Hα Htc]".
      eq_reshape_l (lz_force _ _). eq_reshape_r (getkey _).
      iApply (eq_force_getkey _ _ _ _ _ d r x y α tc β kc (TO2 !! length LB1) (KO2 !! i)).
      { lia. }
      { done. }
      { split.
        - intros HT. destruct (KO2 !! i) as [κ|] eqn:HK; last done.
          destruct (KO_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf2 i (length LB1) r x β kc y α tc κ
                      Hij2 HiA2' HjB2' HK) as (t & HT' & _).
          by rewrite HT in HT'.
        - intros HK. exact (KO_TO_none _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf2 _ _ Hij2 HK). }
      { intros t κ HT HK.
        destruct (KO_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf2 i (length LB1) r x β kc y α tc κ
                    Hij2 HiA2' HjB2' HK) as (t' & HT' & Heqk).
        rewrite HT in HT'. by simplify_eq. }
      iFrame "Hα Htc Hβ Hkc". iIntros (t κ Hκ Hcase) "Hα Htc Hβ Hkc".
      do 4 (rewrite ?int_mul_nat; try eq_pures').
      iDestruct ("HstA" $! κ with "[Hβ Hkc]") as "HstA".
      { rewrite /stA /= lookup_insert_eq. iFrame. }
      iDestruct ("HstB" $! t with "[Hα Htc]") as "HstB".
      { rewrite /stB /= lookup_insert_eq. iFrame. }
      pose proof (facts_key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf2d i (length LB1) r x β kc y α tc t κ
                    Hij2 HiA2' HjB2' Hκ) as Hf2'.
      iApply eq_na_close_rule. iFrame "Hclose".
      iSplitL "HuL HuR HlA HlA' HlB HlB' HcA HcAF HnA Hks HhA How HcB HcBF HnB HhB Hus HstA HstB Hpool Hgp HγEA HγEB HγP HγD HγS HγG".
      { iNext. iExists k2, nF2, msA2, msB2, LA2, LB2, P2, (i :: U2), (<[i := κ]> KO2),
          (<[length LB1 := t]> TO2), GsE, mEA2, mEB2, mP2,
          (<[nkey (length LB1) := LitV (LitBool true)]> mD2), mS2.
        iFrame "∗ #". by iPureIntro. }
      iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
      iRight. iExists _, _. iSplit; first done. iApply eq_group_val.
      by rewrite Hκ /keyg.
  Qed.

  Lemma world_step_p2 (q : nat) :
    ⎡↯ (INR (q * (2 * q + 1) + 1) / Nr)⎤ ⊢
    ⟪ ModA SDHAdvM KEPortsM ⟫ (H1_Q q) (IL_Q q).
  Proof.
    iIntros "Herr". rewrite /ModA /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    rewrite eq_lift_mbang /=.
    iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /SDHAdvM /IProd /NoAdv /VKPub.
    iEval (rewrite eq_lift_prod) in "Hadv". iDestruct "Hadv" as (?? ??) "(-> & -> & Hu1 & Hpub)".
    iEval (rewrite eq_lift_prod) in "Hpub". iDestruct "Hpub" as (pl pr ??) "(-> & -> & #Hpub & Hu2)".
    iEval (rewrite eq_lift_unit) in "Hu1". iDestruct "Hu1" as %[-> ->].
    iEval (rewrite eq_lift_unit) in "Hu2". iDestruct "Hu2" as %[-> ->].
    rewrite plus_INR Rdiv_plus_distr.
    iDestruct (ec_split_D with "Herr") as "[Hpool Hd]"; [apply cred_nonneg|apply cred_nonneg|].
    rewrite /H1_Q /IL_Q /S_SDH_M /S_WORLD_M /F_KE_LZ /WORLD_M /comp_op /tens_op /DH_LIB_lz
      /DH_LIB_real.
    eq_pures'.
    (* d, on the left, avoids 0 *)
    eq_reshape_l (rand _)%E. iApply (eq_rand_avoid_l _ _ _ _ 0).
    iSplitL "Hd". { rewrite /Nr. iExact "Hd". }
    iIntros (d Hd0 Hd). simpl. eq_pures'.
    eq_alloc_l cA as "HcA". eq_pures'.
    eq_alloc_l cB as "HcB". eq_pures'.
    eq_alloc_l nA as "HnA". eq_pures'.
    eq_alloc_l nB as "HnB". eq_pures'.
    eq_alloc_l hA as "HhA". eq_pures'.
    eq_alloc_l hB as "HhB". eq_pures'.
    (* the signature library *)
    rewrite /SIG_LIB /SIG_LIB_body /SIGM_ideal. eq_pures'.
    iPoseProof (val_typed_eq _ _ sigm_keygen_typed) as "#Hkg".
    iCombine "HcA HcB HnA HnB HhA HhB Hpool" as "Hall".
    eq_reshape_l (sigm_keygen _). eq_reshape_r (sigm_keygen _).
    iApply (eq_call0 𝟙%T (VKm × SKm)%T _ with "Hkg [] Hall"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hk Hall". iEval (rewrite eq_lift_prod) in "Hk".
    iDestruct "Hk" as (vkA ? skA ?) "(-> & -> & HvkA & HskA)".
    iEval (rewrite (eq_gnd _)) in "HvkA". iDestruct "HvkA" as %[<- HvkA].
    iEval (rewrite (eq_gnd _)) in "HskA". iDestruct "HskA" as %[<- HskA].
    eq_pures'. eq_alloc_l lA as "HlA". eq_alloc_r lA' as "HlA'". eq_pures'.
    iCombine "Hall HlA HlA'" as "Hall".
    eq_reshape_l (sigm_keygen _). eq_reshape_r (sigm_keygen _).
    iApply (eq_call0 𝟙%T (VKm × SKm)%T _ with "Hkg [] Hall"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hk Hall". iEval (rewrite eq_lift_prod) in "Hk".
    iDestruct "Hk" as (vkB ? skB ?) "(-> & -> & HvkB & HskB)".
    iEval (rewrite (eq_gnd _)) in "HvkB". iDestruct "HvkB" as %[<- HvkB].
    iEval (rewrite (eq_gnd _)) in "HskB". iDestruct "HskB" as %[<- HskB].
    eq_pures'. eq_alloc_l lB as "HlB". eq_alloc_r lB' as "HlB'". eq_pures'.
    iCombine "Hall HlB HlB'" as "Hall".
    (* publishing the keys *)
    eq_reshape_l (pl _). eq_reshape_r (pr _).
    iApply (eq_call0 (VKm × VKm)%T 𝟙%T _ with "Hpub [] Hall"); try (intros; apply _).
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
      iSplitL; by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (??) "Hu Hall". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    iDestruct "Hall" as "[[[HcA [HcB [HnA [HnB [HhA [HhB Hpool]]]]]] [HlA HlA']] [HlB HlB']]".
    rewrite /MSG_LIB /WIRING_M /ROLES_M /QB /QBF. eq_pures'.
    (* the simulator's owners, F's state, the bounds *)
    eq_alloc_r ow as "How". eq_pures'.
    eq_alloc_r cAF as "HcAF". eq_pures'.
    eq_alloc_r cBF as "HcBF". eq_pures'.
    eq_alloc_r ks as "Hks". eq_pures'.
    eq_alloc_r us as "Hus". eq_pures'.
    eq_alloc_l uL as "HuL". eq_alloc_r uR as "HuR". eq_pures'.
    (* the ghost state and the invariant *)
    iMod (ghost_map_alloc_empty (K:=loc) (V:=val)) as (γEA) "HγEA".
    iMod (ghost_map_alloc_empty (K:=loc) (V:=val)) as (γEB) "HγEB".
    iMod (ghost_map_alloc_empty (K:=loc) (V:=val)) as (γP) "HγP".
    iMod (ghost_map_alloc_empty (K:=loc) (V:=val)) as (γD) "HγD".
    iMod (ghost_map_alloc_empty (K:=loc) (V:=val)) as (γS) "HγS".
    iMod (ghost_map_alloc_empty (K:=loc) (V:=val)) as (γG) "HγG".
    iMod ec_zero_D as "Hz".
    iApply (eq_na_alloc (p2_inv d q uL uR lA lA' lB lB' cA nA hA cB nB hB ow cAF cBF ks us
                           γEA γEB γP γD γS γG) NP2).
    iSplitR "".
    { iNext. iExists 0%nat, 0%nat, [], [], [], [], [], [], ∅, ∅, [], ∅, ∅, ∅, ∅, ∅.
      rewrite Nat.sub_0_r. iFrame "Hpool". simpl. rewrite Rdiv_0_l. iFrame.
      iPureIntro. repeat (apply conj; [done|]). constructor; try done.
      all: try (by intros ? ?%elem_of_nil); try (by intros ?? ?%elem_of_nil).
      all: try (by intros ??? ?%elem_of_nil); try (by intros ????? ?%elem_of_nil).
      all: try (by intros ????? ?%elem_of_nil).
      all: try (by intros ??; rewrite lookup_empty).
      all: try (by rewrite map_size_empty).
      all: try lia; try (by intros ???? ?%elem_of_nil).
      all: try (by apply Forall_nil); by apply NoDup_nil. }
    iIntros "#Hinv".
    iApply eq_value. iModIntro. rewrite /KEPortsM /IProd. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplit.
    - iApply (portA_p2 with "Hinv"); done.
    - iApply (portB_p2 with "Hinv"); done.
  Qed.
End ideal_step.
