(* Here I define the orthogonal and bi-orhtogonal lifting of the observation relation obs_refines for contexts and expressions respectively. The logical relation is the lifting defined for expressions*)
From iris.base_logic Require Export na_invariants.
From iris.proofmode Require Import proofmode.
From clutch.common Require Import language ectxi_language.
From clutch.prelude Require Import properness.
From clutch.prob_lang Require Import notation lang.
From clutch.prob_lang.spec Require Import spec_rules.
From clutch.clutch Require Import weakestpre primitive_laws.
From clutch.prob_lang Require Export contextual_refinement.

Definition logN : namespace := nroot .@ "logN".

Class clutchRGS Σ := ClutchRGS {
    clutchRGS_clutchGS :: clutchGS Σ;
    clutchRGS_na_invG :: na_invG Σ;
    clutchRGS_nais : na_inv_pool_name;
}.

(** Semantic intepretation of types *)
Record lrel Σ := LRel {
  lrel_car :> val → val → iProp Σ;
  lrel_persistent v1 v2 : Persistent (lrel_car v1 v2)
}.
Arguments LRel {_} _ {_}.
Arguments lrel_car {_} _ _ _ : simpl never.
Declare Scope lrel_scope.
Bind Scope lrel_scope with lrel.
Delimit Scope lrel_scope with lrel.
Global Existing Instance lrel_persistent.

(* The COFE structure on semantic types *)
Section lrel_ofe.
  Context `{Σ : gFunctors}.

  Global Instance lrel_equiv : Equiv (lrel Σ) := λ A B, ∀ w1 w2, A w1 w2 ≡ B w1 w2.
  Global Instance lrel_dist : Dist (lrel Σ) := λ n A B, ∀ w1 w2, A w1 w2 ≡{n}≡ B w1 w2.
  Lemma lrel_ofe_mixin : OfeMixin (lrel Σ).
  Proof. by apply (iso_ofe_mixin (lrel_car : lrel Σ → (val -d> val -d> iPropO Σ))). Qed.
  Canonical Structure lrelC := Ofe (lrel Σ) lrel_ofe_mixin.

  Global Instance lrel_cofe : Cofe lrelC.
  Proof.
    apply (iso_cofe_subtype' (λ A : val -d> val -d> iPropO Σ,
      ∀ w1 w2, Persistent (A w1 w2)) (@LRel _) lrel_car)=>//.
    - apply _.
    - apply limit_preserving_forall=> w1.
      apply limit_preserving_forall=> w2.
      apply bi.limit_preserving_Persistent.
      intros n P Q HPQ. apply (HPQ w1 w2).
  Qed.

  Global Instance lrel_inhabited : Inhabited (lrel Σ) := populate (LRel inhabitant).

  Global Instance lrel_car_ne n : Proper (dist n ==> (=) ==> (=) ==> dist n) lrel_car.
  Proof. by intros A A' ? w1 w2 <- ? ? <-. Qed.
  Global Instance lrel_car_proper : Proper ((≡) ==> (=) ==> (=) ==> (≡)) lrel_car.
  Proof. solve_proper_from_ne. Qed.
End lrel_ofe.


(** relation on contexts, later used to define a biorthogonal lifting of lrel to contexts *)
Record lrelT Σ := LRelK {
                       lrelT_car :> list ectx_item -> list ectx_item -> iProp Σ;
                       lrelT_persistent K1 K2 : Persistent (lrelT_car K1 K2)
                       }.

Arguments LRelK {_} _ {_}.
Arguments lrelT_car {_} _ _ _ : simpl never.
Declare Scope lrelT_scope.
Bind Scope lrelT_scope with lrelT.
Delimit Scope lrelT_scope with lrelT.
Global Existing Instance lrelT_persistent.

Section lrelT_ofe.
  Context `{Σ : gFunctors}.

  Global Instance lrelT_equiv : Equiv (lrelT Σ) := λ A B, ∀ K1 K2, A K1 K2 ≡ B K1 K2.
  Global Instance lrelT_dist : Dist (lrelT Σ) := λ n A B, ∀ K1 K2, A K1 K2 ≡{n}≡ B K1 K2.
  Lemma lrelT_ofe_mixin : OfeMixin (lrelT Σ).
  Proof. by apply (iso_ofe_mixin (lrelT_car : lrelT Σ -> (list ectx_item -d> list ectx_item -d> iPropO Σ))). Qed.
  Canonical Structure lrelCT := Ofe (lrelT Σ) lrelT_ofe_mixin.

  Global Instance lrelT_cofe : Cofe lrelCT.
  Proof.
    apply (iso_cofe_subtype' (λ A : list ectx_item -d> list ectx_item -d> iPropO Σ,
      ∀ w1 w2, Persistent (A w1 w2)) (@LRelK _) lrelT_car)=>//.
    - apply _.
    - apply limit_preserving_forall=> w1.
      apply limit_preserving_forall=> w2.
      apply bi.limit_preserving_Persistent.
      intros n P Q HPQ. apply (HPQ w1 w2).
  Qed.

  Global Instance lrelT_inhabited : Inhabited (lrelT Σ) := populate (LRelK inhabitant).

  Global Instance lrelT_car_ne n : Proper (dist n ==> (=) ==> (=) ==> dist n) lrelT_car.
  Proof. by intros A A' ? w1 w2 <- ? ? <-. Qed.
  
  Global Instance lrelT_car_proper : Proper ((≡) ==> (=) ==> (=) ==> (≡)) lrelT_car.
  Proof. solve_proper_from_ne. Qed.
  
  End lrelT_ofe.

Arguments lrelC : clear implicits.
Arguments lrelCT : clear implicits.

Canonical Structure ectx_itemO := leibnizO ectx_item.

Definition na_ownP `{!clutchRGS Σ} := na_own clutchRGS_nais.
Definition na_invP `{!clutchRGS Σ} := na_inv clutchRGS_nais.
Definition na_closeP `{!clutchRGS Σ} P N E := (▷ P ∗ na_ownP (E ∖ ↑N) ={⊤}=∗ na_ownP E)%I.

Section semtypes.
  Context `{!clutchRGS Σ}.

  Implicit Types e : expr.
  Implicit Types E : coPset.

  Set Primitive Projections.

   Definition obs_refines_def (E : coPset) (e : expr) (e' : expr) (A : val -d> val -d> Prop)
    : iProp Σ :=
    (∀ K, ⤇ fill K e' -∗
          na_ownP E -∗
          WP e {{ v, ∃ v', ⤇ fill K (of_val v')
                             ∗ na_ownP ⊤
                             ∗ ⌜ A v v' ⌝ }})%I.

  Definition obs_refines_aux : seal obs_refines_def. Proof. by eexists. Qed.
  Definition obs_refines := unseal obs_refines_aux.
  Definition obs_refines_eq : obs_refines = obs_refines_def := seal_eq obs_refines_aux.

  
  Global Instance obs_refines_ne E e1 e2 :
    (*Proper ((=) ==> (=) ==> (dist n) ==> (dist n)) (obs_refines E). *)
    NonExpansive (obs_refines E e1 e2).
  Proof. rewrite obs_refines_eq /obs_refines_def. solve_proper. Qed.

  Global Instance obs_refines_proper E :
    Proper ((=) ==> (=) ==> (≡) ==> (≡)) (obs_refines E).
  Proof. solve_proper_from_ne. Qed.

  Definition lrelTT Σ := expr -> expr -> iProp Σ.
  Global Instance lrelTT_equiv : Equiv (lrelTT Σ) := λ A B, ∀ e1 e2, A e1 e2 ≡ B e1 e2.
  Global Instance lrelTT_dist : Dist (lrelTT Σ) := λ n A B, ∀ e1 e2, A e1 e2 ≡{n}≡ B e1 e2.

  Definition lrel_unit : lrel Σ := LRel (λ w1 w2, ⌜ w1 = #() ∧ w2 = #() ⌝%I).
  Definition lrel_bool : lrel Σ := LRel (λ w1 w2, ∃ b : bool, ⌜ w1 = #b ∧ w2 = #b ⌝)%I.
  Definition lrel_nat : lrel Σ := LRel (λ w1 w2, ∃ n : nat, ⌜ w1 = #n ∧ w2 = #n ⌝)%I.
  Definition lrel_int : lrel Σ := LRel (λ w1 w2, ∃ n : Z, ⌜ w1 = #n ∧ w2 = #n ⌝)%I.

  Definition lrelT_ty (A : val -d> val -d> Prop) (SemTy : lrel Σ) (E : coPset) : lrelT Σ :=
    LRelK (λ K K', □ ∀ v1 v2, SemTy v1 v2 -∗
                                       obs_refines_def E (fill K (of_val v1)) (fill K' (of_val v2)) A)%I.

  Definition lrelTT_ty (A : val -d> val -d> Prop) (SemTyCtx : lrelT Σ) (E: coPset) : lrelTT Σ :=
    (λ e e', ∀ K K', SemTyCtx K K' -∗ obs_refines_def E (fill K e) (fill K' e') A)%I.

  Definition lrel_arr (A1 : lrel Σ) (A2 : lrelTT Σ) : lrel Σ := LRel (λ w1 w2,
          □ ∀ v1 v2, A1 v1 v2 -∗ A2 (App w1 v1) (App w2 v2))%I.

  (*check references interpretation *)
   Definition lrel_ref (A : lrel Σ) : lrel Σ := LRel (λ w1 w2,
    ∃ l1 l2: loc, ⌜w1 = #l1⌝ ∧ ⌜w2 = #l2⌝ ∧
      inv (logN .@ (l1,l2)) (∃ v1 v2, l1 ↦ v1 ∗ l2 ↦ₛ v2 ∗ A v1 v2))%I.

  (* Both tapes are empty and are sampled from the same distribution *)
  Definition lrel_tape : lrel Σ := LRel (λ w1 w2,
    ∃ (α1 α2 : loc) (N: nat), ⌜w1 = #lbl:α1⌝ ∧ ⌜w2 = #lbl:α2⌝ ∧
      inv (logN .@ (α1, α2)) (α1 ↪ (N; []) ∗ α2 ↪ₛ (N; [])))%I.

  Definition lrel_prod (A B : lrel Σ) : lrel Σ := LRel (λ w1 w2,
    ∃ v1 v2 v1' v2', ⌜w1 = (v1,v1')%V⌝ ∧ ⌜w2 = (v2,v2')%V⌝ ∧
        A v1 v2 ∗ B v1' v2')%I.

  Definition lrel_sum (A B : lrel Σ) : lrel Σ := LRel (λ w1 w2,
    ∃ v1 v2, (⌜w1 = InjLV v1⌝ ∧ ⌜w2 = InjLV v2⌝ ∧ A v1 v2)
          ∨  (⌜w1 = InjRV v1⌝ ∧ ⌜w2 = InjRV v2⌝ ∧ B v1 v2))%I.

  Definition lrel_rec1 (C : lrelC Σ -n> lrelC Σ) (rec : lrel Σ) : lrel Σ :=
    LRel (λ w1 w2, ▷ C rec w1 w2)%I.
  Global Instance lrel_rec1_contractive C : Contractive (lrel_rec1 C).
  Proof.
    intros n. intros P Q HPQ.
    unfold lrel_rec1. intros w1 w2. rewrite {1 4}/lrel_car /=.
    f_contractive. f_equiv. by apply C.
  Qed.

  Definition lrel_rec (C : lrelC Σ -n> lrelC Σ) : lrel Σ := fixpoint (lrel_rec1 C).

  Definition lrel_exists (C : lrel Σ → lrel Σ) : lrel Σ := LRel (λ w1 w2,
    ∃ A, C A w1 w2)%I.

  Definition lrel_forall (C : lrel Σ → lrelTT Σ) : lrel Σ := LRel (λ w1 w2,
    ∀ A : lrel Σ, (lrel_arr lrel_unit (C A))%lrel w1 w2)%I.

  Definition lrel_true : lrel Σ := LRel (λ w1 w2, True)%I.

    (** The lrel constructors are non-expansive *)
  Global Instance lrel_prod_ne n : Proper (dist n ==> dist n ==> dist n) lrel_prod.
  Proof. solve_proper. Qed.

  Global Instance lrel_sum_ne n : Proper (dist n ==> dist n ==> dist n) lrel_sum.
  Proof. solve_proper. Qed.

  (*Global Instance lrelT_ty_ne n : Proper (dist n ==> dist n ==> dist n) lrelT_ty.
  Proof. Admitted.*)

  
  Global Instance lrel_arr_ne n : Proper (dist n ==> dist n ==> dist n) (lrel_arr).
  Proof. solve_proper. Qed.

  Global Instance lrel_rec_ne n : Proper (dist n ==> dist n)
       (lrel_rec : (lrelC Σ -n> lrelC Σ) -> lrelC Σ).
  Proof.
    intros F F' HF.
    unfold lrel_rec, lrel_car.
    apply fixpoint_ne=> X w1 w2.
    unfold lrel_rec1, lrel_car. cbn.
    f_equiv.
    apply lrel_car_ne; eauto.
  Qed.

  Lemma lrel_rec_unfold (C : lrelC Σ -n> lrelC Σ) : lrel_rec C ≡ lrel_rec1 C (lrel_rec C).
  Proof. apply fixpoint_unfold. Qed.

   Definition refines_def (E : coPset) (e : expr) (e' : expr) (A : val -d> val -d> Prop) (B : lrelT Σ) 
    : iProp Σ :=
    lrelTT_ty A B E e e'.

  Definition refines_aux : seal refines_def. Proof. by eexists. Qed.
  Definition refines := unseal refines_aux.
  Definition refines_eq : refines = refines_def := seal_eq refines_aux.

  

  End semtypes.

 (** Nice notations *)
 Notation "()" := lrel_unit : lrel_scope.
 Infix "→" := (lrel_arr ⊤) : lrel_scope.
 Notation "A1 → A2" := (lrel_arr A1 A2) : lrel_scope.
 Infix "*" := lrel_prod : lrel_scope.
 Infix "+" := lrel_sum : lrel_scope.
 Notation "'ref' A" := (lrel_ref A) : lrel_scope.
 Notation "∃ A1 .. An , C" :=
  (lrel_exists (λ A1, .. (lrel_exists (λ An, C%lrel)) ..)) : lrel_scope.
 Notation "∀ A1 .. An , C" :=
  (lrel_forall (λ A1, .. (lrel_forall (λ An, C%lrel)) ..)) : lrel_scope.


  Section semtypes_properties.
  Context `{!clutchRGS Σ}.

  (* The reference type relation is functional and injective.
     Thanks to Amin. *)
  Lemma interp_ref_funct E (A : lrel Σ) (l l1 l2 : loc) :
    ↑logN ⊆ E →
    (ref A)%lrel #l #l1 ∗ (ref A)%lrel #l #l2
    ={E}=∗ ⌜l1 = l2⌝.
  Proof.
    iIntros (?) "[Hl1 Hl2] /=".
    iDestruct "Hl1" as (l' l1') "[% [% #Hl1]]". simplify_eq.
    iDestruct "Hl2" as (l l2') "[% [% #Hl2]]". simplify_eq.
    destruct (decide (l1' = l2')) as [->|?]; eauto.
    iInv (logN.@(l, l1')) as (? ?) "[>Hl ?]" "Hcl".
    iInv (logN.@(l, l2')) as (? ?) "[>Hl' ?]" "Hcl'".
    simpl. iExFalso.
    iDestruct (ghost_map_elem_valid_2 with "Hl Hl'") as %[Hfoo _].
    compute in Hfoo. eauto.
  Qed.

  Lemma interp_ref_inj E (A : lrel Σ) (l l1 l2 : loc) :
    ↑logN ⊆ E →
    (ref A)%lrel #l1 #l ∗ (ref A)%lrel #l2 #l
    ={E}=∗ ⌜l1 = l2⌝.
  Proof.
    iIntros (?) "[Hl1 Hl2] /=".
    iDestruct "Hl1" as (l1' l') "[% [% #Hl1]]". simplify_eq.
    iDestruct "Hl2" as (l2' l) "[% [% #Hl2]]". simplify_eq.
    destruct (decide (l1' = l2')) as [->|?]; eauto.
    iInv (logN.@(l1', l)) as (? ?) "(? & >Hl & ?)" "Hcl".
    iInv (logN.@(l2', l)) as (? ?) "(? & >Hl' & ?)" "Hcl'".
    simpl. iExFalso.
    iDestruct (ghost_map_elem_valid_2 with "Hl Hl'") as %[Hfoo <-].
    compute in Hfoo. eauto.
  Qed.

  Lemma interp_tape_funct E (l l1 l2 : loc) :
    ↑logN ⊆ E →
    lrel_tape #lbl:l #lbl:l1 ∗ lrel_tape #lbl:l #lbl:l2
    ={E}=∗ ⌜l1 = l2⌝.
  Proof.
    iIntros (?) "[Hl1 Hl2] /=".
    iDestruct "Hl1" as (l' l1' n1) "[% [% #Hl1]]". simplify_eq.
    iDestruct "Hl2" as (l l2' n2) "[% [% #Hl2]]". simplify_eq.
    destruct (decide (l1' = l2')) as [->|?]; eauto.
    iInv (logN.@(l, l1')) as "[>Hl ?]" "Hcl".
    iInv (logN.@(l, l2')) as "[>Hl' ?]" "Hcl'".
    simpl. iExFalso.
    iDestruct (ghost_map_elem_valid_2 with "Hl Hl'") as %[Hfoo _].
    compute in Hfoo. eauto.
  Qed.

  Lemma interp_tape_inj E (A : lrel Σ) (l l1 l2 : loc) :
    ↑logN ⊆ E →
    lrel_tape #lbl:l1 #lbl:l ∗ lrel_tape #lbl:l2 #lbl:l
    ={E}=∗ ⌜l1 = l2⌝.
  Proof.
    iIntros (?) "[Hl1 Hl2] /=".
    iDestruct "Hl1" as (l1' l' n1) "[% [% #Hl1]]". simplify_eq.
    iDestruct "Hl2" as (l2' l n2) "[% [% #Hl2]]". simplify_eq.
    destruct (decide (l1' = l2')) as [->|?]; eauto.
    iInv (logN.@(l1', l)) as "(? & >Hl)" "Hcl".
    iInv (logN.@(l2', l)) as "(? & >Hl')" "Hcl'".
    simpl. iExFalso.
    iDestruct (ghost_map_elem_valid_2 with "Hl Hl'") as "[%Hfoo _]".
    compute in Hfoo. eauto.
  Qed.

End semtypes_properties.

  Notation "'REL' e1 '<<' e2 '@' E ':' A" :=
  (refines E e1%E e2%E (λ v1 v2, v1= v2) (A)%lrelT)
  (at level 100, E at next level, e1, e2 at next level,
   A at level 200,
   format "'[hv' 'REL'  e1  '/' '<<'  '/  ' e2  '@'  E  :  A ']'").
  Notation "'REL' e1 '<<' t ':' A" :=
  (refines ⊤ e1%E t%E (λ v1 v2, v1= v2) (A)%lrel)
  (at level 100, e1, t at next level,
   A at level 200,
   format "'[hv' 'REL'  e1  '/' '<<'  '/  ' t  :  A ']'").

(** Properties of the relational interpretation *)
Section related_facts.
  Context `{!clutchRGS Σ}.
  Implicit Types e : expr.

  Lemma fupd_refines E e t A :
    (|={⊤}=> refines E e t (λ v1 v2, v1 = v2) A) -∗ refines E e t (λ v1 v2, v1 = v2) A.
  Proof.
    rewrite refines_eq /refines_def /lrelTT_ty.
    iIntros "H". iIntros (K K') "HAKK'".
    (*iIntros (j) "Hr Hna /=".*)
    iMod "H" as "H". iApply ("H" with "HAKK'").
  Qed.

  Global Instance elim_fupd_refines p E e t P A :
   ElimModal True p false (|={⊤}=> P) P
     (refines E e t (λ v1 v2, v1 = v2) A) (refines E e t (λ v1 v2, v1 = v2) A).
  Proof.
    rewrite /ElimModal. intros _.
    iIntros "[HP HI]". iApply fupd_refines.
    destruct p; simpl; rewrite ?bi.intuitionistically_elim;
    iMod "HP"; iModIntro; by iApply "HI".
  Qed.

  Global Instance elim_bupd_logrel p E e t P A :
   ElimModal True p false (|==> P) P
     (refines E e t (λ v1 v2, v1 = v2) A) (refines E e t (λ v1 v2, v1 = v2) A).
  Proof.
    rewrite /ElimModal (bupd_fupd ⊤). apply: elim_fupd_refines.
  Qed.

  (* This + elim_modal_timless_bupd' is useful for stripping off laters of timeless propositions. *)
  Global Instance is_except_0_logrel E e t A :
    IsExcept0 (refines E e t (λ v1 v2, v1 = v2) A).
  Proof.
    rewrite /IsExcept0. iIntros "HL".
    iApply fupd_refines. by iMod "HL".
  Qed.

  Lemma refines_na_alloc P N E e1 e2 A :
    (▷ P ∗ (na_invP N P -∗ REL e1 << e2 @ E : A))
    ⊢ REL e1 << e2 @ E : A.
  Proof.
    iIntros "[HP Hcont]".
    iMod (na_inv_alloc with "HP").
    iApply ("Hcont" with "[$]").
  Qed.

  Lemma refines_na_inv P E N e1 e2 A :
    ↑N ⊆ E →
    na_invP N P ∗
    (▷ P ∗ na_closeP P N E -∗ REL e1 << e2 @ (E ∖ ↑N) : A)%I
    ⊢ REL e1 << e2 @ E : A.
  Proof.
    iIntros (NE) "[Hinv IH]".
    rewrite refines_eq /refines_def /lrelTT_ty /obs_refines_eq /obs_refines_def.
    iIntros (K K') "HAKK'".
    iIntros (K0) "He2 ownE".
    About na_inv_acc.
    iMod (na_inv_acc with "Hinv ownE") as "(HP & Hnais & Hclose)" ; auto.
    iDestruct ("IH" with "[HP Hclose]") as "IH". 1: iFrame.
    iApply ("IH" $! K with "HAKK' He2 Hnais").
  Qed.

  Lemma refines_na_close P E N e1 e2 A :
    (▷ P ∗ na_closeP P N E ∗
    REL e1 << e2 @ E : A)
    ⊢ REL e1 << e2 @ (E ∖ ↑N) : A.
  Proof.
    iIntros "(HP & Hclose & IH)".
    rewrite refines_eq /refines_def /lrelTT_ty /obs_refines_eq /obs_refines_def.
    iIntros (K K') "HAKK'".
    iIntros (K0) "He2 ownE".
    iDestruct ("Hclose" with "[$HP $ownE]") as "own_F".
    iMod "own_F". iApply ("IH" with "HAKK' He2 own_F").
  Qed.

End related_facts.
