(* The steps of the security proof of the Pedersen-style one-time
   signature (pedersen.v), as equivalences of signature modules: the
   algorithms in the logic, the ports of the proof's modules for signers
   that agree, the eager-to-lazy hybrids, the [1/q] step, and the ends of
   the chain.  The theorem is in pedersen_proof.v. *)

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
From clutch.prob_eff_lang.probblaze.uc Require Import advantage uc_advantage.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules sig ot ot_eq ot_arith pedersen
  pedersen_arith.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".
#[local] Arguments Nat.modulo : simpl never.

Section ps_arith.
  Context {vg : val_group} {vgg : @val_group_generator vg}.
  #[local] Notation q := (S (S n'')).

  Lemma rem_nat (a : nat) : (Z.of_nat a `rem` Z.of_nat q)%Z = Z.of_nat (a `mod` q).
  Proof. rewrite Z.rem_mod_nonneg; [|lia|lia]. by rewrite Nat2Z.inj_mod. Qed.

End ps_arith.

Section ps_ops.
  Context `{!probblazeRGS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)}.
  Context {vgg : @val_group_generator vg}.
  #[local] Notation q := (S (S n'')).
  #[local] Open Scope bi_scope.

  (* The algorithms, one side at a time. *)
  Definition ps_sign_sem (x1 x2 y1 y2 : nat) (m : vgG) : val :=
    (#((x1 + int_of_vg_sem m * y1) `mod` q)%nat, #((x2 + int_of_vg_sem m * y2) `mod` q)%nat)%V.

  Lemma eq_ps_sign_l x1 x2 y1 y2 (m : vgG) E K er X R :
    EQ fill K (ps_sign_sem x1 x2 y1 y2 m) ≈ er @ E <|X|> {{ R }} ⊢
    EQ fill K (ps_sign (#x1, #x2, #y1, #y2)%V (vgval m)) ≈ er @ E <|X|> {{ R }}.
  Proof.
    iIntros "H". rewrite /ps_sign. eq_pures_l. eq_int_of_vg_l. rewrite fill_app /=. eq_pures_l.
    rewrite -!Nat2Z.inj_mul -!Nat2Z.inj_add !rem_nat. done.
  Qed.

  Lemma eq_ps_sign_r x1 x2 y1 y2 (m : vgG) E K el X R :
    EQ el ≈ fill K (ps_sign_sem x1 x2 y1 y2 m) @ E <|X|> {{ R }} ⊢
    EQ el ≈ fill K (ps_sign (#x1, #x2, #y1, #y2)%V (vgval m)) @ E <|X|> {{ R }}.
  Proof.
    iIntros "H". rewrite /ps_sign. eq_pures_r. eq_int_of_vg_r. rewrite fill_app /=. eq_pures_r.
    rewrite -!Nat2Z.inj_mul -!Nat2Z.inj_add !rem_nat. done.
  Qed.

  Definition ps_verify_sem (h X Y m : vgG) (s1 s2 : nat) : bool :=
    bool_decide (g ^+ s1 * h ^+ s2 = X * Y ^+ int_of_vg_sem m)%g.

  Lemma eq_ps_verify_l (h X Y m : vgG) (s1 s2 : nat) E K er R' R :
    EQ fill K #(ps_verify_sem h X Y m s1 s2) ≈ er @ E <|R'|> {{ R }} ⊢
    EQ fill K (ps_verify (vgval h, vgval X, vgval Y)%V (vgval m) (#s1, #s2)%V) ≈ er @ E <|R'|> {{ R }}.
  Proof.
    iIntros "H". rewrite /ps_verify. eq_pures_l. eq_int_of_vg_l. rewrite fill_app /=.
    eq_exp_l. rewrite fill_app /=. eq_mult_l. rewrite fill_app /=.
    eq_exp_l. rewrite fill_app /=. eq_exp_l. rewrite fill_app /=.
    eq_mult_l. rewrite fill_app /=. eq_eq_l. done.
  Qed.

  Lemma eq_ps_verify_r (h X Y m : vgG) (s1 s2 : nat) E K el R' R :
    EQ el ≈ fill K #(ps_verify_sem h X Y m s1 s2) @ E <|R'|> {{ R }} ⊢
    EQ el ≈ fill K (ps_verify (vgval h, vgval X, vgval Y)%V (vgval m) (#s1, #s2)%V) @ E <|R'|> {{ R }}.
  Proof.
    iIntros "H". rewrite /ps_verify. eq_pures_r. eq_int_of_vg_r. rewrite fill_app /=.
    eq_exp_r. rewrite fill_app /=. eq_mult_r. rewrite fill_app /=.
    eq_exp_r. rewrite fill_app /=. eq_exp_r. rewrite fill_app /=.
    eq_mult_r. rewrite fill_app /=. eq_eq_r. done.
  Qed.

  Lemma eq_ps_vk_eq_l (h X Y h' X' Y' : vgG) E K er R' R :
    EQ fill K #(bool_decide (h = h' ∧ X = X' ∧ Y = Y')) ≈ er @ E <|R'|> {{ R }} ⊢
    EQ fill K (ps_vk_eq (vgval h, vgval X, vgval Y)%V (vgval h', vgval X', vgval Y')%V) ≈ er @ E <|R'|> {{ R }}.
  Proof.
    iIntros "H". rewrite /ps_vk_eq. eq_pures_l. eq_eq_l. rewrite fill_app /=.
    destruct (decide (h = h')) as [<-|Hh]; last first.
    { rewrite (bool_decide_eq_false_2 (h = h')) // (bool_decide_eq_false_2 (h = h' ∧ _)); last naive_solver.
      by eq_pures_l. }
    rewrite (bool_decide_eq_true_2 (h = h)) //. eq_pures_l. eq_eq_l. rewrite fill_app /=.
    destruct (decide (X = X')) as [<-|HX]; last first.
    { rewrite (bool_decide_eq_false_2 (X = X')) // (bool_decide_eq_false_2 (h = h ∧ _)); last naive_solver.
      by eq_pures_l. }
    rewrite (bool_decide_eq_true_2 (X = X)) //. eq_pures_l. eq_eq_l.
    rewrite (bool_decide_ext (h = h ∧ X = X ∧ Y = Y') (Y = Y')) //. naive_solver.
  Qed.

  Lemma eq_ps_vk_eq_r (h X Y h' X' Y' : vgG) E K el R' R :
    EQ el ≈ fill K #(bool_decide (h = h' ∧ X = X' ∧ Y = Y')) @ E <|R'|> {{ R }} ⊢
    EQ el ≈ fill K (ps_vk_eq (vgval h, vgval X, vgval Y)%V (vgval h', vgval X', vgval Y')%V) @ E <|R'|> {{ R }}.
  Proof.
    iIntros "H". rewrite /ps_vk_eq. eq_pures_r. eq_eq_r. rewrite fill_app /=.
    destruct (decide (h = h')) as [<-|Hh]; last first.
    { rewrite (bool_decide_eq_false_2 (h = h')) // (bool_decide_eq_false_2 (h = h' ∧ _)); last naive_solver.
      by eq_pures_r. }
    rewrite (bool_decide_eq_true_2 (h = h)) //. eq_pures_r. eq_eq_r. rewrite fill_app /=.
    destruct (decide (X = X')) as [<-|HX]; last first.
    { rewrite (bool_decide_eq_false_2 (X = X')) // (bool_decide_eq_false_2 (h = h ∧ _)); last naive_solver.
      by eq_pures_r. }
    rewrite (bool_decide_eq_true_2 (X = X)) //. eq_pures_r. eq_eq_r.
    rewrite (bool_decide_ext (h = h ∧ X = X ∧ Y = Y') (Y = Y')) //. naive_solver.
  Qed.

  Lemma int_of_vg_sem_inj (x y : vgG) : int_of_vg_sem x = int_of_vg_sem y → x = y.
  Proof.
    intros H. apply (f_equal vg_of_int_sem) in H. rewrite !int_of_vg_of_int_sem in H.
    by injection H.
  Qed.

  Lemma int_of_vg_lt (m : vgG) : (int_of_vg_sem m < q)%nat.
  Proof. rewrite -vgG_card. apply int_of_vg_sem_bound. Qed.

  Lemma eq_ground_gnd' φ : eq_ground (Σ := Σ) (sem_ty_gnd φ) φ.
  Proof.
    intros vl vr. split=> d. rewrite monPred_at_pure eq_lift_at.
    destruct d; rewrite /pick /sem_ty_gnd /=; iSplit; iPureIntro; naive_solver.
  Qed.

End ps_ops.

Section ps_s1.
  Context {vg : val_group} {vgg : @val_group_generator vg}.
  #[local] Notation q := (S (S n'')).

  (* The first component of a signature, from [ξ], [η], [a], the exponent
     [e] and the second component [c]. *)
  Definition ps_s1 (ξ η a e c : nat) : nat := (ξ + e * η + (q - a) * c) `mod` q.

  Lemma ps_s1_Z (ξ η a e c : nat) :
    (a ≤ S n'')%nat →
    ((Z.of_nat ξ + Z.of_nat e * Z.of_nat η + (Z.of_nat q - Z.of_nat a) * Z.of_nat c) `rem` Z.of_nat q)%Z
    = Z.of_nat (ps_s1 ξ η a e c).
  Proof.
    intros Ha. rewrite /ps_s1 -rem_nat. f_equal. rewrite !Nat2Z.inj_add !Nat2Z.inj_mul Nat2Z.inj_sub //. lia.
  Qed.

  Lemma ps_s1_lt (ξ η a e c : nat) : (ps_s1 ξ η a e c < q)%nat.
  Proof. apply Nat.mod_upper_bound. lia. Qed.

  (* The second component on exponent [e], from the first [v] on [e0]. *)
  Definition c2_sem (e0 v e y : nat) : nat := (v + (e + q - e0) * y) `mod` q.

  Lemma c2_sem_Z (e0 v e y : nat) :
    (e0 ≤ q)%nat →
    ((Z.of_nat v + (Z.of_nat e + Z.of_nat q - Z.of_nat e0) * Z.of_nat y) `rem` Z.of_nat q)%Z
    = Z.of_nat (c2_sem e0 v e y).
  Proof.
    intros He0. rewrite /c2_sem -rem_nat. f_equal.
    rewrite Nat2Z.inj_add Nat2Z.inj_mul Nat2Z.inj_sub; [|lia]. rewrite Nat2Z.inj_add. lia.
  Qed.

  Lemma c2_sem_lt (e0 v e y : nat) : (c2_sem e0 v e y < q)%nat.
  Proof. apply Nat.mod_upper_bound. lia. Qed.

  (* [u - k w], as the programs compute it. *)
  Lemma lin_Z (u k w : nat) :
    (k ≤ q)%nat →
    ((Z.of_nat u + (Z.of_nat q - Z.of_nat k) * Z.of_nat w) `rem` Z.of_nat q)%Z
    = Z.of_nat ((u + (q - k) * w) `mod` q).
  Proof.
    intros Hk. rewrite -rem_nat. f_equal. rewrite Nat2Z.inj_add Nat2Z.inj_mul Nat2Z.inj_sub //.
  Qed.

End ps_s1.

Section ps_hl.
  Context `{!probblazeRGS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)}.
  Context {vgg : @val_group_generator vg}.
  #[local] Notation q := (S (S n'')).
  Context `{q_prime : is_true (prime.prime q)}.
  #[local] Existing Instance PS.
  #[local] Open Scope bi_scope.

  Definition NPS : namespace := nroot .@ "ps".

  (* The box of the signed message: empty, with half of the right-hand
     points-to held by the signer, or the same message. *)
  Definition sgn_rel (sl sr : loc) : iPropD Σ :=
    (sl ↦ₗ NONEV ∗ sr ↦ᵣ{DfracOwn (1/2)} NONEV) ∨
    (∃ m0 : vgG, sl ↦ₗ SOMEV (vgval m0) ∗ sr ↦ᵣ SOMEV (vgval m0)).

  (* The state of [c2]: the first exponent, its second component, and
     [y2] once known. *)
  Definition oyv (oy : option nat) : val :=
    match oy with None => NONEV | Some y => SOMEV #y end.
  Definition st_val (e v : nat) (oy : option nat) : val := SOMEV (#e, #v, oyv oy)%V.
  Definition st_ok (t : val) : Prop :=
    (t = NONEV ∨ ∃ (e v : nat) (oy : option nat),
      (e < q)%nat ∧ (v < q)%nat ∧ (∀ y, oy = Some y → (y < q)%nat) ∧ t = st_val e v oy)%type.

  (* The invariant of [PS_H_l true] against [PS_H_l false]: before the
     first forgery is decided, the credit, and the state of [c2] is set
     only by the signature, on the signed message; afterwards, the same
     answer and the same state on both sides. *)
  Definition hl_inv (sl sr tl tr rl rr : loc) : iPropD Σ :=
    (rl ↦ₗ NONEV ∗ rr ↦ᵣ NONEV ∗ ⎡↯ (1 / q)⎤ ∗
      ((sl ↦ₗ NONEV ∗ sr ↦ᵣ{DfracOwn (1/2)} NONEV ∗ tl ↦ₗ NONEV ∗ tr ↦ᵣ NONEV) ∨
       (∃ (m0 : vgG) (v : nat), ⌜v < q⌝%nat ∗ sl ↦ₗ SOMEV (vgval m0) ∗ sr ↦ᵣ SOMEV (vgval m0) ∗
          tl ↦ₗ st_val (int_of_vg_sem m0) v None ∗ tr ↦ᵣ st_val (int_of_vg_sem m0) v None)))
    ∨
    (∃ (r : bool) (t : val), rl ↦ₗ SOMEV #r ∗ rr ↦ᵣ SOMEV #r ∗ sgn_rel sl sr ∗
       tl ↦ₗ t ∗ tr ↦ᵣ t ∗ ⌜st_ok t⌝).

  (* The state function [c2] of [PS_H_l], applied to the exponent [e]. *)
  Definition hl_c2_body (t : loc) (e : nat) : expr :=
    match: ! #t with
      NONE => let: "v" := sample #()%V in #t <- SOME (#e, "v", NONE);; "v"
    | SOME "p" =>
        let, ("e0", "v", "oy") := "p" in
        if: #e = "e0" then "v"
        else
          let: "y2" :=
            match: "oy" with
              SOME "y" => "y"
            | NONE => let: "y" := sample #()%V in #t <- SOME ("e0", "v", SOME "y");; "y"
            end in
          ("v" + (#e + #q - "e0") * "y2") `rem` #q
    end.

  (* The first call: the same sample on both sides. *)
  Lemma eq_hl_c2_none (tl tr : loc) (e : nat) E Kl Kr R' R :
    ⊢ tl ↦ₗ NONEV -∗ tr ↦ᵣ NONEV -∗
    (∀ c : nat, ⌜c < q⌝%nat -∗ tl ↦ₗ st_val e c None -∗ tr ↦ᵣ st_val e c None -∗
       EQ fill Kl #c ≈ fill Kr #c @ E <|R'|> {{ R }}) -∗
    EQ fill Kl (hl_c2_body tl e) ≈ fill Kr (hl_c2_body tr e) @ E <|R'|> {{ R }}.
  Proof.
    iIntros "Hl Hr H". rewrite /hl_c2_body /sample. eq_load_l. eq_load_r. rewrite !fill_app /=.
    eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (c Hc). rewrite !fill_app /=. eq_pures_l. eq_pures_r.
    eq_store_l. eq_store_r. rewrite !fill_app /=. eq_pures_l. eq_pures_r.
    iApply ("H" with "[%] Hl Hr"). lia.
  Qed.

  (* The same, avoiding [s2], for a credit. *)
  Lemma eq_hl_c2_none_avoid (tl tr : loc) (e s2 : nat) E Kl Kr R' R :
    (s2 < q)%nat →
    ⊢ ⎡↯ (1 / q)⎤ -∗ tl ↦ₗ NONEV -∗ tr ↦ᵣ NONEV -∗
    (∀ c : nat, ⌜c < q⌝%nat -∗ ⌜c ≠ s2⌝ -∗ tl ↦ₗ st_val e c None -∗ tr ↦ᵣ st_val e c None -∗
       EQ fill Kl #c ≈ fill Kr #c @ E <|R'|> {{ R }}) -∗
    EQ fill Kl (hl_c2_body tl e) ≈ fill Kr (hl_c2_body tr e) @ E <|R'|> {{ R }}.
  Proof.
    iIntros (Hs2) "He Hl Hr H". rewrite /hl_c2_body /sample. eq_load_l. eq_load_r.
    rewrite !fill_app /=. eq_pures_l. eq_pures_r.
    couple_along (λ x : nat, x) avoiding s2; [intros; lia|lia|].
    iFrame "He". iIntros (c Hc Hne). rewrite !fill_app /=. eq_pures_l. eq_pures_r.
    eq_store_l. eq_store_r. rewrite !fill_app /=. eq_pures_l. eq_pures_r.
    iApply ("H" with "[%] [//] Hl Hr"). lia.
  Qed.

  (* A later call: the first value again, for the same exponent; else the
     value from [y2], sampled alike on both sides if not yet known. *)
  Lemma eq_hl_c2_some (tl tr : loc) (e e0 v : nat) (oy : option nat) E Kl Kr R' R :
    (v < q)%nat → (e0 < q)%nat → (∀ y, oy = Some y → (y < q)%nat) →
    ⊢ tl ↦ₗ st_val e0 v oy -∗ tr ↦ᵣ st_val e0 v oy -∗
    (∀ (c : nat) (oy' : option nat), ⌜c < q⌝%nat -∗ ⌜∀ y, oy' = Some y → (y < q)%nat⌝ -∗
       tl ↦ₗ st_val e0 v oy' -∗ tr ↦ᵣ st_val e0 v oy' -∗
       EQ fill Kl #c ≈ fill Kr #c @ E <|R'|> {{ R }}) -∗
    EQ fill Kl (hl_c2_body tl e) ≈ fill Kr (hl_c2_body tr e) @ E <|R'|> {{ R }}.
  Proof.
    iIntros (Hv He0 Hoy) "Hl Hr H". rewrite /hl_c2_body /sample /st_val. eq_load_l. eq_load_r.
    rewrite !fill_app /=. eq_pures_l. eq_pures_r.
    destruct (decide (e = e0)) as [<-|Hne].
    { rewrite bool_decide_eq_true_2 //. eq_pures_l. eq_pures_r.
      by iApply ("H" $! v oy with "[//] [//] Hl Hr"). }
    rewrite bool_decide_eq_false_2; last (intros [=]; lia). eq_pures_l. eq_pures_r.
    destruct oy as [y|]; simpl.
    - eq_pures_l. eq_pures_r. rewrite c2_sem_Z; last lia.
      iApply ("H" with "[%] [//] Hl Hr"). apply c2_sem_lt.
    - eq_pures_l. eq_pures_r. eq_couple_rand_rand. iIntros (y Hy). rewrite !fill_app /=.
      eq_pures_l. eq_pures_r. eq_store_l. eq_store_r. rewrite !fill_app /=. eq_pures_l. eq_pures_r.
      rewrite c2_sem_Z; last lia.
      iApply ("H" $! _ (Some y) with "[%] [%] Hl Hr"); [apply c2_sem_lt|intros ? [= <-]; lia].
  Qed.

  (* A later call on another exponent, [y2] not yet known: it is sampled
     so that the value avoids [s2], for a credit. *)
  Lemma eq_hl_c2_some_avoid (tl tr : loc) (e e0 v s2 : nat) E Kl Kr R' R :
    (v < q)%nat → (e < q)%nat → (e0 < q)%nat → e ≠ e0 →
    ⊢ ⎡↯ (1 / q)⎤ -∗ tl ↦ₗ st_val e0 v None -∗ tr ↦ᵣ st_val e0 v None -∗
    (∀ (c y : nat), ⌜c < q⌝%nat -∗ ⌜c ≠ s2⌝ -∗ ⌜y < q⌝%nat -∗
       tl ↦ₗ st_val e0 v (Some y) -∗ tr ↦ᵣ st_val e0 v (Some y) -∗
       EQ fill Kl #c ≈ fill Kr #c @ E <|R'|> {{ R }}) -∗
    EQ fill Kl (hl_c2_body tl e) ≈ fill Kr (hl_c2_body tr e) @ E <|R'|> {{ R }}.
  Proof.
    iIntros (Hv He He0 Hne) "He Hl Hr H". rewrite /hl_c2_body /sample /st_val. eq_load_l. eq_load_r.
    rewrite !fill_app /=. eq_pures_l. eq_pures_r.
    rewrite bool_decide_eq_false_2; last (intros [=]; lia). eq_pures_l. eq_pures_r.
    (* The slope [e - e0] is not zero. *)
    assert (0 < (e + q - e0) `mod` q)%nat as Hk.
    { destruct (decide (e0 < e)%nat).
      - replace (e + q - e0)%nat with ((e - e0) + 1 * q)%nat by lia.
        rewrite Nat.Div0.mod_add Nat.mod_small; lia.
      - rewrite Nat.mod_small; lia. }
    destruct (affine_avoid q_prime v (e + q - e0) s2 Hk) as [y0 Hy0].
    destruct (decide (y0 < q)%nat) as [Hy0q|Hy0q].
    - couple_along (λ x : nat, x) avoiding y0; [intros; lia|lia|].
      iFrame "He". iIntros (y Hy Hyne). rewrite !fill_app /=. eq_pures_l. eq_pures_r.
      eq_store_l. eq_store_r. rewrite !fill_app /=. eq_pures_l. eq_pures_r.
      rewrite c2_sem_Z; last lia.
      iApply ("H" with "[%] [%] [%] Hl Hr"); [apply c2_sem_lt|apply Hy0; lia|lia].
    - eq_couple_rand_rand. iIntros (y Hy). rewrite !fill_app /=. eq_pures_l. eq_pures_r.
      eq_store_l. eq_store_r. rewrite !fill_app /=. eq_pures_l. eq_pures_r.
      rewrite c2_sem_Z; last lia.
      iApply ("H" with "[%] [%] [%] Hl Hr"); [apply c2_sem_lt|apply Hy0; lia|lia].
  Qed.

  Lemma hl_EQ : ⎡↯ (1 / q)⎤ ⊢ ⟪ ModA NoAdv SigPorts ⟫ (PS_H_l true) (PS_H_l false).
  Proof.
    iIntros "He". rewrite /ModA /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    rewrite eq_lift_mbang /=.
    iApply eq_lift_arr. iIntros (ul ur) "Hu".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /PS_H_l /PS_PORTS /ps_ports /ps_sgn_c /sample. eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (a Ha). eq_pures_l. eq_pures_r.
    eq_exp_l. eq_exp_r. eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (ξ Hξ). eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (η Hη). eq_pures_l. eq_pures_r.
    eq_exp_l. eq_exp_r. eq_exp_l. eq_exp_r. eq_pures_l. eq_pures_r.
    eq_alloc_l tl as "Htl". eq_alloc_r tr as "Htr". eq_pures_l. eq_pures_r.
    eq_alloc_l sl as "Hsl". eq_alloc_r sr as "Hsr". eq_pures_l. eq_pures_r.
    eq_alloc_l rl as "Hrl". eq_alloc_r rr as "Hrr". eq_pures_l. eq_pures_r.
    iDestruct (eq_pt_r_half with "Hsr") as "[Hsr Htok]".
    iApply (eq_na_alloc (hl_inv sl sr tl tr rl rr) NPS).
    iSplitL "He Htl Htr Hsl Hsr Hrl Hrr".
    { iNext. iLeft. iFrame. iLeft. iFrame. }
    iIntros "#I".
    iApply eq_value. iModIntro.
    rewrite /SigPorts. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitL "Htok".
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
      { iEval (rewrite (eq_ground_gnd' vk_ok)). iPureIntro. split; first done. by eexists _, _, _. }
      (* The signature. *)
      iApply eq_lift_arr. iIntros (ml mr) "Hm".
      iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(m & -> & ->).
      eq_pures_l. eq_pures_r.
      iApply (eq_na_open _ _ NPS); first done. iFrame "I". iIntros "[>Hinv Hclose]".
      iDestruct "Hinv" as "[(Hrl & Hrr & He & [(Hsl & Hsr & Htl & Htr)|(%m0 & %v & %Hv & Hsl & Hsr & Htl & Htr)])
        | (%r & %t & Hrl & Hrr & [(Hsl & Hsr)|(%m0 & Hsl & Hsr)] & Htl & Htr & %Ht)]".
      - (* Before any forgery, the first signature. *)
        iDestruct (eq_pt_r_half with "[$Hsr $Htok]") as "Hsr".
        eq_store_l. eq_store_r. eq_pures_l. eq_pures_r.
        eq_int_of_vg_l. eq_int_of_vg_r. eq_pures_l. eq_pures_r.
        eq_reshape_l (Case (Load (Val #tl)) _ _). eq_reshape_r (Case (Load (Val #tr)) _ _).
        iApply (eq_hl_c2_none with "Htl Htr"). iIntros (c Hc) "Htl Htr".
        simpl. eq_pures_l. eq_pures_r.
        rewrite ps_s1_Z //.
        iApply eq_na_close_rule. iFrame "Hclose".
        iSplitL "Hrl Hrr He Hsl Hsr Htl Htr".
        { iNext. iLeft. iFrame. iRight. iExists m, c. by iFrame. }
        iApply eq_value. iModIntro. iEval (rewrite (eq_ground_gnd' sg_ok)). iPureIntro.
        split; first done. eexists _, _. split; last done. split; [apply ps_s1_lt|done].
      - by iDestruct (eq_pt_r_excl with "Hsr Htok") as %[].
      - (* After the first forgery. *)
        iDestruct (eq_pt_r_half with "[$Hsr $Htok]") as "Hsr".
        eq_store_l. eq_store_r. eq_pures_l. eq_pures_r.
        eq_int_of_vg_l. eq_int_of_vg_r. eq_pures_l. eq_pures_r.
        eq_reshape_l (Case (Load (Val #tl)) _ _). eq_reshape_r (Case (Load (Val #tr)) _ _).
        destruct Ht as [->|(e0 & v0 & oy & He0 & Hv0 & Hoy & ->)].
        + iApply (eq_hl_c2_none with "Htl Htr"). iIntros (c Hc) "Htl Htr".
          simpl. eq_pures_l. eq_pures_r. rewrite ps_s1_Z //.
          iApply eq_na_close_rule. iFrame "Hclose".
          iSplitL "Hrl Hrr Hsl Hsr Htl Htr".
          { iNext. iRight. iExists r, _. iFrame. iSplitL; first (iRight; iExists m; iFrame).
            iPureIntro. right. exists (int_of_vg_sem m), c, None.
            split_and!; [apply int_of_vg_lt|done|done|done]. }
          iApply eq_value. iModIntro. iEval (rewrite (eq_ground_gnd' sg_ok)). iPureIntro.
          split; first done. eexists _, _. split; last done. split; [apply ps_s1_lt|done].
        + iApply (eq_hl_c2_some with "Htl Htr"); [done|done|done|].
          iIntros (c oy' Hc Hoy') "Htl Htr".
          simpl. eq_pures_l. eq_pures_r. rewrite ps_s1_Z //.
          iApply eq_na_close_rule. iFrame "Hclose".
          iSplitL "Hrl Hrr Hsl Hsr Htl Htr".
          { iNext. iRight. iExists r, _. iFrame. iSplitL; first (iRight; iExists m; iFrame).
            iPureIntro. right. by exists e0, v0, oy'. }
          iApply eq_value. iModIntro. iEval (rewrite (eq_ground_gnd' sg_ok)). iPureIntro.
          split; first done. eexists _, _. split; last done. split; [apply ps_s1_lt|done].
      - by iDestruct (eq_pt_r_excl with "Hsr Htok") as %[]. }
    (* Verification. *)
    iModIntro. iApply eq_lift_arr. iIntros (kl kr) "Hk".
    iEval (rewrite (eq_ground_gnd' vk_ok)) in "Hk". iDestruct "Hk" as %[<- (h' & X' & Y' & ->)].
    eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. iModIntro. iApply eq_lift_arr. iIntros (ml mr) "Hm".
    iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(m & -> & ->).
    eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hs".
    iEval (rewrite (eq_ground_gnd' sg_ok)) in "Hs".
    iDestruct "Hs" as %[<- (s1 & s2 & [Hs1 Hs2] & ->)].
    eq_pures_l. eq_pures_r.
    eq_reshape_l (ps_verify _ _ _). eq_reshape_r (ps_verify _ _ _).
    iApply eq_ps_verify_l. iApply eq_ps_verify_r.
    destruct (ps_verify_sem h' X' Y' m s1 s2); last first.
    { eq_pures_l. eq_pures_r. iApply eq_value. iModIntro. iApply eq_bool. }
    eq_pures_l. eq_pures_r.
    eq_reshape_l (ps_vk_eq _ _). eq_reshape_r (ps_vk_eq _ _).
    iApply eq_ps_vk_eq_l. iApply eq_ps_vk_eq_r.
    destruct (decide (h' = (g ^+ a)%g ∧ X' = (g ^+ ξ)%g ∧ Y' = (g ^+ η)%g)) as [(-> & -> & ->)|Hne]; last first.
    { rewrite bool_decide_eq_false_2 //. eq_pures_l. eq_pures_r.
      iApply eq_value. iModIntro. iApply eq_bool. }
    rewrite bool_decide_eq_true_2 //. eq_pures_l. eq_pures_r.
    iApply (eq_na_open _ _ NPS); first done. iFrame "I". iIntros "[>Hinv Hclose]".
    iDestruct "Hinv" as "[(Hrl & Hrr & He & [(Hsl & Hsr & Htl & Htr)|(%m0 & %v & %Hv & Hsl & Hsr & Htl & Htr)])
      | (%r & %t & Hrl & Hrr & [(Hsl & Hsr)|(%m0 & Hsl & Hsr)] & Htl & Htr & %Ht)]".
    - (* The first forgery, with nothing signed: its second component is
         sampled now, avoiding the forgery's. *)
      eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
      eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
      eq_int_of_vg_l. eq_int_of_vg_r. eq_pures_l. eq_pures_r.
      eq_reshape_l (Case (Load (Val #tl)) _ _). eq_reshape_r (Case (Load (Val #tr)) _ _).
      iApply (eq_hl_c2_none_avoid _ _ _ s2 with "He Htl Htr"); first done.
      iIntros (c Hc Hne) "Htl Htr". simpl. eq_pures_l. eq_pures_r.
      rewrite ps_s1_Z //.
      destruct (decide (s1 = ps_s1 ξ η a (int_of_vg_sem m) c)) as [->|Hs1n];
        [rewrite bool_decide_eq_true_2 //; eq_pures_l; eq_pures_r;
         rewrite bool_decide_eq_false_2; [|intros [=]; lia]
        |rewrite bool_decide_eq_false_2; [|intros [=]; lia]].
      all: eq_pures_l; eq_pures_r; eq_store_l; eq_store_r; eq_pures_l; eq_pures_r.
      all: iApply eq_na_close_rule; iFrame "Hclose".
      all: iSplitL "Hrl Hrr Hsl Hsr Htl Htr";
        [iNext; iRight; iExists false, _; iFrame; iSplitL; [iLeft; iFrame|iPureIntro; right;
           exists (int_of_vg_sem m), c, None; split_and!; [apply int_of_vg_lt|done|done|done]]|].
      all: iApply eq_value; iModIntro; iApply eq_bool.
    - (* The first forgery, after the signature on [m0]: a message other
         than [m0], so the second component is sampled now. *)
      eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
      eq_eq_l. eq_eq_r.
      destruct (decide (m0 = m)) as [<-|Hm].
      { rewrite bool_decide_eq_true_2 //. eq_pures_l. eq_pures_r.
        iApply eq_na_close_rule. iFrame "Hclose".
        iSplitL "Hrl Hrr He Hsl Hsr Htl Htr"; first (iNext; iLeft; iFrame; iRight; iExists m0, v; by iFrame).
        iApply eq_value. iModIntro. iApply eq_bool. }
      rewrite bool_decide_eq_false_2 //. eq_pures_l. eq_pures_r.
      eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
      eq_int_of_vg_l. eq_int_of_vg_r. eq_pures_l. eq_pures_r.
      eq_reshape_l (Case (Load (Val #tl)) _ _). eq_reshape_r (Case (Load (Val #tr)) _ _).
      iApply (eq_hl_c2_some_avoid _ _ _ _ _ s2 with "He Htl Htr");
        [done|apply int_of_vg_lt|apply int_of_vg_lt| |].
      { intros Hint. apply Hm. symmetry. by apply int_of_vg_sem_inj. }
      iIntros (c y Hc Hne Hy) "Htl Htr". simpl. eq_pures_l. eq_pures_r.
      rewrite ps_s1_Z //.
      destruct (decide (s1 = ps_s1 ξ η a (int_of_vg_sem m) c)) as [->|Hs1n];
        [rewrite bool_decide_eq_true_2 //; eq_pures_l; eq_pures_r;
         rewrite bool_decide_eq_false_2; [|intros [=]; lia]
        |rewrite bool_decide_eq_false_2; [|intros [=]; lia]].
      all: eq_pures_l; eq_pures_r; eq_store_l; eq_store_r; eq_pures_l; eq_pures_r.
      all: iApply eq_na_close_rule; iFrame "Hclose".
      all: iSplitL "Hrl Hrr Hsl Hsr Htl Htr";
        [iNext; iRight; iExists false, _; iFrame; iSplitL; [iRight; iExists m0; iFrame|iPureIntro; right;
           exists (int_of_vg_sem m0), v, (Some y); split_and!; [apply int_of_vg_lt|done|by intros ? [= <-]|done]]|].
      all: iApply eq_value; iModIntro; iApply eq_bool.
    - (* Decided: the same answer. *)
      eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
      eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
      iApply eq_na_close_rule. iFrame "Hclose".
      iSplitL "Hrl Hrr Hsl Hsr Htl Htr"; first (iNext; iRight; iExists r, t; iFrame; iSplitL; [iLeft; iFrame|done]).
      iApply eq_value. iModIntro. iApply eq_bool.
    - eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
      eq_eq_l. eq_eq_r.
      destruct (decide (m0 = m)) as [<-|Hm].
      { rewrite bool_decide_eq_true_2 //. eq_pures_l. eq_pures_r.
        iApply eq_na_close_rule. iFrame "Hclose".
        iSplitL "Hrl Hrr Hsl Hsr Htl Htr"; first (iNext; iRight; iExists r, t; iFrame; iSplitL; [iRight; iExists m0; iFrame|done]).
        iApply eq_value. iModIntro. iApply eq_bool. }
      rewrite bool_decide_eq_false_2 //. eq_pures_l. eq_pures_r.
      eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
      iApply eq_na_close_rule. iFrame "Hclose".
      iSplitL "Hrl Hrr Hsl Hsr Htl Htr"; first (iNext; iRight; iExists r, t; iFrame; iSplitL; [iRight; iExists m0; iFrame|done]).
      iApply eq_value. iModIntro. iApply eq_bool.
  Qed.

End ps_hl.

Section ps_ports_eq.
  Context `{!probblazeRGS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)}.
  Context {vgg : @val_group_generator vg}.
  #[local] Notation q := (S (S n'')).
  #[local] Existing Instance PS.
  #[local] Open Scope bi_scope.

  (* The ports' state: the hidden state [Hid] of the signers, the signed
     message, and the decided forgery. *)
  Definition ports_inv (Hid : iPropD Σ) (sl sr rl rr : loc) : iPropD Σ :=
    Hid ∗ sgn_rel sl sr ∗
    ((rl ↦ₗ NONEV ∗ rr ↦ᵣ NONEV) ∨ (∃ r : bool, rl ↦ₗ SOMEV #r ∗ rr ↦ᵣ SOMEV #r)).

  (* Two signers that give the same signature, keeping [Hid]. *)
  Definition sgn_spec (Hid : iPropD Σ) (sgnl sgnr : val) : Prop :=
    ∀ E Kl Kr (m : vgG) R' R,
      ⊢ Hid -∗
        (∀ s1 s2 : nat, ⌜s1 < q⌝%nat -∗ ⌜s2 < q⌝%nat -∗ Hid -∗
           EQ fill Kl (#s1, #s2)%V ≈ fill Kr (#s1, #s2)%V @ E <|R'|> {{ R }}) -∗
        EQ fill Kl (sgnl (vgval m)) ≈ fill Kr (sgnr (vgval m)) @ E <|R'|> {{ R }}.

  (* The ports are equivalent for such signers. *)
  Lemma eq_ps_ports (b : bool) (h X Y : vgG) (sgnl sgnr : val) (Hid : iPropD Σ) θ :
    Timeless Hid → sgn_spec Hid sgnl sgnr →
    ⊢ Hid -∗ eq_rel ⊤ (PS_PORTS #b (vgval h, vgval X, vgval Y)%V sgnl (λ: "w", #false)%V)
                      (PS_PORTS #b (vgval h, vgval X, vgval Y)%V sgnr (λ: "w", #false)%V)
                      (eq_thy_const []) ⟪ SigPorts θ ⟫.
  Proof.
    iIntros (Htl Hspec) "Hid". rewrite /PS_PORTS /ps_ports. eq_pures_l. eq_pures_r.
    eq_alloc_l sl as "Hsl". eq_alloc_r sr as "Hsr". eq_pures_l. eq_pures_r.
    eq_alloc_l rl as "Hrl". eq_alloc_r rr as "Hrr". eq_pures_l. eq_pures_r.
    iDestruct (eq_pt_r_half with "Hsr") as "[Hsr Htok]".
    iApply (eq_na_alloc (ports_inv Hid sl sr rl rr) NPS).
    iSplitL "Hid Hsl Hsr Hrl Hrr".
    { iNext. iFrame. iSplitL "Hsl Hsr"; iLeft; iFrame. }
    iIntros "#I".
    iApply eq_value. iModIntro.
    rewrite /SigPorts. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitL "Htok".
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
      { iEval (rewrite (eq_ground_gnd' vk_ok)). iPureIntro. split; first done. by eexists _, _, _. }
      (* The signature. *)
      iApply eq_lift_arr. iIntros (ml mr) "Hm".
      iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(m & -> & ->).
      eq_pures_l. eq_pures_r.
      iApply (eq_na_open _ _ NPS); first done. iFrame "I". iIntros "[>(Hid & Hs & Hr) Hclose]".
      iDestruct "Hs" as "[(Hsl & Hsr)|(%m0 & Hsl & Hsr)]"; last first.
      { by iDestruct (eq_pt_r_excl with "Hsr Htok") as %[]. }
      iDestruct (eq_pt_r_half with "[$Hsr $Htok]") as "Hsr".
      eq_store_l. eq_store_r. eq_pures_l. eq_pures_r.
      iApply (Hspec _ [] [] m with "Hid"). iIntros (s1 s2 Hs1 Hs2) "Hid".
      iApply eq_na_close_rule. iFrame "Hclose".
      iSplitL "Hid Hsl Hsr Hr"; first (iNext; iFrame; iRight; iExists m; iFrame).
      iApply eq_value. iModIntro. iEval (rewrite (eq_ground_gnd' sg_ok)). iPureIntro.
      split; first done. by exists s1, s2. }
    (* Verification. *)
    iModIntro. iApply eq_lift_arr. iIntros (kl kr) "Hk".
    iEval (rewrite (eq_ground_gnd' vk_ok)) in "Hk". iDestruct "Hk" as %[<- (h' & X' & Y' & ->)].
    eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. iModIntro. iApply eq_lift_arr. iIntros (ml mr) "Hm".
    iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(m & -> & ->).
    eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hs".
    iEval (rewrite (eq_ground_gnd' sg_ok)) in "Hs".
    iDestruct "Hs" as %[<- (s1 & s2 & [Hs1 Hs2] & ->)].
    eq_pures_l. eq_pures_r.
    eq_reshape_l (ps_verify _ _ _). eq_reshape_r (ps_verify _ _ _).
    iApply eq_ps_verify_l. iApply eq_ps_verify_r.
    destruct (ps_verify_sem h' X' Y' m s1 s2); last first.
    { eq_pures_l. eq_pures_r. iApply eq_value. iModIntro. iApply eq_bool. }
    eq_pures_l. eq_pures_r.
    eq_reshape_l (ps_vk_eq _ _). eq_reshape_r (ps_vk_eq _ _).
    iApply eq_ps_vk_eq_l. iApply eq_ps_vk_eq_r.
    destruct (decide (h' = h ∧ X' = X ∧ Y' = Y)) as [(-> & -> & ->)|Hne]; last first.
    { rewrite bool_decide_eq_false_2 //. eq_pures_l. eq_pures_r.
      iApply eq_value. iModIntro. iApply eq_bool. }
    rewrite bool_decide_eq_true_2 //. eq_pures_l. eq_pures_r.
    iApply (eq_na_open _ _ NPS); first done. iFrame "I". iIntros "[>(Hid & Hs & Hr) Hclose]".
    iDestruct "Hs" as "[(Hsl & Hsr)|(%m0 & Hsl & Hsr)]".
    - eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
      iAssert (sgn_rel sl sr) with "[Hsl Hsr]" as "Hs"; first (iLeft; iFrame).
      iDestruct "Hr" as "[(Hrl & Hrr)|(%r & Hrl & Hrr)]".
      + eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
        eq_reshape_l (sgnl _). eq_reshape_r (sgnr _).
        iApply (Hspec with "Hid"). iIntros (r1 r2 Hr1 Hr2) "Hid". simpl. eq_pures_l. eq_pures_r.
        destruct (decide (s1 = r1)) as [<-|H1];
          [rewrite bool_decide_eq_true_2 //; eq_pures_l; eq_pures_r;
           destruct (decide (s2 = r2)) as [<-|H2];
           [rewrite bool_decide_eq_true_2 //; destruct b|rewrite bool_decide_eq_false_2; [|intros [=]; lia]]
          |rewrite bool_decide_eq_false_2; [|intros [=]; lia]].
        all: eq_pures_l; eq_pures_r; eq_store_l; eq_store_r; eq_pures_l; eq_pures_r.
        all: iApply eq_na_close_rule; iFrame "Hclose".
        all: iSplitL "Hid Hs Hrl Hrr"; [iNext; iFrame; iRight; iExists _; iFrame|].
        all: iApply eq_value; iModIntro; iApply eq_bool.
      + eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
        iApply eq_na_close_rule; iFrame "Hclose".
        iSplitL "Hid Hs Hrl Hrr"; [iNext; iFrame; iRight; iExists _; iFrame|].
        iApply eq_value; iModIntro; iApply eq_bool.
    - eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
      eq_eq_l. eq_eq_r.
      iAssert (sgn_rel sl sr) with "[Hsl Hsr]" as "Hs"; first (iRight; iExists m0; iFrame).
      destruct (decide (m0 = m)) as [<-|Hm].
      { rewrite bool_decide_eq_true_2 //. eq_pures_l. eq_pures_r.
        iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hid Hs Hr"; first (iNext; iFrame).
        iApply eq_value. iModIntro. iApply eq_bool. }
      rewrite bool_decide_eq_false_2 //. eq_pures_l. eq_pures_r.
      iDestruct "Hr" as "[(Hrl & Hrr)|(%r & Hrl & Hrr)]".
      + eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
        eq_reshape_l (sgnl _). eq_reshape_r (sgnr _).
        iApply (Hspec with "Hid"). iIntros (r1 r2 Hr1 Hr2) "Hid". simpl. eq_pures_l. eq_pures_r.
        destruct (decide (s1 = r1)) as [<-|H1];
          [rewrite bool_decide_eq_true_2 //; eq_pures_l; eq_pures_r;
           destruct (decide (s2 = r2)) as [<-|H2];
           [rewrite bool_decide_eq_true_2 //; destruct b|rewrite bool_decide_eq_false_2; [|intros [=]; lia]]
          |rewrite bool_decide_eq_false_2; [|intros [=]; lia]].
        all: eq_pures_l; eq_pures_r; eq_store_l; eq_store_r; eq_pures_l; eq_pures_r.
        all: iApply eq_na_close_rule; iFrame "Hclose".
        all: iSplitL "Hid Hs Hrl Hrr"; [iNext; iFrame; iRight; iExists _; iFrame|].
        all: iApply eq_value; iModIntro; iApply eq_bool.
      + eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
        iApply eq_na_close_rule; iFrame "Hclose".
        iSplitL "Hid Hs Hrl Hrr"; [iNext; iFrame; iRight; iExists _; iFrame|].
        iApply eq_value; iModIntro; iApply eq_bool.
  Qed.

End ps_ports_eq.

Section ps_lazy.
  Context `{!probblazeRGS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)}.
  Context {vgg : @val_group_generator vg}.
  #[local] Notation q := (S (S n'')).
  Context `{q_prime : is_true (prime.prime q)}.
  #[local] Existing Instance PS.
  #[local] Open Scope bi_scope.

  Ltac fa := rewrite ?fill_app /=.

  (* Decide an equality of two integer literals in the goal. *)
  Ltac decide_lit :=
    match goal with
    | |- context [@bool_decide (?a = ?b) _] =>
        let H := fresh "Hd" in
        destruct (decide (a = b)) as [H|H];
        [rewrite (@bool_decide_eq_true_2 _ _ H)|rewrite (@bool_decide_eq_false_2 _ _ H)]
    end.

  (* [PS_E2] against [PS_H_l]: the tape of [y2] is empty until it is read,
     at the same time as the right-hand side samples it; the states of
     [c2] are equal. *)
  Definition e2_hid (ι tl tr : loc) : iPropD Σ :=
    ι ↪ₗN (S n''; []) ∗ ∃ t : val, tl ↦ₗ t ∗ tr ↦ᵣ t ∗ ⌜st_ok t⌝.

  Lemma E2_Hl_EQ (b : bool) : ⊢ ⟪ Mod NoAdv SigPorts ⟫ (PS_E2 b) (PS_H_l b).
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /PS_E2 /PS_H_l /ps_sgn_c /sample. eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (a Ha). eq_pures_l. eq_pures_r.
    eq_exp_l. eq_exp_r. eq_pures_l. eq_pures_r.
    eq_alloctape_l ι as "Hι". iEval (rewrite Nat2Z.id) in "Hι". eq_pures_l.
    eq_couple_rand_rand. iIntros (ξ Hξ). eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (η Hη). eq_pures_l. eq_pures_r.
    eq_exp_l. eq_exp_r. eq_exp_l. eq_exp_r. eq_pures_l. eq_pures_r.
    eq_alloc_l tl as "Htl". eq_alloc_r tr as "Htr". eq_pures_l. eq_pures_r.
    iAssert (e2_hid ι tl tr) with "[Hι Htl Htr]" as "Hid".
    { iFrame. iPureIntro. by left. }
    iApply (eq_ps_ports b _ _ _ _ _ (e2_hid ι tl tr) θ with "Hid").
    intros E Kl Kr m R' R. iIntros "[Hι (%t & Htl & Htr & %Ht)] H".
    eq_pures_l. eq_pures_r. eq_int_of_vg_l. eq_int_of_vg_r. fa. eq_pures_l. eq_pures_r.
    have He : (int_of_vg_sem m < q)%nat by apply int_of_vg_lt.
    destruct Ht as [->|(e0 & v & oy & He0 & Hv & Hoy & ->)].
    - eq_load_l. eq_load_r. fa. eq_pures_l. eq_pures_r.
      eq_couple_rand_rand. iIntros (c Hc). fa. eq_pures_l. eq_pures_r.
      eq_store_l. eq_store_r. fa. eq_pures_l. eq_pures_r.
      rewrite ps_s1_Z //.
      iApply ("H" with "[%] [%] [-]"); [apply ps_s1_lt|lia|].
      iFrame. iPureIntro. right. exists (int_of_vg_sem m), c, None. split_and!; [done|lia|done|done].
    - rewrite /st_val. eq_load_l. eq_load_r. fa. eq_pures_l. eq_pures_r.
      destruct (decide (int_of_vg_sem m = e0)) as [<-|Hne].
      { rewrite bool_decide_eq_true_2 //. eq_pures_l. eq_pures_r. rewrite ps_s1_Z //.
        iApply ("H" with "[%] [%] [-]"); [apply ps_s1_lt|lia|].
        iFrame. iPureIntro. right. by exists (int_of_vg_sem m), v, oy. }
      rewrite bool_decide_eq_false_2; last (intros [=]; lia). eq_pures_l. eq_pures_r.
      destruct oy as [y|]; simpl.
      + eq_pures_l. eq_pures_r. rewrite c2_sem_Z; last lia. rewrite ps_s1_Z //.
        iApply ("H" with "[%] [%] [-]"); [apply ps_s1_lt|apply c2_sem_lt|].
        iFrame. iPureIntro. right. by exists e0, v, (Some y).
      + eq_pures_l. eq_pures_r.
        eq_focus_r (rand #_)%E.
        iApply (eq_couple_tape_rand _ _ _ ι); [apply semantics.fill_not_val; done|].
        iFrame "Hι". iIntros (y Hy) "Hι". simpl.
        eq_rand_l as "_". fa. eq_pures_l. eq_pures_r.
        eq_store_l. eq_store_r. fa. eq_pures_l. eq_pures_r.
        rewrite c2_sem_Z; last lia. rewrite ps_s1_Z //.
        iApply ("H" with "[%] [%] [-]"); [apply ps_s1_lt|apply c2_sem_lt|].
        iFrame. iPureIntro. right. exists e0, v, (Some y). split_and!; [done|done| |done].
        intros ? [= <-]. lia.
  Qed.

  (* [PS_E1] against [PS_E2]: before the first signature, the tapes of
     [x2] and [y2] on the left and of [y2] on the right are empty; then
     [y2] is on the right-hand tape until the right-hand side reads it, and
     the right-hand state holds [c = x2 + e0 y2] for the first exponent. *)
  Definition e1_hid (ιx ιy hl ιr tr : loc) : iPropD Σ :=
    (hl ↦ₗ NONEV ∗ ιx ↪ₗN (S n''; []) ∗ ιy ↪ₗN (S n''; []) ∗ tr ↦ᵣ NONEV ∗ ιr ↪ᵣN (S n''; []))
    ∨ (∃ x2 y2 e0 : nat, ⌜x2 < q ∧ y2 < q ∧ e0 < q⌝%nat ∗ hl ↦ₗ SOMEV (#x2, #y2) ∗
         ((tr ↦ᵣ st_val e0 ((x2 + e0 * y2) `mod` q) None ∗ ιr ↪ᵣN (S n''; [y2])) ∨
          (tr ↦ᵣ st_val e0 ((x2 + e0 * y2) `mod` q) (Some y2) ∗ ιr ↪ᵣN (S n''; [])))).

  Lemma E1_E2_EQ (b : bool) : ⊢ ⟪ Mod NoAdv SigPorts ⟫ (PS_E1 b) (PS_E2 b).
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /PS_E1 /PS_E2 /ps_sgn_c /sample. eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (a Ha). eq_pures_l. eq_pures_r.
    eq_exp_l. eq_exp_r. eq_pures_l. eq_pures_r.
    eq_alloctape_l ιx as "Hιx". iEval (rewrite Nat2Z.id) in "Hιx". eq_pures_l.
    eq_alloctape_l ιy as "Hιy". iEval (rewrite Nat2Z.id) in "Hιy". eq_pures_l.
    eq_alloctape_r ιr as "Hιr". iEval (rewrite Nat2Z.id) in "Hιr". eq_pures_r.
    eq_couple_rand_rand. iIntros (ξ Hξ). eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (η Hη). eq_pures_l. eq_pures_r.
    eq_exp_l. eq_exp_r. eq_exp_l. eq_exp_r. eq_pures_l. eq_pures_r.
    eq_alloc_l hl as "Hhl". eq_alloc_r tr as "Htr". eq_pures_l. eq_pures_r.
    iAssert (e1_hid ιx ιy hl ιr tr) with "[Hιx Hιy Hιr Hhl Htr]" as "Hid".
    { iLeft. iFrame. }
    iApply (eq_ps_ports b _ _ _ _ _ (e1_hid ιx ιy hl ιr tr) θ with "Hid").
    intros E Kl Kr m R' R. iIntros "Hid H".
    have He : (int_of_vg_sem m < q)%nat by apply int_of_vg_lt.
    iDestruct "Hid" as "[(Hhl & Hιx & Hιy & Htr & Hιr)|(%x2 & %y2 & %e0 & %Hb & Hhl & Hr)]".
    - (* The first signature: [y2] on both tapes, [x2] from [c]. *)
      eq_pures_l. eq_load_l. fa. eq_pures_l.
      iApply eq_couple_tapes. iFrame "Hιy Hιr". iIntros (y2) "[Hιy Hιr]". simpl.
      eq_rand_l as "%Hy2". fa. eq_pures_l.
      eq_pures_r. eq_int_of_vg_r. fa. eq_pures_r. eq_load_r. fa. eq_pures_r.
      have Hbij := shift_bij (vg := vg) (vgg := vgg) q_prime (neg (int_of_vg_sem m * y2)).
      eq_focus_r (rand #_)%E.
      iApply (eq_couple_tape_rand_bij _ _ (shift (neg (int_of_vg_sem m * y2))) _ ιx);
        [intros; apply (shift_lt (vg := vg) (vgg := vgg) q_prime); lia
        |apply semantics.fill_not_val; done|].
      iFrame "Hιx". iIntros (c Hc) "Hιx". simpl.
      eq_rand_l as "%Hx2". fa. eq_pures_l. eq_store_l. fa. eq_pures_l.
      rewrite !lin_Z; [|lia|lia].
      iApply eq_ps_sign_l. rewrite /ps_sign_sem.
      fa. eq_pures_r. eq_store_r. fa. eq_pures_r. rewrite ps_s1_Z //.
      set (x2 := shift (neg (int_of_vg_sem m * y2)) c).
      have Hc' : ((x2 + int_of_vg_sem m * y2) `mod` q = c)%nat by apply (shift_neg (vg := vg) (vgg := vgg) q_prime); lia.
      rewrite (s1_reparam q_prime) //; last lia. rewrite Hc' /ps_s1.
      iApply ("H" with "[%] [%] [-]"); [apply Nat.mod_upper_bound; lia|lia|].
      iRight. iExists x2, y2, (int_of_vg_sem m). iFrame. iSplit; first (iPureIntro; split_and!; lia).
      iLeft. rewrite Hc'. iFrame.
    - (* Later: [x2] and [y2] known on the left; [c] from the first and [y2]
         on the right. *)
      destruct Hb as (Hx2 & Hy2 & He0).
      eq_pures_l. eq_load_l. fa. eq_pures_l. rewrite !lin_Z; [|lia|lia].
      iApply eq_ps_sign_l. rewrite /ps_sign_sem.
      eq_pures_r. eq_int_of_vg_r. fa. eq_pures_r.
      iDestruct "Hr" as "[(Htr & Hιr)|(Htr & Hιr)]"; rewrite /st_val; eq_load_r; fa; eq_pures_r.
      + destruct (decide (int_of_vg_sem m = e0)) as [<-|Hne].
        { rewrite bool_decide_eq_true_2 //. eq_pures_r. rewrite ps_s1_Z //.
          rewrite (s1_reparam q_prime) //; last lia. rewrite /ps_s1.
          iApply ("H" with "[%] [%] [-]"); [apply Nat.mod_upper_bound; lia|apply Nat.mod_upper_bound; lia|].
          iRight. iExists x2, y2, (int_of_vg_sem m). iFrame. iSplit; first (iPureIntro; split_and!; lia). iLeft. iFrame. }
        rewrite bool_decide_eq_false_2; last (intros [=]; lia). eq_pures_r.
        eq_rand_r as "_". fa. eq_pures_r. eq_store_r. fa. eq_pures_r.
        rewrite c2_sem_Z; last lia. rewrite ps_s1_Z // /c2_sem (shift_c q_prime) //; last lia.
        rewrite (s1_reparam q_prime) //; last lia. rewrite /ps_s1.
        iApply ("H" with "[%] [%] [-]"); [apply Nat.mod_upper_bound; lia|apply Nat.mod_upper_bound; lia|].
        iRight. iExists x2, y2, e0. iFrame. iSplit; first (iPureIntro; split_and!; lia). iRight. iFrame.
      + destruct (decide (int_of_vg_sem m = e0)) as [<-|Hne].
        { rewrite bool_decide_eq_true_2 //. eq_pures_r. rewrite ps_s1_Z //.
          rewrite (s1_reparam q_prime) //; last lia. rewrite /ps_s1.
          iApply ("H" with "[%] [%] [-]"); [apply Nat.mod_upper_bound; lia|apply Nat.mod_upper_bound; lia|].
          iRight. iExists x2, y2, (int_of_vg_sem m). iFrame. iSplit; first (iPureIntro; split_and!; lia). iRight. iFrame. }
        rewrite bool_decide_eq_false_2; last (intros [=]; lia). eq_pures_r.
        rewrite c2_sem_Z; last lia. rewrite ps_s1_Z // /c2_sem (shift_c q_prime) //; last lia.
        rewrite (s1_reparam q_prime) //; last lia. rewrite /ps_s1.
        iApply ("H" with "[%] [%] [-]"); [apply Nat.mod_upper_bound; lia|apply Nat.mod_upper_bound; lia|].
        iRight. iExists x2, y2, e0. iFrame. iSplit; first (iPureIntro; split_and!; lia). iRight. iFrame.
  Qed.

  (* [PS_H_e] against [PS_E1]: [x2] and [y2] on the right-hand tapes until
     the right-hand side reads them. *)
  Definition he_hid (ιx ιy hr : loc) (x2 y2 : nat) : iPropD Σ :=
    (hr ↦ᵣ NONEV ∗ ιx ↪ᵣN (S n''; [x2]) ∗ ιy ↪ᵣN (S n''; [y2])) ∨ hr ↦ᵣ SOMEV (#x2, #y2).

  Lemma He_E1_EQ (b : bool) : ⊢ ⟪ Mod NoAdv SigPorts ⟫ (PS_H_e b) (PS_E1 b).
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /PS_H_e /PS_E1 /sample. eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (a Ha). eq_pures_l. eq_pures_r.
    eq_exp_l. eq_exp_r. eq_pures_l. eq_pures_r.
    eq_alloctape_r ιx as "Hιx". iEval (rewrite Nat2Z.id) in "Hιx". eq_pures_r.
    eq_alloctape_r ιy as "Hιy". iEval (rewrite Nat2Z.id) in "Hιy". eq_pures_r.
    eq_couple_rand_tape "Hιx". iIntros (x2 Hx2) "Hιx". simpl. eq_pures_l.
    eq_couple_rand_tape "Hιy". iIntros (y2 Hy2) "Hιy". simpl. eq_pures_l.
    have Hb1 := shift_bij (vg := vg) (vgg := vgg) q_prime (a * x2).
    couple_along (shift (a * x2)); first (intros; apply (shift_lt (vg := vg) (vgg := vgg) q_prime); lia).
    iIntros (x1 Hx1). eq_pures_l. eq_pures_r.
    have Hb2 := shift_bij (vg := vg) (vgg := vgg) q_prime (a * y2).
    couple_along (shift (a * y2)); first (intros; apply (shift_lt (vg := vg) (vgg := vgg) q_prime); lia).
    iIntros (y1 Hy1). eq_pures'.
    eq_alloc_r hr as "Hhr". eq_pures_r.
    rewrite !(rep_exp q_prime).
    rewrite (shift_val (vg := vg) (vgg := vgg) q_prime); last lia.
    rewrite (shift_val (vg := vg) (vgg := vgg) q_prime); last lia.
    iAssert (he_hid ιx ιy hr x2 y2) with "[Hιx Hιy Hhr]" as "Hid".
    { iLeft. iFrame. }
    iApply (eq_ps_ports b _ _ _ _ _ (he_hid ιx ιy hr x2 y2) θ with "Hid").
    intros E Kl Kr m R' R. iIntros "Hid H".
    eq_pures_l. iApply eq_ps_sign_l. rewrite /ps_sign_sem.
    eq_pures_r.
    iDestruct "Hid" as "[(Hhr & Hιx & Hιy)|Hhr]".
    - eq_load_r. fa. eq_pures_r. eq_rand_r as "_". fa. eq_pures_r. eq_rand_r as "_". fa. eq_pures_r.
      eq_store_r. fa. eq_pures_r.
      rewrite !lin_Z; [|lia|lia]. rewrite !(unmask q_prime); [|lia|lia|lia|lia].
      iApply eq_ps_sign_r. rewrite /ps_sign_sem.
      iApply ("H" with "[%] [%] [Hhr]"); [apply Nat.mod_upper_bound; lia|apply Nat.mod_upper_bound; lia|].
      by iRight.
    - eq_load_r. fa. eq_pures_r.
      rewrite !lin_Z; [|lia|lia]. rewrite !(unmask q_prime); [|lia|lia|lia|lia].
      iApply eq_ps_sign_r. rewrite /ps_sign_sem.
      iApply ("H" with "[%] [%] [Hhr]"); [apply Nat.mod_upper_bound; lia|apply Nat.mod_upper_bound; lia|].
      by iRight.
  Qed.

  (* The reduction on the ideal challenger is [PS_H_e true]: the same key,
     and a check that always says no. *)
  Lemma W_ideal_He_EQ : ⊢ ⟪ Mod NoAdv SigPorts ⟫ (PS_W DLR_ideal) (PS_H_e true).
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /PS_W /PS_W_body /DLR_ideal /PS_H_e /sample. eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (a Ha). eq_pures'.
    eq_couple_rand_rand. iIntros (x2 Hx2). eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (y2 Hy2). eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (x1 Hx1). eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (y1 Hy1). eq_pures'.
    iApply (eq_ps_ports true _ _ _ _ _ emp%I θ with "[//]").
    intros E Kl Kr m R' R. iIntros "_ H".
    eq_pures_l. eq_pures_r. iApply eq_ps_sign_l. iApply eq_ps_sign_r. rewrite /ps_sign_sem.
    iApply ("H" with "[%] [%] [//]"); apply Nat.mod_upper_bound; lia.
  Qed.

  (* The ideal module of the scheme is [PS_H_e false]: both reject every
     forgery; the hybrid also records that it did. *)
  Definition ideal_inv (sl sr rr : loc) : iPropD Σ :=
    (∃ ov : val, sl ↦ₗ ov ∗ sr ↦ᵣ ov ∗ ⌜ov = NONEV ∨ ∃ m0 : vgG, ov = SOMEV (vgval m0)⌝) ∗
    (rr ↦ᵣ NONEV ∨ rr ↦ᵣ SOMEV #false).

  Lemma ideal_He_EQ : ⊢ ⟪ Mod NoAdv SigPorts ⟫ SIG_ideal (PS_H_e false).
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /SIG_ideal /PS_H_e /PS_PORTS /ps_ports. cbn [sig_keygen sig_sign sig_verify sig_vk_eq PS].
    rewrite /ps_keygen /sample. eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (a Ha). eq_pures'.
    eq_couple_rand_rand. iIntros (x2 Hx2). eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (y2 Hy2). eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (x1 Hx1). eq_pures_l. eq_pures_r.
    eq_couple_rand_rand. iIntros (y1 Hy1). eq_pures'.
    eq_alloc_l sl as "Hsl". eq_pures_l.
    eq_alloc_r sr as "Hsr". eq_pures_r. eq_alloc_r rr as "Hrr". eq_pures_r.
    iApply (eq_na_alloc (ideal_inv sl sr rr) NPS).
    iSplitL "Hsl Hsr Hrr"; first (iNext; iSplitL "Hsl Hsr"; [iExists _; iFrame; by iLeft|by iLeft]).
    iIntros "#I". iApply eq_value. iModIntro.
    rewrite /SigPorts. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplitR.
      { iEval (rewrite (eq_ground_gnd' vk_ok)). iPureIntro. split; first done. by eexists _, _, _. }
      (* The signature. *)
      iApply eq_lift_arr. iIntros (ml mr) "Hm".
      iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(m & -> & ->).
      eq_pures_l. eq_pures_r.
      iApply (eq_na_open _ _ NPS); first done. iFrame "I".
      iIntros "[>((%ov & Hsl & Hsr & _) & Hr) Hclose]".
      eq_store_l. eq_store_r. eq_pures_l. eq_pures_r.
      iApply (eq_ps_sign_l _ _ _ _ _ _ []). iApply (eq_ps_sign_r _ _ _ _ _ _ []). rewrite /ps_sign_sem.
      iApply eq_na_close_rule. iFrame "Hclose".
      iSplitL "Hsl Hsr Hr"; first (iNext; iFrame; iPureIntro; right; by exists m).
      iApply eq_value. iModIntro. iEval (rewrite (eq_ground_gnd' sg_ok)). iPureIntro.
      split; first done. eexists _, _. split; last done. split; apply Nat.mod_upper_bound; lia. }
    (* Verification. *)
    iModIntro. iApply eq_lift_arr. iIntros (kl kr) "Hk".
    iEval (rewrite (eq_ground_gnd' vk_ok)) in "Hk". iDestruct "Hk" as %[<- (h' & X' & Y' & ->)].
    eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. iModIntro. iApply eq_lift_arr. iIntros (ml mr) "Hm".
    iEval (rewrite eq_lift_group) in "Hm". iDestruct "Hm" as %(m & -> & ->).
    eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hs".
    iEval (rewrite (eq_ground_gnd' sg_ok)) in "Hs".
    iDestruct "Hs" as %[<- (s1 & s2 & [Hs1 Hs2] & ->)].
    eq_pures_l. eq_pures_r.
    eq_reshape_l (ps_verify _ _ _). eq_reshape_r (ps_verify _ _ _).
    iApply eq_ps_verify_l. iApply eq_ps_verify_r.
    destruct (ps_verify_sem h' X' Y' m s1 s2); last first.
    { eq_pures_l. eq_pures_r. iApply eq_value. iModIntro. iApply eq_bool. }
    eq_pures_l. eq_pures_r.
    eq_reshape_l (ps_vk_eq _ _). eq_reshape_r (ps_vk_eq _ _).
    iApply eq_ps_vk_eq_l. iApply eq_ps_vk_eq_r.
    destruct (decide (h' = (g ^+ a)%g ∧ X' = (g ^+ x1 * g ^+ a ^+ x2)%g ∧ Y' = (g ^+ y1 * g ^+ a ^+ y2)%g))
      as [(-> & -> & ->)|Hne]; last first.
    { rewrite bool_decide_eq_false_2 //. eq_pures_l. eq_pures_r. iApply eq_value. iModIntro. iApply eq_bool. }
    rewrite bool_decide_eq_true_2 //. eq_pures_l. eq_pures_r.
    iApply (eq_na_open _ _ NPS); first done. iFrame "I".
    iIntros "[>((%ov & Hsl & Hsr & %Hov) & Hr) Hclose]".
    destruct Hov as [->|(m0 & ->)].
    - eq_load_l. eq_load_r. eq_pures_l. eq_pures_r.
      iDestruct "Hr" as "[Hrr|Hrr]"; eq_load_r; eq_pures_r.
      + eq_reshape_r (ps_sign _ _). iApply eq_ps_sign_r. rewrite /ps_sign_sem.
        eq_pures_r. decide_lit; eq_pures_r; try (decide_lit; eq_pures_r); eq_store_r; eq_pures_r.
        all: iApply eq_na_close_rule; iFrame "Hclose".
        all: iSplitL "Hsl Hsr Hrr"; [iNext; iSplitL "Hsl Hsr"; [iExists _; iFrame; by iLeft|by iRight]|].
        all: iApply eq_value; iModIntro; iApply eq_bool.
      + iApply eq_na_close_rule; iFrame "Hclose".
        iSplitL "Hsl Hsr Hrr"; [iNext; iSplitL "Hsl Hsr"; [iExists _; iFrame; by iLeft|by iRight]|].
        iApply eq_value; iModIntro; iApply eq_bool.
    - eq_load_l. eq_load_r. eq_pures_l. eq_pures_r. eq_eq_l. eq_eq_r.
      destruct (decide (m0 = m)) as [<-|Hm].
      { rewrite bool_decide_eq_true_2 //. eq_pures_r.
        iApply eq_na_close_rule; iFrame "Hclose".
        iSplitL "Hsl Hsr Hr"; [iNext; iFrame; iPureIntro; right; by exists m0|].
        iApply eq_value; iModIntro; iApply eq_bool. }
      rewrite bool_decide_eq_false_2 //. eq_pures_r.
      iDestruct "Hr" as "[Hrr|Hrr]"; eq_load_r; eq_pures_r.
      + eq_reshape_r (ps_sign _ _). iApply eq_ps_sign_r. rewrite /ps_sign_sem.
        eq_pures_r. decide_lit; eq_pures_r; try (decide_lit; eq_pures_r); eq_store_r; eq_pures_r.
        all: iApply eq_na_close_rule; iFrame "Hclose".
        all: iSplitL "Hsl Hsr Hrr"; [iNext; iSplitL "Hsl Hsr"; [iExists _; iFrame; iPureIntro; right; by exists m0|by iRight]|].
        all: iApply eq_value; iModIntro; iApply eq_bool.
      + iApply eq_na_close_rule; iFrame "Hclose".
        iSplitL "Hsl Hsr Hrr"; [iNext; iSplitL "Hsl Hsr"; [iExists _; iFrame; iPureIntro; right; by exists m0|by iRight]|].
        iApply eq_value; iModIntro; iApply eq_bool.
  Qed.

End ps_lazy.
