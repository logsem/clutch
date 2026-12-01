(* Arithmetic for the Pedersen-style signature (pedersen.v): exponents
   modulo the prime group order [q], computed by the programs as natural
   numbers reduced with [mod], and reasoned about in the field ['F_q]. *)

From Stdlib Require Import Lia ZArith.
From stdpp Require Import base decidable.
From clutch.prelude Require Import stdpp_ext mc_stdlib.
From clutch.prob_eff_lang.probblaze Require Import valgroup.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import ot_arith.
From mathcomp Require Import ssreflect ssrbool eqtype choice fintype.
From mathcomp Require ssrnat div prime zmodp ssralg.
Import fingroup.
Import fingroup.fingroup.
Import zmodp.
Import ssralg.
Import GRing.Theory.

#[local] Set Default Proof Using "All".

Section pedersen_arith.
  Context {vg : val_group} {vgg : @val_group_generator vg}.
  #[local] Notation q := (S (S n'')).
  Context (q_prime : is_true (prime.prime q)).
  #[local] Open Scope group_scope.

  (* Reduction modulo [q], as a value of the field. *)
  Lemma mod_modn (a : nat) : Nat.modulo a q = div.modn a q.
  Proof.
    apply Nat2Z.inj. rewrite -(rem_modn a q) //.
    rewrite Z.rem_mod_nonneg; [|lia|lia]. by rewrite Nat2Z.inj_mod.
  Qed.

  Lemma modq_F (a : nat) : Nat.modulo a q = nat_of_ord (expF a).
  Proof. by rewrite mod_modn (val_expF q_prime). Qed.

  Lemma expF_modq (a : nat) : expF (Nat.modulo a q) = expF a.
  Proof. by rewrite modq_F (expF_val q_prime). Qed.

  Lemma expF_q : expF q = 0%R.
  Proof.
    apply: val_inj. change (nat_of_ord (expF q) = nat_of_ord (0%R : 'F_q)).
    by rewrite (val_expF q_prime) div.modnn.
  Qed.

  Lemma expF_sub (a : nat) : (a ≤ q)%nat → expF (q - a) = (- expF a)%R.
  Proof.
    move=> Ha. apply: (addIr (expF a)). rewrite addNr -(expF_add q_prime).
    replace (q - a + a)%nat with q by lia. apply expF_q.
  Qed.

  (* Two reductions are equal when the field says so. *)
  Lemma modq_eq (a b : nat) : expF a = expF b → Nat.modulo a q = Nat.modulo b q.
  Proof. move=> H. by rewrite !modq_F H. Qed.

  Lemma modq_small (a : nat) : (a < q)%nat → Nat.modulo a q = a.
  Proof. move=> Ha. by apply Nat.mod_small. Qed.

  Lemma modq_lt (a : nat) : (Nat.modulo a q < q)%nat.
  Proof. apply Nat.mod_upper_bound. lia. Qed.

  (* The ring rewriting of expressions built from [+], [*], [q - _] and
     [mod q]. *)
  Ltac expF_simpl :=
    repeat first [ rewrite expF_modq | rewrite (expF_add q_prime) | rewrite (expF_mul q_prime)
                 | rewrite expF_sub; [|lia] ].

  (* [ξ = x1 + a x2] gives back [x1 = ξ - a x2]. *)
  Lemma unmask (x1 a x2 : nat) :
    (x1 < q)%nat → (a ≤ q)%nat →
    Nat.modulo (Nat.modulo (x1 + a * x2) q + (q - a) * x2) q = x1.
  Proof.
    move=> Hx1 Ha. rewrite -{2}(modq_small x1) //. apply modq_eq. expF_simpl. by rewrite mulNr addrK.
  Qed.

  (* The second component on another exponent, from the first and [y2]. *)
  Lemma shift_c (x2 y2 e0 e : nat) :
    (e0 ≤ q)%nat →
    Nat.modulo (Nat.modulo (x2 + e0 * y2) q + (e + q - e0) * y2) q = Nat.modulo (x2 + e * y2) q.
  Proof.
    move=> He0. apply modq_eq. expF_simpl.
    replace (e + q - e0)%nat with (e + (q - e0))%nat by lia. expF_simpl.
    by rewrite mulrDl mulNr (addrC (expF e * expF y2)%R) addrA addrK.
  Qed.

  (* The first component of the signature, from the reparametrised key. *)
  Lemma s1_reparam (ξ η a x2 y2 e : nat) :
    (a ≤ q)%nat →
    Nat.modulo (Nat.modulo (ξ + (q - a) * x2) q + e * Nat.modulo (η + (q - a) * y2) q) q
    = Nat.modulo (ξ + e * η + (q - a) * Nat.modulo (x2 + e * y2) q) q.
  Proof.
    move=> Ha. apply modq_eq. expF_simpl.
    rewrite !mulrDr (mulrCA (expF e)) !addrA. f_equal. by rewrite addrAC.
  Qed.

  (* The affine maps the proofs couple along. *)
  Definition shift (b : nat) : nat → nat := aff 1%R (expF b).

  Lemma shift_bij (b : nat) : Bij (shift b).
  Proof. apply (aff_bij q_prime). apply oner_neq0. Qed.

  Lemma shift_lt (b r : nat) : (r < q)%nat → (shift b r < q)%nat.
  Proof. apply (aff_lt q_prime). Qed.

  Lemma shift_val (b r : nat) : (r < q)%nat → shift b r = ((Nat.modulo (r + b) q))%nat.
  Proof.
    move=> Hr. rewrite /shift /aff bool_decide_eq_true_2 // modq_F. f_equal.
    by rewrite (expF_add q_prime) mul1r.
  Qed.

  (* The value [-b], for shifting back. *)
  Definition neg (b : nat) : nat := ((Nat.modulo (q - Nat.modulo b q) q))%nat.

  Lemma shift_neg (b r : nat) : (r < q)%nat → (Nat.modulo (shift (neg b) r + b) q) = r.
  Proof.
    move=> Hr. rewrite shift_val // /neg -{2}(modq_small r) //. apply modq_eq. expF_simpl.
    have := modq_lt b. move=> Hb. expF_simpl. by rewrite subrK.
  Qed.

  (* An affine map of nonzero slope hits a value once. *)
  Lemma affine_avoid (v k s : nat) :
    (0 < Nat.modulo k q)%nat →
    ∃ y0 : nat, ∀ y : nat, (y < q)%nat → y ≠ y0 → ((Nat.modulo (v + k * y) q))%nat ≠ s.
  Proof.
    move=> Hk. have Hnz : is_true (expF k != 0%R).
    { apply/eqP => H. have Hk0 : nat_of_ord (expF k) = 0%nat by rewrite H. rewrite -modq_F in Hk0. lia. }
    have [Hinj Hsurj] := aff_bij q_prime (expF v) Hnz.
    destruct (Hsurj s) as [y0 Hy0]. exists y0. move=> y Hy Hne Heq. apply: Hne.
    apply: Hinj. rewrite Hy0 -Heq /aff bool_decide_eq_true_2 // modq_F. f_equal.
    by rewrite (expF_add q_prime) (expF_mul q_prime) addrC.
  Qed.

  (* The group side: [g^x1 h^x2] for [h = g^a] is [g^(x1 + a x2)]. *)
  Lemma rep_exp (a x1 x2 : nat) :
    g ^+ x1 * (g ^+ a) ^+ x2 = g ^+ ((Nat.modulo (x1 + a * x2) q))%nat.
  Proof.
    rewrite -expgM -expgD. apply (expg_eq_mod q_prime).
    by rewrite mod_modn div.modn_mod ssrnat.plusE ssrnat.multE.
  Qed.

  (* Signing is correct: [g^s1 h^s2 = X Y^e] for the signature [(s1, s2)]
     on exponent [e], for [h = g^a]. *)
  Lemma sign_correct (a x1 x2 y1 y2 e : nat) :
    g ^+ Nat.modulo (x1 + e * y1) q * (g ^+ a) ^+ Nat.modulo (x2 + e * y2) q
    = (g ^+ x1 * (g ^+ a) ^+ x2) * (g ^+ y1 * (g ^+ a) ^+ y2) ^+ e.
  Proof.
    rewrite !rep_exp. f_equal. apply modq_eq. expF_simpl.
    rewrite mulrDr mulrDl (mulrC (expF y1)) -(mulrA (expF a)) (mulrC (expF y2)).
    rewrite !addrA. f_equal. by rewrite addrAC.
  Qed.

End pedersen_arith.
