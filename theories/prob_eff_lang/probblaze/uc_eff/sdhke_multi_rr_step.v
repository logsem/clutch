(* The whole-world step of [sdh_multi_secure] from the real DH library to
   the library on one real DDH triple (sdhke_multi.v, the plan in its
   header), under the ideal signatures and the bound [QB q]:

     QB q ⊳ WORLD_M DH_LIB_real (SIG_LIB SIGM_ideal SIGM_ideal)
     ≈ QB q ⊳ WORLD_M (DH_LIB_rr DH_real) (SIG_LIB SIGM_ideal SIGM_ideal)

   up to [q * q / N] for a group of order [N].

   Each session's exponent is coupled with its rerandomisation: an
   initiator's [x] with [s] such that [g^x = A^r g^s], a responder's [y]
   with [u] such that [g^y = B^t g^u] ([add_coupling_nat]).  Then the
   half keys are equal, and so is every shared secret of two registered
   half keys: [DH_LIB_rr] computes [g^((ar+s)(bt+u))] from the triple.

   An initiator computes its secret only on a half key that the ideal
   signatures show to be a responder's, so registered.  A responder
   computes its secret on the half key it receives, before it knows
   whose it is: on a half key no initiator has made, [DH_LIB_rr] gives
   the half key itself.  The responder outputs it only if an initiator
   signed that half key in msg3, so made it: the half key is put in a
   set [Gs] of such "blind" half keys, and every later initiator's half
   key is sampled to avoid [Gs], for [|Gs| / N] error credits.  A
   responder session adds at most one half key to [Gs], and at most [q]
   sessions run, so the credits add up to at most [q * q / N]. *)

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
  sdhke_lib_steps sdhke_world_steps sdhke_multi sdhke_multi_typing sdhke_multi_proof.
From Stdlib Require Import Reals Lra.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".

(* ------------------------------------------------------------------ *)
(* Coupling two samples along a bijection, avoiding a list of values.  *)
(* ------------------------------------------------------------------ *)

Section avoid.
  Context `{!probblazeRGS Σ}.

  Lemma fin_list_of (N : nat) (l : list nat) :
    Forall (λ a, a < S N)%nat l → ∃ l' : list (fin (S N)), fin_to_nat <$> l' = l.
  Proof.
    induction 1 as [|a l Ha _ [l' Hl']]; first by exists [].
    exists (nat_to_fin Ha :: l'). by rewrite fmap_cons fin_to_nat_to_fin Hl'.
  Qed.

  Lemma fin_not_in (N : nat) (l' : list (fin (S N))) (n : fin (S N)) :
    n ∉ l' → fin_to_nat n ∉ (fin_to_nat <$> l').
  Proof.
    intros Hn Hin. apply list_elem_of_fmap in Hin as (m & Heq & Hm).
    apply fin_to_nat_inj in Heq. subst. done.
  Qed.

  Lemma eq_couple_rand_rand_avoid_list E N (l : list nat) f `{!Bij f} Kl Kr X R z :
    TCEq N (Z.to_nat z) → (∀ n, n < S N → f n < S N)%nat%type →
    NoDup l → Forall (λ a, a < S N)%nat l →
    ⎡↯ (length l / S N)⎤ ∗
    (∀ n, ⌜n ≤ N⌝ -∗ ⌜n ∉ l⌝ -∗ EQ fill Kl #n ≈ fill Kr #(f n) @ E <|X|> {{ R }})
    ⊢ EQ fill Kl (rand #z) ≈ fill Kr (rand #z) @ E <|X|> {{ R }}.
  Proof.
    intros HN Hdom Hnd Hl. split=> d.
    rewrite monPred_at_sep monPred_at_embed monPred_at_forall eq_rel_at. iIntros "[Herr H]".
    destruct d; rewrite /pick /=.
    - destruct (fin_list_of N l Hl) as [l' Hl']. subst l.
      iApply (brel_couple_couple_avoid _ _ l' f).
      { by eapply NoDup_fmap_1. }
      { done. }
      rewrite length_fmap. iFrame "Herr". iIntros "!>" (n Hn). iSpecialize ("H" $! (fin_to_nat n)).
      iApply (eq_rel_at_elim Fwd). iApply "H"; iPureIntro.
      + pose proof (fin_to_nat_lt n). lia.
      + by apply fin_not_in.
    - pose proof (f_inv_bij f).
      assert (Forall (λ a, a < S N)%nat (f <$> l)) as Hfl.
      { apply Forall_fmap. eapply Forall_impl; first done. intros a Ha. by apply Hdom. }
      destruct (fin_list_of N _ Hfl) as [l' Hl'].
      iApply (brel_couple_couple_avoid _ _ l' (f_inv f)).
      { apply (NoDup_fmap_1 fin_to_nat). rewrite Hl'. apply NoDup_fmap; [apply _|done]. }
      { intros n Hn. apply (f_inv_restr (S N) f Hdom n Hn). }
      assert (length l' = length l) as ->.
      { by rewrite -(length_fmap fin_to_nat l') Hl' length_fmap. }
      iFrame "Herr". iIntros "!>" (m Hm). iSpecialize ("H" $! (f_inv f (fin_to_nat m))).
      rewrite f_inv_cancel_r.
      iApply (eq_rel_at_elim Bwd). iApply "H"; iPureIntro.
      + pose proof (f_inv_restr (S N) f Hdom m (fin_to_nat_lt m)). lia.
      + intros Hin. apply (fin_not_in _ _ _ Hm). rewrite Hl'.
        apply list_elem_of_fmap. exists (f_inv f (fin_to_nat m)). by rewrite f_inv_cancel_r.
  Qed.
End avoid.

(* ------------------------------------------------------------------ *)
(* The tables of [DH_LIB_rr], on the right.                            *)
(* ------------------------------------------------------------------ *)

Section tables.
  Context `{!probblazeRGS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.

  (* A session index's exponents; the newest entry first. *)
  Fixpoint ntbl (l : list (nat * (nat * nat))) : val :=
    match l with
    | [] => (λ: <>, NONE)%V
    | (k, (a, b)) :: l' => (λ: "i'", if: "i'" = #k then SOME (#a, #b) else (ntbl l') "i'")%V
    end.
  Fixpoint ntbl_lookup (l : list (nat * (nat * nat))) (i : nat) : option (nat * nat) :=
    match l with
    | [] => None
    | (k, ab) :: l' => match decide (i = k) with left _ => Some ab | right _ => ntbl_lookup l' i end
    end.

  (* A half key's exponents; the newest entry first. *)
  Fixpoint htbl (l : list (vgG * (nat * nat))) : val :=
    match l with
    | [] => (λ: <>, NONE)%V
    | (x, (a, b)) :: l' =>
        (λ: "x'", if: veq "x'" (vgval x) then SOME (#a, #b)%V else (htbl l') "x'")%V
    end.
  Fixpoint htbl_lookup (l : list (vgG * (nat * nat))) (y : vgG) : option (nat * nat) :=
    match l with
    | [] => None
    | (x, ab) :: l' => match decide (y = x) with left _ => Some ab | right _ => htbl_lookup l' y end
    end.

  Definition opt_pair (o : option (nat * nat)) : val :=
    match o with None => NONEV | Some (a, b) => SOMEV (#a, #b)%V end.

  Lemma eq_ntbl_r l (i : nat) el Kr E X R :
    EQ el ≈ fill Kr (opt_pair (ntbl_lookup l i)) @ E <|X|> {{ R }} ⊢
    EQ el ≈ fill Kr (ntbl l #i) @ E <|X|> {{ R }}.
  Proof.
    induction l as [|[k [a b]] l IH]; iIntros "H"; simpl.
    - eq_pures_r. done.
    - eq_pures_r. destruct (decide (i = k)) as [->|Hik].
      + rewrite bool_decide_eq_true_2 //. eq_pures_r. done.
      + rewrite bool_decide_eq_false_2; last (intros [=]; lia). eq_pures_r. by iApply IH.
  Qed.

  Lemma fill_if K e0 e1 e2 :
    semantics.fill K (If e0 e1 e2) = semantics.fill (K ++ [IfCtx e1 e2]) e0.
  Proof. by rewrite semantics.fill_app. Qed.

  Lemma eq_htbl_r l (y : vgG) el Kr E X R :
    EQ el ≈ fill Kr (opt_pair (htbl_lookup l y)) @ E <|X|> {{ R }} ⊢
    EQ el ≈ fill Kr (htbl l (vgval y)) @ E <|X|> {{ R }}.
  Proof.
    induction l as [|[x [a b]] l IH]; iIntros "H"; simpl.
    - eq_pures_r. done.
    - eq_pures'. rewrite -fill_if.
      destruct (decide (y = x)) as [->|Hyx].
      + rewrite bool_decide_eq_true_2 //. eq_pures_r. done.
      + rewrite bool_decide_eq_false_2 //. eq_pures_r. by iApply IH.
  Qed.

  Lemma htbl_lookup_in l y ab : htbl_lookup l y = Some ab → (y, ab) ∈ l.
  Proof.
    induction l as [|[x ab'] l IH]; simpl; first done.
    case_decide; intros Hl.
    - simplify_eq. by left.
    - right. by apply IH.
  Qed.

  Lemma htbl_lookup_none l y : htbl_lookup l y = None → y ∉ l.*1.
  Proof.
    induction l as [|[x ab'] l IH]; simpl; first by intros _ ?%elem_of_nil.
    case_decide; first done. intros Hl Hin%elem_of_cons. destruct Hin; [done|by apply IH].
  Qed.

  Lemma htbl_lookup_some l y : y ∈ l.*1 → ∃ ab, htbl_lookup l y = Some ab.
  Proof.
    induction l as [|[x ab'] l IH]; simpl; first by intros ?%elem_of_nil.
    case_decide; first by eauto. intros Hin%elem_of_cons. destruct Hin; [done|by apply IH].
  Qed.
End tables.

(* ------------------------------------------------------------------ *)
(* Exponent arithmetic.                                                 *)
(* ------------------------------------------------------------------ *)

Section group.
  #[local] Open Scope group_scope.
  Context `{!probblazeRGS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.

  Lemma half_coupled (c : vgG) (x : nat) :
    (x < S (S n''))%nat → c * g ^+ (add_coupling_nat c^-1 x) = g ^+ x.
  Proof. intros Hx. apply add_coupling_nat_mult_inv. done. Qed.

  Lemma expg_g_nat (m k : nat) : (g ^+ m) ^+ k = g ^+ (m * k).
  Proof. by rewrite -expgM -ssrnat.multE. Qed.

  Lemma mul_g_nat (m k : nat) : g ^+ m * g ^+ k = g ^+ (m + k).
  Proof. by rewrite -expgD -ssrnat.plusE. Qed.

  (* The secret [DH_LIB_rr] computes from two sessions' exponents. *)
  Lemma rr_key_g (a b r s t u : nat) :
    (g ^+ (a * b)) ^+ (r * t) * ((g ^+ a) ^+ (r * u) * ((g ^+ b) ^+ (s * t) * g ^+ (s * u)))
    = g ^+ ((a * r + s) * (b * t + u)).
  Proof.
    rewrite !expg_g_nat !mul_g_nat. f_equal. lia.
  Qed.

  Lemma half_g (a r s : nat) : (g ^+ a) ^+ r * g ^+ s = g ^+ (a * r + s).
  Proof. by rewrite expg_g_nat mul_g_nat. Qed.

  (* A secret computed with one's own exponent [x], [g^x] being one's half
     key, from the other's half key with exponents [t, u]. *)
  Lemma secret_g (b t u x m : nat) :
    g ^+ x = g ^+ m → ((g ^+ b) ^+ t * g ^+ u) ^+ x = g ^+ (m * (b * t + u)).
  Proof.
    intros Hx. rewrite half_g expg_g_nat.
    rewrite Nat.mul_comm -expg_g_nat Hx expg_g_nat. done.
  Qed.
End group.

(* ------------------------------------------------------------------ *)
(* The step.                                                           *)
(* ------------------------------------------------------------------ *)

Section rr_step.
  #[local] Open Scope group_scope.
  Context `{!probblazeRGS Σ} `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.
  Context `{!WIRE_model} {WS : WIRE_spec} {SS : SIGM_spec}.
  #[local] Notation n := (S n'').
  #[local] Instance rr_ghost_mapG : ghost_mapG Σ loc val := probblazeGS_heap.

  (* The group's order. *)
  Definition Nr : R := INR (S (S n'')).

  (* Ghost keys: a session index, a half key. *)
  Definition nkey (i : nat) : loc := Loc (Z.of_nat i).
  Definition gkey (x : vgG) : loc := Loc (Z.of_nat (fin_to_nat (g_log x))).
  Definition gs_map (Gs : list vgG) : gmap loc val :=
    list_to_map ((λ x, (gkey x, LitV LitUnit)) <$> Gs).

  (* The closures of the worlds, as the world's creation makes them. *)
  Definition dh_real_v : val :=
    ((λ: <>, rand #n)%V, (λ: "x", g^"x")%V, (λ: "x" "h", "h"^"x")%V)%V.
  Definition rr_libv (ga gb gc : val) (c nn h h' : loc) (base : val) (first : bool) : val :=
    ((λ: <>, rr_fresh #c #nn)%V, (λ: "i", rr_half #nn #h base "i")%V,
     (λ: "i" "y", rr_secret ga gb gc #nn #h' #first "i" "y")%V)%V.
  Definition lib_fn (dh sig msg : val) : val :=
    (λ: "net", let, ("send", "recv") := "net" in (dh, sig, msg, "send", "recv"))%V.
  Definition roleA_port (lib : val) : val := (λ: "net", INITIATOR (lib "net") #()%V)%V.
  Definition roleB_port (lib : val) : val := (λ: "net", RESPONDER (lib "net") #()%V)%V.
  Definition port_start (u : loc) (q : nat) (p : val) : val :=
    (λ: "net", let: "u" := !#u in
       if: "u" < #(Z.of_nat q) then #u <- "u" + #1;; p "net" else NONE)%V.

  (* What holds of the state. *)
  Definition rr_facts (q a b k : nat) (msA msB : list val)
      (LA LB : list (nat * (nat * nat))) (MA MB : list (vgG * (nat * nat)))
      (Gs : list vgG) (mA : gmap loc val) : Prop :=
    ((k ≤ q)%nat ∧ (length LA ≤ k)%nat ∧
    Forall sigm_msg_ok msA ∧ Forall sigm_msg_ok msB ∧
    (∀ m, m ∈ msA → ∃ x y, m = enc_msg3 (0%Z, 1%Z, x, y) ∧ x ∈ MA.*1) ∧
    (∀ m, m ∈ msB → ∃ x y, m = enc_msg2 (0%Z, 1%Z, x, y) ∧ y ∈ MB.*1) ∧
    (∀ x r s, (x, (r, s)) ∈ MA → x = g ^+ (a * r + s)) ∧
    (∀ y t u, (y, (t, u)) ∈ MB → y = g ^+ (b * t + u)) ∧
    (∀ i v, mA !! nkey i = Some v →
       ∃ r s : nat, v = (#r, #s)%V ∧ ntbl_lookup LA i = Some (r, s) ∧ g ^+ (a * r + s) ∈ MA.*1) ∧
    (∀ l v, mA !! l = Some v → ∃ i, l = nkey i ∧ (i < length LA)%nat) ∧
    (∀ x, x ∈ Gs → x ∉ MA.*1) ∧ NoDup Gs)%type.

  Definition rr_inv (q a b : nat) (uL uR lA lA' lB lB' cA nA hA cB nB hB : loc)
      (γA γG : gname) : iPropD Σ :=
    ∃ (k : nat) (msA msB : list val) (LA LB : list (nat * (nat * nat)))
      (MA MB : list (vgG * (nat * nat))) (Gs : list vgG) (mA : gmap loc val),
      uL ↦ₗ #k ∗ uR ↦ᵣ #k ∗
      lA ↦ₗ memfn msA ∗ lA' ↦ᵣ memfn msA ∗ lB ↦ₗ memfn msB ∗ lB' ↦ᵣ memfn msB ∗
      cA ↦ᵣ #(length LA) ∗ nA ↦ᵣ ntbl LA ∗ cB ↦ᵣ #(length LB) ∗ nB ↦ᵣ ntbl LB ∗
      hA ↦ᵣ htbl MA ∗ hB ↦ᵣ htbl MB ∗
      ⎡↯ (INR ((q - k) * q) / Nr)⎤ ∗ ⎡↯ (INR (length Gs * (q - length LA)) / Nr)⎤ ∗
      ⎡ghost_map_auth γA 1 mA⎤ ∗ ⎡ghost_map_auth γG 1 (gs_map Gs)⎤ ∗
      ⎡[∗ list] x ∈ Gs, gkey x ↪[γG]□ LitV LitUnit⎤ ∗
      ⌜rr_facts q a b k msA msB LA LB MA MB Gs mA⌝.

  Definition NR : namespace := nroot .@ "sdhke_rr".

  Lemma ec_zero_D : ⊢@{iPropD Σ} |==> ⎡↯ 0⎤.
  Proof. rewrite -embed_bupd. iModIntro. iApply ec_zero. Qed.


  (* ---------------------------------------------------------------- *)
  (* Credits and ghost maps in the logic over directions.              *)
  (* ---------------------------------------------------------------- *)

  Lemma Nr_pos : (0 < Nr)%R.
  Proof. rewrite /Nr. apply lt_0_INR. lia. Qed.

  Lemma cred_nonneg (m : nat) : (0 <= INR m / Nr)%R.
  Proof. apply Rmult_le_pos; [apply pos_INR|left; apply Rinv_0_lt_compat, Nr_pos]. Qed.

  Lemma ec_split_D (x y : R) : (0 <= x)%R → (0 <= y)%R → ⎡↯ (x + y)⎤ ⊢@{iPropD Σ} ⎡↯ x⎤ ∗ ⎡↯ y⎤.
  Proof. intros. rewrite -embed_sep. apply embed_mono, ec_split; done. Qed.

  Lemma ec_weaken_D (x y : R) : (0 <= y <= x)%R → ⎡↯ x⎤ ⊢@{iPropD Σ} ⎡↯ y⎤.
  Proof. intros. apply embed_mono. iIntros "H". by iApply (ec_weaken with "H"). Qed.

  Lemma ec_combine_D (x y : R) : ⎡↯ x⎤ ∗ ⎡↯ y⎤ ⊢@{iPropD Σ} ⎡↯ (x + y)⎤.
  Proof. rewrite -embed_sep. apply embed_mono, ec_combine. Qed.

  Lemma gm_insert_D γ (m : gmap loc val) k v :
    m !! k = None →
    ⎡ghost_map_auth γ 1 m⎤ ⊢@{iPropD Σ} |==> ⎡ghost_map_auth γ 1 (<[k:=v]> m)⎤ ∗ ⎡k ↪[γ]□ v⎤.
  Proof.
    intros. rewrite -embed_sep -embed_bupd. apply embed_mono. iIntros "H".
    by iApply (ghost_map_insert_persist with "H").
  Qed.

  Lemma gm_lookup_D γ (m : gmap loc val) k v :
    ⎡ghost_map_auth γ 1 m⎤ ∗ ⎡k ↪[γ]□ v⎤ ⊢@{iPropD Σ} ⌜m !! k = Some v⌝.
  Proof.
    rewrite -embed_sep -embed_pure. apply embed_mono. iIntros "[H1 H2]".
    iApply (ghost_map_lookup with "H1 H2").
  Qed.

  Lemma gp_split (gs la q : nat) :
    (la < q)%nat → (INR (gs * (q - la))%nat / Nr = INR gs / Nr + INR (gs * (q - S la))%nat / Nr)%R.
  Proof.
    intros. assert (gs * (q - la) = gs + gs * (q - S la))%nat as -> by nia.
    rewrite plus_INR /Rdiv Rmult_plus_distr_r //.
  Qed.

  Lemma pool_le (q k : nat) : (0 <= INR ((q - S k) * q)%nat / Nr <= INR ((q - k) * q)%nat / Nr)%R.
  Proof.
    split; first apply cred_nonneg.
    apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat, Nr_pos|apply le_INR; nia].
  Qed.

  Lemma pool_split (q k : nat) :
    (k < q)%nat → (INR ((q - k) * q)%nat / Nr = INR q / Nr + INR ((q - S k) * q)%nat / Nr)%R.
  Proof.
    intros. assert ((q - k) * q = q + (q - S k) * q)%nat as -> by nia.
    rewrite plus_INR /Rdiv Rmult_plus_distr_r //.
  Qed.

  Lemma gp_add (gs la q : nat) :
    (INR (gs * (q - la))%nat / Nr + INR (q - la)%nat / Nr = INR (S gs * (q - la))%nat / Nr)%R.
  Proof.
    assert (S gs * (q - la) = gs * (q - la) + (q - la))%nat as -> by nia.
    rewrite plus_INR /Rdiv Rmult_plus_distr_r //.
  Qed.

  Lemma deposit_le (la q : nat) : (0 <= INR (q - la)%nat / Nr <= INR q / Nr)%R.
  Proof.
    split; first apply cred_nonneg.
    apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat, Nr_pos|apply le_INR; lia].
  Qed.

  (* The half keys to avoid, as exponents. *)
  Definition glogs (Gs : list vgG) : list nat := (λ x, fin_to_nat (g_log x)) <$> Gs.

  Lemma glogs_nodup Gs : NoDup Gs → NoDup (glogs Gs).
  Proof.
    intros. apply NoDup_fmap_2; last done.
    intros x y Hxy. rewrite -(g_log_id x) -(g_log_id y). f_equal.
    first [done | by apply fin_to_nat_inj].
  Qed.

  Lemma glogs_bound Gs : Forall (λ m, m < S (S n''))%nat (glogs Gs).
  Proof. apply Forall_fmap, Forall_forall. intros. apply fin_to_nat_lt. Qed.

  Lemma glogs_length Gs : length (glogs Gs) = length Gs.
  Proof. apply length_fmap. Qed.

  Lemma glogs_avoid Gs (x : nat) : (x < S (S n''))%nat → x ∉ glogs Gs → g ^+ x ∉ Gs.
  Proof.
    intros Hx Hn Hin. apply Hn. apply list_elem_of_fmap. exists (g ^+ x).
    split; last done. by rewrite id_g_log_nat.
  Qed.

  Lemma gkey_inj x y : gkey x = gkey y → x = y.
  Proof.
    rewrite /gkey. intros [= Heq]. rewrite -(g_log_id x) -(g_log_id y).
    assert (fin_to_nat (g_log x) = fin_to_nat (g_log y)) as Heq' by lia. by rewrite Heq'.
  Qed.

  Lemma nkey_inj i j : nkey i = nkey j → i = j.
  Proof. rewrite /nkey. intros [= Heq]. lia. Qed.

  Lemma gs_map_lookup Gs x v : gs_map Gs !! gkey x = Some v → x ∈ Gs.
  Proof.
    rewrite /gs_map. intros Hl. apply elem_of_list_to_map_2 in Hl.
    apply list_elem_of_fmap in Hl as (y & Hxy & Hy).
    apply pair_equal_spec in Hxy as [Heq _]. by rewrite (gkey_inj _ _ Heq).
  Qed.

  Lemma gs_map_none Gs x : x ∉ Gs → gs_map Gs !! gkey x = None.
  Proof.
    intros Hx. apply eq_None_not_Some. intros [v Hv]. by apply Hx, (gs_map_lookup _ _ v).
  Qed.

  Lemma gs_map_cons Gs x : gs_map (x :: Gs) = <[gkey x := LitV LitUnit]> (gs_map Gs).
  Proof. done. Qed.

  (* A secret computed with one's exponent [x] on a half key [g^y]. *)
  Lemma secret_g2 (m y x : nat) : g ^+ x = g ^+ m → (g ^+ y) ^+ x = g ^+ (m * y).
  Proof.
    intros Hx. rewrite expg_g_nat Nat.mul_comm -expg_g_nat Hx expg_g_nat. done.
  Qed.

  (* The membership test of a set of signed messages, in a context. *)
  Lemma eq_memfn_ctx ms m Kl Kr E X R :
    sigm_msg_ok m → Forall sigm_msg_ok ms →
    EQ fill Kl #(bool_decide (m ∈ ms)) ≈ fill Kr #(bool_decide (m ∈ ms)) @ E <|X|> {{ R }} ⊢
    EQ fill Kl (memfn ms m) ≈ fill Kr (memfn ms m) @ E <|X|> {{ R }}.
  Proof.
    intros Hm. induction ms as [|a ms IH]; intros Hms.
    - rewrite bool_decide_eq_false_2; last by apply not_elem_of_nil.
      iIntros "H". simpl. eq_pures'. done.
    - apply Forall_cons in Hms as [Ha Hms].
      iIntros "H". cbn [memfn]. eq_pures'.
      rewrite !fill_if.
      iApply sigm_msg_eq_dec; [done|done|]. rewrite -!fill_if.
      destruct (decide (m = a)) as [->|Hne].
      + rewrite (bool_decide_eq_true_2 (a ∈ a :: ms)); last by left.
        rewrite (bool_decide_eq_true_2 (a = a)) //. eq_pures'. done.
      + rewrite (bool_decide_ext (m ∈ a :: ms) (m ∈ ms)); last (rewrite elem_of_cons; naive_solver).
        rewrite (bool_decide_eq_false_2 (m = a)); [|done]. eq_pures'. by iApply IH.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The invariant's facts through the steps.                           *)
  (* ---------------------------------------------------------------- *)

  Lemma facts_freshA q a b k msA msB LA LB MA MB Gs mA (r s x : nat) :
    rr_facts q a b k msA msB LA LB MA MB Gs mA → (k < q)%nat →
    g ^+ x = g ^+ (a * r + s) → g ^+ x ∉ Gs →
    rr_facts q a b (S k) msA msB ((length LA, (r, s)) :: LA) LB ((g ^+ x, (r, s)) :: MA) MB Gs
      (<[nkey (length LA) := (#r, #s)%V]> mA).
  Proof.
    intros (Hkq & HLA & HokA & HokB & HmsA & HmsB & HMA & HMB & HmA & HdomA & HGs & Hnd) Hk Hx HxG.
    rewrite /rr_facts /=. split_and!; try done; try lia.
    - intros m Hm. destruct (HmsA m Hm) as (x' & y & -> & Hx'). exists x', y. split; first done.
      by right.
    - intros x' r' s' [[= -> -> ->]|Hin]%elem_of_cons; [done|by eapply HMA].
    - intros i v Hl. destruct (decide (nkey i = nkey (length LA))) as [Heq|Hne].
      + apply nkey_inj in Heq as ->. rewrite lookup_insert_eq in Hl. simplify_eq.
        exists r, s. split; first done. rewrite decide_True //. split; first done.
        rewrite -Hx. by left.
      + rewrite lookup_insert_ne in Hl; last done.
        destruct (HmA i v Hl) as (r' & s' & -> & Hlk & Hin).
        exists r', s'. split; first done. rewrite decide_False; last (intros ->; done).
        split; first done. by right.
    - intros l v Hl. destruct (decide (l = nkey (length LA))) as [->|Hne].
      + exists (length LA). split; first done. lia.
      + rewrite lookup_insert_ne in Hl; last done.
        destruct (HdomA l v Hl) as (i & -> & Hi). exists i. split; first done. lia.
    - intros x' Hx' [->|Hin]%elem_of_cons; first done. by apply (HGs x').
  Qed.

  Lemma facts_fresh_none q a b k msA msB LA LB MA MB Gs mA :
    rr_facts q a b k msA msB LA LB MA MB Gs mA → mA !! nkey (length LA) = None.
  Proof.
    intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & HdomA & _).
    apply eq_None_not_Some. intros [v Hv]. destruct (HdomA _ _ Hv) as (i & Hi & Hlt).
    apply nkey_inj in Hi. lia.
  Qed.

  Lemma facts_signA q a b k msA msB LA LB MA MB Gs mA (x y : vgG) :
    rr_facts q a b k msA msB LA LB MA MB Gs mA → x ∈ MA.*1 →
    rr_facts q a b k (enc_msg3 (0%Z, 1%Z, x, y) :: msA) msB LA LB MA MB Gs mA.
  Proof.
    intros (Hkq & HLA & HokA & HokB & HmsA & HmsB & HMA & HMB & HmA & HdomA & HGs & Hnd) Hx.
    rewrite /rr_facts. split_and!; try done.
    - constructor; last done. apply bytes_msg_ok, enc_msg3_ok.
    - intros m [->|Hm]%elem_of_cons; first by eauto. by apply HmsA.
  Qed.

  Lemma facts_start q a b k msA msB LA LB MA MB Gs mA :
    rr_facts q a b k msA msB LA LB MA MB Gs mA → (k < q)%nat →
    rr_facts q a b (S k) msA msB LA LB MA MB Gs mA.
  Proof.
    intros (Hkq & HLA & Hrest) Hk. rewrite /rr_facts. split_and!; try lia; apply Hrest.
  Qed.

  Lemma facts_freshB q a b k msA msB LA LB MA MB Gs mA (t u y : nat) :
    rr_facts q a b k msA msB LA LB MA MB Gs mA → g ^+ y = g ^+ (b * t + u) →
    rr_facts q a b k msA msB LA ((length LB, (t, u)) :: LB) MA ((g ^+ y, (t, u)) :: MB) Gs mA.
  Proof.
    intros (Hkq & HLA & HokA & HokB & HmsA & HmsB & HMA & HMB & HmA & HdomA & HGs & Hnd) Hy.
    rewrite /rr_facts /=. split_and!; try done.
    - intros m Hm. destruct (HmsB m Hm) as (x' & y' & -> & Hy'). exists x', y'. split; first done.
      by right.
    - intros y' t' u' [[= -> -> ->]|Hin]%elem_of_cons; [done|by eapply HMB].
  Qed.

  Lemma facts_garbage q a b k msA msB LA LB MA MB Gs mA (x : vgG) :
    rr_facts q a b k msA msB LA LB MA MB Gs mA → x ∉ MA.*1 → x ∉ Gs →
    rr_facts q a b k msA msB LA LB MA MB (x :: Gs) mA.
  Proof.
    intros (Hkq & HLA & HokA & HokB & HmsA & HmsB & HMA & HMB & HmA & HdomA & HGs & Hnd) HxM HxG.
    rewrite /rr_facts. split_and!; try done.
    - intros z [->|Hz]%elem_of_cons; [done|by apply HGs].
    - by constructor.
  Qed.

  Lemma facts_signB q a b k msA msB LA LB MA MB Gs mA (x y : vgG) :
    rr_facts q a b k msA msB LA LB MA MB Gs mA → y ∈ MB.*1 →
    rr_facts q a b k msA (enc_msg2 (0%Z, 1%Z, x, y) :: msB) LA LB MA MB Gs mA.
  Proof.
    intros (Hkq & HLA & HokA & HokB & HmsA & HmsB & HMA & HMB & HmA & HdomA & HGs & Hnd) Hy.
    rewrite /rr_facts. split_and!; try done.
    - constructor; last done. apply bytes_msg_ok, enc_msg2_ok.
    - intros m [->|Hm]%elem_of_cons; first by eauto. by apply HmsB.
  Qed.

  Lemma gs_elem_D γ Gs x :
    x ∈ Gs → ⎡[∗ list] z ∈ Gs, gkey z ↪[γ]□ LitV LitUnit⎤ ⊢@{iPropD Σ} ⎡gkey x ↪[γ]□ LitV LitUnit⎤.
  Proof. intros. apply embed_mono. iIntros "H". by iApply (big_sepL_elem_of with "H"). Qed.

  (* ---------------------------------------------------------------- *)
  (* Opening and closing the invariant.                                 *)
  (* ---------------------------------------------------------------- *)

  Ltac open_rr k msA msB LA LB MA MB Gs mA Hf :=
    iApply (eq_na_open _ _ NR); first done; iFrame "Hinv"; iIntros "[>Hi Hclose]";
    iDestruct "Hi" as (k msA msB LA LB MA MB Gs mA)
      "(HuL & HuR & HlA & HlA' & HlB & HlB' & HcA & HnA & HcB & HnB & HhA & HhB & Hpool & Hgp & HγA & HγG & #HGs & %Hfacts_tmp)";
    rename Hfacts_tmp into Hf.

  Ltac close_rr :=
    iApply eq_na_close_rule; iFrame "Hclose";
    iSplitL "HuL HuR HlA HlA' HlB HlB' HcA HnA HcB HnB HhA HhB Hpool Hgp HγA HγG";
    [iNext; iExists _, _, _, _, _, _, _, _, _; iFrame "∗ #"; by iPureIntro|].

  Ltac port_none :=
    iApply eq_value; iModIntro; iEval (rewrite eq_lift_option); by iLeft.

  Lemma Z_succ_nat (k : nat) : (Z.of_nat k + 1)%Z = Z.of_nat (S k).
  Proof. lia. Qed.

  Lemma portA_eq θ (q a b : nat) (uL uR lA lA' lB lB' cA nA hA cB nB hB : loc) γA γG
      (skA vkB : val) :
    sigm_sk_ok skA → sigm_vk_ok vkB →
    ⊢ eq_na_inv NR (rr_inv q a b uL uR lA lA' lB lB' cA nA hA cB nB hB γA γG) -∗
      ⟪ KEPortM θ ⟫
        (port_start uL q (roleA_port (lib_fn dh_real_v (sig_part lA lB skA vkB) msg_part)))
        (port_start uR q (roleA_port (lib_fn
           (rr_libv (vgval (g ^+ a)) (vgval (g ^+ b)) (vgval (g ^+ (a * b))) cA nA hA hB
              (vgval (g ^+ a)) true)
           (sig_part lA' lB' skA vkB) msg_part))).
  Proof.
    intros HskA HvkB. iIntros "#Hinv".
    iPoseProof (val_typed_eq _ _ sigm_verify_typed) as "#Hvf".
    iPoseProof (val_typed_eq _ _ sigm_sign_typed) as "#Hsg".
    rewrite /KEPortM. iEval (rewrite eq_lift_mbang /=). iModIntro.
    iApply eq_lift_arr. iIntros (nl nr) "Hn".
    rewrite /NetP. iEval (rewrite eq_lift_prod) in "Hn".
    iDestruct "Hn" as (sAl sAr rAl rAr) "(-> & -> & #HsA & #HrA)".
    rewrite /port_start. eq_pures'.
    (* the bound *)
    open_rr k msA msB LA LB MA MB Gs mA Hf.
    eq_load_l. eq_load_r. eq_pures'.
    destruct (decide (k < q)%nat) as [Hkq|Hkq]; last first.
    { rewrite bool_decide_eq_false_2; last lia. eq_pures'. close_rr. port_none. }
    rewrite bool_decide_eq_true_2; last lia. eq_pures'.
    eq_store_l. eq_store_r. eq_pures'.
    rewrite /roleA_port /lib_fn /INITIATOR /dh_real_v /rr_libv /sig_part /msg_part /sign_fn
      /open_fn /signI /verifyI /rr_fresh /rr_half /rr_secret /rr_key.
    eq_pures'.
    (* create_nonce: the session's index, r, and s coupled with x *)
    eq_load_r. eq_pures'. eq_store_r. eq_pures'.
    eq_reshape_r (rand _)%E. iApply eq_randU_r. iIntros (r Hr). simpl. eq_pures'.
    pose proof Hf as (Hkq' & HLA & _).
    rewrite (gp_split (length Gs) (length LA) q); last lia.
    iDestruct (ec_split_D with "Hgp") as "[Hav Hgp]"; [apply cred_nonneg|apply cred_nonneg|].
    eq_reshape_l (rand _)%E. eq_reshape_r (rand _)%E.
    iApply (eq_couple_rand_rand_avoid_list _ _ (glogs Gs) (add_coupling_nat (((g ^+ a) ^+ r)^-1))).
    all: try (apply add_coupling_nat_bound || apply glogs_bound).
    { apply glogs_nodup. by destruct Hf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ?). }
    rewrite glogs_length /Nr. iFrame "Hav". iIntros (x Hx Hxl). simpl. eq_pures'.
    eq_load_r. eq_pures'. eq_store_r. eq_pures'.
    (* dh_exp: the half key, registered *)
    eq_load_r. eq_pures'. rewrite bool_decide_true //. eq_pures'.
    rewrite (half_coupled ((g ^+ a) ^+ r) x); last lia.
    eq_load_r. eq_pures'. eq_store_r. eq_pures'.
    iMod (gm_insert_D γA mA (nkey (length LA)) (#r, #(add_coupling_nat (((g ^+ a) ^+ r)^-1) x))%V
           with "HγA") as "[HγA #Hel]".
    { by eapply facts_fresh_none. }
    iDestruct (ec_weaken_D _ _ (pool_le q k) with "Hpool") as "Hpool".
    rewrite !Z_succ_nat.
    assert (g ^+ x = g ^+ (a * r + add_coupling_nat (((g ^+ a) ^+ r)^-1) x)) as Hxrs.
    { by rewrite -half_g half_coupled; last lia. }
    pose proof (facts_freshA _ _ _ _ _ _ _ _ _ _ _ _ r _ x Hf Hkq Hxrs
                  (glogs_avoid _ x ltac:(lia) Hxl)) as Hf'.
    set (s := add_coupling_nat (((g ^+ a) ^+ r)^-1) x) in *.
    iApply eq_na_close_rule. iFrame "Hclose".
    iSplitL "HuL HuR HlA HlA' HlB HlB' HcA HnA HcB HnB HhA HhB Hpool Hgp HγA HγG".
    { iNext. iExists (S k), msA, msB, ((length LA, (r, s)) :: LA), LB, ((g ^+ x, (r, s)) :: MA),
        MB, Gs, _. simpl. iFrame "∗ #". by iPureIntro. }
    clear Hf Hf'.
    (* send_msg1 *)
    eq_reshape_l (marshal_msg1 _). eq_reshape_r (marshal_msg1 _). iApply marshal_msg1_eq. eq_pures'.
    eq_reshape_l (sAl _). eq_reshape_r (sAr _).
    iApply (eq_call_net θ Bytes 𝟙%T emp%I with "HsA [] [//]"); try (intros; apply _).
    { iApply eq_bytes. apply enc_msg1_ok. }
    iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    eq_pures'.
    (* recv_msg2 *)
    eq_reshape_l (rAl _). eq_reshape_r (rAr _).
    iApply (eq_call_net θ 𝟙%T Bytes emp%I with "HrA [] [//]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hb _". iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb2].
    eq_pures'.
    eq_reshape_l (detach _). eq_reshape_r (detach _). iApply detach_eq; first done.
    destruct (dec_signed _) as [[sg d]|] eqn:Hdec; simpl; last first.
    { eq_pures'. port_none. }
    destruct (dec_signed_ok _ _ _ Hdec) as [Hsg' Hd]. eq_pures'.
    (* open: B's ideal verification *)
    eq_reshape_l (sigm_verify _). eq_reshape_r (sigm_verify _).
    iApply (eq_call_lib θ VKm (MSGm → SGm → 𝔹)%T emp%I with "Hvf [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (f1l f1r) "#Hf1 _". simpl.
    eq_reshape_l (f1l _). eq_reshape_r (f1r _).
    iApply (eq_call_lib θ MSGm (SGm → 𝔹)%T emp%I with "Hf1 [] [//]"); try (intros; apply _).
    { iEval (rewrite (eq_gnd _)). iPureIntro. split; first done. by apply bytes_msg_ok. }
    iIntros "!>" (f2l f2r) "#Hf2 _". simpl.
    eq_reshape_l (f2l _). eq_reshape_r (f2r _).
    iApply (eq_call_lib θ SGm 𝔹 emp%I with "Hf2 [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (cl cr) "Hc _". iEval (rewrite eq_lift_bool) in "Hc".
    iDestruct "Hc" as %(c & -> & ->). simpl.
    destruct c; eq_pures'; last port_none.
    eq_reshape_l (sigm_vk_eq _ _). eq_reshape_r (sigm_vk_eq _ _).
    iApply sigm_vk_eq_refl; first done. eq_pures'.
    (* the invariant stays open until A has signed msg3 *)
    iClear "HGs". open_rr k1 msA1 msB1 LA1 LB1 MA1 MB1 Gs1 mA1 Hf1.
    eq_load_l. eq_load_r.
    pose proof Hf1 as (_ & _ & HokA1 & HokB1 & HmsA1 & HmsB1 & HMA1 & HMB1 & HmA1 & _).
    eq_reshape_l (memfn _ _). eq_reshape_r (memfn _ _).
    iApply eq_memfn_ctx; [by apply bytes_msg_ok|done|].
    simpl. case_bool_decide as Hin; eq_pures'; last (close_rr; port_none).
    (* B signed it, so it is a msg2 with B's half key *)
    destruct (HmsB1 _ Hin) as (x' & y & -> & Hy).
    eq_reshape_l (unmarshal_msg2 _). eq_reshape_r (unmarshal_msg2 _).
    iApply unmarshal_msg2_eq; first done. rewrite dec_enc_msg2. simpl. eq_pures'.
    case_bool_decide as Hxx; eq_pures'; last (close_rr; port_none).
    subst x'.
    (* the shared secret *)
    iDestruct (gm_lookup_D with "[$HγA $Hel]") as %HelA.
    destruct (HmA1 _ _ HelA) as (r' & s' & Heqrs & Hlk & HxA).
    injection Heqrs as Hr1 Hs1. assert (r' = r) as -> by lia. assert (s' = s) as -> by lia.
    destruct (htbl_lookup_some MB1 y Hy) as [[t u] Hlky].
    pose proof (HMB1 _ _ _ (htbl_lookup_in _ _ _ Hlky)) as Hyg.
    eq_load_r. eq_pures'. eq_load_r. eq_pures'.
    eq_reshape_r (ntbl _ _). iApply eq_ntbl_r. rewrite Hlk /=. eq_pures'.
    eq_reshape_r (htbl _ _). iApply eq_htbl_r. rewrite Hlky /=. eq_pures'.
    do 4 (rewrite ?int_mul_nat; eq_pures').
    rewrite rr_key_g Hyg (secret_g2 (a * r + s) (b * t + u) x); last done.
    rewrite -Hyg.
    (* send_msg3, signed into A's set *)
    eq_reshape_l (marshal_msg3 _). eq_reshape_r (marshal_msg3 _).
    iApply (marshal_msg3_eq (0%Z, 1%Z, g ^+ x, y)%g). simpl. eq_pures'.
    eq_load_l. eq_load_r. eq_pures'. eq_store_l. eq_store_r.
    iApply eq_na_close_rule. iFrame "Hclose".
    iSplitL "HuL HuR HlA HlA' HlB HlB' HcA HnA HcB HnB HhA HhB Hpool Hgp HγA HγG".
    { iNext. iExists k1, (enc_msg3 (0%Z, 1%Z, g ^+ x, y)%g :: msA1), msB1, LA1, LB1, MA1, MB1, Gs1, mA1.
      iFrame "∗ #". iPureIntro. apply facts_signA; first done. by rewrite Hxrs. }
    eq_pures'.
    eq_reshape_l (sigm_sign _). eq_reshape_r (sigm_sign _).
    iApply (eq_call_lib θ SKm (MSGm → SGm)%T emp%I with "Hsg [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (fl fr) "#Hf _". simpl.
    eq_reshape_l (fl _). eq_reshape_r (fr _).
    iApply (eq_call_lib θ MSGm SGm emp%I with "Hf [] [//]"); try (intros; apply _).
    { iEval (rewrite (eq_gnd _)). iPureIntro. split; first done. apply bytes_msg_ok, enc_msg3_ok. }
    iIntros "!>" (sl sr) "Hs _". iEval (rewrite (eq_gnd _)) in "Hs". iDestruct "Hs" as %[<- Hs].
    simpl.
    eq_reshape_l (attach _ _). eq_reshape_r (attach _ _).
    iApply attach_eq; [done|apply enc_msg3_ok|]. eq_pures'.
    eq_reshape_l (sAl _). eq_reshape_r (sAr _).
    iApply (eq_call_net θ Bytes 𝟙%T emp%I with "HsA [] [//]"); try (intros; apply _).
    { iApply eq_bytes. apply enc_signed_ok; [done|apply enc_msg3_ok]. }
    iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    eq_pures'.
    iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
    iRight. iExists _, _. iSplit; first done. by iApply eq_group_val.
  Qed.

  Lemma portB_eq θ (q a b : nat) (uL uR lA lA' lB lB' cA nA hA cB nB hB : loc) γA γG
      (skB vkA : val) :
    sigm_sk_ok skB → sigm_vk_ok vkA →
    ⊢ eq_na_inv NR (rr_inv q a b uL uR lA lA' lB lB' cA nA hA cB nB hB γA γG) -∗
      ⟪ KEPortM θ ⟫
        (port_start uL q (roleB_port (lib_fn dh_real_v (sig_part lB lA skB vkA) msg_part)))
        (port_start uR q (roleB_port (lib_fn
           (rr_libv (vgval (g ^+ a)) (vgval (g ^+ b)) (vgval (g ^+ (a * b))) cB nB hB hA
              (vgval (g ^+ b)) false)
           (sig_part lB' lA' skB vkA) msg_part))).
  Proof.
    intros HskB HvkA. iIntros "#Hinv".
    iPoseProof (val_typed_eq _ _ sigm_verify_typed) as "#Hvf".
    iPoseProof (val_typed_eq _ _ sigm_sign_typed) as "#Hsg".
    rewrite /KEPortM. iEval (rewrite eq_lift_mbang /=). iModIntro.
    iApply eq_lift_arr. iIntros (nl nr) "Hn".
    rewrite /NetP. iEval (rewrite eq_lift_prod) in "Hn".
    iDestruct "Hn" as (sBl sBr rBl rBr) "(-> & -> & #HsB & #HrB)".
    rewrite /port_start. eq_pures'.
    (* the bound; the session takes q/N from the pool for a garbage half key *)
    open_rr k msA msB LA LB MA MB Gs mA Hf.
    eq_load_l. eq_load_r. eq_pures'.
    destruct (decide (k < q)%nat) as [Hkq|Hkq]; last first.
    { rewrite bool_decide_eq_false_2; last lia. eq_pures'. close_rr. port_none. }
    rewrite bool_decide_eq_true_2; last lia. eq_pures'.
    eq_store_l. eq_store_r. eq_pures'.
    rewrite (pool_split q k); last done.
    iDestruct (ec_split_D with "Hpool") as "[Hbud Hpool]"; [apply cred_nonneg|apply cred_nonneg|].
    rewrite !Z_succ_nat.
    iApply eq_na_close_rule. iFrame "Hclose".
    iSplitL "HuL HuR HlA HlA' HlB HlB' HcA HnA HcB HnB HhA HhB Hpool Hgp HγA HγG".
    { iNext. iExists (S k), msA, msB, LA, LB, MA, MB, Gs, mA. iFrame "∗ #".
      iPureIntro. by apply facts_start. }
    iClear "HGs". clear Hf.
    rewrite /roleB_port /lib_fn /RESPONDER /dh_real_v /rr_libv /sig_part /msg_part /sign_fn
      /open_fn /signI /verifyI /rr_fresh /rr_half /rr_secret /rr_key.
    eq_pures'.
    (* recv_msg1; the budget travels through the call's frame *)
    eq_reshape_l (rBl _). eq_reshape_r (rBr _).
    iApply (eq_call_net θ 𝟙%T Bytes (⎡↯ (INR q / Nr)⎤)%I with "HrB [] Hbud");
      try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hb Hbud". iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb1].
    eq_pures'.
    eq_reshape_l (unmarshal_msg1 _). eq_reshape_r (unmarshal_msg1 _).
    iApply unmarshal_msg1_eq; first done.
    destruct (dec_msg1 _) as [x|] eqn:Hx1; simpl; last first.
    { eq_pures'. port_none. }
    eq_pures'.
    (* create_nonce: the session's index, t, and u coupled with y *)
    open_rr k1 msA1 msB1 LA1 LB1 MA1 MB1 Gs1 mA1 Hf1.
    eq_load_r. eq_pures'. eq_store_r. eq_pures'.
    eq_reshape_r (rand _)%E. iApply eq_randU_r. iIntros (t Ht). simpl. eq_pures'.
    eq_reshape_l (rand _)%E. eq_reshape_r (rand _)%E.
    iApply (eq_couple_rand_rand_bij _ _ (add_coupling_nat (((g ^+ b) ^+ t)^-1))).
    { intros. by apply add_coupling_nat_bound. }
    iIntros (y Hy). simpl. eq_pures'.
    eq_load_r. eq_pures'. eq_store_r. eq_pures'.
    (* dh_exp: the half key, registered *)
    eq_load_r. eq_pures'. rewrite bool_decide_true //. eq_pures'.
    rewrite (half_coupled ((g ^+ b) ^+ t) y); last lia.
    eq_load_r. eq_pures'. eq_store_r. eq_pures'.
    assert (g ^+ y = g ^+ (b * t + add_coupling_nat (((g ^+ b) ^+ t)^-1) y)) as Hyt.
    { by rewrite -half_g half_coupled; last lia. }
    set (u := add_coupling_nat (((g ^+ b) ^+ t)^-1) y) in *.
    pose proof (facts_freshB _ _ _ _ _ _ _ _ _ _ _ _ t u y Hf1 Hyt) as Hf1'.
    rewrite !Z_succ_nat.
    (* dh_shared_secret *)
    eq_load_r. eq_pures'. eq_load_r. eq_pures'. rewrite bool_decide_true //. eq_pures'.
    eq_reshape_r (htbl _ _). iApply eq_htbl_r.
    pose proof Hf1 as (_ & _ & _ & _ & _ & _ & HMA1 & _ & _ & _ & HGs1 & _).
    destruct (htbl_lookup MA1 x) as [[r s]|] eqn:Hlkx; simpl; eq_pures'.
    (* X is A's: the secrets agree *)
    1: pose proof (HMA1 _ _ _ (htbl_lookup_in _ _ _ Hlkx)) as Hxg.
    1: do 4 (rewrite ?int_mul_nat; eq_pures').
    1: assert (x ^+ y = g ^+ ((a * r + s) * (b * t + u))) as Hk
         by rewrite Hxg (secret_g2 (b * t + u) (a * r + s) y) // Nat.mul_comm //.
    1: rewrite Hk rr_key_g.
    1: iAssert (□ (⌜x ∈ Gs1⌝ -∗ ⎡gkey x ↪[γG]□ LitV LitUnit⎤))%I as "#HxB";
         first (iIntros "!> %Hz"; by iApply (gs_elem_D with "HGs")).
    1: (iClear "Hbud"; iRename "HGs" into "HGsB"; pose proof Hf1' as Hf'; set (GsB := Gs1) in * ).
    (* X is garbage, already known *)
    2: apply htbl_lookup_none in Hlkx.
    2: destruct (decide (x ∈ Gs1)) as [HxG|HxG].
    2: iAssert (□ (⌜x ∈ Gs1⌝ -∗ ⎡gkey x ↪[γG]□ LitV LitUnit⎤))%I as "#HxB";
         first (iIntros "!> %Hz"; by iApply (gs_elem_D with "HGs")).
    2: (iClear "Hbud"; iRename "HGs" into "HGsB"; pose proof Hf1' as Hf'; set (GsB := Gs1) in * ).
    (* X is garbage, new: it joins Gs, the session's budget pays for it *)
    3: iMod (gm_insert_D γG (gs_map Gs1) (gkey x) (LitV LitUnit) with "HγG") as "[HγG #Hgx]";
         first by apply gs_map_none.
    3: rewrite -gs_map_cons.
    3: iDestruct (ec_weaken_D _ _ (deposit_le (length LA1) q) with "Hbud") as "Hdep".
    3: iDestruct (ec_combine_D with "[$Hgp $Hdep]") as "Hgp".
    3: rewrite gp_add.
    3: iAssert (⎡[∗ list] z ∈ x :: Gs1, gkey z ↪[γG]□ LitV LitUnit⎤)%I as "#HGsB";
         first (iEval (rewrite big_sepL_cons embed_sep); iFrame "#").
    3: iAssert (□ (⌜x ∈ x :: Gs1⌝ -∗ ⎡gkey x ↪[γG]□ LitV LitUnit⎤))%I as "#HxB";
         first (iIntros "!> _"; iFrame "Hgx").
    3: iClear "HGs".
    3: pose proof (facts_garbage _ _ _ _ _ _ _ _ _ _ _ _ x Hf1' Hlkx HxG) as Hf'.
    3: set (GsB := x :: Gs1) in *.
    (* the rest of the session, alike in the three cases *)
    all: (
    eq_pures';
    (* send_msg2, signed into B's set; then the invariant closes *)
    eq_reshape_l (marshal_msg2 _); eq_reshape_r (marshal_msg2 _);
    iApply (marshal_msg2_eq (0%Z, 1%Z, x, g ^+ y)%g); simpl; eq_pures';
    eq_load_l; eq_load_r; eq_pures'; eq_store_l; eq_store_r;
    iApply eq_na_close_rule; iFrame "Hclose";
    iSplitL "HuL HuR HlA HlA' HlB HlB' HcA HnA HcB HnB HhA HhB Hpool Hgp HγA HγG";
    [iNext; iExists k1, msA1, (enc_msg2 (0%Z, 1%Z, x, g ^+ y)%g :: msB1), LA1,
       ((length LB1, (t, u)) :: LB1), MA1, ((g ^+ y, (t, u)) :: MB1), GsB, mA1; cbn [length];
     iFrame "∗ #"; iPureIntro; apply facts_signB; [done|by left]|];
    clear Hf';
    eq_pures';
    eq_reshape_l (sigm_sign _); eq_reshape_r (sigm_sign _);
    iApply (eq_call_lib θ SKm (MSGm → SGm)%T emp%I with "Hsg [] [//]"); try (intros; apply _);
    [by iEval (rewrite (eq_gnd _))|];
    iIntros "!>" (fl fr) "#Hf _"; simpl;
    eq_reshape_l (fl _); eq_reshape_r (fr _);
    iApply (eq_call_lib θ MSGm SGm emp%I with "Hf [] [//]"); try (intros; apply _);
    [iEval (rewrite (eq_gnd _)); iPureIntro; split; [done|apply bytes_msg_ok, enc_msg2_ok]|];
    iIntros "!>" (sl sr) "Hs _"; iEval (rewrite (eq_gnd _)) in "Hs"; iDestruct "Hs" as %[<- Hs];
    simpl;
    eq_reshape_l (attach _ _); eq_reshape_r (attach _ _);
    iApply attach_eq; [done|apply enc_msg2_ok|]; eq_pures';
    eq_reshape_l (sBl _); eq_reshape_r (sBr _);
    iApply (eq_call_net θ Bytes 𝟙%T emp%I with "HsB [] [//]"); try (intros; apply _);
    [iApply eq_bytes; apply enc_signed_ok; [done|apply enc_msg2_ok]|];
    iIntros "!>" (??) "Hu _"; iEval (rewrite eq_lift_unit) in "Hu"; iDestruct "Hu" as %[-> ->];
    eq_pures';
    (* recv_msg3 *)
    eq_reshape_l (rBl _); eq_reshape_r (rBr _);
    iApply (eq_call_net θ 𝟙%T Bytes emp%I with "HrB [] [//]"); try (intros; apply _);
    [by iEval (rewrite eq_lift_unit)|];
    iIntros "!>" (??) "Hb _"; iEval (rewrite (eq_gnd _)) in "Hb"; iDestruct "Hb" as %[<- Hb3];
    eq_pures';
    eq_reshape_l (detach _); eq_reshape_r (detach _); iApply detach_eq; [done|];
    destruct (dec_signed _) as [[sg d]|] eqn:Hdec; simpl; [|eq_pures'; port_none];
    destruct (dec_signed_ok _ _ _ Hdec) as [Hsg' Hd]; eq_pures';
    (* open: A's ideal verification *)
    eq_reshape_l (sigm_verify _); eq_reshape_r (sigm_verify _);
    iApply (eq_call_lib θ VKm (MSGm → SGm → 𝔹)%T emp%I with "Hvf [] [//]"); try (intros; apply _);
    [by iEval (rewrite (eq_gnd _))|];
    iIntros "!>" (f1l f1r) "#Hf1 _"; simpl;
    eq_reshape_l (f1l _); eq_reshape_r (f1r _);
    iApply (eq_call_lib θ MSGm (SGm → 𝔹)%T emp%I with "Hf1 [] [//]"); try (intros; apply _);
    [iEval (rewrite (eq_gnd _)); iPureIntro; split; [done|by apply bytes_msg_ok]|];
    iIntros "!>" (f2l f2r) "#Hf2 _"; simpl;
    eq_reshape_l (f2l _); eq_reshape_r (f2r _);
    iApply (eq_call_lib θ SGm 𝔹 emp%I with "Hf2 [] [//]"); try (intros; apply _);
    [by iEval (rewrite (eq_gnd _))|];
    iIntros "!>" (cl cr) "Hc _"; iEval (rewrite eq_lift_bool) in "Hc";
    iDestruct "Hc" as %(c & -> & ->); simpl;
    destruct c; eq_pures'; [|port_none];
    eq_reshape_l (sigm_vk_eq _ _); eq_reshape_r (sigm_vk_eq _ _);
    iApply sigm_vk_eq_refl; [done|]; eq_pures';
    (* A's set; the garbage half keys are still garbage *)

    open_rr k2 msA2 msB2 LA2 LB2 MA2 MB2 Gs2 mA2 Hf2;
    eq_load_l; eq_load_r;
    pose proof Hf2 as (_ & _ & HokA2 & _ & HmsA2 & _ & _ & _ & _ & _ & HGs2 & _);
    iAssert (⌜x ∈ GsB → x ∈ Gs2⌝)%I as %Hmono;
    [iIntros (Hz); iDestruct ("HxB" with "[//]") as "#Hz";
     iDestruct (gm_lookup_D with "[$HγG $Hz]") as %Hl; iPureIntro; by eapply gs_map_lookup|];
    close_rr;
    eq_reshape_l (memfn _ _); eq_reshape_r (memfn _ _);
    iApply eq_memfn_ctx; [by apply bytes_msg_ok|done|];
    simpl; case_bool_decide as Hin; eq_pures'; [|port_none];
    destruct (HmsA2 _ Hin) as (x' & y' & -> & Hx');
    eq_reshape_l (unmarshal_msg3 _); eq_reshape_r (unmarshal_msg3 _);
    iApply unmarshal_msg3_eq; [done|]; rewrite dec_enc_msg3; simpl; eq_pures';
    case_bool_decide as Hxa; eq_pures'; [|port_none];
    subst x';
    case_bool_decide as Hya; eq_pures'; [|port_none];
    iApply eq_value; iModIntro; iEval (rewrite eq_lift_option);
    iRight; iExists _, _; iSplit; [done|]; iApply eq_group_val).
    - done.
    - exfalso. by apply (HGs2 x (Hmono HxG)).
    - exfalso. apply (HGs2 x (Hmono ltac:(rewrite /GsB; by left))). done.
  Qed.

  Lemma world_step_rr (q : nat) :
    ⎡↯ (INR (q * q) / Nr)⎤ ⊢
    ⟪ ModA SDHAdvM KEPortsM ⟫
      (QB q ⊳ WORLD_M DH_LIB_real (SIG_LIB SIGM_ideal SIGM_ideal))%md
      (QB q ⊳ WORLD_M (DH_LIB_rr DH_real) (SIG_LIB SIGM_ideal SIGM_ideal))%md.
  Proof.
    iIntros "Herr". rewrite /ModA /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    rewrite eq_lift_mbang /=.
    iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /SDHAdvM /IProd /NoAdv /VKPub.
    iEval (rewrite eq_lift_prod) in "Hadv". iDestruct "Hadv" as (?? ??) "(-> & -> & Hu1 & Hpub)".
    iEval (rewrite eq_lift_prod) in "Hpub". iDestruct "Hpub" as (pl pr ??) "(-> & -> & #Hpub & Hu2)".
    iEval (rewrite eq_lift_unit) in "Hu1". iDestruct "Hu1" as %[-> ->].
    iEval (rewrite eq_lift_unit) in "Hu2". iDestruct "Hu2" as %[-> ->].
    rewrite /WORLD_M /comp_op /tens_op /DH_LIB_real /DH_LIB_rr /DH_LIB_rr_body /DH_real /sample.
    eq_pures'.
    (* the DDH triple, on the right *)
    eq_reshape_r (rand _)%E. iApply eq_randU_r. iIntros (a Ha). simpl. eq_pures'.
    eq_reshape_r (rand _)%E. iApply eq_randU_r. iIntros (b Hb). simpl. eq_pures'.
    rewrite int_mul_nat. eq_pures'.
    eq_alloc_r cA as "HcA". eq_pures'.
    eq_alloc_r cB as "HcB". eq_pures'.
    eq_alloc_r nA as "HnA". eq_pures'.
    eq_alloc_r nB as "HnB". eq_pures'.
    eq_alloc_r hA as "HhA". eq_pures'.
    eq_alloc_r hB as "HhB". eq_pures'.
    (* the signature library *)
    rewrite /SIG_LIB /SIG_LIB_body /SIGM_ideal. eq_pures'.
    iPoseProof (val_typed_eq _ _ sigm_keygen_typed) as "#Hkg".
    iCombine "HcA HcB HnA HnB HhA HhB Herr" as "Hall".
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
    iDestruct "Hall" as "[[[HcA [HcB [HnA [HnB [HhA [HhB Herr]]]]]] [HlA HlA']] [HlB HlB']]".
    rewrite /MSG_LIB /WIRING_M /ROLES_M /QB. eq_pures'.
    eq_alloc_l uL as "HuL". eq_alloc_r uR as "HuR". eq_pures'.
    (* the ghost state and the invariant *)
    iMod (ghost_map_alloc_empty (K:=loc) (V:=val)) as (γA) "HγA".
    iMod (ghost_map_alloc_empty (K:=loc) (V:=val)) as (γG) "HγG".
    iMod ec_zero_D as "Hz".
    iApply (eq_na_alloc (rr_inv q a b uL uR lA lA' lB lB' cA nA hA cB nB hB γA γG) NR).
    iSplitR "".
    { iNext. iExists 0%nat, [], [], [], [], [], [], [], ∅. simpl. iFrame.
      rewrite Nat.sub_0_r Rdiv_0_l. iFrame "Herr Hz".
      iPureIntro. rewrite /rr_facts. split_and!; try done; try lia.
      all: try (by intros ? ?%elem_of_nil); try (by intros ?? ?%elem_of_nil).
      all: try (by intros ??? ?%elem_of_nil).
      all: try (by intros ??; rewrite lookup_empty); try constructor. }
    iIntros "#Hinv".
    iApply eq_value. iModIntro. rewrite /KEPortsM /IProd. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplit.
    - iApply (portA_eq with "Hinv"); done.
    - iApply (portB_eq with "Hinv"); done.
  Qed.
End rr_step.

(* ------------------------------------------------------------------ *)
(* The step as a bound on advantages.                                  *)
(* ------------------------------------------------------------------ *)

Section rr_advantage.
  Context `{WIRE} `{SIGM_scheme}.
  Context `{Hpre : probblazeRGpreS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  Context {G : ∀ `{!probblazeRGS Σ}, clutch_group (vg:=vg) (cg:=cg)}.
  Context `{!WIRE_model}.
  Context {WS : ∀ `{!probblazeRGS Σ}, @WIRE_spec Σ _ _ _ vg _}.
  Context {SS : ∀ `{!probblazeRGS Σ}, @SIGM_spec Σ _ _}.

  Lemma step_rr_M (q : nat) (A : val) (b : bool) :
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (ModA SDHAdvM KEPortsM → 𝔹)%T) →
    (advantage A (QB q ⊳ WORLD_M DH_LIB_real (SIG_LIB SIGM_ideal SIGM_ideal))%md
                 (QB q ⊳ WORLD_M (DH_LIB_rr DH_real) (SIG_LIB SIGM_ideal SIGM_ideal))%md #b
       <= INR (q * q) / INR (S (S n'')))%R.
  Proof.
    intros HA.
    apply (sem_typed_advantage_aff A _ _ (λ H : probblazeRGS Σ, ModA SDHAdvM KEPortsM)).
    { apply Rmult_le_pos; [apply pos_INR|left; apply Rinv_0_lt_compat, lt_0_INR; lia]. }
    { exact HA. }
    split; intros HRGS; iIntros "Herr".
    - pose proof (world_step_rr (G := G HRGS) (WS := WS HRGS) (SS := SS HRGS) q) as [Hw].
      specialize (Hw Fwd). rewrite /Nr !monPred_at_embed eq_lift_at /pick /= in Hw. by iApply Hw.
    - pose proof (world_step_rr (G := G HRGS) (WS := WS HRGS) (SS := SS HRGS) q) as [Hw].
      specialize (Hw Bwd). rewrite /Nr !monPred_at_embed eq_lift_at /pick /= in Hw. by iApply Hw.
  Qed.
End rr_advantage.
