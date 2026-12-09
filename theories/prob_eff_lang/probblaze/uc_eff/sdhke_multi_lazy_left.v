(* The first hybrid step of the last step of [sdh_multi_secure]
   (sdhke_multi_lazy.v), exactly:

     QB q ⊳ WORLD_M (DH_LIB_rr DH_rand) (SIG_LIB SIGM_ideal SIGM_ideal)
     ≈ H1_Q q

   On a random triple (g^a, g^b, g^c), [DH_LIB_rr] gives an initiator with
   exponents r, s the half key X = g^(ar+s), a responder with t, u the half
   key Y = g^(bt+u), and to the two the secret

     g^(c rt + a ru + b st + su) = g^(xy) (g^d)^(rt)

   for x, y the logarithms of X, Y and d = c - ab.  So c is coupled with
   [DH_LIB_lz]'s d, an initiator's s with its x, and a responder's u with
   its y; a responder's t, sampled at once on the left, with the next value
   of its tape on the right.  The tape is read when the secret is first
   output: [QBF] forces it.  A per-responder state in the invariant says
   that the tape holds t until then, and its cell t after; a ghost map
   from responder indices to their tapes lets a later reading find it. *)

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
  sdhke_multi_rr_step sdhke_multi_tables sdhke_multi_lazy.
From Stdlib Require Import Reals Lra.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".

(* ------------------------------------------------------------------ *)
(* Exponent arithmetic.                                                 *)
(* ------------------------------------------------------------------ *)

Section group.
  #[local] Open Scope group_scope.
  Context `{!probblazeRGS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.

  (* The secret of [DH_LIB_rr] on a random triple is the one of
     [DH_LIB_lz]. *)
  Lemma lz_key_g (a b c d r s t u x y : nat) :
    g ^+ x = (g ^+ a) ^+ r * g ^+ s → g ^+ y = (g ^+ b) ^+ t * g ^+ u →
    g ^+ d = (g ^+ (a * b))^-1 * g ^+ c →
    g ^+ (x * y) * ((g ^+ d) ^+ r) ^+ t
    = (g ^+ c) ^+ (r * t) * ((g ^+ a) ^+ (r * u) * ((g ^+ b) ^+ (s * t) * g ^+ (s * u))).
  Proof.
    intros Hx Hy Hd. rewrite half_g in Hx. rewrite half_g in Hy.
    assert (g ^+ c = g ^+ (a * b + d)) as Hc.
    { by rewrite -mul_g_nat Hd mulKVg. }
    assert (g ^+ (x * y) = g ^+ ((a * r + s) * (b * t + u))) as Hxy.
    { rewrite -expg_g_nat Hx expg_g_nat Nat.mul_comm -expg_g_nat Hy expg_g_nat.
      f_equal. lia. }
    rewrite Hxy Hc !expg_g_nat !mul_g_nat. f_equal. nia.
  Qed.
End group.

(* ------------------------------------------------------------------ *)
(* The step.                                                           *)
(* ------------------------------------------------------------------ *)

Section lz_left.
  #[local] Open Scope group_scope.
  Context `{!probblazeRGS Σ} `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.
  Context `{!WIRE_model} {WS : WIRE_spec} {SS : SIGM_spec}.
  #[local] Notation n := (S n'').
  #[local] Existing Instance rr_ghost_mapG.

  (* The closures of [DH_LIB_lz], as the world's creation makes them. *)
  Definition lz_libv (gd fresh : val) (c nn h h' : loc) (first : bool) : val :=
    ((λ: <>, fresh #c #nn)%V, (λ: "i", lz_half #nn #h "i")%V,
     (λ: "i" "y", lz_secret gd #nn #h' #first "i" "y")%V)%V.
  Definition port_startF (u : loc) (q : nat) (p : val) : val :=
    (λ: "net", let: "u" := !#u in
       if: "u" < #(Z.of_nat q) then
         #u <- "u" + #1;;
         match: p "net" with NONE => NONE | SOME "k" => SOME ("k" #()%V) end
       else NONE)%V.

  (* The entries of the tables: an initiator's (r, s, x), a responder's
     (t, u, y, α, tc); the left keeps (r, s) and (t, u), the right (r, x)
     and ((α, tc), y). *)
  Definition eA : Type := nat * nat * nat.
  Definition eB : Type := nat * nat * nat * loc * loc.
  Definition fAl (e : eA) : expr := let '(r, s, x) := e in (#r, #s)%E.
  Definition fAr (e : eA) : expr := let '(r, s, x) := e in (#r, #x)%E.
  Definition gAl (e : eA) : expr := let '(r, s, x) := e in Val (#r, #s)%V.
  Definition gAr (e : eA) : expr := let '(r, s, x) := e in Val (#r, #x)%V.
  Definition fBl (e : eB) : expr := let '(t, u, y, α, tc) := e in (#t, #u)%E.
  Definition fBr (e : eB) : expr := let '(t, u, y, α, tc) := e in ((#lbl:α, #tc), #y)%E.
  Definition gBl (e : eB) : expr := let '(t, u, y, α, tc) := e in Val (#t, #u)%V.
  Definition gBr (e : eB) : expr := let '(t, u, y, α, tc) := e in Val ((#lbl:α, #tc), #y)%V.

  Lemma closed_fAl : closed_pl fAl. Proof. by intros [[??]?] ??. Qed.
  Lemma closed_fAr : closed_pl fAr. Proof. by intros [[??]?] ??. Qed.
  Lemma closed_gAl : closed_pl gAl. Proof. by intros [[??]?] ??. Qed.
  Lemma closed_gAr : closed_pl gAr. Proof. by intros [[??]?] ??. Qed.
  Lemma closed_fBl : closed_pl fBl. Proof. by intros [[[[??]?]?]?] ??. Qed.
  Lemma closed_fBr : closed_pl fBr. Proof. by intros [[[[??]?]?]?] ??. Qed.
  Lemma closed_gBl : closed_pl gBl. Proof. by intros [[[[??]?]?]?] ??. Qed.
  Lemma closed_gBr : closed_pl gBr. Proof. by intros [[[[??]?]?]?] ??. Qed.

  (* A responder's t: on its tape until read, then in its cell. *)
  Definition tstate (t : nat) (α tc : loc) : iPropD Σ :=
    (tc ↦ᵣ NONEV ∗ α ↪ᵣN (n; [t])) ∨ (tc ↦ᵣ SOMEV #t ∗ α ↪ᵣN (n; [])).
  Definition tst (je : nat * eB) : iPropD Σ :=
    let '(_, (t, _, _, α, tc)) := je in tstate t α tc.
  Definition tval (e : eB) : val := let '(t, _, _, α, tc) := e in (#t, #lbl:α, #tc)%V.
  Definition tfrag (γT : gname) (je : nat * eB) : iPropD Σ :=
    ⎡nkey je.1 ↪[γT]□ tval je.2⎤.

  #[global] Instance tst_timeless je : Timeless (tst je).
  Proof. destruct je as [? [[[[??]?]?]?]]. rewrite /tst /tstate. apply _. Qed.
  #[global] Instance tfrag_timeless γT je : Timeless (tfrag γT je).
  Proof. rewrite /tfrag. apply _. Qed.

  #[global] Instance tfrags_persistent γT LB : Persistent ([∗ list] je ∈ LB, tfrag γT je).
  Proof. apply big_sepL_persistent. intros. apply _. Qed.

  Definition lz_facts (a b : nat) (msA msB : list val) (LA : list (nat * eA)) (LB : list (nat * eB))
      (MA : list (vgG * eA)) (MB : list (vgG * eB)) (mT : gmap loc val) : Prop :=
    (Forall sigm_msg_ok msA ∧ Forall sigm_msg_ok msB ∧
    (∀ m, m ∈ msA → ∃ x y, m = enc_msg3 (0%Z, 1%Z, x, y)) ∧
    (∀ m, m ∈ msB → ∃ x y, m = enc_msg2 (0%Z, 1%Z, x, y)) ∧
    (∀ i r s x, (i, (r, s, x)) ∈ LA → g ^+ x = ((g ^+ a) ^+ r * g ^+ s)%g) ∧
    (∀ X r s x, (X, (r, s, x)) ∈ MA → g ^+ x = ((g ^+ a) ^+ r * g ^+ s)%g) ∧
    (∀ j t u y α tc, (j, (t, u, y, α, tc)) ∈ LB → g ^+ y = ((g ^+ b) ^+ t * g ^+ u)%g) ∧
    (∀ Y e, (Y, e) ∈ MB → ∃ j, (j, e) ∈ LB) ∧
    (∀ l v, mT !! l = Some v →
       ∃ j e, l = nkey j ∧ v = tval e ∧ (j, e) ∈ LB ∧ (j < length LB)%nat))%type.

  Definition lz_inv (a b : nat) (uL uR lA lA' lB lB' cA nA hA cB nB hB cA' nA' hA' cB' nB' hB' : loc)
      (γT : gname) : iPropD Σ :=
    ∃ (k : nat) (msA msB : list val) (LA : list (nat * eA)) (LB : list (nat * eB))
      (MA : list (vgG * eA)) (MB : list (vgG * eB)) (mT : gmap loc val),
      uL ↦ₗ #k ∗ uR ↦ᵣ #k ∗
      lA ↦ₗ memfn msA ∗ lA' ↦ᵣ memfn msA ∗ lB ↦ₗ memfn msB ∗ lB' ↦ᵣ memfn msB ∗
      cA ↦ₗ #(length LA) ∗ cA' ↦ᵣ #(length LA) ∗ nA ↦ₗ itbl fAl LA ∗ nA' ↦ᵣ itbl fAr LA ∗
      cB ↦ₗ #(length LB) ∗ cB' ↦ᵣ #(length LB) ∗ nB ↦ₗ itbl fBl LB ∗ nB' ↦ᵣ itbl fBr LB ∗
      hA ↦ₗ gtbl gAl MA ∗ hA' ↦ᵣ gtbl gAr MA ∗ hB ↦ₗ gtbl gBl MB ∗ hB' ↦ᵣ gtbl gBr MB ∗
      ([∗ list] je ∈ LB, tst je) ∗
      ⎡ghost_map_auth γT 1 mT⎤ ∗ ([∗ list] je ∈ LB, tfrag γT je) ∗
      ⌜lz_facts a b msA msB LA LB MA MB mT⌝.

  Definition NL : namespace := nroot .@ "sdhke_lz_left".

  (* ---------------------------------------------------------------- *)
  (* The invariant's facts through the steps.                           *)
  (* ---------------------------------------------------------------- *)

  Lemma lz_facts_freshA a b msA msB LA LB MA MB mT (r s x : nat) :
    lz_facts a b msA msB LA LB MA MB mT → g ^+ x = (g ^+ a) ^+ r * g ^+ s →
    lz_facts a b msA msB ((length LA, (r, s, x)) :: LA) LB ((g ^+ x, (r, s, x)) :: MA) MB mT.
  Proof.
    intros (HokA & HokB & HmsA & HmsB & HLA & HMA & HLB & HMB & HmT) Hx. rewrite /lz_facts.
    split_and!; try done.
    - intros i r' s' x' [[= -> -> -> ->]|Hin]%elem_of_cons; [done|by eapply HLA].
    - intros X r' s' x' [[= -> -> -> ->]|Hin]%elem_of_cons; [done|by eapply HMA].
  Qed.

  Lemma lz_facts_fresh_none a b msA msB LA LB MA MB mT :
    lz_facts a b msA msB LA LB MA MB mT → mT !! nkey (length LB) = None.
  Proof.
    intros (_ & _ & _ & _ & _ & _ & _ & _ & HmT).
    apply eq_None_not_Some. intros [v Hv]. destruct (HmT _ _ Hv) as (j & e & Hj & _ & _ & Hlt).
    apply nkey_inj in Hj. lia.
  Qed.

  Lemma lz_facts_freshB a b msA msB LA LB MA MB mT (t u y : nat) (α tc : loc) :
    lz_facts a b msA msB LA LB MA MB mT → g ^+ y = (g ^+ b) ^+ t * g ^+ u →
    lz_facts a b msA msB LA ((length LB, (t, u, y, α, tc)) :: LB) MA
      ((g ^+ y, (t, u, y, α, tc)) :: MB)
      (<[nkey (length LB) := tval (t, u, y, α, tc)]> mT).
  Proof.
    intros (HokA & HokB & HmsA & HmsB & HLA & HMA & HLB & HMB & HmT) Hy. rewrite /lz_facts.
    split_and!; try done.
    - intros j t' u' y' α' tc' [[= -> -> -> -> -> ->]|Hin]%elem_of_cons; [done|by eapply HLB].
    - intros Y e [[= -> ->]|Hin]%elem_of_cons.
      + exists (length LB). by left.
      + destruct (HMB _ _ Hin) as [j Hj]. exists j. by right.
    - intros l v Hl. destruct (decide (l = nkey (length LB))) as [->|Hne].
      + rewrite lookup_insert_eq in Hl. simplify_eq.
        exists (length LB), (t, u, y, α, tc). split_and!; try done; [by left|simpl; lia].
      + rewrite lookup_insert_ne in Hl; last done.
        destruct (HmT l v Hl) as (j & e & -> & -> & Hin & Hlt).
        exists j, e. split_and!; try done; [by right|simpl; lia].
  Qed.

  Lemma lz_facts_signA a b msA msB LA LB MA MB mT (x y : vgG) :
    lz_facts a b msA msB LA LB MA MB mT →
    lz_facts a b (enc_msg3 (0%Z, 1%Z, x, y) :: msA) msB LA LB MA MB mT.
  Proof.
    intros (HokA & HokB & HmsA & HmsB & HLA & HMA & HLB & HMB & HmT). rewrite /lz_facts. split_and!; try done.
    - constructor; last done. apply bytes_msg_ok, enc_msg3_ok.
    - intros m [->|Hm]%elem_of_cons; first by eauto. by apply HmsA.
  Qed.

  Lemma lz_facts_signB a b msA msB LA LB MA MB mT (x y : vgG) :
    lz_facts a b msA msB LA LB MA MB mT →
    lz_facts a b msA (enc_msg2 (0%Z, 1%Z, x, y) :: msB) LA LB MA MB mT.
  Proof.
    intros (HokA & HokB & HmsA & HmsB & HLA & HMA & HLB & HMB & HmT). rewrite /lz_facts. split_and!; try done.
    - constructor; last done. apply bytes_msg_ok, enc_msg2_ok.
    - intros m [->|Hm]%elem_of_cons; first by eauto. by apply HmsB.
  Qed.

  Lemma tval_inj e e' : tval e = tval e' →
    let '(t, _, _, α, tc) := e in let '(t', _, _, α', tc') := e' in t = t' ∧ α = α' ∧ tc = tc'.
  Proof.
    destruct e as [[[[t u] y] α] tc], e' as [[[[t' u'] y'] α'] tc']. simpl.
    intros [= Ht -> ->]. split_and!; [lia|done|done].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Opening and closing the invariant.                                 *)
  (* ---------------------------------------------------------------- *)

  Ltac open_lz k msA msB LA LB MA MB mT Hf :=
    iApply (eq_na_open _ _ NL); first done; iFrame "Hinv"; iIntros "[>Hi Hclose]";
    iDestruct "Hi" as (k msA msB LA LB MA MB mT)
      "(HuL & HuR & HlA & HlA' & HlB & HlB' & HcA & HcA' & HnA & HnA' & HcB & HcB' & HnB & HnB' & HhA & HhA' & HhB & HhB' & Hts & HγT & #Hfr & %Hfacts_tmp)";
    rename Hfacts_tmp into Hf.

  Ltac close_lz :=
    iApply eq_na_close_rule; iFrame "Hclose";
    iSplitL "HuL HuR HlA HlA' HlB HlB' HcA HcA' HnA HnA' HcB HcB' HnB HnB' HhA HhA' HhB HhB' Hts HγT";
    [iNext; iExists _, _, _, _, _, _, _, _; iFrame "∗ #"; by iPureIntro|].

  Ltac port_none :=
    iApply eq_value; iModIntro; iEval (rewrite eq_lift_option); by iLeft.

  (* A responder's t-state, from its ghost fragment. *)
  Lemma tstate_acc γT a b msA msB LA LB MA MB mT j (t : nat) (α tc : loc) :
    lz_facts a b msA msB LA LB MA MB mT →
    ⎡ghost_map_auth γT 1 mT⎤ -∗ ⎡nkey j ↪[γT]□ (#t, #lbl:α, #tc)%V⎤ -∗ ([∗ list] je ∈ LB, tst je) -∗
    ⎡ghost_map_auth γT 1 mT⎤ ∗ tstate t α tc ∗ (tstate t α tc -∗ [∗ list] je ∈ LB, tst je).
  Proof.
    intros (_ & _ & _ & _ & _ & _ & _ & _ & HmT). iIntros "HγT #Hj Hts".
    iDestruct (gm_lookup_D with "[$HγT $Hj]") as %Hl.
    destruct (HmT _ _ Hl) as (j' & e' & Hj' & Hv & Hin & _).
    apply nkey_inj in Hj'. subst j'.
    destruct e' as [[[[t' u'] y'] α'] tc'].
    assert (tval (t, 0, 0, α, tc)%nat = tval (t', u', y', α', tc')) as Hv' by done.
    apply tval_inj in Hv' as (-> & -> & ->).
    iFrame "HγT". by iApply (big_sepL_elem_of_acc _ _ _ Hin with "Hts").
  Qed.

  (* Reading a responder's t on the right, for its ghost fragment "Hj":
     the goal keeps [#t] in place of the read. *)
  Ltac force_r :=
    rewrite /lz_force; eq_pures';
    iApply (eq_na_open _ _ NL); first done; iFrame "Hinv"; iIntros "[>Hi Hclose]";
    iDestruct "Hi" as (?k ?msA ?msB ?LA ?LB ?MA ?MB ?mT)
      "(HuL & HuR & HlA & HlA' & HlB & HlB' & HcA & HcA' & HnA & HnA' & HcB & HcB' & HnB & HnB' & HhA & HhA' & HhB & HhB' & Hts & HγT & #HfrF & %)";
    iDestruct (tstate_acc with "HγT Hj Hts") as "(HγT & Hst & Hts)"; first done;
    iDestruct "Hst" as "[[Htc Hα]|[Htc Hα]]";
    [ eq_load_r; eq_pures'; eq_reshape_r (rand(_) _)%E; iApply eq_rand_r; iFrame "Hα";
      iIntros "Hα %"; eq_pures'; eq_store_r; eq_pures';
      iDestruct ("Hts" with "[Htc Hα]") as "Hts"; [iRight; iFrame|]
    | eq_load_r; eq_pures';
      iDestruct ("Hts" with "[Htc Hα]") as "Hts"; [iRight; iFrame|] ];
    close_lz.

  Lemma portA_lz θ (q a b c d : nat)
      (uL uR lA lA' lB lB' cA nA hA cB nB hB cA' nA' hA' cB' nB' hB' : loc) γT (skA vkB : val) :
    sigm_sk_ok skA → sigm_vk_ok vkB → g ^+ d = (g ^+ (a * b))^-1 * g ^+ c →
    ⊢ eq_na_inv NL (lz_inv a b uL uR lA lA' lB lB' cA nA hA cB nB hB cA' nA' hA' cB' nB' hB' γT) -∗
      ⟪ KEPortM θ ⟫
        (port_start uL q (roleA_port (lib_fn
           (rr_libv (vgval (g ^+ a)) (vgval (g ^+ b)) (vgval (g ^+ c)) cA nA hA hB
              (vgval (g ^+ a)) true)
           (sig_part lA lB skA vkB) msg_part)))
        (port_startF uR q (roleA_port (lib_fn
           (lz_libv (vgval (g ^+ d)) lz_freshA cA' nA' hA' hB' true)
           (sig_part lA' lB' skA vkB) msg_part))).
  Proof.
    intros HskA HvkB Hd. iIntros "#Hinv".
    iPoseProof (val_typed_eq _ _ sigm_verify_typed) as "#Hvf".
    iPoseProof (val_typed_eq _ _ sigm_sign_typed) as "#Hsg".
    rewrite /KEPortM. iEval (rewrite eq_lift_mbang /=). iModIntro.
    iApply eq_lift_arr. iIntros (nl nr) "Hn".
    rewrite /NetP. iEval (rewrite eq_lift_prod) in "Hn".
    iDestruct "Hn" as (sAl sAr rAl rAr) "(-> & -> & #HsA & #HrA)".
    rewrite /port_start /port_startF. eq_pures'.
    (* the bound *)
    open_lz k msA msB LA LB MA MB mT Hf.
    eq_load_l. eq_load_r. eq_pures'.
    destruct (decide (k < q)%nat) as [Hkq|Hkq]; last first.
    { rewrite bool_decide_eq_false_2; last lia. eq_pures'. close_lz. port_none. }
    rewrite bool_decide_eq_true_2; last lia. eq_pures'.
    eq_store_l. eq_store_r. eq_pures'.
    rewrite /roleA_port /lib_fn /INITIATOR /rr_libv /lz_libv /sig_part /msg_part /sign_fn
      /open_fn /signI /verifyI /rr_fresh /rr_half /rr_secret /rr_key /lz_freshA /lz_half
      /lz_secret /lz_key.
    eq_pures'.
    (* create_nonce: the session's index, r, and s coupled with x *)
    eq_load_l. eq_load_r. eq_pures'. eq_store_l. eq_store_r. eq_pures'.
    eq_reshape_l (rand _)%E. eq_reshape_r (rand _)%E.
    iApply eq_couple_rand_rand. iIntros (r Hr). simpl. eq_pures'.
    eq_reshape_l (rand _)%E. eq_reshape_r (rand _)%E.
    iApply (eq_couple_rand_rand_bij _ _ (add_coupling_nat ((g ^+ a) ^+ r))).
    { intros. by apply add_coupling_nat_bound. }
    iIntros (s Hs). simpl. eq_pures'.
    eq_load_l. eq_load_r. eq_pures'. eq_store_l. eq_store_r. eq_pures'.
    (* dh_exp: the half key, registered *)
    eq_load_l. eq_load_r. eq_pures'. rewrite bool_decide_true //. eq_pures'.
    assert (g ^+ (add_coupling_nat ((g ^+ a) ^+ r) s) = (g ^+ a) ^+ r * g ^+ s) as Hxrs.
    { apply add_coupling_nat_mult. lia. }
    set (x := add_coupling_nat ((g ^+ a) ^+ r) s) in *.
    rewrite -Hxrs.
    eq_load_l. eq_load_r. eq_pures'. eq_store_l. eq_store_r. eq_pures'.
    rewrite !Z_succ_nat.
    pose proof (lz_facts_freshA _ _ _ _ _ _ _ _ _ r s x Hf Hxrs) as Hf'.
    iApply eq_na_close_rule. iFrame "Hclose".
    iSplitL "HuL HuR HlA HlA' HlB HlB' HcA HcA' HnA HnA' HcB HcB' HnB HnB' HhA HhA' HhB HhB' Hts HγT".
    { iNext. iExists (S k), msA, msB, ((length LA, (r, s, x)) :: LA), LB, ((g ^+ x, (r, s, x)) :: MA),
        MB, mT. simpl. iFrame "∗ #". by iPureIntro. }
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
    destruct (dec_signed _) as [[sg dt]|] eqn:Hdec; simpl; last first.
    { eq_pures'. port_none. }
    destruct (dec_signed_ok _ _ _ Hdec) as [Hsg' Hdt]. eq_pures'.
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
    iDestruct "Hc" as %(cb & -> & ->). simpl.
    destruct cb; eq_pures'; last port_none.
    eq_reshape_l (sigm_vk_eq _ _). eq_reshape_r (sigm_vk_eq _ _).
    iApply sigm_vk_eq_refl; first done. eq_pures'.
    (* the invariant stays open until A has signed msg3 *)
    iClear "Hfr". open_lz k1 msA1 msB1 LA1 LB1 MA1 MB1 mT1 Hf1.
    eq_load_l. eq_load_r.
    pose proof Hf1 as (HokA1 & HokB1 & HmsA1 & HmsB1 & HLA1 & HMA1 & HLB1 & HMB1 & HmT1).
    eq_reshape_l (memfn _ _). eq_reshape_r (memfn _ _).
    iApply eq_memfn_ctx; [by apply bytes_msg_ok|done|].
    simpl. case_bool_decide as Hin; eq_pures'; last (close_lz; port_none).
    (* B signed it, so it is a msg2 *)
    destruct (HmsB1 _ Hin) as (x' & y & ->).
    eq_reshape_l (unmarshal_msg2 _). eq_reshape_r (unmarshal_msg2 _).
    iApply unmarshal_msg2_eq; first done. rewrite dec_enc_msg2. simpl. eq_pures'.
    case_bool_decide as Hxx; eq_pures'; last (close_lz; port_none).
    subst x'.
    (* the shared secret: a value on the left, a thunk on the right *)
    eq_load_l. eq_load_r. eq_pures'. eq_load_l. eq_load_r. eq_pures'.
    eq_reshape_l (itbl _ _ _). iApply eq_itbl_l; first apply closed_fAl.
    eq_reshape_r (itbl _ _ _). iApply eq_itbl_r; first apply closed_fAr.
    destruct (ilookup LA1 (length LA)) as [[[r1 s1] x1]|] eqn:Hlk; simpl; eq_pures'.
    1: eq_reshape_l (gtbl _ _ _).
    1: iApply eq_gtbl_l; first apply closed_gBl.
    1: eq_reshape_r (gtbl _ _ _).
    1: iApply eq_gtbl_r; first apply closed_gBr.
    1: destruct (glookup MB1 y) as [[[[[t u] y1] α] tc]|] eqn:Hlky; simpl; eq_pures'.
    (* both sessions known: the secret of the tables *)
    1: pose proof (HLA1 _ _ _ _ (ilookup_in _ _ _ Hlk)) as Hx1.
    1: destruct (HMB1 _ _ (glookup_in _ _ _ Hlky)) as [j Hj].
    1: pose proof (HLB1 _ _ _ _ _ _ Hj) as Hy1.
    1: iDestruct (big_sepL_elem_of _ _ _ Hj with "Hfr") as "#Hj".
    1: do 4 (rewrite ?int_mul_nat; eq_pures').
    (* the rest of the session, alike in the three cases *)
    all: (
    eq_reshape_l (marshal_msg3 _); eq_reshape_r (marshal_msg3 _);
    iApply (marshal_msg3_eq (0%Z, 1%Z, g ^+ x, y)%g); simpl; eq_pures';
    eq_load_l; eq_load_r; eq_pures'; eq_store_l; eq_store_r;
    iApply eq_na_close_rule; iFrame "Hclose";
    iSplitL "HuL HuR HlA HlA' HlB HlB' HcA HcA' HnA HnA' HcB HcB' HnB HnB' HhA HhA' HhB HhB' Hts HγT";
    [iNext; iExists k1, (enc_msg3 (0%Z, 1%Z, g ^+ x, y)%g :: msA1), msB1, LA1, LB1, MA1, MB1, mT1;
     iFrame "∗ #"; iPureIntro; by apply lz_facts_signA|];
    eq_pures';
    eq_reshape_l (sigm_sign _); eq_reshape_r (sigm_sign _);
    iApply (eq_call_lib θ SKm (MSGm → SGm)%T emp%I with "Hsg [] [//]"); try (intros; apply _);
    [by iEval (rewrite (eq_gnd _))|];
    iIntros "!>" (fl fr) "#Hf _"; simpl;
    eq_reshape_l (fl _); eq_reshape_r (fr _);
    iApply (eq_call_lib θ MSGm SGm emp%I with "Hf [] [//]"); try (intros; apply _);
    [iEval (rewrite (eq_gnd _)); iPureIntro; split; [done|apply bytes_msg_ok, enc_msg3_ok]|];
    iIntros "!>" (sl sr) "Hs _"; iEval (rewrite (eq_gnd _)) in "Hs"; iDestruct "Hs" as %[<- Hsig3];
    simpl;
    eq_reshape_l (attach _ _); eq_reshape_r (attach _ _);
    iApply attach_eq; [done|apply enc_msg3_ok|]; eq_pures';
    eq_reshape_l (sAl _); eq_reshape_r (sAr _);
    iApply (eq_call_net θ Bytes 𝟙%T emp%I with "HsA [] [//]"); try (intros; apply _);
    [iApply eq_bytes; apply enc_signed_ok; [done|apply enc_msg3_ok]|];
    iIntros "!>" (??) "Hu _"; iEval (rewrite eq_lift_unit) in "Hu"; iDestruct "Hu" as %[-> ->];
    eq_pures').
    (* the output: [QBF] reads the responder's t *)
    - force_r.
      all: rewrite ?int_mul_nat; eq_pures'; iApply eq_value; iModIntro; iEval (rewrite eq_lift_option);
        iRight; iExists _, _; iSplit; [done|]; iApply eq_group_val.
      all: by rewrite (lz_key_g a b c d r1 s1 t u x1 y1).
    - iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
      iRight. iExists _, _. iSplit; first done. by iApply eq_group_val.
    - iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
      iRight. iExists _, _. iSplit; first done. by iApply eq_group_val.
  Qed.
  Lemma portB_lz θ (q a b c d : nat)
      (uL uR lA lA' lB lB' cA nA hA cB nB hB cA' nA' hA' cB' nB' hB' : loc) γT (skB vkA : val) :
    sigm_sk_ok skB → sigm_vk_ok vkA → g ^+ d = (g ^+ (a * b))^-1 * g ^+ c →
    ⊢ eq_na_inv NL (lz_inv a b uL uR lA lA' lB lB' cA nA hA cB nB hB cA' nA' hA' cB' nB' hB' γT) -∗
      ⟪ KEPortM θ ⟫
        (port_start uL q (roleB_port (lib_fn
           (rr_libv (vgval (g ^+ a)) (vgval (g ^+ b)) (vgval (g ^+ c)) cB nB hB hA
              (vgval (g ^+ b)) false)
           (sig_part lB lA skB vkA) msg_part)))
        (port_startF uR q (roleB_port (lib_fn
           (lz_libv (vgval (g ^+ d)) lz_freshB cB' nB' hB' hA' false)
           (sig_part lB' lA' skB vkA) msg_part))).
  Proof.
    intros HskB HvkA Hd. iIntros "#Hinv".
    iPoseProof (val_typed_eq _ _ sigm_verify_typed) as "#Hvf".
    iPoseProof (val_typed_eq _ _ sigm_sign_typed) as "#Hsg".
    rewrite /KEPortM. iEval (rewrite eq_lift_mbang /=). iModIntro.
    iApply eq_lift_arr. iIntros (nl nr) "Hn".
    rewrite /NetP. iEval (rewrite eq_lift_prod) in "Hn".
    iDestruct "Hn" as (sBl sBr rBl rBr) "(-> & -> & #HsB & #HrB)".
    rewrite /port_start /port_startF. eq_pures'.
    (* the bound *)
    open_lz k msA msB LA LB MA MB mT Hf.
    eq_load_l. eq_load_r. eq_pures'.
    destruct (decide (k < q)%nat) as [Hkq|Hkq]; last first.
    { rewrite bool_decide_eq_false_2; last lia. eq_pures'. close_lz. port_none. }
    rewrite bool_decide_eq_true_2; last lia. eq_pures'.
    eq_store_l. eq_store_r. eq_pures'.
    rewrite !Z_succ_nat. close_lz. iClear "Hfr". clear Hf.
    rewrite /roleB_port /lib_fn /RESPONDER /rr_libv /lz_libv /sig_part /msg_part /sign_fn
      /open_fn /signI /verifyI /rr_fresh /rr_half /rr_secret /rr_key /lz_freshB /lz_half
      /lz_secret /lz_key.
    eq_pures'.
    (* recv_msg1 *)
    eq_reshape_l (rBl _). eq_reshape_r (rBr _).
    iApply (eq_call_net θ 𝟙%T Bytes emp%I with "HrB [] [//]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hb _". iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb1].
    eq_pures'.
    eq_reshape_l (unmarshal_msg1 _). eq_reshape_r (unmarshal_msg1 _).
    iApply unmarshal_msg1_eq; first done.
    destruct (dec_msg1 _) as [x|] eqn:Hdm1; simpl; last first.
    { eq_pures'. port_none. }
    eq_pures'.
    (* create_nonce: the session's index; t on the right's tape; u coupled with y *)
    open_lz k1 msA1 msB1 LA1 LB1 MA1 MB1 mT1 Hf1.
    eq_load_l. eq_load_r. eq_pures'. eq_store_l. eq_store_r. eq_pures'.
    eq_reshape_r (alloc _)%E. iApply eq_alloctape_r. iIntros (α) "Hα". eq_pures_r.
    eq_alloc_r tc as "Htc". eq_pures_r.
    eq_reshape_l (rand _)%E. iApply (eq_couple_rand_tape _ _ _ α); first done.
    iFrame "Hα". iIntros (t Ht) "Hα". simpl. eq_pures'.
    eq_reshape_l (rand _)%E. eq_reshape_r (rand _)%E.
    iApply (eq_couple_rand_rand_bij _ _ (add_coupling_nat ((g ^+ b) ^+ t))).
    { intros. by apply add_coupling_nat_bound. }
    iIntros (u Hu). simpl. eq_pures'.
    eq_load_l. eq_load_r. eq_pures'. eq_store_l. eq_store_r. eq_pures'.
    (* dh_exp: the half key, registered *)
    eq_load_l. eq_load_r. eq_pures'. rewrite bool_decide_true //. eq_pures'.
    assert (g ^+ (add_coupling_nat ((g ^+ b) ^+ t) u) = (g ^+ b) ^+ t * g ^+ u) as Hytu.
    { apply add_coupling_nat_mult. lia. }
    set (y := add_coupling_nat ((g ^+ b) ^+ t) u) in *.
    rewrite -Hytu.
    eq_load_l. eq_load_r. eq_pures'. eq_store_l. eq_store_r. eq_pures'.
    iMod (gm_insert_D γT mT1 (nkey (length LB1)) (tval (t, u, y, α, tc)) with "HγT")
      as "[HγT #Hj]".
    { by eapply lz_facts_fresh_none. }
    pose proof (lz_facts_freshB _ _ _ _ _ _ _ _ _ t u y α tc Hf1 Hytu) as Hf1'.
    iAssert (tst (length LB1, (t, u, y, α, tc))) with "[Htc Hα]" as "Hst".
    { rewrite /tst /tstate. iLeft. iFrame. }
    iAssert (tfrag γT (length LB1, (t, u, y, α, tc))) as "#Hj'".
    { rewrite /tfrag /=. iExact "Hj". }
    rewrite !Z_succ_nat.
    (* dh_shared_secret: a value on the left, a thunk on the right *)
    eq_load_l. eq_load_r. eq_pures'. eq_load_l. eq_load_r. eq_pures'.
    rewrite bool_decide_true //. eq_pures'.
    eq_reshape_l (gtbl _ _ _). iApply eq_gtbl_l; first apply closed_gAl.
    eq_reshape_r (gtbl _ _ _). iApply eq_gtbl_r; first apply closed_gAr.
    pose proof Hf1 as (_ & _ & _ & _ & _ & HMA1 & _).
    destruct (glookup MA1 x) as [[[r s] x1]|] eqn:Hlkx; simpl; eq_pures'.
    1: pose proof (HMA1 _ _ _ _ (glookup_in _ _ _ Hlkx)) as Hx1.
    1: do 4 (rewrite ?int_mul_nat; eq_pures').
    (* the rest of the session, alike in the two cases *)
    all: (
    eq_reshape_l (marshal_msg2 _); eq_reshape_r (marshal_msg2 _);
    iApply (marshal_msg2_eq (0%Z, 1%Z, x, g ^+ y)%g); simpl; eq_pures';
    eq_load_l; eq_load_r; eq_pures'; eq_store_l; eq_store_r;
    iApply eq_na_close_rule; iFrame "Hclose";
    iSplitL "HuL HuR HlA HlA' HlB HlB' HcA HcA' HnA HnA' HcB HcB' HnB HnB' HhA HhA' HhB HhB' Hts Hst HγT";
    [iNext; iExists k1, msA1, (enc_msg2 (0%Z, 1%Z, x, g ^+ y)%g :: msB1), LA1,
       ((length LB1, (t, u, y, α, tc)) :: LB1), MA1, ((g ^+ y, (t, u, y, α, tc)) :: MB1),
       (<[nkey (length LB1) := tval (t, u, y, α, tc)]> mT1);
     rewrite !big_sepL_cons; cbn [length];
     iFrame "∗ #"; iPureIntro; by apply lz_facts_signB|];
    clear Hf1';
    eq_pures';
    eq_reshape_l (sigm_sign _); eq_reshape_r (sigm_sign _);
    iApply (eq_call_lib θ SKm (MSGm → SGm)%T emp%I with "Hsg [] [//]"); try (intros; apply _);
    [by iEval (rewrite (eq_gnd _))|];
    iIntros "!>" (fl fr) "#Hf _"; simpl;
    eq_reshape_l (fl _); eq_reshape_r (fr _);
    iApply (eq_call_lib θ MSGm SGm emp%I with "Hf [] [//]"); try (intros; apply _);
    [iEval (rewrite (eq_gnd _)); iPureIntro; split; [done|apply bytes_msg_ok, enc_msg2_ok]|];
    iIntros "!>" (sl sr) "Hs _"; iEval (rewrite (eq_gnd _)) in "Hs"; iDestruct "Hs" as %[<- Hsig2];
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
    destruct (dec_signed _) as [[sg dt]|] eqn:Hdec; simpl; [|eq_pures'; port_none];
    destruct (dec_signed_ok _ _ _ Hdec) as [Hsg' Hdt]; eq_pures';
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
    iDestruct "Hc" as %(cb & -> & ->); simpl;
    destruct cb; eq_pures'; [|port_none];
    eq_reshape_l (sigm_vk_eq _ _); eq_reshape_r (sigm_vk_eq _ _);
    iApply sigm_vk_eq_refl; [done|]; eq_pures';
    (* A's set *)
    iClear "Hfr"; open_lz k2 msA2 msB2 LA2 LB2 MA2 MB2 mT2 Hf2;
    eq_load_l; eq_load_r;
    pose proof Hf2 as (HokA2 & _ & HmsA2 & _);
    close_lz;
    eq_reshape_l (memfn _ _); eq_reshape_r (memfn _ _);
    iApply eq_memfn_ctx; [by apply bytes_msg_ok|done|];
    simpl; case_bool_decide as Hin; eq_pures'; [|port_none];
    destruct (HmsA2 _ Hin) as (x' & y' & ->);
    eq_reshape_l (unmarshal_msg3 _); eq_reshape_r (unmarshal_msg3 _);
    iApply unmarshal_msg3_eq; [done|]; rewrite dec_enc_msg3; simpl; eq_pures';
    case_bool_decide as Hxa; eq_pures'; [|port_none];
    case_bool_decide as Hya; eq_pures'; [|port_none]).
    (* the output: [QBF] reads the session's own t *)
    - force_r.
      all: rewrite ?int_mul_nat; eq_pures'; iApply eq_value; iModIntro; iEval (rewrite eq_lift_option);
        iRight; iExists _, _; iSplit; [done|]; iApply eq_group_val.
      all: by rewrite (lz_key_g a b c d r s t u x1 y).
    - iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
      iRight. iExists _, _. iSplit; first done. by iApply eq_group_val.
  Qed.

  Lemma world_step_lz (q : nat) :
    ⊢ ⟪ ModA SDHAdvM KEPortsM ⟫
      (QB q ⊳ WORLD_M (DH_LIB_rr DH_rand) (SIG_LIB SIGM_ideal SIGM_ideal))%md
      (H1_Q q).
  Proof.
    rewrite /ModA /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    rewrite eq_lift_mbang /=.
    iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /SDHAdvM /IProd /NoAdv /VKPub.
    iEval (rewrite eq_lift_prod) in "Hadv". iDestruct "Hadv" as (?? ??) "(-> & -> & Hu1 & Hpub)".
    iEval (rewrite eq_lift_prod) in "Hpub". iDestruct "Hpub" as (pl pr ??) "(-> & -> & #Hpub & Hu2)".
    iEval (rewrite eq_lift_unit) in "Hu1". iDestruct "Hu1" as %[-> ->].
    iEval (rewrite eq_lift_unit) in "Hu2". iDestruct "Hu2" as %[-> ->].
    rewrite /H1_Q /WORLD_M /comp_op /tens_op /DH_LIB_lz /DH_LIB_rr /DH_LIB_rr_body /DH_rand /sample.
    eq_pures'.
    (* the triple on the left; its c coupled with the right's d *)
    eq_reshape_l (rand _)%E. iApply eq_randU_l. iIntros (a Ha). simpl. eq_pures'.
    eq_reshape_l (rand _)%E. iApply eq_randU_l. iIntros (b Hb). simpl. eq_pures'.
    eq_reshape_l (rand _)%E. eq_reshape_r (rand _)%E.
    iApply (eq_couple_rand_rand_bij _ _ (add_coupling_nat ((g ^+ (a * b))^-1))).
    { intros. by apply add_coupling_nat_bound. }
    iIntros (c Hc). simpl. eq_pures'.
    assert (g ^+ (add_coupling_nat ((g ^+ (a * b))^-1) c) = (g ^+ (a * b))^-1 * g ^+ c) as Hd.
    { apply add_coupling_nat_mult. lia. }
    set (d := add_coupling_nat ((g ^+ (a * b))^-1) c) in *.
    eq_alloc_l cA as "HcA". eq_alloc_r cA' as "HcA'". eq_pures'.
    eq_alloc_l cB as "HcB". eq_alloc_r cB' as "HcB'". eq_pures'.
    eq_alloc_l nA as "HnA". eq_alloc_r nA' as "HnA'". eq_pures'.
    eq_alloc_l nB as "HnB". eq_alloc_r nB' as "HnB'". eq_pures'.
    eq_alloc_l hA as "HhA". eq_alloc_r hA' as "HhA'". eq_pures'.
    eq_alloc_l hB as "HhB". eq_alloc_r hB' as "HhB'". eq_pures'.
    (* the signature library *)
    rewrite /SIG_LIB /SIG_LIB_body /SIGM_ideal. eq_pures'.
    iPoseProof (val_typed_eq _ _ sigm_keygen_typed) as "#Hkg".
    iCombine "HcA HcB HnA HnB HhA HhB HcA' HcB' HnA' HnB' HhA' HhB'" as "Hall".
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
    iDestruct "Hall" as
      "[[[HcA [HcB [HnA [HnB [HhA [HhB [HcA' [HcB' [HnA' [HnB' [HhA' HhB']]]]]]]]]]] [HlA HlA']] [HlB HlB']]".
    rewrite /MSG_LIB /WIRING_M /ROLES_M /QB /QBF. eq_pures'.
    eq_alloc_l uL as "HuL". eq_alloc_r uR as "HuR". eq_pures'.
    (* the ghost state and the invariant *)
    iMod (ghost_map_alloc_empty (K:=loc) (V:=val)) as (γT) "HγT".
    iApply (eq_na_alloc (lz_inv a b uL uR lA lA' lB lB' cA nA hA cB nB hB cA' nA' hA' cB' nB' hB' γT) NL).
    iSplitR "".
    { iNext. iExists 0%nat, [], [], [], [], [], [], ∅. simpl. iFrame.
      iPureIntro. rewrite /lz_facts. split_and!; try constructor.
      all: try (by intros ? ?%elem_of_nil); try (by intros ?? ?%elem_of_nil).
      all: try (by intros ???? ?%elem_of_nil); try (by intros ?????? ?%elem_of_nil).
      by intros ??; rewrite lookup_empty. }
    iIntros "#Hinv".
    iApply eq_value. iModIntro. rewrite /KEPortsM /IProd. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplit.
    - iApply (portA_lz with "Hinv"); done.
    - iApply (portB_lz with "Hinv"); done.
  Qed.
End lz_left.
