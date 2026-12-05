(* Step 7 of the signed DHKE's proof (sdhke.v): the world on a random
   DDH triple is the ideal world.  Four exact steps, with
   S := SIG_LIB SIGM_ideal SIGM_ideal:

        WORLD (DH_LIB_ddh DH_rand) S
     7a ≈ WORLD DH_LIB_ddh_lazy S
            library step  ⊢ ⟪ Mod NoAdv DHLibs ⟫ (DH_LIB_ddh DH_rand) DH_LIB_ddh_lazy
     7d ≈ F_KE_OPT_tape ⊳ (DUMMY_KE ⊳ WORLD DH_LIB_tape S)
            whole world
     7c ≈ F_KE_OPT_tape ⊳ (DUMMY_KE ⊳ WORLD DH_LIB_real S)
            step 4 again, by the typings
     7b ≈ F_KE_OPT ⊳ (DUMMY_KE ⊳ WORLD DH_LIB_real S)  = IDEAL_SDH
            ⊢ ⟪ Mod KEAdv KEPorts ⟫ F_KE_OPT F_KE_OPT_tape

   The left samples c when the world is built; the ideal functionality
   samples the key when the initiator starts, after the whole world is
   built.  A tape on each side lets the two meet: [DH_LIB_ddh_lazy]
   reads c from a tape on first use, [F_KE_OPT_tape] reads the key from
   a tape when the initiator starts, and the whole-world step couples
   the two tapes once both worlds are built. *)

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
From clutch.prob_eff_lang.probblaze.examples.dhke Require Import dhke_def.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules sig sigm sdhke sdhke_typing sdhke_lib_steps sdhke_world_steps.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".

(* ------------------------------------------------------------------ *)
(* The proof devices.                                                  *)
(* ------------------------------------------------------------------ *)

Section defs.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  #[local] Notation n := (S n'').

  (* The DDH library with a and b sampled when it is built, and c read
     from a tape on first use and kept. *)
  Definition DH_LIB_ddh_lazy : val :=
    λ: <>,
      let: "a" := rand #n in
      let: "b" := rand #n in
      let: "γ" := alloc #n in
      let: "cr" := ref NONE in
      let: "ga" := g^"a" in
      let: "gb" := g^"b" in
      let: "gc" := (λ: <>,
        match: !"cr" with
          NONE => let: "v" := g^(rand("γ") #n) in "cr" <- SOME "v";; "v"
        | SOME "v" => "v"
        end) in
      ((λ: <>, #0, λ: <>, "ga", λ: <> "h", if: veq "h" "gb" then "gc" #()%V else "h"),
       (λ: <>, #0, λ: <>, "gb", λ: <> "h", if: veq "h" "ga" then "gc" #()%V else "h")).

  (* [F_KE_OPT] with its key on a tape made when it is built. *)
  Definition F_KE_OPT_tape : val :=
    λ: "adv",
      let, ("run_a", "run_b") := "adv" in
      let: "γ" := alloc #n in
      let: "kr" := ref NONE in
      (λ: <>,
         let: "key" := g^(rand("γ") #n) in
         "kr" <- SOME "key";;
         if: "run_a" #()%V then SOME "key" else NONE,
       λ: <>,
         if: "run_b" #()%V then !"kr" else NONE).

  (* The values these build. *)
  Definition gcI (γ cr : loc) : val :=
    (λ: <>,
       match: !#cr with
         NONE => let: "v" := g^(rand(#lbl:γ) #n) in #cr <- SOME "v";; "v"
       | SOME "v" => "v"
       end)%V.
  Definition gc_body (γ cr : loc) : expr :=
    (match: !#cr with
       NONE => let: "v" := g^(rand(#lbl:γ) #n) in #cr <- SOME "v";; "v"
     | SOME "v" => "v"
     end)%E.
  Definition dh_lazy (x y : vgG) (γ cr : loc) : val :=
    ((λ: <>, #0)%V, (λ: <>, vgval x)%V,
     (λ: <> "h", if: veq "h" (vgval y) then gcI γ cr #()%V else "h")%V)%V.
  Definition dummy_port (p : val) : val :=
    (λ: <>, match: p #()%V with NONE => #false | SOME <> => #true end)%V.
  Definition FportA (γ kr : loc) (ra : val) : val :=
    (λ: <>,
       let: "key" := g^(rand(#lbl:γ) #n) in
       #kr <- SOME "key";;
       if: ra #()%V then SOME "key" else NONE)%V.
  Definition FportB (kr : loc) (rb : val) : val :=
    (λ: <>, if: rb #()%V then !#kr else NONE)%V.
End defs.

(* ------------------------------------------------------------------ *)
(* The steps.                                                          *)
(* ------------------------------------------------------------------ *)

Section ideal_steps.
  Context `{!probblazeRGS Σ} `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.
  Context `{!WIRE_model} {WS : WIRE_spec} {SS : SIGM_spec}.
  #[local] Notation n := (S n'').
  #[local] Open Scope bi_scope.

  Ltac merge_fill := rewrite ?fill_app /=.
  Ltac port_none :=
    iApply eq_value; iModIntro; iEval (rewrite eq_lift_option); by iLeft.

  (* ---------------------------------------------------------------- *)
  (* Reading c.                                                         *)
  (* ---------------------------------------------------------------- *)

  Definition NC : namespace := nroot .@ "sdhke_c".

  (* c on the tape, or read and kept. *)
  Definition c_inv_l (c : nat) (γ cr : loc) : iPropD Σ :=
    (cr ↦ₗ NONEV ∗ γ ↪ₗN (n; [c])) ∨ cr ↦ₗ SOMEV (vgval (g ^+ c)).
  Definition c_inv_r (c : nat) (γ cr : loc) : iPropD Σ :=
    (cr ↦ᵣ NONEV ∗ γ ↪ᵣN (n; [c])) ∨ cr ↦ᵣ SOMEV (vgval (g ^+ c)).

  Lemma eq_gc_body_l c γ cr K er X R :
    ⊢ eq_na_inv NC (c_inv_l c γ cr) -∗
      EQ fill K (vgval (g ^+ c)) ≈ er <|X|> {{ R }} -∗
      EQ fill K (gc_body γ cr) ≈ er <|X|> {{ R }}.
  Proof.
    iIntros "#Hinv H". rewrite /gc_body.
    iApply (eq_na_open _ _ NC); first done. iFrame "Hinv". iIntros "[>Hc Hclose]".
    iDestruct "Hc" as "[[Hcr Hγ]|Hcr]".
    - eq_load_l. merge_fill. eq_pures_l.
      eq_focus_l (rand(_) _)%E. iApply eq_rand_l. iFrame "Hγ". iIntros "Hγ _". simpl.
      merge_fill. eq_pures'. merge_fill. eq_pures_l. eq_store_l. merge_fill. eq_pures_l.
      iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hcr"; [iNext; by iRight|done].
    - eq_load_l. merge_fill. eq_pures_l.
      iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hcr"; [iNext; by iRight|done].
  Qed.

  Lemma eq_gc_body_r c γ cr K el X R :
    ⊢ eq_na_inv NC (c_inv_r c γ cr) -∗
      EQ el ≈ fill K (vgval (g ^+ c)) <|X|> {{ R }} -∗
      EQ el ≈ fill K (gc_body γ cr) <|X|> {{ R }}.
  Proof.
    iIntros "#Hinv H". rewrite /gc_body.
    iApply (eq_na_open _ _ NC); first done. iFrame "Hinv". iIntros "[>Hc Hclose]".
    iDestruct "Hc" as "[[Hcr Hγ]|Hcr]".
    - eq_load_r. merge_fill. eq_pures_r.
      eq_focus_r (rand(_) _)%E. iApply eq_rand_r. iFrame "Hγ". iIntros "Hγ _". simpl.
      merge_fill. eq_pures'. merge_fill. eq_pures_r. eq_store_r. merge_fill. eq_pures_r.
      iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hcr"; [iNext; by iRight|done].
    - eq_load_r. merge_fill. eq_pures_r.
      iApply eq_na_close_rule. iFrame "Hclose". iSplitL "Hcr"; [iNext; by iRight|done].
  Qed.

  (* The DH library's shared secret on the left: c read if the half key
     is the peer's. *)
  Lemma eq_gc_if_l c γ cr P `{Decision P} (v : val) K er X R :
    ⊢ eq_na_inv NC (c_inv_l c γ cr) -∗
      EQ fill K (Val (if bool_decide P then vgval (g ^+ c) else v)) ≈ er <|X|> {{ R }} -∗
      EQ fill K (if: #(bool_decide P) then gcI γ cr #()%V else Val v)%E ≈ er <|X|> {{ R }}.
  Proof.
    iIntros "#Hinv H". destruct (bool_decide P); eq_pures_l; last done.
    rewrite /gcI. merge_fill. eq_pures_l. by iApply (eq_gc_body_l with "Hinv").
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Step 7a: c lazily, from a tape.                                    *)
  (* ---------------------------------------------------------------- *)

  Lemma eq_dh_lazy_fns c γ cr (x y : vgG) :
    eq_na_inv NC (c_inv_r c γ cr) ⊢
    ⟪ DHLib ⟫ ((λ: <>, #0)%V, (λ: <>, vgval x)%V,
               (λ: <> "h", if: veq "h" (vgval y) then vgval (g ^+ c) else "h")%V)%V
              (dh_lazy x y γ cr).
  Proof.
    iIntros "#Hinv". rewrite /DHLib /dh_lazy.
    iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplitL.
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done). iSplitL.
      - iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hw".
        iEval (rewrite eq_lift_unit) in "Hw". iDestruct "Hw" as %[-> ->]. eq_pures'.
        iApply eq_value. iModIntro. iApply (eq_nonce 0).
      - iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hw".
        iEval (rewrite (eq_gnd _)) in "Hw". iDestruct "Hw" as %[<- [k ->]].
        eq_pures'. iApply eq_value. iModIntro. by iApply eq_group_val. }
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (wl wr) "Hw".
    iEval (rewrite (eq_gnd _)) in "Hw". iDestruct "Hw" as %[<- [k ->]].
    eq_pures'. iApply eq_value. iModIntro.
    iEval (rewrite eq_lift_mbang /=). iModIntro. iApply eq_lift_arr. iIntros (hl hr) "Hh".
    iEval (rewrite eq_lift_group) in "Hh". iDestruct "Hh" as %(h & -> & ->).
    eq_pures'. case_bool_decide; eq_pures'.
    - rewrite /gcI. eq_pures_r.
      iApply (eq_gc_body_r _ _ _ [] with "Hinv"). iApply eq_value. iModIntro. by iApply eq_group_val.
    - iApply eq_value. iModIntro. by iApply eq_group_val.
  Qed.

  Lemma DH_LIB_ddh_lazy_eq :
    ⊢@{iPropD Σ} ⟪ Mod NoAdv DHLibs ⟫ (DH_LIB_ddh DH_rand) DH_LIB_ddh_lazy.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    rewrite /NoAdv. iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /DH_LIB_ddh /DH_LIB_ddh_body /DH_rand /sample /DH_LIB_ddh_lazy. eq_pures'.
    eq_couple_rand_rand. iIntros (a Ha). eq_pures'.
    eq_couple_rand_rand. iIntros (b Hb). eq_pures'.
    (* c: the left's sample goes on the right's tape *)
    eq_reshape_r (alloc _)%E. iApply eq_alloctape_r. iIntros (γ) "Hγ". simpl. eq_pures'.
    eq_reshape_l (rand _)%E. iApply (eq_couple_rand_tape _ _ _ γ); [done|]. iFrame "Hγ".
    iIntros (c Hc) "Hγ". simpl. eq_pures'.
    eq_alloc_r cr as "Hcr". eq_pures'.
    iApply (eq_na_alloc (c_inv_r c γ cr) NC).
    iSplitL "Hcr Hγ"; first (iNext; iLeft; iFrame). iIntros "#Hinv".
    iApply eq_value. iModIntro. rewrite /DHLibs. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done).
    iSplitL; iApply (eq_dh_lazy_fns with "Hinv").
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Step 7b: the ideal functionality's key on a tape.                  *)
  (* ---------------------------------------------------------------- *)

  Lemma F_KE_OPT_tape_step_eq : ⊢@{iPropD Σ} ⟪ Mod KEAdv KEPorts ⟫ F_KE_OPT F_KE_OPT_tape.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /KEAdv. iEval (rewrite eq_lift_prod) in "Hadv".
    iDestruct "Hadv" as (ral rar rbl rbr) "(-> & -> & Hra & Hrb)".
    rewrite /F_KE_OPT /F_KE_OPT_tape. eq_pures_l. eq_alloc_l kr as "Hkr". eq_pures_l.
    eq_pures_r. eq_reshape_r (alloc _)%E. iApply eq_alloctape_r. iIntros (γ) "Hγ". simpl.
    eq_pures_r. eq_alloc_r kr' as "Hkr'". eq_pures_r.
    iApply (eq_na_alloc (box_rel_gen gelt kr kr') NKE).
    iSplitL "Hkr Hkr'"; first (iNext; iLeft; iFrame). iIntros "#Hinv".
    iAssert (⎡(¡ θ)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hρ"; first by iApply row_le_refl.
    iApply eq_value. iModIntro. rewrite /KEPorts /IProd. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitL "Hra Hγ".
    - (* the initiator: the left's sample goes on the tape, the tape is read *)
      rewrite /KEPort. iApply eq_lift_arr. iIntros (ul ur) "Hu".
      iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->]. eq_pures'.
      eq_reshape_l (rand _)%E. iApply (eq_couple_rand_tape _ _ _ γ); [done|]. iFrame "Hγ".
      iIntros (k Hk) "Hγ". simpl.
      eq_reshape_r (rand(_) _)%E. iApply eq_rand_r. iFrame "Hγ". iIntros "_ _". simpl.
      eq_pures'.
      eq_reshape_l (Store _ _). eq_reshape_r (Store _ _).
      iApply (eq_na_store_box with "Hinv"); first by eexists. eq_pures'.
      eq_reshape_l (ral _). eq_reshape_r (rar _).
      iApply (eq_call_frame_aff θ (¡ θ)%R 𝟙%T 𝔹%T emp%I with "Hρ Hra [] []");
        try (intros; apply _); [by iEval (rewrite eq_lift_unit)|done|].
      iIntros "!>" (bl br) "Hb _". iEval (rewrite eq_lift_bool) in "Hb".
      iDestruct "Hb" as %(b & -> & ->).
      destruct b; eq_pures'; iApply eq_value; iModIntro; iEval (rewrite eq_lift_option).
      + iRight. iExists _, _. iSplit; first done. by iApply eq_group_val.
      + by iLeft.
    - rewrite /KEPort. iApply eq_lift_arr. iIntros (ul ur) "Hu".
      iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->]. eq_pures'.
      eq_reshape_l (rbl _). eq_reshape_r (rbr _).
      iApply (eq_call_frame_aff θ (¡ θ)%R 𝟙%T 𝔹%T emp%I with "Hρ Hrb [] []");
        try (intros; apply _); [by iEval (rewrite eq_lift_unit)|done|].
      iIntros "!>" (bl br) "Hb _". iEval (rewrite eq_lift_bool) in "Hb".
      iDestruct "Hb" as %(b & -> & ->).
      destruct b; eq_pures'.
      + eq_reshape_l (Load _). eq_reshape_r (Load _).
        iApply (eq_na_load_box with "Hinv"). iIntros (w) "%Hw".
        iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
        destruct Hw as [->|(x & (y & ->) & ->)].
        * by iLeft.
        * iRight. iExists _, _. iSplit; first done. by iApply eq_group_val.
      + iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). by iLeft.
  Qed.

  (* [F_KE_OPT_tape] against itself, for step 7c. *)
  Lemma F_KE_OPT_tape_eq : ⊢@{iPropD Σ} ⟪ Mod KEAdv KEPorts ⟫ F_KE_OPT_tape F_KE_OPT_tape.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /KEAdv. iEval (rewrite eq_lift_prod) in "Hadv".
    iDestruct "Hadv" as (ral rar rbl rbr) "(-> & -> & Hra & Hrb)".
    rewrite /F_KE_OPT_tape. eq_pures'.
    eq_reshape_l (alloc _)%E. iApply eq_alloctape_l. iIntros (γ) "Hγ". simpl.
    eq_reshape_r (alloc _)%E. iApply eq_alloctape_r. iIntros (γ') "Hγ'". simpl. eq_pures'.
    eq_alloc_l kr as "Hkr". eq_alloc_r kr' as "Hkr'". eq_pures'.
    iApply (eq_na_alloc (box_rel_gen gelt kr kr') NKE).
    iSplitL "Hkr Hkr'"; first (iNext; iLeft; iFrame). iIntros "#Hinv".
    iAssert (⎡(¡ θ)%R ≤ᵣ (¡ θ)%R⎤)%I as "#Hρ"; first by iApply row_le_refl.
    iApply eq_value. iModIntro. rewrite /KEPorts /IProd. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iSplitL "Hra Hγ Hγ'".
    - rewrite /KEPort. iApply eq_lift_arr. iIntros (ul ur) "Hu".
      iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->]. eq_pures'.
      iApply (eq_couple_tapes _ n _ _ _ _ γ γ' [] []). iFrame "Hγ Hγ'".
      iIntros (k) "[Hγ Hγ']". simpl.
      eq_reshape_l (rand(_) _)%E. iApply eq_rand_l. iFrame "Hγ". iIntros "_ _". simpl.
      eq_reshape_r (rand(_) _)%E. iApply eq_rand_r. iFrame "Hγ'". iIntros "_ _". simpl.
      eq_pures'.
      eq_reshape_l (Store _ _). eq_reshape_r (Store _ _).
      iApply (eq_na_store_box with "Hinv"); first by eexists. eq_pures'.
      eq_reshape_l (ral _). eq_reshape_r (rar _).
      iApply (eq_call_frame_aff θ (¡ θ)%R 𝟙%T 𝔹%T emp%I with "Hρ Hra [] []");
        try (intros; apply _); [by iEval (rewrite eq_lift_unit)|done|].
      iIntros "!>" (bl br) "Hb _". iEval (rewrite eq_lift_bool) in "Hb".
      iDestruct "Hb" as %(b & -> & ->).
      destruct b; eq_pures'; iApply eq_value; iModIntro; iEval (rewrite eq_lift_option).
      + iRight. iExists _, _. iSplit; first done. by iApply eq_group_val.
      + by iLeft.
    - rewrite /KEPort. iApply eq_lift_arr. iIntros (ul ur) "Hu".
      iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->]. eq_pures'.
      eq_reshape_l (rbl _). eq_reshape_r (rbr _).
      iApply (eq_call_frame_aff θ (¡ θ)%R 𝟙%T 𝔹%T emp%I with "Hρ Hrb [] []");
        try (intros; apply _); [by iEval (rewrite eq_lift_unit)|done|].
      iIntros "!>" (bl br) "Hb _". iEval (rewrite eq_lift_bool) in "Hb".
      iDestruct "Hb" as %(b & -> & ->).
      destruct b; eq_pures'.
      + eq_reshape_l (Load _). eq_reshape_r (Load _).
        iApply (eq_na_load_box with "Hinv"). iIntros (w) "%Hw".
        iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
        destruct Hw as [->|(x & (y & ->) & ->)].
        * by iLeft.
        * iRight. iExists _, _. iSplit; first done. by iApply eq_group_val.
      + iApply eq_value. iModIntro. iEval (rewrite eq_lift_option). by iLeft.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Step 7d: the whole world.                                          *)
  (* ---------------------------------------------------------------- *)

  (* A's signed set; once it is not empty, the functionality's key is
     stored (the initiator stores it before it runs). *)
  Definition sig_inv_kr (P : val → Prop) (l l' : loc) (Q : iPropD Σ) : iPropD Σ :=
    ∃ ms, ⌜Forall sigm_msg_ok ms ∧ Forall P ms⌝ ∗ l ↦ₗ memfn ms ∗ l' ↦ᵣ memfn ms ∗
          (⌜ms = []⌝ ∨ Q).
  Definition kr_set (kr : loc) (c : nat) : iPropD Σ := kr ↦ᵣ□ SOMEV (vgval (g ^+ c)).

  (* What a role's port becomes, once the functionality is built around
     the right one and c is known. *)
  Definition portA7 θ (a : nat) (γ cr lA lA' : loc) (pl pr : val) : iPropD Σ :=
    ∀ (c : nat) (γ' kr : loc),
      eq_na_inv (NW .@ "A") (sig_inv_kr (signedA (g ^+ a)) lA lA' (kr_set kr c)) -∗
      eq_na_inv NC (c_inv_l c γ cr) -∗
      γ' ↪ᵣN (n; [c]) -∗ kr ↦ᵣ NONEV -∗
      ⟪ KEPort θ ⟫ pl (FportA γ' kr (dummy_port pr)).
  Definition portB7 θ (a : nat) (γ cr lA lA' : loc) (pl pr : val) : iPropD Σ :=
    ∀ (c : nat) (kr : loc),
      eq_na_inv (NW .@ "A") (sig_inv_kr (signedA (g ^+ a)) lA lA' (kr_set kr c)) -∗
      eq_na_inv NC (c_inv_l c γ cr) -∗
      ⟪ KEPort θ ⟫ pl (FportB kr (dummy_port pr)).

  Lemma init_port7 θ (α : loc) (a b : nat) (γ cr lA lA' lB lB' : loc)
      (skA vkB sAl sAr rAl rAr : val) Kl Kr X R :
    sigm_sk_ok skA → sigm_vk_ok vkB →
    ⊢ □ ⟪ Bytes -{ θ }-> 𝟙 ⟫ sAl sAr -∗ □ ⟪ 𝟙 -{ θ }-> Bytes ⟫ rAl rAr -∗
      eq_na_inv (NW .@ "B") (sig_inv (signedB (g ^+ b)) lB lB') -∗
      α ↪ᵣN (n; [a]) -∗
      (∀ pl pr, portA7 θ a γ cr lA lA' pl pr -∗ EQ fill Kl (Val pl) ≈ fill Kr (Val pr) <|X|> {{ R }}) -∗
      EQ INITIATOR (plib (dh_lazy (g ^+ a) (g ^+ b) γ cr) (sig_part lA lB skA vkB) sAl rAl)
       ≈ INITIATOR (plib (dh_tape α) (sig_part lA' lB' skA vkB) sAr rAr)
       <|(⊥ : iLblThy Σ)|> {{ λ vl vr, EQ fill Kl (Val vl) ≈ fill Kr (Val vr) <|X|> {{ R }} }}.
  Proof.
    intros HskA HvkB. iIntros "#HsA #HrA #HinvB Hα Hk".
    iPoseProof (val_typed_eq _ _ sigm_verify_typed) as "#Hvf".
    iPoseProof (val_typed_eq _ _ sigm_sign_typed) as "#Hsg".
    rewrite /INITIATOR /plib /dh_lazy /dh_tape /sig_part /msg_part /sign_fn /open_fn
      /signI /verifyI.
    eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. iApply "Hk".
    iIntros (c γ' kr) "#HinvA #HinvC Hγ' Hkr".
    rewrite /KEPort /FportA /dummy_port. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->]. eq_pures'.
    (* F samples the key and stores it; then the right role samples a. *)
    eq_reshape_r (rand(_) _)%E. iApply eq_rand_r. iFrame "Hγ'". iIntros "_ _". simpl.
    eq_pures'. eq_store_r. iMod (eq_pt_r_persist with "Hkr") as "#Hkr". eq_pures'.
    eq_reshape_r (rand(_) _)%E. iApply eq_rand_r. iFrame "Hα". iIntros "_ _". simpl.
    eq_pures'.
    (* msg1 *)
    eq_reshape_l (marshal_msg1 _). eq_reshape_r (marshal_msg1 _).
    iApply marshal_msg1_eq. eq_pures'.
    eq_reshape_l (sAl _). eq_reshape_r (sAr _).
    iApply (eq_call_net θ Bytes 𝟙%T emp%I with "HsA [] [//]"); try (intros; apply _).
    { iApply eq_bytes. apply enc_msg1_ok. }
    iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu".
    iDestruct "Hu" as %[-> ->]. eq_pures'.
    (* msg2 *)
    eq_reshape_l (rAl _). eq_reshape_r (rAr _).
    iApply (eq_call_net θ 𝟙%T Bytes emp%I with "HrA [] [//]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hb _". iEval (rewrite (eq_gnd _)) in "Hb".
    iDestruct "Hb" as %[<- Hb2]. eq_pures'.
    eq_reshape_l (detach _). eq_reshape_r (detach _).
    iApply detach_eq; first done.
    destruct (dec_signed _) as [[sg d]|] eqn:Hdec; simpl; last first.
    { eq_pures'. port_none. }
    destruct (dec_signed_ok _ _ _ Hdec) as [Hsg' Hd]. eq_pures'.
    eq_reshape_l (sigm_verify _). eq_reshape_r (sigm_verify _).
    iApply (eq_call_lib θ VKm (MSGm → SGm → 𝔹)%T emp%I with "Hvf [] [//]");
      try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (f1l f1r) "#Hf1 _". simpl.
    eq_reshape_l (f1l _). eq_reshape_r (f1r _).
    iApply (eq_call_lib θ MSGm (SGm → 𝔹)%T emp%I with "Hf1 [] [//]");
      try (intros; apply _).
    { iEval (rewrite (eq_gnd _)). iPureIntro. split; first done. by apply bytes_msg_ok. }
    iIntros "!>" (f2l f2r) "#Hf2 _". simpl.
    eq_reshape_l (f2l _). eq_reshape_r (f2r _).
    iApply (eq_call_lib θ SGm 𝔹 emp%I with "Hf2 [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (cl cr') "Hc _". iEval (rewrite eq_lift_bool) in "Hc".
    iDestruct "Hc" as %(cb & -> & ->). simpl.
    destruct cb; eq_pures'; last port_none.
    eq_reshape_l (sigm_vk_eq _ _). eq_reshape_r (sigm_vk_eq _ _).
    iApply sigm_vk_eq_refl; first done. eq_pures'.
    iApply (eq_na_open _ _ (NW .@ "B")); first done. iFrame "HinvB".
    iIntros "[>H Hclose]". iDestruct "H" as (ms [Hms HmsB]) "[Hl Hl']".
    eq_load_l. eq_load_r.
    iApply eq_na_close_rule. iFrame "Hclose".
    iSplitL "Hl Hl'"; first (iNext; iExists ms; by iFrame).
    eq_reshape_l (memfn _ _). eq_reshape_r (memfn _ _).
    iApply eq_bind_nil. iApply eq_memfn; [by apply bytes_msg_ok|done|].
    iApply eq_value. iModIntro. simpl.
    case_bool_decide as Hin; eq_pures'; last port_none.
    rewrite Forall_forall in HmsB. destruct (HmsB _ Hin) as [x ->].
    eq_reshape_l (unmarshal_msg2 _). eq_reshape_r (unmarshal_msg2 _).
    iApply unmarshal_msg2_eq; first done. rewrite dec_enc_msg2. simpl. eq_pures'.
    case_bool_decide; eq_pures'; last port_none. subst x. eq_pures'.
    (* The left shared secret is g^c, read through the lazy closure. *)
    eq_reshape_l (if: _ then _ else _)%E. iApply (eq_gc_if_l with "HinvC").
    rewrite bool_decide_eq_true_2 //. simpl. eq_pures'.
    (* msg3: record it in A's signed set together with the stored key. *)
    eq_reshape_l (marshal_msg3 _). eq_reshape_r (marshal_msg3 _).
    iApply (marshal_msg3_eq (0%Z, 1%Z, g ^+ a, g ^+ b)%g). simpl. eq_pures'.
    iApply (eq_na_open _ _ (NW .@ "A")); first done. iFrame "HinvA".
    iIntros "[>H Hclose]".
    iDestruct "H" as (msA [HmsA HmsAA]) "(Hl & Hl' & _)".
    eq_load_l. eq_load_r. eq_pures'. eq_store_l. eq_store_r.
    iApply eq_na_close_rule. iFrame "Hclose".
    iSplitL "Hl Hl'".
    { iNext. iExists (enc_msg3 (0%Z, 1%Z, g ^+ a, g ^+ b)%g :: msA).
      iFrame "Hl Hl'". iSplit; last by iRight.
      iPureIntro. split; constructor; try done.
      - apply bytes_msg_ok, enc_msg3_ok.
      - by exists (g ^+ b)%g. }
    eq_pures'.
    eq_reshape_l (sigm_sign _). eq_reshape_r (sigm_sign _).
    iApply (eq_call_lib θ SKm (MSGm → SGm)%T emp%I with "Hsg [] [//]");
      try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (fl fr) "#Hf _". simpl.
    eq_reshape_l (fl _). eq_reshape_r (fr _).
    iApply (eq_call_lib θ MSGm SGm emp%I with "Hf [] [//]"); try (intros; apply _).
    { iEval (rewrite (eq_gnd _)). iPureIntro. split; first done.
      apply bytes_msg_ok, enc_msg3_ok. }
    iIntros "!>" (sl sr) "Hs _". iEval (rewrite (eq_gnd _)) in "Hs".
    iDestruct "Hs" as %[<- Hs]. simpl.
    eq_reshape_l (attach _ _). eq_reshape_r (attach _ _).
    iApply attach_eq; [done|apply enc_msg3_ok|]. eq_pures'.
    eq_reshape_l (sAl _). eq_reshape_r (sAr _).
    iApply (eq_call_net θ Bytes 𝟙%T emp%I with "HsA [] [//]"); try (intros; apply _).
    { iApply eq_bytes. apply enc_signed_ok; [done|apply enc_msg3_ok]. }
    iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu".
    iDestruct "Hu" as %[-> ->]. eq_pures'.
    iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
    iRight. iExists _, _. iSplit; first done. by iApply eq_group_val.
  Qed.

  Lemma resp_port7 θ (β : loc) (a b : nat) (γ cr lA lA' lB lB' : loc)
      (skB vkA sBl sBr rBl rBr : val) Kl Kr X R :
    sigm_sk_ok skB → sigm_vk_ok vkA →
    ⊢ □ ⟪ Bytes -{ θ }-> 𝟙 ⟫ sBl sBr -∗ □ ⟪ 𝟙 -{ θ }-> Bytes ⟫ rBl rBr -∗
      eq_na_inv (NW .@ "B") (sig_inv (signedB (g ^+ b)) lB lB') -∗
      β ↪ᵣN (n; [b]) -∗
      (∀ pl pr, portB7 θ a γ cr lA lA' pl pr -∗ EQ fill Kl (Val pl) ≈ fill Kr (Val pr) <|X|> {{ R }}) -∗
      EQ RESPONDER (plib (dh_lazy (g ^+ b) (g ^+ a) γ cr) (sig_part lB lA skB vkA) sBl rBl)
       ≈ RESPONDER (plib (dh_tape β) (sig_part lB' lA' skB vkA) sBr rBr)
       <|(⊥ : iLblThy Σ)|> {{ λ vl vr, EQ fill Kl (Val vl) ≈ fill Kr (Val vr) <|X|> {{ R }} }}.
  Proof.
    intros HskB HvkA. iIntros "#HsB #HrB #HinvB Hβ Hk".
    iPoseProof (val_typed_eq _ _ sigm_verify_typed) as "#Hvf".
    iPoseProof (val_typed_eq _ _ sigm_sign_typed) as "#Hsg".
    rewrite /RESPONDER /plib /dh_lazy /dh_tape /sig_part /msg_part /sign_fn /open_fn
      /signI /verifyI.
    eq_pures_l. eq_pures_r.
    iApply eq_value. iModIntro. iApply "Hk".
    iIntros (c kr) "#HinvA #HinvC".
    rewrite /KEPort /FportB /dummy_port. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->]. eq_pures'.
    (* recv_msg1; the right's tape travels through the call's frame *)
    eq_reshape_l (rBl _). eq_reshape_r (rBr _).
    iApply (eq_call_net θ 𝟙%T Bytes (β ↪ᵣN (n; [b])) with "HrB [] Hβ");
      try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hb Hβ". iEval (rewrite (eq_gnd _)) in "Hb".
    iDestruct "Hb" as %[<- Hb1]. eq_pures'.
    eq_reshape_l (unmarshal_msg1 _). eq_reshape_r (unmarshal_msg1 _).
    iApply unmarshal_msg1_eq; first done.
    destruct (dec_msg1 _) as [x|] eqn:Hx; simpl; last first.
    { eq_pures'. port_none. }
    eq_pures'.
    eq_reshape_r (rand(_) _)%E. iApply eq_rand_r. iFrame "Hβ". iIntros "_ _". simpl.
    eq_pures'.
    (* the left shared secret: g^c if X = g^a, else X *)
    eq_reshape_l (if: _ then _ else _)%E. iApply (eq_gc_if_l with "HinvC").
    set (kl := if bool_decide (x = g ^+ a)%g then vgval (g ^+ c) else vgval x).
    simpl. eq_pures'.
    (* send_msg2, signed into B's set *)
    eq_reshape_l (marshal_msg2 _). eq_reshape_r (marshal_msg2 _).
    iApply (marshal_msg2_eq (0%Z, 1%Z, x, g ^+ b)%g). simpl. eq_pures'.
    iApply (eq_na_open _ _ (NW .@ "B")); first done. iFrame "HinvB".
    iIntros "[>H Hclose]". iDestruct "H" as (msB [HmsB HmsBB]) "[Hl Hl']".
    eq_load_l. eq_load_r. eq_pures'. eq_store_l. eq_store_r.
    iApply eq_na_close_rule. iFrame "Hclose".
    iSplitL "Hl Hl'".
    { iNext. iExists (enc_msg2 (0%Z, 1%Z, x, g ^+ b)%g :: msB). iFrame.
      iPureIntro. split; constructor; try done.
      - apply bytes_msg_ok, enc_msg2_ok.
      - by exists x. }
    eq_pures'.
    eq_reshape_l (sigm_sign _). eq_reshape_r (sigm_sign _).
    iApply (eq_call_lib θ SKm (MSGm → SGm)%T emp%I with "Hsg [] [//]");
      try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (fl fr) "#Hf _". simpl.
    eq_reshape_l (fl _). eq_reshape_r (fr _).
    iApply (eq_call_lib θ MSGm SGm emp%I with "Hf [] [//]"); try (intros; apply _).
    { iEval (rewrite (eq_gnd _)). iPureIntro. split; first done.
      apply bytes_msg_ok, enc_msg2_ok. }
    iIntros "!>" (sl sr) "Hs _". iEval (rewrite (eq_gnd _)) in "Hs".
    iDestruct "Hs" as %[<- Hs]. simpl.
    eq_reshape_l (attach _ _). eq_reshape_r (attach _ _).
    iApply attach_eq; [done|apply enc_msg2_ok|]. eq_pures'.
    eq_reshape_l (sBl _). eq_reshape_r (sBr _).
    iApply (eq_call_net θ Bytes 𝟙%T emp%I with "HsB [] [//]"); try (intros; apply _).
    { iApply eq_bytes. apply enc_signed_ok; [done|apply enc_msg2_ok]. }
    iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu".
    iDestruct "Hu" as %[-> ->]. eq_pures'.
    (* recv_msg3 *)
    eq_reshape_l (rBl _). eq_reshape_r (rBr _).
    iApply (eq_call_net θ 𝟙%T Bytes emp%I with "HrB [] [//]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hb _". iEval (rewrite (eq_gnd _)) in "Hb".
    iDestruct "Hb" as %[<- Hb3]. eq_pures'.
    eq_reshape_l (detach _). eq_reshape_r (detach _). iApply detach_eq; first done.
    destruct (dec_signed _) as [[sg d]|] eqn:Hdec; simpl; last first.
    { eq_pures'. port_none. }
    destruct (dec_signed_ok _ _ _ Hdec) as [Hsg' Hd]. eq_pures'.
    eq_reshape_l (sigm_verify _). eq_reshape_r (sigm_verify _).
    iApply (eq_call_lib θ VKm (MSGm → SGm → 𝔹)%T emp%I with "Hvf [] [//]");
      try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (f1l f1r) "#Hf1 _". simpl.
    eq_reshape_l (f1l _). eq_reshape_r (f1r _).
    iApply (eq_call_lib θ MSGm (SGm → 𝔹)%T emp%I with "Hf1 [] [//]");
      try (intros; apply _).
    { iEval (rewrite (eq_gnd _)). iPureIntro. split; first done. by apply bytes_msg_ok. }
    iIntros "!>" (f2l f2r) "#Hf2 _". simpl.
    eq_reshape_l (f2l _). eq_reshape_r (f2r _).
    iApply (eq_call_lib θ SGm 𝔹 emp%I with "Hf2 [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (cl cr') "Hc _". iEval (rewrite eq_lift_bool) in "Hc".
    iDestruct "Hc" as %(cb & -> & ->). simpl.
    destruct cb; eq_pures'; last port_none.
    eq_reshape_l (sigm_vk_eq _ _). eq_reshape_r (sigm_vk_eq _ _).
    iApply sigm_vk_eq_refl; first done. eq_pures'.
    (* A's signed set; once it holds a message, F's key is stored *)
    iApply (eq_na_open _ _ (NW .@ "A")); first done. iFrame "HinvA".
    iIntros "[>H Hclose]". iDestruct "H" as (ms [Hms HmsA]) "(Hl & Hl' & #Hor)".
    eq_load_l. eq_load_r.
    iApply eq_na_close_rule. iFrame "Hclose".
    iSplitL "Hl Hl'"; first (iNext; iExists ms; iFrame "Hl Hl' Hor"; by iPureIntro).
    eq_reshape_l (memfn _ _). eq_reshape_r (memfn _ _).
    iApply eq_bind_nil. iApply eq_memfn; [by apply bytes_msg_ok|done|].
    iApply eq_value. iModIntro. simpl.
    case_bool_decide as Hin; eq_pures'; last port_none.
    iDestruct "Hor" as "[%Hnil|#Hkr]"; first (subst ms; set_solver).
    rewrite Forall_forall in HmsA. destruct (HmsA _ Hin) as [y ->].
    eq_reshape_l (unmarshal_msg3 _). eq_reshape_r (unmarshal_msg3 _).
    iApply unmarshal_msg3_eq; first done. rewrite dec_enc_msg3. simpl. eq_pures'.
    case_bool_decide as Hxa; eq_pures'; last port_none.
    subst x.
    case_bool_decide as Hy; eq_pures'; last port_none.
    rewrite /kr_set. eq_load_r.
    iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
    iRight. iExists _, _. iSplit; first done. by iApply eq_group_val.
  Qed.

  Lemma world_step_ideal :
    ⊢@{iPropD Σ} ⟪ Mod SDHNet KEPorts ⟫
       (WORLD DH_LIB_ddh_lazy (SIG_LIB SIGM_ideal SIGM_ideal))
       (F_KE_OPT_tape ⊳ (DUMMY_KE ⊳ WORLD DH_LIB_tape (SIG_LIB SIGM_ideal SIGM_ideal)))%md.
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /SDHNet /IProd /NoAdv /VKPub /NetP.
    iEval (rewrite eq_lift_prod) in "Hadv".
    iDestruct "Hadv" as (?? ??) "(-> & -> & Hpub & Hnet)".
    iEval (rewrite eq_lift_prod) in "Hpub".
    iDestruct "Hpub" as (?? ??) "(-> & -> & Hu1 & Hpub)".
    iEval (rewrite eq_lift_prod) in "Hpub".
    iDestruct "Hpub" as (pl pr ??) "(-> & -> & #Hpub & Hu2)".
    iEval (rewrite eq_lift_unit) in "Hu1". iDestruct "Hu1" as %[-> ->].
    iEval (rewrite eq_lift_unit) in "Hu2". iDestruct "Hu2" as %[-> ->].
    iEval (rewrite eq_lift_prod) in "Hnet".
    iDestruct "Hnet" as (?? ??) "(-> & -> & HnA & HnB)".
    iEval (rewrite eq_lift_prod) in "HnA".
    iDestruct "HnA" as (sAl sAr rAl rAr) "(-> & -> & #HsA & #HrA)".
    iEval (rewrite eq_lift_prod) in "HnB".
    iDestruct "HnB" as (sBl sBr rBl rBr) "(-> & -> & #HsB & #HrB)".
    rewrite /WORLD /comp_op /tens_op /DH_LIB_tape /DH_LIB_ddh_lazy.
    eq_pures_l. eq_pures_r.
    (* the DH libraries: the right's tapes get the left's exponents *)
    eq_reshape_r (alloc _)%E. iApply eq_alloctape_r. iIntros (α) "Hα". simpl. eq_pures_r.
    eq_reshape_r (alloc _)%E. iApply eq_alloctape_r. iIntros (β) "Hβ". simpl. eq_pures_r.
    eq_reshape_l (rand _)%E. iApply (eq_couple_rand_tape _ _ _ α); [done|]. iFrame "Hα".
    iIntros (a Ha) "Hα". simpl. eq_pures_l.
    eq_reshape_l (rand _)%E. iApply (eq_couple_rand_tape _ _ _ β); [done|]. iFrame "Hβ".
    iIntros (b Hb) "Hβ". simpl. eq_pures_l.
    eq_reshape_l (alloc _)%E. iApply eq_alloctape_l. iIntros (γ) "Hγ". simpl. eq_pures_l.
    eq_alloc_l cr as "Hcr". eq_pures'.
    (* the signature library; A's signed set gets its invariant only once
       the functionality's key cell exists *)
    rewrite /SIG_LIB /SIG_LIB_body /SIGM_ideal. eq_pures'.
    iPoseProof (val_typed_eq _ _ sigm_keygen_typed) as "#Hkg".
    eq_reshape_l (sigm_keygen _). eq_reshape_r (sigm_keygen _).
    iApply (eq_call0 𝟙%T (VKm × SKm)%T
              (α ↪ᵣN (n; [a]) ∗ β ↪ᵣN (n; [b]) ∗ γ ↪ₗN (n; []) ∗ cr ↦ₗ NONEV)
              with "Hkg [] [$Hα $Hβ $Hγ $Hcr]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hk (Hα & Hβ & Hγ & Hcr)". iEval (rewrite eq_lift_prod) in "Hk".
    iDestruct "Hk" as (vkA ? skA ?) "(-> & -> & HvkA & HskA)".
    iEval (rewrite (eq_gnd _)) in "HvkA". iDestruct "HvkA" as %[<- HvkA].
    iEval (rewrite (eq_gnd _)) in "HskA". iDestruct "HskA" as %[<- HskA].
    eq_pures'. eq_alloc_l lA as "HlA". eq_alloc_r lA' as "HlA'". eq_pures'.
    eq_reshape_l (sigm_keygen _). eq_reshape_r (sigm_keygen _).
    iApply (eq_call0 𝟙%T (VKm × SKm)%T
              (α ↪ᵣN (n; [a]) ∗ β ↪ᵣN (n; [b]) ∗ γ ↪ₗN (n; []) ∗ cr ↦ₗ NONEV ∗
               lA ↦ₗ memfn [] ∗ lA' ↦ᵣ memfn [])
              with "Hkg [] [$Hα $Hβ $Hγ $Hcr $HlA $HlA']"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hk (Hα & Hβ & Hγ & Hcr & HlA & HlA')".
    iEval (rewrite eq_lift_prod) in "Hk".
    iDestruct "Hk" as (vkB ? skB ?) "(-> & -> & HvkB & HskB)".
    iEval (rewrite (eq_gnd _)) in "HvkB". iDestruct "HvkB" as %[<- HvkB].
    iEval (rewrite (eq_gnd _)) in "HskB". iDestruct "HskB" as %[<- HskB].
    eq_pures'. eq_alloc_l lB as "HlB". eq_alloc_r lB' as "HlB'". eq_pures'.
    iApply (eq_na_alloc (sig_inv (signedB (g ^+ b)) lB lB') (NW .@ "B")).
    iSplitL "HlB HlB'"; first (iNext; iExists []; by iFrame). iIntros "#HinvB".
    (* publishing the keys *)
    eq_reshape_l (pl _). eq_reshape_r (pr _).
    iApply (eq_call0 (VKm × VKm)%T 𝟙%T
              (α ↪ᵣN (n; [a]) ∗ β ↪ᵣN (n; [b]) ∗ γ ↪ₗN (n; []) ∗ cr ↦ₗ NONEV ∗
               lA ↦ₗ memfn [] ∗ lA' ↦ᵣ memfn [])
              with "Hpub [] [$Hα $Hβ $Hγ $Hcr $HlA $HlA']"); try (intros; apply _).
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
      iSplitL; by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (??) "Hu (Hα & Hβ & Hγ & Hcr & HlA & HlA')".
    iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /MSG_LIB /id_mod /WIRING. eq_pures_l. eq_pures_r.
    (* the parties *)
    eq_reshape_l (INITIATOR _). eq_reshape_r (INITIATOR _). iApply eq_bind_nil.
    iApply (init_port7 θ α a b γ cr lA lA' lB lB' skA vkB with "HsA HrA HinvB Hα");
      [done|done|].
    iIntros (pAl pAr) "HpA". simpl. eq_pures'.
    eq_reshape_l (RESPONDER _). eq_reshape_r (RESPONDER _). iApply eq_bind_nil.
    iApply (resp_port7 θ β a b γ cr lA lA' lB lB' skB vkA with "HsB HrB HinvB Hβ");
      [done|done|].
    iIntros (pBl pBr) "HpB". simpl. eq_pures'.
    (* the simulator and the functionality; c gets coupled with F's key *)
    rewrite /DUMMY_KE /F_KE_OPT_tape. eq_pures_r.
    eq_reshape_r (alloc _)%E. iApply eq_alloctape_r. iIntros (γ') "Hγ'". simpl. eq_pures_r.
    eq_alloc_r kr as "Hkr". eq_pures_r.
    iApply (eq_couple_tapes _ n _ _ _ _ γ γ' [] []). iFrame "Hγ Hγ'".
    iIntros (c) "[Hγ Hγ']". simpl.
    iApply (eq_na_alloc (c_inv_l c γ cr) NC).
    iSplitL "Hγ Hcr"; first (iNext; iLeft; iFrame). iIntros "#HinvC".
    iApply (eq_na_alloc (sig_inv_kr (signedA (g ^+ a)) lA lA' (kr_set kr c)) (NW .@ "A")).
    iSplitL "HlA HlA'"; first (iNext; iExists []; iFrame; iSplit; [done|by iLeft]).
    iIntros "#HinvA".
    iApply eq_value. iModIntro. rewrite /KEPorts /IProd. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done).
    iSplitL "HpA Hγ' Hkr".
    - iApply ("HpA" with "HinvA HinvC Hγ' Hkr").
    - iApply ("HpB" with "HinvA HinvC").
  Qed.

  (* Step 7d, as two typings. *)
  Lemma world_step_ideal_typed :
    let sg := SIG_LIB SIGM_ideal SIGM_ideal in
    (⊢ ⊨ᵥ WORLD DH_LIB_ddh_lazy sg ≤ (F_KE_OPT_tape ⊳ (DUMMY_KE ⊳ WORLD DH_LIB_tape sg))%md
         : Mod SDHNet KEPorts) ∧
    (⊢ ⊨ᵥ (F_KE_OPT_tape ⊳ (DUMMY_KE ⊳ WORLD DH_LIB_tape sg))%md ≤ WORLD DH_LIB_ddh_lazy sg
         : Mod SDHNet KEPorts).
  Proof. apply eq_val_typed_both, world_step_ideal. Qed.


  (* ---------------------------------------------------------------- *)
  (* Steps 7a, 7c, 7b as typings.                                       *)
  (* ---------------------------------------------------------------- *)

  (* 7a: the DDH triple's c is read lazily from a tape. *)
  Lemma world_step_lazy_typed :
    let sg := SIG_LIB SIGM_ideal SIGM_ideal in
    (⊢ ⊨ᵥ WORLD (DH_LIB_ddh DH_rand) sg ≤ WORLD DH_LIB_ddh_lazy sg : Mod SDHNet KEPorts) ∧
    (⊢ ⊨ᵥ WORLD DH_LIB_ddh_lazy sg ≤ WORLD (DH_LIB_ddh DH_rand) sg : Mod SDHNet KEPorts).
  Proof.
    destruct (eq_val_typed_both _ _ _ DH_LIB_ddh_lazy_eq) as [Hd1 Hd2].
    pose proof (eq_val_typed _ _ (SIG_LIB_eq _ _ SIGM_ideal_eq SIGM_ideal_eq)) as Hsg.
    split; by apply WORLD_typed2.
  Qed.

  (* 7c: under the functionality and the simulator, step 4 backwards. *)
  Lemma world_step_F_real_typed :
    let sg := SIG_LIB SIGM_ideal SIGM_ideal in
    (⊢ ⊨ᵥ (F_KE_OPT_tape ⊳ (DUMMY_KE ⊳ WORLD DH_LIB_tape sg))%md
        ≤ (F_KE_OPT_tape ⊳ S_SDH)%md : Mod SDHNet KEPorts) ∧
    (⊢ ⊨ᵥ (F_KE_OPT_tape ⊳ S_SDH)%md
        ≤ (F_KE_OPT_tape ⊳ (DUMMY_KE ⊳ WORLD DH_LIB_tape sg))%md : Mod SDHNet KEPorts).
  Proof.
    destruct world_step_dh_tape_ideal as [Hw1 Hw2].
    pose proof (eq_val_typed _ _ F_KE_OPT_tape_eq) as HF.
    pose proof (eq_val_typed _ _ DUMMY_KE_eq) as HD.
    rewrite /S_SDH /S_WORLD.
    split; (iApply comp_op_typed; [iApply HF|]); iApply comp_op_typed;
      [iApply HD|iApply Hw2|iApply HD|iApply Hw1].
  Qed.

  (* 7b: the functionality's key is sampled from a tape. *)
  Lemma F_tape_step_typed :
    (⊢ ⊨ᵥ IDEAL_SDH ≤ (F_KE_OPT_tape ⊳ S_SDH)%md : Mod SDHNet KEPorts) ∧
    (⊢ ⊨ᵥ (F_KE_OPT_tape ⊳ S_SDH)%md ≤ IDEAL_SDH : Mod SDHNet KEPorts).
  Proof.
    destruct (eq_val_typed_both _ _ _ F_KE_OPT_tape_step_eq) as [HF1 HF2].
    rewrite /IDEAL_SDH.
    split; (iApply comp_op_typed; [iApply HF1 || iApply HF2|iApply S_SDH_typed]).
  Qed.

End ideal_steps.
