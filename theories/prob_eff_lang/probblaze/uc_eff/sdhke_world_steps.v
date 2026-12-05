(* The whole-world steps of the signed DHKE's proof (sdhke.v, steps 5
   and 7). *)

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
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules eq_modules sig sigm sdhke sdhke_typing sdhke_lib_steps.

Import fingroup.
Import fingroup.fingroup.
Import valgroup_notation.

#[local] Set Default Proof Using "All".

Section world_steps.
  Context `{!probblazeRGS Σ} `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct}.
  Context {G : clutch_group (vg:=vg) (cg:=cg)} {vgg : @val_group_generator vg}.
  Context `{!WIRE_model} {WS : WIRE_spec} {SS : SIGM_spec}.
  #[local] Notation n := (S n'').
  #[local] Open Scope bi_scope.

  (* ---------------------------------------------------------------- *)
  (* Step 5                                                             *)
  (* ---------------------------------------------------------------- *)

  Definition NW : namespace := nroot .@ "sdhke_world".

  (* What each party signs: A only msg3 with its own half, B only msg2
     with its own half. *)
  Definition signedA (xa : vgG) (m : val) : Prop := ∃ y : vgG, m = enc_msg3 (0%Z, 1%Z, xa, y).
  Definition signedB (yb : vgG) (m : val) : Prop := ∃ x : vgG, m = enc_msg2 (0%Z, 1%Z, x, yb).

  Definition sig_inv (P : val → Prop) (l l' : loc) : iPropD Σ :=
    ∃ ms, ⌜Forall sigm_msg_ok ms ∧ Forall P ms⌝ ∗ l ↦ₗ memfn ms ∗ l' ↦ᵣ memfn ms.

  (* The libraries a party gets, as values. *)
  Definition sign_fn : val := (λ: "data" "sk", attach ("sk" "data") "data")%V.
  Definition open_fn (v : val) : val :=
    (λ: "signed" "pk",
       let:m "sd" := detach "signed" in
       let, ("signature", "data") := "sd" in
       if: v "pk" "data" "signature" then SOME "data" else NONE)%V.
  Definition signI (l : loc) (sk : val) : val :=
    (λ: "m",
       let: "old" := !#l in
       #l <- (λ: "m'", (sigm_msg_eq "m'" "m") || ("old" "m'"));;
       sigm_sign sk "m")%V.
  Definition verifyI (l : loc) (vk : val) : val :=
    (λ: "vk'" "m" "s",
       if: sigm_verify "vk'" "m" "s" then
         if: sigm_vk_eq "vk'" vk then (!#l) "m" else #true
       else #false)%V.
  (* A party's signatures: its own set [l] and key, the peer's set and key. *)
  Definition sig_part (l lp : loc) (sk vkp : val) : val :=
    ((λ: <>, (#0, #1, signI l sk, vkp))%V, sign_fn, open_fn (verifyI lp vkp))%V.
  Definition msg_part : val :=
    (marshal_msg1, unmarshal_msg1, marshal_msg2, unmarshal_msg2, marshal_msg3, unmarshal_msg3)%V.
  Definition dh_tape (α : loc) : val :=
    ((λ: <>, rand(#lbl:α) #n)%V, (λ: "x", g^"x")%V, (λ: "x" "h", "h"^"x")%V)%V.
  Definition dh_ddh (x y z : vgG) : val :=
    ((λ: <>, #0)%V, (λ: <>, vgval x)%V,
     (λ: <> "h", if: veq "h" (vgval y) then vgval z else "h")%V)%V.
  Definition plib (dh sig s r : val) : val := (dh, sig, msg_part, s, r)%V.

  Ltac port_none :=
    iApply eq_value; iModIntro; iEval (rewrite eq_lift_option); by iLeft.

  Lemma init_port5 θ (α : loc) (a b : nat) (lA lA' lB lB' : loc) (skA vkB sAl sAr rAl rAr : val)
      Kl Kr X R :
    sigm_sk_ok skA → sigm_vk_ok vkB →
    ⊢ □ ⟪ Bytes -{ θ }-> 𝟙 ⟫ sAl sAr -∗ □ ⟪ 𝟙 -{ θ }-> Bytes ⟫ rAl rAr -∗
      eq_na_inv (NW .@ "A") (sig_inv (signedA (g ^+ a)) lA lA') -∗
      eq_na_inv (NW .@ "B") (sig_inv (signedB (g ^+ b)) lB lB') -∗
      α ↪ₗN (n; [a]) -∗
      (∀ pl pr, ⟪ KEPort θ ⟫ pl pr -∗ EQ fill Kl (Val pl) ≈ fill Kr (Val pr) <|X|> {{ R }}) -∗
      EQ INITIATOR (plib (dh_tape α) (sig_part lA lB skA vkB) sAl rAl)
       ≈ INITIATOR (plib (dh_ddh (g ^+ a) (g ^+ b) (g ^+ (a * b))) (sig_part lA' lB' skA vkB) sAr rAr)
       <|(⊥ : iLblThy Σ)|> {{ λ vl vr, EQ fill Kl (Val vl) ≈ fill Kr (Val vr) <|X|> {{ R }} }}.
  Proof.
    intros HskA HvkB. iIntros "#HsA #HrA #HinvA #HinvB Hα Hk".
    iPoseProof (val_typed_eq _ _ sigm_verify_typed) as "#Hvf".
    iPoseProof (val_typed_eq _ _ sigm_sign_typed) as "#Hsg".
    rewrite /INITIATOR /plib /dh_tape /dh_ddh /sig_part /msg_part /sign_fn /open_fn /signI /verifyI.
    eq_pures_l. eq_pures_r. eq_pures'.
    iApply eq_value. iModIntro. iApply "Hk".
    rewrite /KEPort. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->]. eq_pures'.
    (* x = create_nonce (): A's tape on the left, [a] fixed on the right *)
    eq_reshape_l (rand(_) _)%E. iApply eq_rand_l. iFrame "Hα". iIntros "_ _". simpl. eq_pures'.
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
    iApply (eq_na_open _ _ (NW .@ "B")); first done. iFrame "HinvB". iIntros "[>H Hclose]".
    iDestruct "H" as (ms [Hms HmsB]) "[Hl Hl']". eq_load_l. eq_load_r.
    iApply eq_na_close_rule. iFrame "Hclose".
    iSplitL "Hl Hl'"; first (iNext; iExists ms; by iFrame).
    eq_reshape_l (memfn _ _). eq_reshape_r (memfn _ _).
    iApply eq_bind_nil. iApply eq_memfn; [by apply bytes_msg_ok|done|].
    iApply eq_value. iModIntro. simpl.
    case_bool_decide as Hin; eq_pures'; last port_none.
    (* B signed it, so it is B's msg2 *)
    rewrite Forall_forall in HmsB. destruct (HmsB _ Hin) as [x ->].
    eq_reshape_l (unmarshal_msg2 _). eq_reshape_r (unmarshal_msg2 _).
    iApply unmarshal_msg2_eq; first done. rewrite dec_enc_msg2. simpl. eq_pures'.
    case_bool_decide; eq_pures'; last port_none.
    subst x. rewrite bool_decide_eq_true_2 //. eq_pures'.
    (* the shared secret: (g^b)^a = g^(a*b) *)
    rewrite -expgM -ssrnat.multE (Nat.mul_comm b a).
    (* send_msg3 *)
    eq_reshape_l (marshal_msg3 _). eq_reshape_r (marshal_msg3 _).
    iApply (marshal_msg3_eq (0%Z, 1%Z, g ^+ a, g ^+ b)%g). simpl. eq_pures'.
    iApply (eq_na_open _ _ (NW .@ "A")); first done. iFrame "HinvA". iIntros "[>H Hclose]".
    iDestruct "H" as (msA [HmsA HmsAA]) "[Hl Hl']".
    eq_load_l. eq_load_r. eq_pures'. eq_store_l. eq_store_r.
    iApply eq_na_close_rule. iFrame "Hclose".
    iSplitL "Hl Hl'".
    { iNext. iExists (enc_msg3 (0%Z, 1%Z, g ^+ a, g ^+ b)%g :: msA). iFrame.
      iPureIntro. split; constructor; try done.
      - apply bytes_msg_ok, enc_msg3_ok.
      - by exists (g ^+ b)%g. }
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

  (* A decided [if:] on the right, as the value it picks. *)
  Lemma eq_if_decide_r P `{Decision P} (u v : val) el Kr E X R :
    EQ el ≈ fill Kr (Val (if bool_decide P then u else v)) @ E <|X|> {{ R }} ⊢
    EQ el ≈ fill Kr (if: #(bool_decide P) then Val u else Val v)%E @ E <|X|> {{ R }}.
  Proof.
    iIntros "H". destruct (bool_decide P); eq_pures_r; done.
  Qed.

  Lemma resp_port5 θ (β : loc) (a b : nat) (lA lA' lB lB' : loc) (skB vkA sBl sBr rBl rBr : val)
      Kl Kr X R :
    sigm_sk_ok skB → sigm_vk_ok vkA →
    ⊢ □ ⟪ Bytes -{ θ }-> 𝟙 ⟫ sBl sBr -∗ □ ⟪ 𝟙 -{ θ }-> Bytes ⟫ rBl rBr -∗
      eq_na_inv (NW .@ "A") (sig_inv (signedA (g ^+ a)) lA lA') -∗
      eq_na_inv (NW .@ "B") (sig_inv (signedB (g ^+ b)) lB lB') -∗
      β ↪ₗN (n; [b]) -∗
      (∀ pl pr, ⟪ KEPort θ ⟫ pl pr -∗ EQ fill Kl (Val pl) ≈ fill Kr (Val pr) <|X|> {{ R }}) -∗
      EQ RESPONDER (plib (dh_tape β) (sig_part lB lA skB vkA) sBl rBl)
       ≈ RESPONDER (plib (dh_ddh (g ^+ b) (g ^+ a) (g ^+ (a * b))) (sig_part lB' lA' skB vkA) sBr rBr)
       <|(⊥ : iLblThy Σ)|> {{ λ vl vr, EQ fill Kl (Val vl) ≈ fill Kr (Val vr) <|X|> {{ R }} }}.
  Proof.
    intros HskB HvkA. iIntros "#HsB #HrB #HinvA #HinvB Hβ Hk".
    iPoseProof (val_typed_eq _ _ sigm_verify_typed) as "#Hvf".
    iPoseProof (val_typed_eq _ _ sigm_sign_typed) as "#Hsg".
    rewrite /RESPONDER /plib /dh_tape /dh_ddh /sig_part /msg_part /sign_fn /open_fn /signI /verifyI.
    eq_pures_l. eq_pures_r. eq_pures'.
    iApply eq_value. iModIntro. iApply "Hk".
    rewrite /KEPort. iApply eq_lift_arr. iIntros (ul ur) "Hu".
    iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->]. eq_pures'.
    (* recv_msg1; the tape travels through the call's frame *)
    eq_reshape_l (rBl _). eq_reshape_r (rBr _).
    iApply (eq_call_net θ 𝟙%T Bytes (β ↪ₗN (n; [b])) with "HrB [] Hβ"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hb Hβ". iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb1].
    eq_pures'.
    eq_reshape_l (unmarshal_msg1 _). eq_reshape_r (unmarshal_msg1 _).
    iApply unmarshal_msg1_eq; first done.
    destruct (dec_msg1 _) as [x|] eqn:Hx; simpl; last first.
    { eq_pures'. port_none. }
    eq_pures'.
    (* y = create_nonce () *)
    eq_reshape_l (rand(_) _)%E. iApply eq_rand_l. iFrame "Hβ". iIntros "_ _". simpl. eq_pures'.
    (* the shared secret: X^b on the left; on the right g^(ab) if X = g^a, else X *)
    eq_reshape_r (if: _ then _ else _)%E. iApply eq_if_decide_r.
    set (kr := if bool_decide (x = g ^+ a)%g then vgval (g ^+ (a * b)) else vgval x).
    simpl. eq_pures'.
    (* send_msg2, signed into B's set *)
    eq_reshape_l (marshal_msg2 _). eq_reshape_r (marshal_msg2 _).
    iApply (marshal_msg2_eq (0%Z, 1%Z, x, g ^+ b)%g). simpl. eq_pures'.
    iApply (eq_na_open _ _ (NW .@ "B")); first done. iFrame "HinvB". iIntros "[>H Hclose]".
    iDestruct "H" as (msB [HmsB HmsBB]) "[Hl Hl']".
    eq_load_l. eq_load_r. eq_pures'. eq_store_l. eq_store_r.
    iApply eq_na_close_rule. iFrame "Hclose".
    iSplitL "Hl Hl'".
    { iNext. iExists (enc_msg2 (0%Z, 1%Z, x, g ^+ b)%g :: msB). iFrame.
      iPureIntro. split; constructor; try done.
      - apply bytes_msg_ok, enc_msg2_ok.
      - by exists x. }
    eq_pures'.
    eq_reshape_l (sigm_sign _). eq_reshape_r (sigm_sign _).
    iApply (eq_call_lib θ SKm (MSGm → SGm)%T emp%I with "Hsg [] [//]"); try (intros; apply _).
    { by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (fl fr) "#Hf _". simpl.
    eq_reshape_l (fl _). eq_reshape_r (fr _).
    iApply (eq_call_lib θ MSGm SGm emp%I with "Hf [] [//]"); try (intros; apply _).
    { iEval (rewrite (eq_gnd _)). iPureIntro. split; first done. apply bytes_msg_ok, enc_msg2_ok. }
    iIntros "!>" (sl sr) "Hs _". iEval (rewrite (eq_gnd _)) in "Hs". iDestruct "Hs" as %[<- Hs].
    simpl.
    eq_reshape_l (attach _ _). eq_reshape_r (attach _ _).
    iApply attach_eq; [done|apply enc_msg2_ok|]. eq_pures'.
    eq_reshape_l (sBl _). eq_reshape_r (sBr _).
    iApply (eq_call_net θ Bytes 𝟙%T emp%I with "HsB [] [//]"); try (intros; apply _).
    { iApply eq_bytes. apply enc_signed_ok; [done|apply enc_msg2_ok]. }
    iIntros "!>" (??) "Hu _". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    eq_pures'.
    (* recv_msg3 *)
    eq_reshape_l (rBl _). eq_reshape_r (rBr _).
    iApply (eq_call_net θ 𝟙%T Bytes emp%I with "HrB [] [//]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hb _". iEval (rewrite (eq_gnd _)) in "Hb". iDestruct "Hb" as %[<- Hb3].
    eq_pures'.
    eq_reshape_l (detach _). eq_reshape_r (detach _). iApply detach_eq; first done.
    destruct (dec_signed _) as [[sg d]|] eqn:Hdec; simpl; last first.
    { eq_pures'. port_none. }
    destruct (dec_signed_ok _ _ _ Hdec) as [Hsg' Hd]. eq_pures'.
    (* open: A's ideal verification *)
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
    iApply (eq_na_open _ _ (NW .@ "A")); first done. iFrame "HinvA". iIntros "[>H Hclose]".
    iDestruct "H" as (ms [Hms HmsA]) "[Hl Hl']". eq_load_l. eq_load_r.
    iApply eq_na_close_rule. iFrame "Hclose".
    iSplitL "Hl Hl'"; first (iNext; iExists ms; by iFrame).
    eq_reshape_l (memfn _ _). eq_reshape_r (memfn _ _).
    iApply eq_bind_nil. iApply eq_memfn; [by apply bytes_msg_ok|done|].
    iApply eq_value. iModIntro. simpl.
    case_bool_decide as Hin; eq_pures'; last port_none.
    (* A signed it, so its X is g^a *)
    rewrite Forall_forall in HmsA. destruct (HmsA _ Hin) as [y ->].
    eq_reshape_l (unmarshal_msg3 _). eq_reshape_r (unmarshal_msg3 _).
    iApply unmarshal_msg3_eq; first done. rewrite dec_enc_msg3. simpl. eq_pures'.
    case_bool_decide as Hxa; eq_pures'; last port_none.
    subst x.
    case_bool_decide as Hy; eq_pures'; last port_none.
    (* (g^a)^b = g^(ab) *)
    rewrite /kr -expgM -ssrnat.multE.
    iApply eq_value. iModIntro. iEval (rewrite eq_lift_option).
    iRight. iExists _, _. iSplit; first done. by iApply eq_group_val.
  Qed.

  Lemma world_step_ddh_real :
    ⊢@{iPropD Σ} ⟪ Mod SDHNet KEPorts ⟫
       (WORLD DH_LIB_tape (SIG_LIB SIGM_ideal SIGM_ideal))
       (WORLD (DH_LIB_ddh DH_real) (SIG_LIB SIGM_ideal SIGM_ideal)).
  Proof.
    rewrite /Mod /ModM. iEval (rewrite eq_lift_forall). iIntros (θ).
    iModIntro. iApply eq_lift_arr. iIntros (advl advr) "Hadv".
    rewrite /SDHNet /IProd /NoAdv /VKPub /NetP.
    iEval (rewrite eq_lift_prod) in "Hadv". iDestruct "Hadv" as (?? ??) "(-> & -> & Hpub & Hnet)".
    iEval (rewrite eq_lift_prod) in "Hpub". iDestruct "Hpub" as (?? ??) "(-> & -> & Hu1 & Hpub)".
    iEval (rewrite eq_lift_prod) in "Hpub". iDestruct "Hpub" as (pl pr ??) "(-> & -> & #Hpub & Hu2)".
    iEval (rewrite eq_lift_unit) in "Hu1". iDestruct "Hu1" as %[-> ->].
    iEval (rewrite eq_lift_unit) in "Hu2". iDestruct "Hu2" as %[-> ->].
    iEval (rewrite eq_lift_prod) in "Hnet". iDestruct "Hnet" as (?? ??) "(-> & -> & HnA & HnB)".
    iEval (rewrite eq_lift_prod) in "HnA". iDestruct "HnA" as (sAl sAr rAl rAr) "(-> & -> & #HsA & #HrA)".
    iEval (rewrite eq_lift_prod) in "HnB". iDestruct "HnB" as (sBl sBr rBl rBr) "(-> & -> & #HsB & #HrB)".
    rewrite /WORLD /comp_op /tens_op /DH_LIB_tape /DH_LIB_ddh /DH_LIB_ddh_body /DH_real /sample.
    eq_pures'.
    (* the DH library: the left's tapes get the right's exponents *)
    eq_reshape_l (alloc _)%E. iApply eq_alloctape_l. iIntros (α) "Hα". simpl. eq_pures'.
    eq_reshape_l (alloc _)%E. iApply eq_alloctape_l. iIntros (β) "Hβ". simpl. eq_pures'.
    eq_reshape_r (rand _)%E. iApply (eq_couple_tape_rand _ _ _ α); first done. iFrame "Hα".
    iIntros (a Ha) "Hα". simpl. eq_pures'.
    eq_reshape_r (rand _)%E. iApply (eq_couple_tape_rand _ _ _ β); first done. iFrame "Hβ".
    iIntros (b Hb) "Hβ". simpl. eq_pures'.
    (* the signature library *)
    rewrite /SIG_LIB /SIG_LIB_body /SIGM_ideal. eq_pures'.
    rewrite -Nat2Z.inj_mul. eq_pures'.
    iPoseProof (val_typed_eq _ _ sigm_keygen_typed) as "#Hkg".
    eq_reshape_l (sigm_keygen _). eq_reshape_r (sigm_keygen _).
    iApply (eq_call0 𝟙%T (VKm × SKm)%T (α ↪ₗN (n; [a]) ∗ β ↪ₗN (n; [b]))
              with "Hkg [] [$Hα $Hβ]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hk [Hα Hβ]". iEval (rewrite eq_lift_prod) in "Hk".
    iDestruct "Hk" as (vkA ? skA ?) "(-> & -> & HvkA & HskA)".
    iEval (rewrite (eq_gnd _)) in "HvkA". iDestruct "HvkA" as %[<- HvkA].
    iEval (rewrite (eq_gnd _)) in "HskA". iDestruct "HskA" as %[<- HskA].
    eq_pures'. eq_alloc_l lA as "HlA". eq_alloc_r lA' as "HlA'". eq_pures'.
    iApply (eq_na_alloc (sig_inv (signedA (g ^+ a)) lA lA') (NW .@ "A")).
    iSplitL "HlA HlA'"; first (iNext; iExists []; by iFrame). iIntros "#HinvA".
    eq_reshape_l (sigm_keygen _). eq_reshape_r (sigm_keygen _).
    iApply (eq_call0 𝟙%T (VKm × SKm)%T (α ↪ₗN (n; [a]) ∗ β ↪ₗN (n; [b]))
              with "Hkg [] [$Hα $Hβ]"); try (intros; apply _).
    { by iEval (rewrite eq_lift_unit). }
    iIntros "!>" (??) "Hk [Hα Hβ]". iEval (rewrite eq_lift_prod) in "Hk".
    iDestruct "Hk" as (vkB ? skB ?) "(-> & -> & HvkB & HskB)".
    iEval (rewrite (eq_gnd _)) in "HvkB". iDestruct "HvkB" as %[<- HvkB].
    iEval (rewrite (eq_gnd _)) in "HskB". iDestruct "HskB" as %[<- HskB].
    eq_pures'. eq_alloc_l lB as "HlB". eq_alloc_r lB' as "HlB'". eq_pures'.
    iApply (eq_na_alloc (sig_inv (signedB (g ^+ b)) lB lB') (NW .@ "B")).
    iSplitL "HlB HlB'"; first (iNext; iExists []; by iFrame). iIntros "#HinvB".
    (* publishing the keys *)
    eq_reshape_l (pl _). eq_reshape_r (pr _).
    iApply (eq_call0 (VKm × VKm)%T 𝟙%T (α ↪ₗN (n; [a]) ∗ β ↪ₗN (n; [b]))
              with "Hpub [] [$Hα $Hβ]"); try (intros; apply _).
    { iEval (rewrite eq_lift_prod). iExists _, _, _, _. do 2 (iSplit; first done).
      iSplitL; by iEval (rewrite (eq_gnd _)). }
    iIntros "!>" (??) "Hu [Hα Hβ]". iEval (rewrite eq_lift_unit) in "Hu". iDestruct "Hu" as %[-> ->].
    rewrite /MSG_LIB /id_mod /WIRING. eq_pures'.
    (* the parties *)
    eq_reshape_l (INITIATOR _). eq_reshape_r (INITIATOR _). iApply eq_bind_nil.
    iApply (init_port5 θ α a b lA lA' lB lB' skA vkB with "HsA HrA HinvA HinvB Hα"); [done|done|].
    iIntros (pAl pAr) "HpA". simpl. eq_pures'.
    eq_reshape_l (RESPONDER _). eq_reshape_r (RESPONDER _). iApply eq_bind_nil.
    iApply (resp_port5 θ β a b lA lA' lB lB' skB vkA with "HsB HrB HinvA HinvB Hβ"); [done|done|].
    iIntros (pBl pBr) "HpB". simpl. eq_pures'.
    iApply eq_value. iModIntro. rewrite /KEPorts /IProd. iEval (rewrite eq_lift_prod).
    iExists _, _, _, _. do 2 (iSplit; first done). iFrame.
  Qed.

  (* Step 5, as two typings. *)
  Lemma world_step_ddh_real_typed :
    let sg := SIG_LIB SIGM_ideal SIGM_ideal in
    (⊢ ⊨ᵥ WORLD DH_LIB_tape sg ≤ WORLD (DH_LIB_ddh DH_real) sg : Mod SDHNet KEPorts) ∧
    (⊢ ⊨ᵥ WORLD (DH_LIB_ddh DH_real) sg ≤ WORLD DH_LIB_tape sg : Mod SDHNet KEPorts).
  Proof. apply eq_val_typed_both, world_step_ddh_real. Qed.

End world_steps.
