(* Diffie-Hellman key exchange over two channels signed with the
   Pedersen-style one-time signature (pedersen.v): a closed bound.

   For an environment that instantiates the protocol once, the advantage
   between DHKE over the signed channels and the ideal key exchange with
   its simulator is at most

     four times (the discrete-logarithm advantage of a reduction + 1/q)
     + the DDH advantage of a reduction,

   one [ε_ps] per forger of auth2_sig_proof.v.  The composition is
   [uc_composition] in one-instance mode ([OS]); each forger is typed as an
   environment of a one-instance signature module (auth2_sig_typing.v),
   which is what [ps_security] asks. *)

From iris.proofmode Require Import base proofmode classes.
From iris.bi Require Import monpred.
From iris.proofmode Require Import monpred.
From clutch.prob_eff_lang.probblaze Require Import notation semantics logic adequacy mode.
From clutch.prob_eff_lang.probblaze Require Import sem_def sem_types sem_row sem_judgement.
From clutch.prob_eff_lang.probblaze.uc Require Import advantage uc_advantage.
From clutch.prob_eff_lang.probblaze.examples.dhke Require Import dhke_def.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules auth auth_typing dhke dhke_typing
  dhke_proof sig auth2_sig auth2_sig_proof auth2_sig_typing pedersen pedersen_spec pedersen_proof.
From Stdlib Require Import Reals Psatz.

#[local] Set Default Proof Using "All".

Section dhke_pedersen.
  Context `{Hpre : probblazeRGpreS Σ}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  Context {G : ∀ `{!probblazeRGS Σ}, clutch_group (vg:=vg) (cg:=cg)}.
  #[local] Notation q := (S (S n'')).
  Context `{q_prime : is_true (prime.prime q)}.
  #[local] Existing Instance PS.
  #[local] Open Scope R_scope.

  (* The bound of the signature, for an environment [B] of one instance. *)
  Definition ε_ps (B : val) : R := ε_dlr (RED_PS B) + 1 / q.

  (* The bound of the two channels: one per forger. *)
  Definition ε_auth2_ps (A : val) : R :=
    ε_ps (RED2_A A) + ε_ps (RED2_B A) + ε_ps (DENV2_A A) + ε_ps (DENV2_B A).

  (* The two signed channels realise [F_AUTH], for an environment that
     instantiates them once. *)
  Lemma auth2_ps_security (A : val) :
    (∀ `{probblazeRGS Σ}, ⊢ ⊨ᵥ A ≤ A : (ModA AuthNet2 Eps → 𝔹)) →
    advantage A REAL_AUTH2 IDEAL_AUTH2 #true <= ε_auth2_ps A.
  Proof.
    intros HA.
    etrans.
    { apply (auth2_sig_security (G := G) (SIGS := λ HRGS, PS_spec (G := G HRGS))).
      intros HRGS. iApply env_ModA_Mod. iApply HA. }
    pose proof (ps_security (G := G) (q_prime := q_prime)) as Hps.
    rewrite /ε_auth2_ps /ε_ps.
    apply Rplus_le_compat; [apply Rplus_le_compat; [apply Rplus_le_compat|]|].
    - apply Hps. intros HRGS. iApply (RED2_A_typed (G := G _) (SIGS := PS_spec (G := G _))).
      iApply HA.
    - apply Hps. intros HRGS. iApply (RED2_B_typed (G := G _) (SIGS := PS_spec (G := G _))).
      iApply HA.
    - apply Hps. intros HRGS. iApply (DENV2_A_typed (G := G _) (SIGS := PS_spec (G := G _))).
      iApply HA.
    - apply Hps. intros HRGS. iApply (DENV2_B_typed (G := G _) (SIGS := PS_spec (G := G _))).
      iApply HA.
  Qed.

  (* DHKE over the two signed channels realises the ideal key exchange,
     with the simulator [S_DHKE ⊳ S2 SIG_real SIG_real], for an environment
     that instantiates it once. *)
  Theorem dhke_ps_security (A : val) :
    (∀ `{probblazeRGS Σ}, ⊢ ⊨ᵥ A ≤ A : (ModA AuthNet2 Keys → 𝔹)) →
    advantage A (DH_KE ⊳ REAL_AUTH2)%md (F_KE ⊳ (S_DHKE ⊳ S2 SIG_real SIG_real))%md #true
      <= ε_auth2_ps (λ: "v", A (comp_app DH_KE "v"))%V
         + advantage (RED_DHKE (λ: "v", A (comp_app "v" (S2 SIG_real SIG_real)))%V)
             DH_real DH_rand #true.
  Proof.
    intros HA.
    apply (uc_composition OS REAL_AUTH2 (S2 SIG_real SIG_real) F_AUTH DH_KE S_DHKE F_KE true
             ε_auth2_ps (λ B, advantage (RED_DHKE B) DH_real DH_rand #true)
             (λ H, AuthNet2) (λ H, Net) (λ H, Ctl) (λ H, Eps) (λ H, Keys));
      [| | | | | | |exact HA].
    - intros HRGS. iApply Mod_ModA_typed.
      iApply (S2_real_typed (G := G _) (SIGS := PS_spec (G := G _))).
    - intros HRGS. iApply Mod_ModA_typed. iApply (F_AUTH_typed (G := G _)).
    - intros HRGS. iApply Mod_ModA_typed. iApply (DH_KE_typed (G := G _)).
    - intros HRGS. iApply Mod_ModA_typed. iApply (S_DHKE_typed (G := G _)).
    - intros HRGS. iApply Mod_ModA_typed. iApply (F_KE_typed (G := G _)).
    - intros B HB. by apply auth2_ps_security.
    - apply (advantage_Mod_ModA _ _ _ _ (λ H, Net) (λ H, Keys)).
      intros B HB. by apply (dhke_security (G := G)).
  Qed.

End dhke_pedersen.
