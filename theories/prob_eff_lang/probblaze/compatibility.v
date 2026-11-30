(* compatibility.v *)

(* The compatibility lemmas are what one gets when the syntactic typing judgment
   is replaced with a semantic typing judgment. *)

From iris.proofmode Require Import base proofmode.
From iris.base_logic.lib Require Import iprop invariants.

(* Local imports *)
From clutch.prob_eff_lang.probblaze Require Import notation class_instances proofmode  mode sem_def sem_sig sem_types sem_row sem_env logic sem_judgement sem_operators pure_weakestpre tactics.
From clutch.prob_eff_lang.probblaze Require Import primitive_laws coupling_rules.


Open Scope stdpp_scope.
Open Scope sem_ty_scope.
Open Scope sem_row_scope.
Open Scope bi_scope.
(* Semantic typing rules. *)

Section compatibility.

  Context `{!probblazeRGS Σ}.
   
   Lemma sem_oval_typed_val τ v1 v2 : 
    ⊢ ⊨ᵥ v1 ≤ v2 : τ -∗ sem_oval_typed [] v1 v2 τ.
   Proof.
     iIntros "#Hv". 
     rewrite /sem_oval_typed /sem_val_typed /=.
     iIntros (?) "!> H /=". 
     by rewrite /prel /=.
   Qed.

  Lemma sem_typed_oval τ Γ1 Γ2 e1 e2 :
    ⊢ (sem_oval_typed Γ1 e1 e2 τ) -∗ (sem_typed (Γ1 ++ Γ2) e1 e2 ⟨⟩ τ Γ2).
  Proof.
    iIntros "#Hv !# %γ HΓ12 /=".
    iApply prel_brel. 
    rewrite env_sem_typed_app. iDestruct "HΓ12" as "(HΓ1 & HΓ2)". 
    iDestruct ("Hv" with "HΓ1") as "Hprel".
    iApply (prel_mono with "[HΓ2][$]").
    by iIntros (??) "$".
  Qed.

  Lemma sem_typed_val τ Γ v1 v2 : 
    ⊢  ⊨ᵥ v1 ≤ v2 : τ -∗ sem_typed Γ v1 v2 ⊥ τ Γ.
  Proof.
    iIntros "#Hv". iIntros "!# %vvs HΓ /=".
    iApply brel_value. iFrame. unfold sem_val_typed. simpl. iIntros. iFrame. done.
  Qed.     
  (* Base rules *)
  
  Lemma sem_typed_var τ Γ x :
    ⊢ sem_typed ((x, τ) :: Γ) x x sem_row_nil τ Γ.
  Proof.
    iIntros (γ) "!# /= [%v (%Hrw & Hτ & HΓ₁)] /=".
    rewrite !lookup_fmap. rewrite Hrw. simpl.
    iApply brel_value. iIntros. by iFrame.
  Qed. 

  Lemma sem_typed_unit Γ :
    ⊢ sem_typed Γ #()%V #()%V ⟨⟩ 𝟙 Γ.
  Proof.
    iIntros (γ) "!# HΓ₁ //=".
    iApply brel_value. iIntros. by iFrame.
  Qed.
  
  Lemma sem_typed_bool Γ (b : bool) :
    ⊢ sem_typed Γ #b #b ⟨⟩ 𝔹 Γ.
  Proof.
    iIntros (γ) "!# HΓ₁ //=".
    iApply brel_value. iFrame. iIntros. iFrame. iExists b. done.
  Qed.
  
  Lemma sem_typed_int Γ (i : Z) :
    ⊢ sem_typed Γ #i #i ⟨⟩ ℤ Γ.
  Proof.
    iIntros (γ) "!# HΓ₁ //=". 
    iApply brel_value. iFrame. iIntros. iFrame. iExists i; done.
  Qed.

  Lemma sem_typed_void_in_env τ Γ1 Γ2 e1 e2 x :
    ⊢ sem_typed ((x, ⊥) :: Γ1) e1 e2 ⟨⟩ τ Γ2.
  Proof.
    iIntros (γ) "!# /= [%v (%Hrw & [] & _)] /=". 
  Qed.

  Lemma sem_typed_closure τ ρ κ f x e1 e2 m :
    match f with BNamed f => BNamed f ≠ x | BAnon => True end →
    ⊢ sem_typed ((x, τ) ::? (f, τ -{ ρ }-[m]-> κ) ::? []) e1 e2 ρ κ [] -∗ 
    ⊨ᵥ (rec: f x := e1) ≤ (rec: f x := e2): (τ -{ ρ }-[m]-> κ).
  Proof.
    iIntros (?) "#He !#". iLöb as "IH".
    rewrite /sem_ty_arr /sem_ty_mbang /=.
    destruct m; simpl; last first.
    - iIntros "%v1 %v2 !# Hτ /=".
      brel_pures_l. brel_pures_r.
      destruct x; destruct f.
      + rewrite -!subst_map_binder_insert_2_empty /sem_typed /=.
        eassert (subst_map ∅ e1 = subst_map (fst <$> ∅) e1) as -> by done.
        eassert (subst_map ∅ e2 = subst_map (snd <$> ∅) e2) as -> by done.
        iApply brel_wand; [by iApply "He"|].
        iIntros (??) "!# ($&_)".
      + simpl. rewrite -!subst_map_singleton.
        eassert ({[s := (rec: s <> := e1)%V]} = fst <$> {[s := ((rec: s <> := e1)%V, (rec: s <> := e2)%V)]}) as -> by (rewrite fmap_insert //=).
        eassert ({[s := (rec: s <> := e2)%V]} = snd <$> {[s := ((rec: s <> := e1)%V, (rec: s <> := e2)%V)]}) as -> by (rewrite fmap_insert //=).
        iApply brel_wand; [iApply "He"|iIntros (??) "!# ($&_)"].
        solve_env.
      + simpl. rewrite -!subst_map_singleton.
        eassert ({[s := v1]} = fst <$> {[s := (v1, v2)]}) as -> by (rewrite fmap_insert //=).
        eassert ({[s := v2]} = snd <$> {[s := (v1, v2)]}) as -> by (rewrite fmap_insert //=).
        iApply (brel_wand with "[Hτ]"); [iApply "He"|iIntros (??) "!# ($&_)"].
        solve_env.
      + rewrite -!subst_map_binder_insert_2_empty //=.
        eassert (<[s0 := _]> (<[s:=v1]> ∅) = fst <$> (<[s0:=(_,(rec: s0 s := e2)%V)]> (<[s:=(v1, v2)]> ∅))) as -> by (rewrite !fmap_insert //=).
        eassert (<[s0 := _]> (<[s:=v2]> ∅) = snd <$> (<[s0:=((rec: s0 s := e1)%V,_)]> (<[s:=(v1, v2)]> ∅))) as -> by (rewrite !fmap_insert //=).
        iApply (brel_wand with "[Hτ]"); [iApply "He"|iIntros (??) "!# ($&_)"].
        solve_env. 
        by assert (s ≠ s0) by (intros ?; simplify_eq).
    - iIntros "%v1 %v2 Hτ /=".
      brel_pures_l. brel_pures_r.
      destruct x; destruct f.
      + rewrite -!subst_map_binder_insert_2_empty /sem_typed /=.
        eassert (subst_map ∅ e1 = subst_map (fst <$> ∅) e1) as -> by done.
        eassert (subst_map ∅ e2 = subst_map (snd <$> ∅) e2) as -> by done.
        iApply brel_wand; [by iApply "He"|].
        iIntros (??) "!# ($&_)".
      + simpl. rewrite -!subst_map_singleton.
        eassert ({[s := (rec: s <> := e1)%V]} = fst <$> {[s := ((rec: s <> := e1)%V, (rec: s <> := e2)%V)]}) as -> by (rewrite fmap_insert //=).
        eassert ({[s := (rec: s <> := e2)%V]} = snd <$> {[s := ((rec: s <> := e1)%V, (rec: s <> := e2)%V)]}) as -> by (rewrite fmap_insert //=).
        iApply brel_wand; [iApply "He"|iIntros (??) "!# ($&_)"].
        solve_env.
      + simpl. rewrite -!subst_map_singleton.
        eassert ({[s := v1]} = fst <$> {[s := (v1, v2)]}) as -> by (rewrite fmap_insert //=).
        eassert ({[s := v2]} = snd <$> {[s := (v1, v2)]}) as -> by (rewrite fmap_insert //=).
        iApply (brel_wand with "[Hτ]"); [iApply "He"|iIntros (??) "!# ($&_)"].
        solve_env.
      + rewrite -!subst_map_binder_insert_2_empty //=.
        eassert (<[s0 := _]> (<[s:=v1]> ∅) = fst <$> (<[s0:=(_,(rec: s0 s := e2)%V)]> (<[s:=(v1, v2)]> ∅))) as -> by (rewrite !fmap_insert //=).
        eassert (<[s0 := _]> (<[s:=v2]> ∅) = snd <$> (<[s0:=((rec: s0 s := e1)%V,_)]> (<[s:=(v1, v2)]> ∅))) as -> by (rewrite !fmap_insert //=).
        iApply (brel_wand with "[Hτ]"); [iApply "He"|iIntros (??) "!# ($&_)"].
        solve_env. 
        by assert (s ≠ s0) by (intros ?; simplify_eq).
  Qed.
  
  Lemma sem_val_typed_sub v1 v2 κ τ : 
    ⊢ κ ≤ₜ τ -∗ ⊨ᵥ v1 ≤ v2 : κ -∗ ⊨ᵥ v1 ≤ v2 : τ.
  Proof.
    iIntros "#Hlt #Hκ !#".
    rewrite /sem_val_typed //=.
    by iApply "Hlt".
  Qed. 

  Lemma sem_typed_Tclosure τ v1 v2 :
    ⊢ (∀ α, ⊨ᵥ v1 ≤ v2 : τ α) -∗ 
    ⊨ᵥ v1 ≤ v2 : (∀ₜ α, τ α).
  Proof.
    iIntros "#He !# %u". rewrite /sem_val_typed /=. iApply "He".
  Qed.
  
  (* row abstraction and application *)
  Lemma sem_typed_Rclosure C v1 v2 : 
    ⊢ (∀ θ, ⊨ᵥ v1 ≤ v2 : C θ) -∗
    ⊨ᵥ v1 ≤ v2 : (∀ᵣ θ , C θ)%T.
  Proof.
    iIntros "#He !# %u". rewrite /sem_val_typed /=. iApply "He".
  Qed.
  
  (* mode abstraction and application *)
  Lemma sem_typed_Mclosure C v1 v2 : 
    ⊢ (∀ ν, ⊨ᵥ v1 ≤ v2 : C ν) -∗
    ⊨ᵥ v1 ≤ v2 : (∀ₘ ν , C ν)%T.
  Proof.
    iIntros "#He !# %u". rewrite /sem_val_typed /=. iApply "He". 
  Qed.

  (* mode abstraction and application *)
  Lemma sem_val_typed_bang v1 v2 τ :
    ⊢ ⊨ᵥ v1 ≤ v2 : τ -∗
           ⊨ᵥ v1 ≤ v2 : ![MS] τ.
  Proof. iIntros "#He !# //". Qed.

  (* Subsumption rule *)
  Lemma sem_typed_sub Γ₁ Γ₁' Γ₂ Γ₂' e1 e2 ρ ρ' τ τ':
    ⊢ Γ₁  ≤ₑ Γ₁' -∗
    Γ₂' ≤ₑ Γ₂ -∗
    ρ'  ≤ᵣ ρ -∗ 
    τ'  ≤ₜ τ -∗
    sem_typed Γ₁' e1 e2 ρ' τ' Γ₂' -∗ sem_typed Γ₁ e1 e2 ρ τ Γ₂.
  Proof.
    iIntros "#HΓ₁le #HΓ₂le #Hρle #Hτle #He !# %γ HΓ₁ //=".
    iDestruct ("HΓ₁le" with "HΓ₁") as "HΓ₁'".
    rewrite -(to_iThyIfMonoMS (iLblSig_to_iLblThy ρ)).
    iApply (brel_mono with "[Hρle] [HΓ₁']"); [by iApply "Hρle"|by iApply "He" |]. simpl.
    iIntros "!# % % (Hτ & HΓ)".
    iSplitL "Hτ"; [by iApply "Hτle"|by iApply "HΓ₂le"].
  Qed.

  (* Convenient Subsumption rules *)
  Corollary sem_typed_sub_ty τ' τ Γ1 Γ2 e1 e2 ρ :
  ⊢ τ' ≤ₜ τ -∗
  (sem_typed Γ1 e1 e2 ρ τ' Γ2) -∗ (sem_typed Γ1 e1 e2 ρ τ Γ2).
  Proof.
    iIntros "#Hτ".
    iApply (sem_typed_sub Γ1 Γ1 Γ2 Γ2 _ _ ρ ρ);
      (iApply row_le_refl || iApply env_le_refl || done). 
  Qed.

  Corollary sem_typed_sub_row ρ ρ' Γ1 Γ2 e1 e2 τ :
    ⊢ ρ' ≤ᵣ ρ -∗
    (sem_typed Γ1 e1 e2 ρ' τ Γ2) -∗ (sem_typed Γ1 e1 e2 ρ τ Γ2).
  Proof.
    iIntros "#Hρ".
    iApply (sem_typed_sub Γ1 Γ1 Γ2 Γ2 _ _ ρ ρ' τ τ) ; try done.
    - iApply env_le_refl.
    - iApply env_le_refl.
    - iApply ty_le_refl.
  Qed.

  Corollary sem_typed_sub_nil Γ1 Γ2 e1 e2 τ ρ :
   ⊢ (sem_typed Γ1 e1 e2 ⟨⟩ τ Γ2) -∗ (sem_typed Γ1 e1 e2 ρ τ Γ2).
  Proof. iApply sem_typed_sub_row. iApply row_le_nil. Qed.
  
  Corollary sem_typed_sub_u2aarr Γ1 Γ2 e1 e2 τ κ ρ ρ' :
    ⊢ (sem_typed Γ1 e1 e2 ρ' (τ -{ ρ }-> κ) Γ2) -∗ (sem_typed Γ1 e1 e2 ρ' (τ -{ ρ }-∘ κ) Γ2).
  Proof.
    iIntros "#He".
    iApply sem_typed_sub_ty; [iApply ty_le_u2aarr|done].
  Qed.

  Corollary sem_typed_sub_env Γ1 Γ1' Γ2 e1 e2 ρ τ :
    ⊢ Γ1 ≤ₑ Γ1' -∗
    (sem_typed Γ1' e1 e2 ρ τ Γ2) -∗ (sem_typed Γ1 e1 e2 ρ τ Γ2).
  Proof.
    iIntros "#HΓ₁".
    iApply (sem_typed_sub Γ1 Γ1' Γ2 Γ2 _ _ ρ ρ τ τ) => //.
    - iApply env_le_refl.
    - iApply row_le_refl.
    - iApply ty_le_refl.
  Qed.

  Corollary sem_typed_sub_env_final Γ1 Γ2 Γ2' e1 e2 ρ τ :
    ⊢ Γ2' ≤ₑ Γ2 -∗
    (sem_typed Γ1 e1 e2 ρ τ Γ2') -∗ (sem_typed Γ1 e1 e2 ρ τ Γ2).
  Proof.
    iIntros "#HΓ₂".
    iApply (sem_typed_sub Γ1 Γ1 Γ2 Γ2' _ _ ρ ρ τ τ).
    - iApply env_le_refl.
    - done.
    - iApply row_le_refl.
    - iApply ty_le_refl.
  Qed.

  Corollary sem_typed_swap_second Γ1 Γ2 x y e1 e2 ρ τ1 τ2 κ :
    ⊢ (sem_typed ((y, τ2) :: (x, τ1) :: Γ1) e1 e2 ρ κ Γ2) -∗ 
    (sem_typed ((x, τ1) :: (y, τ2) :: Γ1) e1 e2 ρ κ Γ2).
  Proof.
    iIntros "He".
    iApply sem_typed_sub_env; [iApply env_le_swap_second|iApply "He"].
  Qed.

  Corollary sem_typed_swap_third Γ₁ Γ₂ x y z e1 e2 ρ τ₁ τ₂ τ₃ κ :
    ⊢ (sem_typed ((z, τ₃) :: (x, τ₁) :: (y, τ₂) :: Γ₁) e1 e2 ρ κ Γ₂) -∗ 
    (sem_typed ((x, τ₁) :: (y, τ₂) :: (z, τ₃) :: Γ₁) e1 e2 ρ κ Γ₂).
  Proof.
    iIntros "He".
    iApply sem_typed_sub_env; [|iApply "He"].
    iApply env_le_trans; iApply env_le_swap_third.
  Qed.

  Corollary sem_typed_swap_env_singl Γ1 Γ2 x e1 e2 ρ τ κ :
    ⊢ (sem_typed (Γ1 ++ [(x, τ)]) e1 e2 ρ κ Γ2) -∗ 
    (sem_typed ((x, τ) :: Γ1) e1 e2 ρ κ Γ2). 
  Proof.
    iIntros "He".
    iApply sem_typed_sub_env; [|iApply "He"].
    iApply env_le_swap_env_sing.
  Qed.

 (* Corollary sem_typed_contraction Γ1 Γ2 x e1 e2 ρ τ κ `{! MultiT τ} :
    ⊢ sem_typed ((x, τ) :: (x, τ) :: Γ1) e1 e2 ρ κ Γ2 -∗ 
    sem_typed ((x, τ) :: Γ1) e1 e2 ρ κ Γ2.
  Proof.
    iIntros "He".
    iApply sem_typed_sub_env; 
      [by iApply env_le_contraction|iApply "He"].
  Qed.*)

 (* Corollary sem_typed_weaken Γ1 Γ2 x e1 e2 ρ τ κ :
    ⊢ (sem_typed Γ1 e1 e2 ρ κ Γ2) -∗ (sem_typed ((x, τ) :: Γ1) e1 e2 ρ κ Γ2).
  Proof.
    iIntros "He".
    iApply sem_typed_sub_env; [iApply env_le_weaken|iApply "He"].
  Qed.*)

  Corollary sem_typed_weaken_env Γ Γ1 Γ2 e1 e2 ρ τ :
    ⊢ (sem_typed Γ1 e1 e2 ρ τ Γ2) -∗ (sem_typed (Γ ++ Γ1) e1 e2 ρ τ Γ2).
  Proof.
    iIntros "#He".
    iInduction Γ as [|[x κ] Γ'] "IH"; simpl.
    { iApply "He". }
    iApply sem_typed_sub_env; [iApply env_le_weaken|iApply "IH"].
  Qed.

  (* TODO: type-related rules -- figure out where to place these *)
  Lemma brel_mono_on_prop e1 e2 ρ P R :
    ⊢ mono_prot_on_prop ρ P -∗ P -∗
    BREL e1 ≤ e2 <| iLblSig_to_iLblThy ρ |> {{ R }} -∗
    BREL e1 ≤ e2 <| iLblSig_to_iLblThy ρ |> {{ λ v1 v2, R v1 v2 ∗ P }}.
  Proof.
    iIntros "#Hmono HP".
    iIntros "Hbrel #Hvalid Hdistinct".
    iDestruct ("Hbrel" with "[$][$]") as "Hrel".
    iLöb as "IH" forall (e1 e2).
    rewrite !rel_unfold /rel_pre.
    iIntros "%k1 %k2 %T Hkwp".
    iApply "Hrel".
    iSplit.
    - iIntros (v1 v2) "HR". iApply "Hkwp". iFrame.
    - iIntros (e1' e2' Q) "HX #Hrel".
      iDestruct "Hkwp" as "[_ Hkwp]".
      (* set Q' := (λ s1 s2, REL s1 ≤ s2 <|iThyMono Y|> {{S}})%I. *)
      iApply ("Hkwp" $! e1' e2' (λ v1 v2, Q v1 v2 ∗ P) with "[HP HX]"); first iApply ("Hmono" with "[$][$]").
      iIntros (??) "!# !> (HQ & HP)".
      iApply ("IH" with "[$]"). by iApply "Hrel".
  Qed.
  
  Lemma sem_typed_frame_gen Γ1 e1 e2 ρ x τ κ Γ2 `{! ρ ᵣ⪯ₜ τ }:
    ⊢ sem_typed Γ1 e1 e2 ρ κ Γ2 -∗
    sem_typed ((x, τ) :: Γ1) e1 e2 ρ κ ((x, τ) :: Γ2).
  Proof.
    iIntros "#He %γ !# (%vv & %Hrw & Hτ & HΓ1)".
    iApply (brel_wand _ _ _ (λ v1 v2, (κ v1 v2 ∗ Γ2 ⊨ₑ γ) ∗ τ vv.1 vv.2) with "[Hτ HΓ1]").
    { iApply (brel_mono_on_prop with "[] [Hτ]"); [iApply row_type_sub |iApply "Hτ"|]. by iApply "He". }
    iIntros "!# % % ((Hκ & HΓ2) & Hτ)". iFrame. iExists vv. iFrame. by iPureIntro.
  Qed.

  Corollary sem_typed_frame Γ1 e1 e2 (ρ : sem_row Σ) x τ κ Γ2 `{! OnceR ρ}:
    ⊢ sem_typed Γ1 e1 e2 ρ κ Γ2 -∗
    sem_typed ((x, τ) :: Γ1) e1 e2 ρ κ ((x, τ) :: Γ2).
  Proof. iApply sem_typed_frame_gen. Qed.

  Corollary sem_typed_frame_ms Γ1 e1 e2 ρ x τ κ Γ2 `{! MultiT τ }:
    ⊢ sem_typed Γ1 e1 e2 ρ κ Γ2 -∗
    sem_typed ((x, τ) :: Γ1) e1 e2 ρ κ ((x, τ) :: Γ2).
  Proof. iApply sem_typed_frame_gen. Qed.

  Lemma sem_typed_frame_env_gen Γ1 Γ' e1 e2 (ρ : sem_row Σ) τ Γ2 `{! ρ ᵣ⪯ₑ Γ' }:
    ⊢ sem_typed Γ1 e1 e2 ρ τ Γ2 -∗
    sem_typed (Γ' ++ Γ1) e1 e2 ρ τ (Γ' ++ Γ2).
  Proof.
    iIntros "#He %γ !# HΓ'Γ₁".
    iDestruct (env_sem_typed_app with "HΓ'Γ₁") as "[HΓ' HΓ1]".
    iApply (brel_wand _ _ _ (λ v1 v2, (τ v1 v2 ∗ Γ2 ⊨ₑ γ) ∗ Γ' ⊨ₑ γ)  with "[HΓ' HΓ1]").
    { iApply (brel_mono_on_prop with "[][HΓ']"); [iApply row_env_sub| iFrame |by iApply "He"]. }
    iIntros "!# % % ((Hτ & HΓ2) & HΓ')". iFrame.
    iApply env_sem_typed_app. iFrame.
  Qed.

  Corollary sem_typed_frame_env Γ1 Γ' e1 e2 (ρ : sem_row Σ) τ Γ2 `{! OnceR ρ}:
    ⊢ sem_typed Γ1 e1 e2 ρ τ Γ2 -∗
    sem_typed (Γ' ++ Γ1) e1 e2 ρ τ (Γ' ++ Γ2).
  Proof. iApply sem_typed_frame_env_gen. Qed.

  Corollary sem_typed_frame_env_ms Γ1 Γ' e1 e2 ρ τ Γ2 `{! MultiE Γ'} :
    ⊢ sem_typed Γ1 e1 e2 ρ τ Γ2 -∗
    sem_typed (Γ' ++ Γ1) e1 e2 ρ τ (Γ' ++ Γ2).
  Proof. iApply sem_typed_frame_env_gen. Qed.

  Corollary sem_typed_unit' Γ ρ : 
    ⊢ sem_typed Γ #()%V #()%V ρ 𝟙 Γ.
  Proof.
    iApply sem_typed_sub_nil. iApply sem_typed_unit.
  Qed.
  
  Corollary sem_typed_bool' Γ ρ (b : bool) : 
    ⊢ sem_typed Γ #b #b ρ 𝔹 Γ.
  Proof.
    iApply sem_typed_sub_nil. iApply sem_typed_bool.
  Qed.
  
  Corollary sem_typed_int' Γ ρ (i : Z) : 
    ⊢ sem_typed Γ #i #i ρ ℤ Γ.
  Proof.
    iApply sem_typed_sub_nil. iApply sem_typed_int.
  Qed.
  
  Corollary sem_typed_var' τ Γ ρ x : 
    ⊢ sem_typed ((x, τ) :: Γ) x x ρ τ Γ.
  Proof.
    iApply sem_typed_sub_nil. iApply sem_typed_var.
  Qed.

  (* bang intro *)
  Lemma sem_typed_mbang m Γ e1 e2 τ `{ m ₘ⪯ₑ Γ } :
    ⊢ (sem_oval_typed Γ e1 e2 τ) -∗
    sem_oval_typed Γ e1 e2 (![m] τ).
  Proof.
    iIntros "#He !# %γ HΓ /=". 
    inv H. iDestruct (mode_env_sub with "HΓ") as "HΓ". destruct m; simpl.
    - iDestruct ("He" with "HΓ") as "He'". done.
    - rewrite /sem_ty_mbang /=. iDestruct "HΓ" as "#HΓ".
      iDestruct ("He" with "HΓ") as "Hprel".
      by iDestruct (prel_intuitionistically with "Hprel") as "H".
  Qed.

  (* λ-calculus rules *)
 
  Lemma sem_oval_typed_afun τ ρ Γ1 x e1 e2 κ: 
    x ∉ (env_dom Γ1) →
    ⊢ sem_typed ((x,τ) ::? Γ1) e1 e2 ρ κ [] -∗
    sem_oval_typed Γ1 (λ: x, e1) (λ: x, e2) (τ -{ ρ }-∘ κ).
  Proof.
    iIntros (?) "#He !# %γ HΓ1 //=".
    rewrite /prel /=. iExists _,_,1%nat,1%nat.
    iSplit.
    - iPureIntro. repeat split.
      all: by apply pure_recc.
    - iNext. rewrite /sem_ty_arr /=. 
      iIntros (??) "Hτ".
      iApply brel_pure_step_r; first done. 
      iApply brel_pure_step_later; first done; iModIntro. simpl.
      rewrite -!subst_map_binder_insert.
      assert (w1 = fst (w1, w2) ∧ w2 = snd (w1, w2)) as (-> & ->) by done.
      rewrite -!binder_insert_fmap /=.
      iApply (brel_wand with "[HΓ1 Hτ]"); [iApply "He"| iIntros "!# % % [$ _] //="].
      destruct x; solve_env.
  Qed. 
  
  Lemma sem_oval_typed_ufun τ ρ κ Γ1 f x e1 e2 `{! MultiE Γ1 }:
    x ∉ (env_dom Γ1) → f ∉ (env_dom Γ1) → 
    match f with BNamed f => BNamed f ≠ x | BAnon => True end →
    ⊢ sem_typed ((x, τ) ::? (f, τ -{ ρ }-> κ) ::? Γ1) e1 e2 ρ κ [] -∗
    sem_oval_typed Γ1 (rec: f x := e1) (rec: f x := e2) (τ -{ ρ }-> κ).
  Proof.
    iIntros (???) "#He !# %γ #HΓ1 //=".
    rewrite /prel /=. iExists _,_,1%nat,1%nat.
    iSplit; first (iPureIntro; repeat split; by apply pure_recc).
    iNext. iLöb as "IH". rewrite /sem_ty_mbang /sem_ty_arr /=.
    iIntros "!# % % Hτ".
    iApply brel_pure_step_r; first done.
    iApply brel_pure_step_later; first done. iModIntro.
    destruct f; destruct x; simpl.
    - iApply brel_wand;
        [by iApply "He"|iIntros (??) "!# ($&_)"].
    - rewrite -!subst_map_insert. 
      assert (w1 = fst (w1, w2) ∧ w2 = snd (w1, w2)) as (->&->) by done.
      rewrite -!fmap_insert. simpl.  
      iApply (brel_wand with "[Hτ]"); [iApply "He"|iIntros (??) "!# ($&_)"].
      solve_env.
    - rewrite -!subst_map_insert.
      assert ((rec: _ _ := _)%V = fst (_,(rec: s <> := subst_map (delete s (snd <$> γ)) e2)%V)) as -> by done.
      assert ((rec: s <> := subst_map _ e2)%V = snd ((rec: s <> := subst_map (delete s (fst <$> γ)) e1)%V, _)) as -> by done.
      rewrite -!fmap_insert; simpl.
      iApply brel_wand;
        [iApply "He"|iIntros (??) "!# ($&_)"].
      solve_env.
    - assert (s ≠ s0) by (intros ?; simplify_eq).
      do 2 (rewrite subst_subst_ne; last done;
            rewrite -subst_map_insert;
            rewrite -delete_insert_ne; last done;
            rewrite -subst_map_insert).
      assert (w1 = fst (w1, w2) ∧ w2 = snd (w1, w2)) as (->&->) by done.
      rewrite -!fmap_insert; simpl.
      assert ((rec: _ _ := _)%V = fst (_,(rec: s s0 := subst_map (delete s0 (delete s (snd <$> γ))) e2)%V)) as -> by done.
      assert ((rec: s s0 := subst_map _ e2)%V = snd ((rec: s s0 := subst_map (delete s0 (delete s (fst <$> γ)))  e1)%V, _)) as -> by done.
      rewrite -!fmap_insert; simpl.
      iApply (brel_wand with "[Hτ]"); [iApply "He"|iIntros (??) "!# ($ &_)"].
      solve_env.
      by do 2 (rewrite -env_sem_typed_insert; last done).
  Qed.

  (* Weaken a [![MS]]-wrapped oval (a duplicable closure) to [![m]] for
     an arbitrary mode [m]: [![MS]τ = □(τ ..)] is the strongest mbang and
     entails [![m]τ = □?m(τ ..)] pointwise. *)
  Lemma sem_oval_typed_mbang_MS_weaken m Γ e1 e2 τ :
    ⊢ sem_oval_typed Γ e1 e2 (![MS] τ) -∗ sem_oval_typed Γ e1 e2 (![m] τ).
  Proof.
    iIntros "#He !# %γ HΓ /=".
    iDestruct ("He" with "HΓ") as "Hprel".
    iApply (prel_mono with "[] Hprel").
    iIntros (w1 w2). rewrite /sem_ty_mbang /=.
    iIntros "#H". by iApply bi.intuitionistically_intuitionistically_if.
  Qed.

  (* Recursive-closure oval at an arbitrary mode [m]: build the [![MS]]
     version with [sem_oval_typed_ufun] (needs [MultiE Γ1]) then weaken. *)
  Lemma sem_oval_typed_ufun_mode τ ρ κ m Γ1 f x e1 e2 `{! MultiE Γ1 }:
    x ∉ (env_dom Γ1) → f ∉ (env_dom Γ1) →
    match f with BNamed f => BNamed f ≠ x | BAnon => True end →
    ⊢ sem_typed ((x, τ) ::? (f, τ -{ ρ }-> κ) ::? Γ1) e1 e2 ρ κ [] -∗
    sem_oval_typed Γ1 (rec: f x := e1) (rec: f x := e2)
      (![m] (sem_ty_arr ρ τ κ)).
  Proof.
    iIntros (???) "#He".
    iApply sem_oval_typed_mbang_MS_weaken.
    by iApply (sem_oval_typed_ufun with "He").
  Qed.

  (* Recursive-closure oval taking the body context in the exact shape the
     syntactic [Rec] rules produce: the recursive binder [f] comes first
     and is typed at the rule's mode [m] (its interpretation), i.e.
     [![m](arr)].  Internally we reduce to [sem_oval_typed_ufun_mode]
     (whose body context is [(x,τ) ::? (f, ![MS](arr)) ::? Γ1]) by (1)
     swapping [f] and [x] and (2) weakening the recursive binder's type
     from [![MS](arr)] (the duplicable closure the recursion provides) down
     to [![m](arr)] via [ty_le_mbang_elim_MS]. *)
  Lemma sem_oval_typed_ufun_rec τ ρ κ m Γ1 f x e1 e2 `{! MultiE Γ1 }:
    x ∉ (env_dom Γ1) → f ∉ (env_dom Γ1) →
    match f with BNamed f => BNamed f ≠ x | BAnon => True end →
    ⊢ sem_typed ((f, ![m] (sem_ty_arr ρ τ κ)) ::? (x, τ) ::? Γ1)
        e1 e2 ρ κ [] -∗
    sem_oval_typed Γ1 (rec: f x := e1) (rec: f x := e2)
      (![m] (sem_ty_arr ρ τ κ)).
  Proof.
    iIntros (Hx Hf Hfx) "#He".
    iApply (sem_oval_typed_ufun_mode τ ρ κ m Γ1 f x e1 e2 Hx Hf Hfx).
    iApply (sem_typed_sub_env with "[] He").
    destruct f as [|sf]; destruct x as [|sx]; simpl.
    - iApply env_le_refl.
    - iApply env_le_refl.
    - iApply env_le_cons; [iApply env_le_refl| iApply ty_le_mbang_elim_MS].
    - iApply env_le_trans; [iApply env_le_swap_second|].
      iApply env_le_cons; [iApply env_le_refl|iApply ty_le_mbang_elim_MS].
  Qed.

  (* As [sem_oval_typed_ufun_rec] but with the body context in the order the
     [Rec_pure] rule produces: argument binder [x] first, recursive binder
     [f] second (typed at [![m](arr)]).  Since [sem_oval_typed_ufun_mode]
     already expects [(x,τ) ::? (f, ![MS](arr)) ::? Γ1] no swap is needed —
     only the [![MS] → ![m]] weakening of the [f] slot. *)
  Lemma sem_oval_typed_ufun_rec_xf τ ρ κ m Γ1 f x e1 e2 `{! MultiE Γ1 }:
    x ∉ (env_dom Γ1) → f ∉ (env_dom Γ1) →
    match f with BNamed f => BNamed f ≠ x | BAnon => True end →
    ⊢ sem_typed ((x, τ) ::? (f, ![m] (sem_ty_arr ρ τ κ)) ::? Γ1)
        e1 e2 ρ κ [] -∗
    sem_oval_typed Γ1 (rec: f x := e1) (rec: f x := e2)
      (![m] (sem_ty_arr ρ τ κ)).
  Proof.
    iIntros (Hx Hf Hfx) "#He".
    iApply (sem_oval_typed_ufun_mode τ ρ κ m Γ1 f x e1 e2 Hx Hf Hfx).
    iApply (sem_typed_sub_env with "[] He").
    destruct f as [|sf]; destruct x as [|sx]; simpl.
    - iApply env_le_refl.
    - iApply env_le_refl.
    - iApply env_le_cons; [iApply env_le_refl|iApply ty_le_mbang_elim_MS].
    - iApply env_le_cons; [|iApply ty_le_refl].
      iApply env_le_cons; [iApply env_le_refl|iApply ty_le_mbang_elim_MS].
  Qed.

  (* Pure compatibility: pairs and injections at the oval level. *)
  Lemma sem_oval_typed_pair (Γ1 Γ2 : env Σ) e1 e1' e2 e2' τ κ :
    ⊢ sem_oval_typed Γ1 e1 e1' τ -∗
    sem_oval_typed Γ2 e2 e2' κ -∗
    sem_oval_typed (Γ1 ++ Γ2) (Pair e1 e2) (Pair e1' e2') (sem_ty_prod τ κ).
  Proof.
    iIntros "#H1 #H2". rewrite /sem_oval_typed /tc_opaque.
    iIntros (vs) "!> HΓ /=".
    iDestruct (env_sem_typed_app with "HΓ") as "(HΓ1 & HΓ2)".
    iDestruct ("H1" with "HΓ1") as "H1'".
    iDestruct ("H2" with "HΓ2") as "H2'".
    iPoseProof (prel_pair with "H1' H2'") as "Hp".
    iApply (prel_mono with "[] Hp").
    iIntros (w1 w2) "(%a1 & %a2 & %b1 & %b2 & %Hw1 & %Hw2 & HΦ & HΨ)".
    rewrite /sem_ty_prod. iExists a1, a2, b1, b2. by iFrame.
  Qed.

  Lemma sem_oval_typed_injl (Γ : env Σ) e e' τ κ :
    ⊢ sem_oval_typed Γ e e' τ -∗
    sem_oval_typed Γ (InjL e) (InjL e') (sem_ty_sum τ κ).
  Proof.
    iIntros "#H". rewrite /sem_oval_typed /tc_opaque.
    iIntros (vs) "!> HΓ /=".
    iDestruct ("H" with "HΓ") as "H'".
    iPoseProof (prel_injl with "H'") as "Hp".
    iApply (prel_mono with "[] Hp").
    iIntros (w1 w2) "(%a1 & %a2 & %Hw1 & %Hw2 & HΦ)".
    rewrite /sem_ty_sum. iExists a1, a2. iLeft. by iFrame.
  Qed.

  Lemma sem_oval_typed_injr (Γ : env Σ) e e' τ κ :
    ⊢ sem_oval_typed Γ e e' κ -∗
    sem_oval_typed Γ (InjR e) (InjR e') (sem_ty_sum τ κ).
  Proof.
    iIntros "#H". rewrite /sem_oval_typed /tc_opaque.
    iIntros (vs) "!> HΓ /=".
    iDestruct ("H" with "HΓ") as "H'".
    iPoseProof (prel_injr with "H'") as "Hp".
    iApply (prel_mono with "[] Hp").
    iIntros (w1 w2) "(%a1 & %a2 & %Hw1 & %Hw2 & HΦ)".
    rewrite /sem_ty_sum. iExists a1, a2. iRight. by iFrame.
  Qed.

  (* Pure compatibility: type conversion, recursive and existential types. *)
  Lemma sem_oval_typed_type_cong Γ e1 e2 (τ τ' : sem_ty Σ) :
    (τ ≡ τ')%stdpp →
    sem_oval_typed Γ e1 e2 τ' ⊢ sem_oval_typed Γ e1 e2 τ.
  Proof.
    iIntros (Hτ) "#He". rewrite /sem_oval_typed /tc_opaque.
    iIntros (vs) "!> HΓ /=".
    iApply (prel_mono with "[] (He HΓ)").
    iIntros (w1 w2) "H". rewrite (Hτ w1 w2). iExact "H".
  Qed.

  (* Mirror of [sem_typed_sub]: contravariant in the context, covariant in
     the type. *)
  Lemma sem_oval_typed_sub Γ Γ' e1 e2 τ' τ :
    ⊢ Γ ≤ₑ Γ' -∗ τ' ≤ₜ τ -∗
      sem_oval_typed Γ' e1 e2 τ' -∗ sem_oval_typed Γ e1 e2 τ.
  Proof.
    iIntros "#HΓle #Hτle #He !# %vs HΓ /=".
    iDestruct ("HΓle" with "HΓ") as "HΓ'".
    iApply (prel_mono with "[] (He HΓ')").
    iIntros (w1 w2) "H". by iApply "Hτle".
  Qed.

  Lemma sem_oval_typed_fold C Γ e1 e2 `{NonExpansive C} :
    ⊢ sem_oval_typed Γ e1 e2 (C (μₜ α, C α)) -∗
    sem_oval_typed Γ e1 e2 (μₜ α, C α).
  Proof.
    iIntros "#He". rewrite /sem_oval_typed /tc_opaque.
    iIntros (vs) "!> HΓ /=".
    iApply (prel_mono with "[] (He HΓ)").
    iIntros (w1 w2) "H". by iApply sem_ty_rec_unfold.
  Qed.

  Lemma sem_oval_typed_pack C τ Γ e1 e2 :
    ⊢ sem_oval_typed Γ e1 e2 (C τ) -∗
    sem_oval_typed Γ e1 e2 (∃ₜ α, C α).
  Proof.
    iIntros "#He". rewrite /sem_oval_typed /tc_opaque.
    iIntros (vs) "!> HΓ /=".
    iApply (prel_mono with "[] (He HΓ)").
    iIntros (w1 w2) "H". by iExists _.
  Qed.

  (* Unfolding takes one step ([rec_unfold] is [λ x, x]); that step pays for
     the later in [sem_ty_rec_unfold]. *)
  Lemma sem_oval_typed_unfold C Γ e1 e2 `{NonExpansive C} :
    ⊢ sem_oval_typed Γ e1 e2 (μₜ α, C α) -∗
    sem_oval_typed Γ (rec_unfold e1) (rec_unfold e2) (C (μₜ α, C α)).
  Proof.
    iIntros "#He". rewrite /sem_oval_typed /tc_opaque.
    iIntros (vs) "!> HΓ /=".
    iDestruct (prel_steps_to_val with "(He HΓ)")
      as (v1 v2 n1 n2) "(%Hs1 & %Hs2 & HΦ)".
    iApply (prel_of_steps _ _ v1 v2 _ _ (n1 + 1)%nat _
              (rec_unfold_nsteps _ _ _ Hs1) (rec_unfold_nsteps _ _ _ Hs2));
      first lia.
    rewrite bi.laterN_add.
    iApply (bi.laterN_wand with "[] HΦ"). iApply bi.laterN_intro.
    iIntros "HΦ". iEval (rewrite sem_ty_rec_unfold) in "HΦ".
    iNext. iExact "HΦ".
  Qed.

  (* The unpacked value is only related [n1] laters from now, but the body
     needs it now.  [prel_continue] bridges this given that the body
     terminates for every value substituted for [x] (the two termination
     premises; for pure-typed bodies they follow from [pure_terminates]). *)
  Lemma sem_oval_typed_unpack C κ Γ1 Γ2 (x : binder) e1 e1' e2 e2' :
    (match x with BNamed s => s ∉ env_dom Γ2 | BAnon => True end) →
    (∀ (m : gmap string val) (v : val), (∀ y, y ∈ env_dom Γ2 → y ∈ dom m) →
       ∃ (w : val) k, nsteps pure_step k (subst_map (binder_insert x v m) e2) (of_val w)) →
    (∀ (m : gmap string val) (v : val), (∀ y, y ∈ env_dom Γ2 → y ∈ dom m) →
       ∃ (w : val) k, nsteps pure_step k (subst_map (binder_insert x v m) e2') (of_val w)) →
    ⊢ sem_oval_typed Γ1 e1 e1' (∃ₜ α, C α) -∗
    (∀ τ, sem_oval_typed
            (match x with BNamed s => (s, C τ) :: Γ2 | BAnon => Γ2 end)
            e2 e2' κ) -∗
    sem_oval_typed (Γ1 ++ Γ2) (unpack: x := e1 in e2)%E
      (unpack: x := e1' in e2')%E κ.
  Proof.
    iIntros (Hx Ht Ht') "#He1 #He2". rewrite /sem_oval_typed /tc_opaque.
    iIntros (vs) "!> HΓ /=".
    iDestruct (env_sem_typed_app with "HΓ") as "(HΓ1 & HΓ2)".
    iDestruct (env_sem_typed_dom with "HΓ2") as %Hdom.
    iDestruct ("He1" with "HΓ1") as "H1".
    set (b1 := subst_map (binder_delete x (fst <$> vs)) e2).
    set (b2 := subst_map (binder_delete x (snd <$> vs)) e2').
    assert (T1 : ∀ v, ∃ (w : val) k, nsteps pure_step k (val_subst' x v b1) (of_val w)).
    { intros v. rewrite /b1 -subst_map_binder_insert. apply Ht.
      intros y Hy. rewrite dom_fmap_L. by apply Hdom. }
    assert (T2 : ∀ v, ∃ (w : val) k, nsteps pure_step k (val_subst' x v b2) (of_val w)).
    { intros v. rewrite /b2 -subst_map_binder_insert. apply Ht'.
      intros y Hy. rewrite dom_fmap_L. by apply Hdom. }
    iDestruct (prel_continue _ _ _ κ (λ v, val_subst' x v b1) (λ v, val_subst' x v b2)
                 T1 T2 with "H1 [HΓ2]")
      as (v1 v1' w w' n1 n1' m m') "(%Hs1 & %Hs1' & %Hm & %Hm' & Hκ)".
    { iIntros (u u') "Hu". iDestruct "Hu" as (τ) "Hτ".
      rewrite /b1 /b2. destruct x as [|s]; simpl.
      - iApply ("He2" $! τ with "HΓ2").
      - iAssert (((s, C τ) :: Γ2) ⊨ₑ (<[s:=(u,u')]> vs))%I
          with "[HΓ2 Hτ]" as "Henv".
        { rewrite env_sem_typed_cons. iSplitL "Hτ".
          { iExists u, u'. iSplitR "Hτ"; [iPureIntro; by simplify_map_eq|iFrame]. }
          iApply (bi.equiv_entails_1_1 _ _
                    (env_sem_typed_insert Γ2 vs s (u,u') Hx) with "HΓ2"). }
        iDestruct ("He2" $! τ with "Henv") as "H2".
        iEval (rewrite !fmap_insert /= !subst_map_insert) in "H2".
        iExact "H2". }
    iApply (prel_of_steps _ _ w w' _ _ (n1 + m)%nat _
              (nsteps_trans _ _ _ _ _ (unpack_nsteps _ _ _ x b1 Hs1) Hm)
              (nsteps_trans _ _ _ _ _ (unpack_nsteps _ _ _ x b2 Hs1') Hm'));
      first lia.
    iExact "Hκ".
  Qed.

  Lemma sem_oval_typed_var (Γ : env Σ) (x : string) τ :
    ⊢ sem_oval_typed ((x, τ) :: Γ) (Var x) (Var x) τ.
  Proof.
    rewrite /sem_oval_typed /tc_opaque.
    iIntros (vs) "!> HΓ /=".
    rewrite env_sem_typed_cons.
    iDestruct "HΓ" as "[(%v1 & %v2 & %Hrw & Hτ) _]".
    rewrite !lookup_fmap Hrw /=.
    rewrite /prel /=. iApply "Hτ".
  Qed.

  (* Generic App Rule *)
  Lemma sem_typed_app_gen τ ρ' ρ ρ'' κ Γ1 Γ2 Γ3 e1 e1' e2 e2' `{ ρ' ᵣ⪯ₜ τ } `{ ρ'' ᵣ⪯ₑ Γ3 } :
    ⊢ ρ' ≤ᵣ ρ -∗ ρ'' ≤ᵣ ρ -∗
    sem_typed Γ2 e1 e2 ρ' (τ -{ ρ'' }-∘ κ) Γ3 -∗
    sem_typed Γ1 e1' e2' ρ τ Γ2 -∗
    sem_typed Γ1 (e1 e1') (e2 e2') ρ κ Γ3.
  Proof.
    iIntros "#Hρ'ρ #Hρ''ρ #Hee1 #Hee2 !# %γ HΓ1 /=". 
    iApply (brel_bind [AppRCtx _] [AppRCtx _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iDestruct ("Hee2" with "HΓ1") as "He2brel".
    iApply (brel_wand with "He2brel").
    iIntros "!# % % (Hτ & HΓ2) /=".
    iApply (brel_bind [AppLCtx _] [AppLCtx _]); [iApply traversable_to_iThy|iApply "Hρ'ρ"|].
    iApply (brel_wand with "[Hτ HΓ2]").
    { iApply (brel_mono_on_prop with "[][Hτ]"); [iApply row_type_sub| iApply "Hτ"|]. by iApply "Hee1". }
    iIntros "!# % % ((Hfun & HΓ3) & Hτ) /=".
    iDestruct ("Hfun" with "Hτ") as "Hfun".
    iApply brel_introduction_mono; [iApply "Hρ''ρ"|].
    iApply (brel_wand with "[Hfun HΓ3]").
    { iApply (brel_mono_on_prop with "[][HΓ3]"); [iApply row_env_sub|iApply "HΓ3" |done]. }
    iIntros "!# % % ($&$)". 
  Qed.

  (* Derived App Rules *)
  Corollary sem_typed_app τ ρ' ρ κ Γ1 Γ2 e1 e2 e1' e2' :
    ⊢ ¡ ρ' ≤ᵣ ρ -∗
    sem_typed Γ2 e1 e2 (¡ ρ') (τ -{ ρ }-∘ κ) [] -∗
    sem_typed Γ1 e1' e2' ρ τ Γ2 -∗
    sem_typed Γ1 (e1 e1') (e2 e2') ρ κ [].
  Proof.
    iIntros "#Hρ'ρ #He #He'". 
    iApply (sem_typed_app_gen with "Hρ'ρ [] He He'"). 
    iApply row_le_refl.
  Qed.

  Corollary sem_typed_app_nil τ ρ κ Γ1 Γ2 e1 e2 e1' e2' :
    ⊢ sem_typed Γ2 e1 e2 ⟨⟩ (τ -{ ρ }-∘ κ) [] -∗
    sem_typed Γ1 e1' e2' ρ τ Γ2 -∗
    sem_typed Γ1 (e1 e1') (e2 e2') ρ κ [].
  Proof.
    iIntros "#He₁ #He₂".
    iApply (sem_typed_app _ ⟨⟩%R).
    { iApply row_le_trans; [iApply (row_le_mfbang_elim_nil)|iApply row_le_nil]. }
    { iApply sem_typed_sub_nil. iApply "He₁". }
    iApply "He₂".
  Qed.

  Corollary sem_typed_app_os τ (ρ : sem_row Σ) κ Γ1 Γ2 Γ3 e1 e2 e1' e2' `{! OnceR ρ}: 
    ⊢ sem_typed Γ2 e1 e2 ρ (τ -{ ρ }-∘ κ) Γ3 -∗
    sem_typed Γ1 e1' e2' ρ τ Γ2 -∗
    sem_typed Γ1 (e1 e1') (e2 e2') ρ κ Γ3.
  Proof.
    iIntros "#He1 #He2". inv OnceR0.
    iApply sem_typed_sub_row; first iApply row_le_mfbang_elim.
    iApply (sem_typed_app_gen τ (¡ ρ)%R (¡ ρ)%R (¡ ρ)%R). 
    - iApply row_le_refl. 
    - iApply row_le_refl. 
    - iApply sem_typed_sub_row; first iApply (row_le_mfbang_intro OS).
      iApply sem_typed_sub_ty; [iApply ty_le_arr|iApply "He1"]; 
        first iApply (row_le_mfbang_intro OS); try iApply ty_le_refl.
    - iApply sem_typed_sub_row; first iApply (row_le_mfbang_intro OS).
      iApply "He2".
  Qed.

  Corollary sem_typed_app_ms τ ρ κ Γ1 Γ2 Γ3 e1 e2 e1' e2' `{! MultiE Γ3 } `{! MultiT τ } :
    ⊢ sem_typed Γ2 e1 e2 ρ (τ -{ ρ }-∘ κ) Γ3 -∗
    sem_typed Γ1 e1' e2' ρ τ Γ2 -∗
    sem_typed Γ1 (e1 e1') (e2 e2') ρ κ Γ3.
  Proof.
    iIntros "#He #He'".
    iApply (sem_typed_app_gen _ ρ ρ ρ). 
    - iApply row_le_refl.
    - iApply row_le_refl.
    - iApply "He".
    - iApply "He'".
  Qed.

  Lemma sem_typed_seq τ ρ κ Γ1 Γ2 Γ3 e1 e2 e1' e2' : 
    ⊢ sem_typed Γ1 e1 e2 ρ τ Γ2 -∗
    sem_typed Γ2 e1' e2' ρ κ Γ3 -∗
    sem_typed Γ1 (e1 ;; e1') (e2 ;; e2') ρ κ Γ3.
  Proof.
    iIntros "#He #He' !# %γ HΓ1 /=".
    iApply (brel_bind [AppRCtx _] [AppRCtx _]); [iApply traversable_to_iThy| iApply to_iThy_le_refl |].
    iApply (brel_wand with "[HΓ1]"); [by iApply "He"|].
    iIntros "!# % % (Hτ & HΓ2) /=". 
    brel_pures_l. brel_pures_r.
    iApply (brel_wand with "[Hτ HΓ2]"); [iApply "He'"|]; first done.
    iIntros "!# % % ($&$)".
  Qed.
  
  Lemma sem_typed_fst x τ κ Γ : 
    ⊢ sem_typed ((x, τ × κ) :: Γ) (Fst x) (Fst x) ⟨⟩ τ ((x, ⊤ × κ) :: Γ).
  Proof.
    iIntros "!# %γ /= (% & % & [(% & % & % & % &% & %  & Hτ & Hκ) HΓ]) //=". rewrite !lookup_fmap. rewrite H /= H0 H1.
    brel_pures_l. brel_pures_r. 
    solve_env.
  Qed. 

  Lemma sem_typed_snd x τ κ Γ : 
    ⊢ sem_typed ((x, τ × κ) :: Γ) (Snd x) (Snd x) ⟨⟩ κ ((x, τ × ⊤) :: Γ).
  Proof.
    iIntros "!# %γ /= (% & % & [(% & % & % & % &% & %  & Hτ & Hκ) HΓ]) //=".
    rewrite !lookup_fmap. rewrite H /= H0 H1.
    brel_pures_l. brel_pures_r. 
    solve_env.
  Qed.

  Lemma sem_typed_pair_elim τ ρ κ ι Γ1 Γ2 Γ3 x1 x2 e1 e2 e1' e2' :
    x1 ∉ (env_dom Γ2) → x2 ∉ (env_dom Γ2) →
    x1 ∉ (env_dom Γ3) → x2 ∉ (env_dom Γ3) →
    x1 ≠ x2 →
    ⊢ sem_typed Γ1 e1 e2 ρ (τ × κ) Γ2 -∗
    sem_typed ((x1, τ) :: (x2, κ) :: Γ2) e1' e2' ρ ι Γ3 -∗
    sem_typed Γ1 (let, (x1, x2) := e1 in e1') (let, (x1, x2) := e2 in e2') ρ ι Γ3.
  Proof.
    iIntros (?????) "#He #He' !# %γ HΓ1 //=".
    iApply (brel_bind [AppRCtx _] [AppRCtx _]); [iApply traversable_to_iThy |iApply to_iThy_le_refl |].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He".
    iIntros "!# % % ((% & % & % & % & % & % & Hτ & Hκ) & HΓ2) //=".
    rewrite H4 H5.
    brel_pures_l. brel_pures_r.
    rewrite !(delete_delete _ x1).
    rewrite !lookup_delete_eq /=. destruct (decide _) as [[]|[]]; [|split; [done|congruence]].
    rewrite !(@decide_True _ (x2 = x2)); try done.
    rewrite !decide_False; try (intros (_& contra); done).
    brel_pures_l. brel_pures_r.
    rewrite !(delete_delete _ _ x1) -!(subst_map_insert x1) -!delete_insert_ne; try done.
    rewrite !delete_delete_eq.
    rewrite !decide_True; try (split; [done|congruence]).
    rewrite -!subst_map_insert.
    assert (w1 = fst (w1, w1')) as ->; first done.
    assert (w2 = fst (w2, w2')) as ->; first done.
    assert (w1' = snd (w1, w1')) as ->; first done.
    assert (w2' = snd (w2, w2')) as ->; first done.
    rewrite -!fmap_insert. simpl.
    iApply (brel_wand with "[Hτ Hκ HΓ2]"); first iApply "He'".
    - rewrite env_sem_typed_cons. iSplitL "Hτ".
      { iFrame. rewrite lookup_insert_ne; last done. by rewrite lookup_insert_eq. }
      rewrite env_sem_typed_cons. iSplitL "Hκ"; last by do 2 (rewrite -env_sem_typed_insert; last done).
      iExists _, _. iFrame. iPureIntro. apply lookup_insert_eq.
    - iIntros "!# % % ($ & HΓ3)". by do 2 (rewrite -env_sem_typed_insert; last done).
  Qed.

  Lemma sem_typed_let τ κ ρ Γ1 Γ2 Γ3 (x : binder) e1 e2 e1' e2' :
    x ∉ (env_dom Γ2) → x ∉ (env_dom Γ3) →
    ⊢ sem_typed Γ1 e1 e2 ρ τ Γ2 -∗
    sem_typed ((x, τ) ::? Γ2) e1' e2' ρ κ Γ3 -∗
    sem_typed Γ1 (let: x := e1 in e1') (let: x := e2 in e2') ρ κ Γ3.
  Proof.
    iIntros (??) "#He #He' !# %γ HΓ1 //=".
    iApply (brel_bind [AppRCtx _] [AppRCtx _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He".
    iIntros "!# % % (Hτ & HΓ2) //=".
    brel_pures_l. brel_pures_r.
    rewrite -!subst_map_binder_insert.
    assert (v1 = fst (v1, v2) ∧ v2 = snd (v1, v2)) as (-> & ->) by done.
    rewrite -!binder_insert_fmap /=.
    iApply (brel_wand with "[Hτ HΓ2]"); first iApply "He'".
    - destruct x; solve_env.
    - iIntros "!# % % ($ & HΓ3)". destruct x; [done|]. by rewrite -env_sem_typed_insert.
  Qed.

  (* Case rule with shadowing, per branch.  A branch binder may shadow
     variables of the scrutinee's output context [Γ2]: each branch picks a
     frame [Γsx]/[Γsy] that is set aside around it (hence [ρ ᵣ⪯ₑ Γs*]) and
     returned unchanged, and a branch context [Γ2x]/[Γ2y] avoiding its
     binder.  The splits are given up to [≤ₑ], so a branch may also drop or
     reorder entries; a variable shadowed in one branch can still be used
     in the other.  Also covers [match: e with NONE => e1 | SOME x => e2 end]
     (with [x := BAnon]).  The frames come first and the premises are in
     data-flow order, so that [iApply (sem_typed_match_split Γsx Γsy)]
     leaves every other context to be fixed by the subproofs. *)
  Lemma sem_typed_match_split Γsx Γsy τ1 τ2 τ ρ Γ1 Γ2 Γ2x Γ3x Γ2y Γ3y Γ3 (x y : binder) e0 e0' e1 e1' e2 e2' `{! ρ ᵣ⪯ₑ Γsx } `{! ρ ᵣ⪯ₑ Γsy } :
    x ∉ (env_dom Γ2x) → x ∉ (env_dom Γ3x) →
    y ∉ (env_dom Γ2y) → y ∉ (env_dom Γ3y) →
    ⊢ sem_typed Γ1 e0 e0' ρ (τ1 + τ2) Γ2 -∗
    Γ2 ≤ₑ Γsx ++ Γ2x -∗ sem_typed ((x, τ1) ::? Γ2x) e1 e1' ρ τ Γ3x -∗ Γsx ++ Γ3x ≤ₑ Γ3 -∗
    Γ2 ≤ₑ Γsy ++ Γ2y -∗ sem_typed ((y, τ2) ::? Γ2y) e2 e2' ρ τ Γ3y -∗ Γsy ++ Γ3y ≤ₑ Γ3 -∗
    sem_typed Γ1
      (match: e0 with InjL x => e1 | InjR y => e2 end)
      (match: e0' with InjL x => e1' | InjR y => e2' end) ρ τ Γ3.
  Proof.
    iIntros (????) "#He0 #Hx2 #He1 #Hx3 #Hy2 #He2 #Hy3 !# %γ HΓ1 //=".
    iApply (brel_bind [CaseCtx _ _] [CaseCtx _ _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He0".
    iIntros "!# % % ((% & % & [(-> & -> & Hτ)|(-> & -> & Hτ)]) & HΓ2) //=".
    - iDestruct ("Hx2" with "HΓ2") as "HΓsΓ2".
      iDestruct (env_sem_typed_app with "HΓsΓ2") as "[HΓs HΓ2]".
      brel_pures_l; brel_pures_r.
      rewrite -!subst_map_binder_insert.
      iApply (brel_wand _ _ _ (λ v1 v2, (τ v1 v2 ∗ Γ3x ⊨ₑ γ) ∗ Γsx ⊨ₑ γ) with "[HΓs HΓ2 Hτ]").
      2:{ iIntros "!# % % ((Hτ & HΓ3) & HΓs)". iFrame. iApply "Hx3". iApply env_sem_typed_app. iFrame. }
      iApply (brel_mono_on_prop with "[][HΓs]"); [iApply row_env_sub|iFrame|].
      assert (w1 = fst (w1, w2) ∧ w2 = snd (w1, w2)) as (-> & ->) by done.
      rewrite -!binder_insert_fmap /=.
      iApply (brel_wand with "[Hτ HΓ2]"); first iApply "He1".
      + destruct x; solve_env.
      + iIntros "!# % % ($ & HΓ3)". destruct x; [done|]. by rewrite -env_sem_typed_insert.
    - iDestruct ("Hy2" with "HΓ2") as "HΓsΓ2".
      iDestruct (env_sem_typed_app with "HΓsΓ2") as "[HΓs HΓ2]".
      brel_pures_l; brel_pures_r.
      rewrite -!subst_map_binder_insert.
      iApply (brel_wand _ _ _ (λ v1 v2, (τ v1 v2 ∗ Γ3y ⊨ₑ γ) ∗ Γsy ⊨ₑ γ) with "[HΓs HΓ2 Hτ]").
      2:{ iIntros "!# % % ((Hτ & HΓ3) & HΓs)". iFrame. iApply "Hy3". iApply env_sem_typed_app. iFrame. }
      iApply (brel_mono_on_prop with "[][HΓs]"); [iApply row_env_sub|iFrame|].
      assert (w1 = fst (w1, w2) ∧ w2 = snd (w1, w2)) as (-> & ->) by done.
      rewrite -!binder_insert_fmap /=.
      iApply (brel_wand with "[Hτ HΓ2]"); first iApply "He2".
      + destruct y; solve_env.
      + iIntros "!# % % ($ & HΓ3)". destruct y; [done|]. by rewrite -env_sem_typed_insert.
  Qed.

  (* Both branches share the frame [Γs] and the branch context [Γ2]. *)
  Corollary sem_typed_match_gen τ1 τ2 τ ρ Γ1 Γs Γ2 Γ3 (x y : binder) e0 e0' e1 e1' e2 e2' `{! ρ ᵣ⪯ₑ Γs } :
    x ∉ (env_dom Γ2) → x ∉ (env_dom Γ3) →
    y ∉ (env_dom Γ2) → y ∉ (env_dom Γ3) →
    ⊢ sem_typed Γ1 e0 e0' ρ (τ1 + τ2) (Γs ++ Γ2) -∗
    sem_typed ((x, τ1) ::? Γ2) e1 e1' ρ τ Γ3 -∗
    sem_typed ((y, τ2) ::? Γ2) e2 e2' ρ τ Γ3 -∗
    sem_typed Γ1
      (match: e0 with InjL x => e1 | InjR y => e2 end)
      (match: e0' with InjL x => e1' | InjR y => e2' end) ρ τ (Γs ++ Γ3).
  Proof.
    iIntros (????) "#He0 #He1 #He2".
    iApply (sem_typed_match_split Γs Γs with "He0 [] He1 [] [] He2 []");
      try done; iApply env_le_refl.
  Qed.

  Corollary sem_typed_match τ1 τ2 τ ρ Γ1 Γ2 Γ3 (x y : binder) e0 e0' e1 e1' e2 e2' :
    x ∉ (env_dom Γ2) → x ∉ (env_dom Γ3) →
    y ∉ (env_dom Γ2) → y ∉ (env_dom Γ3) →
    ⊢ sem_typed Γ1 e0 e0' ρ (τ1 + τ2) Γ2 -∗
    sem_typed ((x, τ1) ::? Γ2) e1 e1' ρ τ Γ3 -∗
    sem_typed ((y, τ2) ::? Γ2) e2 e2' ρ τ Γ3 -∗
    sem_typed Γ1
      (match: e0 with InjL x => e1 | InjR y => e2 end)
      (match: e0' with InjL x => e1' | InjR y => e2' end) ρ τ Γ3.
  Proof. iIntros (????). iApply (sem_typed_match_gen _ _ _ _ _ []); done. Qed.

  (* Variable rules for an entry at any position [n]; the copy variant
     keeps a [MultiT] entry in the context. *)
  Lemma sem_typed_var_at (Γ : env Σ) n x τ ρ :
    nth_error Γ n = Some (x, τ) →
    ⊢ sem_typed Γ x x ρ τ (list.list_delete n Γ).
  Proof.
    iIntros (Hn). iApply sem_typed_sub_env; first by iApply env_le_bring_forth.
    iApply sem_typed_sub_nil. iApply sem_typed_var.
  Qed.

  Lemma sem_typed_var_copy_at (Γ : env Σ) n x τ ρ `{! MultiT τ} :
    nth_error Γ n = Some (x, τ) →
    ⊢ sem_typed Γ x x ρ τ Γ.
  Proof.
    iIntros (Hn). iApply sem_typed_sub_env_final; first by iApply env_le_bring_forth_rev.
    iApply sem_typed_sub_env.
    { iApply env_le_trans; [by iApply env_le_bring_forth|by iApply env_le_contraction]. }
    iApply sem_typed_sub_nil. iApply sem_typed_var.
  Qed.

  Lemma sem_typed_injl (τ κ : sem_ty Σ) ρ Γ1 Γ2 e e' :
    ⊢ sem_typed Γ1 e e' ρ τ Γ2 -∗ sem_typed Γ1 (InjL e) (InjL e') ρ (τ + κ) Γ2.
  Proof.
    iIntros "#He !# %γ HΓ1 //=".
    iApply (brel_bind [InjLCtx] [InjLCtx]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He".
    iIntros "!# % % (Hτ & HΓ2) //=".
    brel_pures_l. brel_pures_r.
    iFrame. iExists _,_. iLeft. by iFrame.
  Qed.

  Lemma sem_typed_injr (τ κ : sem_ty Σ) ρ Γ1 Γ2 e e' :
    ⊢ sem_typed Γ1 e e' ρ κ Γ2 -∗ sem_typed Γ1 (InjR e) (InjR e') ρ (τ + κ) Γ2.
  Proof.
    iIntros "#He !# %γ HΓ1 //=".
    iApply (brel_bind [InjRCtx] [InjRCtx]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He".
    iIntros "!# % % (Hκ & HΓ2) //=".
    brel_pures_l. brel_pures_r.
    iFrame. iExists _,_. iRight. by iFrame.
  Qed.

  (* Pairs evaluate right to left, so the right component's value must
     survive the left one's effects ([ρ ᵣ⪯ₜ κ]). *)
  Lemma sem_typed_pair (τ κ : sem_ty Σ) ρ Γ1 Γ2 Γ3 e1 e1' e2 e2' `{! ρ ᵣ⪯ₜ κ } :
    ⊢ sem_typed Γ1 e2 e2' ρ κ Γ2 -∗ sem_typed Γ2 e1 e1' ρ τ Γ3 -∗
      sem_typed Γ1 (e1, e2) (e1', e2') ρ (τ × κ) Γ3.
  Proof.
    iIntros "#He2 #He1 !# %γ HΓ1 //=".
    iApply (brel_bind [PairRCtx _] [PairRCtx _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He2".
    iIntros "!# % % (Hκ & HΓ2) //=".
    iApply (brel_bind [PairLCtx _] [PairLCtx _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[Hκ HΓ2]").
    { iApply (brel_mono_on_prop with "[][Hκ]"); [iApply row_type_sub|iApply "Hκ"|]. by iApply "He1". }
    iIntros "!# % % ((Hτ & HΓ3) & Hκ) //=".
    brel_pures_l. brel_pures_r.
    iFrame. by iModIntro.
  Qed.

  (* App rule for a function position typed at the empty row (a variable
     or a value); the context left after the call only has to be
     preserved by the callee's row [ρ''].  Premises in evaluation order:
     argument, then function. *)
  Corollary sem_typed_app_fun_nil (τ κ : sem_ty Σ) ρ ρ'' Γ1 Γ2 Γ3 e1 e2 e1' e2' `{! ρ'' ᵣ⪯ₑ Γ3 } :
    ⊢ ρ'' ≤ᵣ ρ -∗
    sem_typed Γ1 e1' e2' ρ τ Γ2 -∗
    sem_typed Γ2 e1 e2 ⟨⟩ (τ -{ ρ'' }-∘ κ) Γ3 -∗
    sem_typed Γ1 (e1 e1') (e2 e2') ρ κ Γ3.
  Proof.
    iIntros "#Hρ #He2 #He1".
    iApply (sem_typed_app_gen τ ⟨⟩%R ρ ρ'' with "[] Hρ He1 He2"). iApply row_le_nil.
  Qed.

  Lemma sem_typed_fst_gen (τ κ : sem_ty Σ) ρ Γ1 Γ2 e e' :
    ⊢ sem_typed Γ1 e e' ρ (τ × κ) Γ2 -∗ sem_typed Γ1 (Fst e) (Fst e') ρ τ Γ2.
  Proof.
    iIntros "#He !# %γ HΓ1 //=".
    iApply (brel_bind [FstCtx] [FstCtx]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He".
    iIntros "!# % % ((% & % & % & % & -> & -> & Hτ & _) & HΓ2) //=".
    brel_pures_l. brel_pures_r. iFrame. by iModIntro.
  Qed.

  Lemma sem_typed_snd_gen (τ κ : sem_ty Σ) ρ Γ1 Γ2 e e' :
    ⊢ sem_typed Γ1 e e' ρ (τ × κ) Γ2 -∗ sem_typed Γ1 (Snd e) (Snd e') ρ κ Γ2.
  Proof.
    iIntros "#He !# %γ HΓ1 //=".
    iApply (brel_bind [SndCtx] [SndCtx]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He".
    iIntros "!# % % ((% & % & % & % & -> & -> & _ & Hκ) & HΓ2) //=".
    brel_pures_l. brel_pures_r. iFrame. by iModIntro.
  Qed.

  (* A multi-shot function at row [ρ] can be used once at the once-row [¡ρ]. *)
  Lemma ty_le_uarr_mfbang (τ κ : sem_ty Σ) ρ :
    ⊢ (τ -{ ρ }-> κ) ≤ₜ (τ -{ ¡ ρ }-∘ κ).
  Proof.
    iApply ty_le_trans; [iApply ty_le_u2aarr|].
    iApply ty_le_arr; [iApply row_le_mfbang_intro|iApply ty_le_refl|iApply ty_le_refl].
  Qed.

  (* Tapes: both tapes are empty and have the same bound ([sem_ty_tape]);
     drawing from them couples the two samples with the identity. *)
  Global Instance multi_ty_nat : @MultiT Σ ℕ.
  Proof.
    constructor. iIntros "!#" (v1 v2) "(%n & -> & ->)".
    rewrite /sem_ty_mbang /=. iModIntro. by iExists n.
  Qed.

  Global Instance multi_ty_tape : MultiT sem_ty_tape.
  Proof.
    constructor. iIntros "!#" (v1 v2) "#H".
    rewrite /sem_ty_mbang /=. by iModIntro.
  Qed.

  Lemma sem_typed_alloctape Γ1 Γ2 ρ e1 e2 :
    ⊢ sem_typed Γ1 e1 e2 ρ ℤ Γ2 -∗
      sem_typed Γ1 (alloc e1) (alloc e2) ρ sem_ty_tape Γ2.
  Proof.
    iIntros "#He !# %γ HΓ1 //=".
    iApply (brel_bind [AllocTapeCtx] [AllocTapeCtx]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He".
    iIntros "!# % % ((%z & -> & ->) & HΓ2) //=".
    iApply (brel_alloctape_l _ (Z.to_nat z)). iIntros "!> %α1 Hα1".
    iApply (brel_alloctape_r _ (Z.to_nat z)). iIntros "%α2 Hα2".
    iDestruct (tapeN_to_empty with "Hα1") as "Hα1".
    iMod (inv_alloc (logN.@(α1,α2)) _
            (α1 ↪ (Z.to_nat z; []) ∗ α2 ↪ₛ (Z.to_nat z; []))%I with "[Hα1 Hα2]") as "#Hinv".
    { iFrame. }
    iApply brel_value. iIntros. iFrame.
    iExists α1, α2, (Z.to_nat z). by iFrame "Hinv".
  Qed.

  Lemma sem_typed_rand Γ1 Γ2 Γ3 ρ e1 e2 e1' e2' :
    ⊢ sem_typed Γ1 e2 e2' ρ sem_ty_tape Γ2 -∗ sem_typed Γ2 e1 e1' ρ ℤ Γ3 -∗
      sem_typed Γ1 (rand(e2) e1) (rand(e2') e1') ρ ℕ Γ3.
  Proof.
    iIntros "#He2 #He1 !# %γ HΓ1 //=".
    iApply (brel_bind [RandRCtx _] [RandRCtx _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He2".
    iIntros "!# % % ((%α1 & %α2 & %N & -> & -> & #Hinv) & HΓ2) //=".
    iApply (brel_bind [RandLCtx _] [RandLCtx _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ2]"); first by iApply "He1".
    iIntros "!# % % ((%z & -> & ->) & HΓ3) //=".
    iApply (brel_atomic_l _ []).
    iIntros (K') "Hj".
    iMod (inv_acc _ (logN.@(α1,α2)) with "Hinv") as "[(>Hα1 & >Hα2) Hclose]"; first done.
    iModIntro.
    iApply (wp_couple_rand_lbl_rand_lbl _ (λ n : nat, n) with "[$Hα1 $Hα2 $Hj]"); [done|].
    iIntros (n) "!> (Hα1 & Hα2 & Hj & %Hlt)".
    iMod ("Hclose" with "[$Hα1 $Hα2]") as "_".
    iModIntro. iExists _. iFrame.
    iApply brel_value. iIntros. iFrame.
    iExists n. iModIntro. by iSplit.
  Qed.

  Lemma sem_typed_none (τ : sem_ty Σ) Γ ρ :
    ⊢ sem_typed Γ NONEV NONEV ρ (Option τ) Γ.
  Proof.
    iApply sem_typed_sub_nil. iApply sem_typed_val.
    iIntros "!>". iExists _, _. iLeft. done.
  Qed.

  Lemma ty_le_row_forall_inst (C : sem_row Σ → sem_ty Σ) ρ :
    ⊢ (∀ᵣ θ, C θ) ≤ₜ C ρ.
  Proof. iIntros "!#" (v1 v2) "H". iApply "H". Qed.

  (* Building a context head-first: take [(x,τ)] from position [n] of [Γ],
     consuming it, or (for a [MultiT] entry) copying it. *)
  Lemma env_le_pick (Γ Γ' : env Σ) n x τ :
    nth_error Γ n = Some (x, τ) →
    ⊢ list.list_delete n Γ ≤ₑ Γ' -∗ Γ ≤ₑ (x, τ) :: Γ'.
  Proof.
    iIntros (Hn) "#H". iApply env_le_trans; first by iApply env_le_bring_forth.
    iApply (env_le_cons with "H"). iApply ty_le_refl.
  Qed.

  Lemma env_le_pick_copy (Γ Γ' : env Σ) n x τ `{! MultiT τ} :
    nth_error Γ n = Some (x, τ) →
    ⊢ Γ ≤ₑ Γ' -∗ Γ ≤ₑ (x, τ) :: Γ'.
  Proof.
    iIntros (Hn) "#H". iApply env_le_trans; first by iApply env_le_bring_forth.
    iApply env_le_trans; first by iApply env_le_contraction.
    iApply env_le_cons; last iApply ty_le_refl.
    iApply env_le_trans; last iApply "H". by iApply env_le_bring_forth_rev.
  Qed.

  Lemma bin_op_copy_types (τ κ ι : sem_ty Σ) op :
    typed_bin_op op τ κ ι → MultiT τ ∧ MultiT κ ∧ MultiT ι.
  Proof. intros []; (split; last split); apply _. Qed.

  Lemma sem_typed_bin_op op τ κ ι Γ1 Γ2 Γ3 ρ e1 e1' e2 e2' :
    typed_bin_op op τ κ ι →
    ⊢ sem_typed Γ2 e1 e1' ρ τ Γ3 -∗ sem_typed Γ1 e2 e2' ρ κ Γ2 -∗
      sem_typed Γ1 (BinOp op e1 e2) (BinOp op e1' e2') ρ ι Γ3.
  Proof.
    intros Hop. iIntros "#He1 #He2 !# %γ HΓ1 /=".
    destruct (bin_op_copy_types _ _ _ _ Hop) as [? [? ?]].
    iApply (brel_bind [BinOpRCtx _ _] [BinOpRCtx _ _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He2".
    iIntros "!# % % (#Hκ & HΓ2) /=".
    iApply (brel_bind [BinOpLCtx _ _] [BinOpLCtx _ _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ2]"); first by iApply "He1".
    iIntros "!# % % (#Hτ & HΓ3) /=".
    destruct op; inversion Hop; subst;
      iDestruct "Hκ" as "(%n1 & -> & ->)";
      iDestruct "Hτ" as "(%n2 & -> & ->)";
      brel_pures_l; brel_pures_r; iModIntro; iFrame; eauto.
  Qed.

  Lemma sem_typed_if Γ1 Γ2 Γ3 ρ τ e0 e0' e1 e1' e2 e2' :
    ⊢ sem_typed Γ1 e0 e0' ρ 𝔹 Γ2 -∗
      sem_typed Γ2 e1 e1' ρ τ Γ3 -∗ sem_typed Γ2 e2 e2' ρ τ Γ3 -∗
      sem_typed Γ1 (if: e0 then e1 else e2) (if: e0' then e1' else e2') ρ τ Γ3.
  Proof.
    iIntros "#He0 #He1 #He2 !# %γ HΓ1 /=".
    iApply (brel_bind [IfCtx _ _] [IfCtx _ _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He0".
    iIntros "!# % % ((% & -> & ->) & HΓ2) /=".
    destruct b; brel_pures_l; brel_pures_r; [by iApply "He1"|by iApply "He2"].
  Qed.

  (* Type abstraction and application *)
  Lemma sem_typed_TLam C Γ1 e1 e2 : 
     ⊢ (∀ α, sem_oval_typed Γ1 e1 e2 (C α)) -∗
           sem_oval_typed Γ1 e1 e2 (∀ₜ α, C α).
  Proof.
     iIntros "#He !# %γ HΓ1 //=".
     iApply prel_forall.
     iIntros (α). by iApply "He".
  Qed.

  Lemma sem_typed_TApp C τ ρ Γ1 Γ2 e1 e2 :
    ⊢ sem_typed Γ1 e1 e2 ρ (∀ₜ α , C α) Γ2 -∗
    sem_typed Γ1 e1 e2 ρ (C τ) Γ2. 
  Proof.
    iIntros "#He !# %γ HΓ1 /=".
    iApply (brel_wand with "[HΓ1]"); first by iApply "He".
    iIntros "!# % % (HC & $) //=".
  Qed.

  (* row abstraction and application *)
  Lemma sem_typed_RLam C Γ1 e1 e2 :
    ⊢ (∀ α, sem_oval_typed Γ1 e1 e2 (C α)) -∗
    sem_oval_typed Γ1 e1 e2 (∀ᵣ α, C α).
  Proof.
     iIntros "#He !# %γ HΓ1 //=".
     iApply prel_forall.
     iIntros (α). by iApply "He".
  Qed.

  Lemma sem_typed_RApp C ρ ρ' Γ1 Γ2 e1 e2 :
    ⊢ sem_typed Γ1 e1 e2 ρ (∀ᵣ θ , C θ) Γ2 -∗
    sem_typed Γ1 e1 e2 ρ (C ρ') Γ2. 
  Proof.
    iIntros "#He !# %γ HΓ1 /=".
    iApply (brel_wand with "[HΓ1]"); first by iApply "He".
    iIntros "!# % % (HC & $) //=".
  Qed.

  (* mode abstraction and application *)
  Lemma sem_typed_MLam C Γ1 e1 e2 : 
    ⊢ (∀ α, sem_oval_typed Γ1 e1 e2 (C α)) -∗
    sem_oval_typed Γ1 e1 e2 (∀ₘ α, C α).
  Proof.
     iIntros "#He !# %γ HΓ1 //=".
     iApply prel_forall.
     iIntros (α). by iApply "He".
  Qed.

  Lemma sem_typed_MApp C ρ m Γ1 Γ2 e1 e2 :
    ⊢ sem_typed Γ1 e1 e2 ρ (∀ₘ ν , C ν) Γ2 -∗
    sem_typed Γ1 e1 e2 ρ (C m) Γ2. 
  Proof.
    iIntros "#He !# %γ HΓ1 /=".
    iApply (brel_wand with "[HΓ1]"); first by iApply "He".
    iIntros "!# % % (HC & $) //=".
  Qed.

  (* Existential type packing and unpacking *)
  Lemma sem_typed_pack C τ ρ Γ1 Γ2 e1 e2 :
    ⊢ sem_typed Γ1 e1 e2 ρ (C τ) Γ2 -∗
    sem_typed Γ1 e1 e2 ρ (∃ₜ α, C α) Γ2. 
  Proof.
    iIntros "#He %γ !# HΓ1 //=".
    iApply (brel_wand with "[HΓ1]"); first by iApply "He".
    iIntros "!# % % (HC & $) //=". by iExists _. 
  Qed.

  Lemma sem_typed_unpack C κ ρ Γ1 Γ2 Γ3 x e1 e1' e2 e2' :
    x ∉ env_dom Γ2 → x ∉ env_dom Γ3 →
    ⊢ sem_typed Γ1 e1 e1' ρ (∃ₜ α, C α) Γ2 -∗
    (∀ τ, sem_typed ((x, C τ) :: Γ2) e2 e2' ρ κ Γ3) -∗
    sem_typed Γ1 (unpack: x := e1 in e2)%E (unpack: x := e1' in e2')%E ρ κ Γ3.
  Proof.
    iIntros (??) "#He1 #He2 %γ !# HΓ1 //=".
    iApply (brel_bind [AppLCtx _; _] [AppLCtx _; _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He1".
    iIntros "!# %v1 %v1' ((%τ & Hτww) & HΓ2) ".
    unfold unpack. brel_pures_l. brel_pures_r.
    rewrite -!subst_map_insert.
    assert (v1 = fst (v1, v1') ∧ v1' = snd (v1, v1')) as (-> & ->) by done. rewrite -!fmap_insert. simpl.
    iApply (brel_wand with "[HΓ2 Hτww]").
    { iDestruct ("He2" $! τ) as "He2'". iApply "He2'". solve_env. }
    iIntros "!# % % (Hκ & HΓ3) //=". iFrame. solve_env.
  Qed.

  (* Binder-general unpack: [x] may be [BAnon] (bound var unused) or
     [BNamed]. The body env is extended only in the [BNamed] case; for
     [BAnon] the bound variable is dropped both from the env and from the
     substitution.  Used by the [TUnpack] fundamental case, whose binder
     is a [binder]. *)
  Lemma sem_typed_unpack_gen C κ ρ Γ1 Γ2 Γ3 (x : binder) e1 e1' e2 e2' :
    (match x with BNamed s => s ∉ env_dom Γ2 | BAnon => True end) →
    (match x with BNamed s => s ∉ env_dom Γ3 | BAnon => True end) →
    ⊢ sem_typed Γ1 e1 e1' ρ (∃ₜ α, C α) Γ2 -∗
    (∀ τ, sem_typed
            (match x with BNamed s => (s, C τ) :: Γ2 | BAnon => Γ2 end)
            e2 e2' ρ κ Γ3) -∗
    sem_typed Γ1 (unpack: x := e1 in e2)%E
      (unpack: x := e1' in e2')%E ρ κ Γ3.
  Proof.
    destruct x as [|s].
    - (* BAnon *)
      iIntros (_ _) "#He1 #He2 %γ !# HΓ1 //=".
      iApply (brel_bind [AppLCtx _; _] [AppLCtx _; _]);
        [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
      iApply (brel_wand with "[HΓ1]"); first by iApply "He1".
      iIntros "!# %v1 %v1' ((%τ & Hτww) & HΓ2) ".
      unfold unpack. brel_pures_l. brel_pures_r.
      iApply (brel_wand with "[HΓ2]").
      { iDestruct ("He2" $! τ) as "He2'". iApply "He2'". iFrame. }
      iIntros "!# % % (Hκ & HΓ3) //=". iFrame.
    - (* BNamed *)
      exact (sem_typed_unpack C κ ρ Γ1 Γ2 Γ3 s e1 e1' e2 e2').
  Qed.

  (* Recursive type rules *)
  Lemma sem_typed_fold C ρ Γ1 Γ2 e1 e2 `{NonExpansive C}:
    ⊢ sem_typed Γ1 e1 e2 ρ (C (μₜ α, C α)) Γ2 -∗
    sem_typed Γ1 e1 e2 ρ (μₜ α, C α) Γ2.
  Proof.
    iIntros "#He %γ !# HΓ1 //=".
    iApply (brel_wand with "[HΓ1]"); first by iApply "He".
    iIntros "!# % % (HC & HΓ2) //=". iFrame.
    by iApply sem_ty_rec_unfold.
  Qed.     

  Lemma sem_typed_unfold C ρ Γ1 Γ2 e1 e2 `{NonExpansive C}:
    ⊢ sem_typed Γ1 e1 e2 ρ (μₜ α, C α) Γ2 -∗
    sem_typed Γ1 (rec_unfold e1) (rec_unfold e2) ρ (C (μₜ α, C α)) Γ2.
  Proof.
    iIntros "#He1 %γ !# HΓ1 //=".
    iApply (brel_bind [AppRCtx _] [AppRCtx _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He1".
    iIntros "!# %v1 %v1' (Hτ & HΓ2) //=".
    rewrite sem_ty_rec_unfold.
    unfold rec_unfold. brel_pures_l. brel_pures_r.
    by iFrame. 
  Qed.

  (* Reference rules *)
  
  Lemma sem_typed_load τ Γ x : 
    ⊢ sem_typed ((x, Ref τ) :: Γ) (Load x) (Load x) ⟨⟩ τ  ((x, Ref ⊤) :: Γ).
  Proof.
    iIntros "%γ !# //= [%vv (%Hrw & (%w1 & %w2 & %Heq1 & %Heq2 & (%l1 & %l2 & Hl1 & Hl2 & Hτ)) & HΓ)]".
    destruct vv as (v1, v2). simpl in *. simplify_eq.
    rewrite !lookup_fmap. rewrite Hrw //=.
    iApply (brel_load_l with "Hl1"). iIntros "!> Hl1".
    iApply (brel_load_r with "Hl2"). iIntros "Hl2".
    iApply brel_value. iFrame. solve_env.
  Qed.

  Lemma sem_typed_load_copy τ Γ x `{! MultiT τ }:
    ⊢ sem_typed ((x, Ref τ) :: Γ) (Load x) (Load x) ⟨⟩ τ ((x, Ref τ) :: Γ).
  Proof.
    iIntros "%γ !# //= [%vv (%Hrw & (%w1 & %w2 & %Heq1 & %Heq2 & (%l1 & %l2 & Hl1 & Hl2 & #Hτ)) & HΓ)]".
    destruct vv as (v1, v2). simpl in *. simplify_eq.
    rewrite !lookup_fmap. rewrite Hrw //=.
    iApply (brel_load_l with "Hl1"). iIntros "!> Hl1".
    iApply (brel_load_r with "Hl2"). iIntros "Hl2".
    iApply brel_value. iFrame. solve_env.
  Qed.

  Lemma sem_typed_alloc_cpy τ ρ Γ1 Γ2 e1 e2 :
    ⊢ sem_typed Γ1 e1 e2 ρ τ Γ2 -∗
    sem_typed Γ1 (ref e1) (ref e2) ρ (Refᶜ τ) Γ2.
  Proof.
    iIntros "#He !# %γ HΓ1 //=".
    iApply (brel_bind [AllocNRCtx _] [AllocNRCtx _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He".
    iIntros "!# % % (Hτ & HΓ2) /=".
    iApply brel_alloc_l. iIntros (l1) "!> Hl1".
    iApply brel_alloc_r. iIntros (l2) "Hl2".
    iApply (brel_na_alloc (∃ w1 w2, l1 ↦ w1 ∗ l2 ↦ₛ w2 ∗ τ w1 w2)%I (tyN.@(l1,l2))).
    iSplitL "Hl1 Hl2 Hτ"; [iNext; iExists _, _; iFrame|].
    iIntros "#Hinv".
    iApply brel_value. iIntros "Hown !>". iFrame.
    iExists l1, l2. iFrame "Hinv". by auto.
  Qed. 

  Lemma sem_typed_load_cpy τ ρ Γ1 Γ2 e1 e2 `{! MultiT τ } :
    ⊢ sem_typed Γ1 e1 e2 ρ (Refᶜ τ) Γ2 -∗
    sem_typed Γ1 (Load e1) (Load e2) ρ τ Γ2.
  Proof.
    iIntros "#He %γ !# //= HΓ1".
    iApply (brel_bind [LoadCtx] [LoadCtx]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He".
    iIntros "!# % % ((%l1 & %l2 & -> & -> & #Hinv) & HΓ2) //=".
    iApply (brel_na_inv _ _ (tyN.@(l1,l2))); [solve_ndisj|].
    iSplitR; [iApply "Hinv"|].
    iIntros "[(%w1 & %w2 & Hl1 & Hl2 & #Hτ) Hclose]".
    iApply (brel_load_l with "Hl1"). iIntros "!> Hl1".
    iApply (brel_load_r with "Hl2"). iIntros "Hl2".
    iApply (brel_na_close (∃ w1 w2, l1 ↦ w1 ∗ l2 ↦ₛ w2 ∗ τ w1 w2)%I).
    iSplitL "Hl1 Hl2"; [iNext; iExists _, _; iFrame "∗ #"|].
    iSplitL "Hclose"; [iApply "Hclose"|].
    iApply brel_value. iIntros. by iFrame.
  Qed.

  (* Expression-level substructural Load rule (linear reference). *)
  Lemma sem_typed_load_expr τ ρ Γ1 Γ2 e1 e2 :
    ⊢ sem_typed Γ1 e1 e2 ρ (Ref τ) Γ2 -∗
    sem_typed Γ1 (Load e1) (Load e2) ρ τ Γ2.
  Proof.
    iIntros "#He %γ !# //= HΓ1".
    iApply (brel_bind [LoadCtx] [LoadCtx]);
      [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He".
    iIntros "!# % % ((%l1 & %l2 & -> & -> & (%w1 & %w2 & Hl1 & Hl2 & Hτ))
                       & HΓ2) //=".
    iApply (brel_load_l with "Hl1"). iIntros "!> Hl1".
    iApply (brel_load_r with "Hl2"). iIntros "Hl2".
    iApply brel_value. iIntros. by iFrame.
  Qed.

  (* Generic Store (cpy) rule *)
  Lemma sem_typed_store_cpy_gen τ ρ Γ1 Γ2 Γ3 e1 e1' e2 e2' `{ ρ ᵣ⪯ₜ τ} :
    ⊢ sem_typed Γ2 e1 e1' ρ (Refᶜ τ) Γ3 -∗
    sem_typed Γ1 e2 e2' ρ τ Γ2 -∗
    sem_typed Γ1 (e1 <- e2) (e1' <- e2') ρ 𝟙 Γ3.
  Proof.
    iIntros "#He1 #He2 %γ !# /= HΓ1 /=".
    iApply (brel_bind [StoreRCtx _] [StoreRCtx _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He2".
    iIntros "!# % % (Hτ & HΓ2) //=".
    iApply (brel_bind [StoreLCtx _] [StoreLCtx _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ2 Hτ]").
    { iApply (brel_mono_on_prop with "[][Hτ]"); [iApply row_type_sub|iApply "Hτ"|]. by iApply "He1". }
    iIntros "!# % % (((%l1 & %l2 & -> & -> & #Hinv) & HΓ3) & Hτ) //=".
    iApply (brel_na_inv _ _ (tyN.@(l1,l2))); [solve_ndisj|].
    iSplitR; [iApply "Hinv"|].
    iIntros "[(%w1 & %w2 & Hl1 & Hl2 & Hτw) Hclose]".
    iApply (brel_store_l with "Hl1"). iIntros "!> Hl1".
    iApply (brel_store_r with "Hl2"). iIntros "Hl2".
    iApply (brel_na_close (∃ w1 w2, l1 ↦ w1 ∗ l2 ↦ₛ w2 ∗ τ w1 w2)%I).
    iSplitL "Hl1 Hl2 Hτ"; [iNext; iExists _, _; iFrame|].
    iSplitL "Hclose"; [iApply "Hclose"|].
    iApply brel_value. iIntros. by iFrame.
  Qed.

  (* Replace on a copyable reference: no [MultiT τ], because the old value is
     moved out of the invariant and the new one moved in.  The invariant stays
     open across the load, the store and the pure steps between them, which
     [na_invP] allows.  [ρ ᵣ⪯ₜ τ] carries the value of [e2] across the effects
     of [e1], as in [sem_typed_store_cpy_gen]. *)
  Lemma sem_typed_replace_cpy τ ρ Γ1 Γ2 Γ3 e1 e1' e2 e2' `{ ρ ᵣ⪯ₜ τ} :
    ⊢ sem_typed Γ2 e1 e1' ρ (Refᶜ τ) Γ3 -∗
    sem_typed Γ1 e2 e2' ρ τ Γ2 -∗
    sem_typed Γ1 (replace e1 e2) (replace e1' e2') ρ τ Γ3.
  Proof.
    iIntros "#He1 #He2 %γ !# /= HΓ1 /=".
    iApply (brel_bind [AppRCtx _] [AppRCtx _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He2".
    iIntros "!# %v1 %v1' (Hτ & HΓ2) //=".
    iApply (brel_bind [AppLCtx _; AppRCtx _] [AppLCtx _; AppRCtx _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ2 Hτ]").
    { iApply (brel_mono_on_prop with "[][Hτ]"); [iApply row_type_sub|iApply "Hτ"|]. by iApply "He1". }
    iIntros "!# % % (((%l1 & %l2 & -> & -> & #Hinv) & HΓ3) & Hτ) //=".
    iApply (brel_na_inv _ _ (tyN.@(l1,l2))); [solve_ndisj|].
    iSplitR; [iApply "Hinv"|].
    iIntros "[(%w1 & %w2 & Hl1 & Hl2 & Hτw) Hclose]".
    unfold replace. brel_pures_l. brel_pures_r.
    iApply (brel_load_l with "Hl1"). iIntros "!> Hl1".
    iApply (brel_load_r with "Hl2"). iIntros "Hl2".
    brel_pures_l. brel_pures_r.
    iApply (brel_store_l with "Hl1"). iIntros "!> Hl1".
    iApply (brel_store_r with "Hl2"). iIntros "Hl2".
    brel_pures_l. brel_pures_r.
    iApply (brel_na_close (∃ w1 w2, l1 ↦ w1 ∗ l2 ↦ₛ w2 ∗ τ w1 w2)%I).
    iSplitL "Hl1 Hl2 Hτ"; [iNext; iExists _, _; iFrame|].
    iSplitL "Hclose"; [iApply "Hclose"|].
    iApply brel_value. iIntros. by iFrame.
  Qed.

  (* Expression-level Store rule for a LINEAR reference ([sem_ty_ref], the
     interpretation of the syntactic [ref τ]), as opposed to the copyable
     [Refᶜ] of [sem_typed_store_cpy_gen].  The stored value is carried
     across the reference subexpression's effects via [row_type_sub]
     (whence the [ρ ᵣ⪯ₜ τ] side condition), and the actual write is a
     direct [brel_store_l]/[brel_store_r] on the linear points-to (no
     invariant, mirroring [sem_typed_load_expr]). *)
  Lemma sem_typed_store_expr τ ρ Γ1 Γ2 Γ3 e1 e1' e2 e2'
    `{ ρ ᵣ⪯ₜ τ} :
    ⊢ sem_typed Γ2 e1 e1' ρ (Ref τ) Γ3 -∗
    sem_typed Γ1 e2 e2' ρ τ Γ2 -∗
    sem_typed Γ1 (e1 <- e2) (e1' <- e2') ρ 𝟙 Γ3.
  Proof.
    iIntros "#He1 #He2 %γ !# /= HΓ1 /=".
    iApply (brel_bind [StoreRCtx _] [StoreRCtx _]);
      [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He2".
    iIntros "!# % % (Hτ & HΓ2) //=".
    iApply (brel_bind [StoreLCtx _] [StoreLCtx _]);
      [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ2 Hτ]").
    { iApply (brel_mono_on_prop with "[][Hτ]");
        [iApply row_type_sub|iApply "Hτ"|]. by iApply "He1". }
    iIntros "!# % % (((%l1 & %l2 & -> & -> & (%w1 & %w2 & Hl1 & Hl2 & _))
                       & HΓ3) & Hτ) //=".
    iApply (brel_store_l with "Hl1"). iIntros "!> Hl1".
    iApply (brel_store_r with "Hl2"). iIntros "Hl2".
    iApply brel_value. iIntros. by iFrame.
  Qed.
  
  (* Effect allocation rule *)
  (* TODO: type-related rules -- figure out where to place these *)
  Lemma brel_add_label_l_sem_sig e1 e2 l1 l1s l2 l2s L R :
    ⊢ is_label l1 (DfracOwn 1) -∗
    BREL e1 ≤ e2 <|((l1 :: l1s, l2s, sem_sig_bottom l1 l2 : iThy Σ) :: L)|> {{R}} -∗
    BREL e1 ≤ e2 <|((l1s, l2s, sem_sig_bottom l1 l2 : iThy Σ) :: L)|> {{R}}.
  Proof.
    iIntros "Hl1 Hbrel
      [#Hvalid_l1s #Hvalid_l2s]
      [%Hdistinct_l1s %Hdistinct_l2s]".
    iDestruct (distinct_l_cons with "[$] [$] [//]") as %Hdistinct_cons_l1s.
    iMod (is_label_persist with "Hl1") as "#Hl1". 
    iSpecialize ("Hbrel" with "[] []").
    { iSplit; [|done]. rewrite !/valid_l !labels_l_cons //=. by iSplit. }
    { by iSplit. }
    iApply (rel_introduction_mono with "Hbrel").
    iApply (iThy_le_trans _ (to_iThy L)).
    { iApply (iThy_le_trans _ (iThySum (iThyTraverse (l1 :: l1s) l2s (sem_sig_bottom l1 l2)) (to_iThy L))).
      { iApply iThy_le_to_iThy_sum. }
      iApply iThy_le_sum_1; last iApply iThy_le_refl. 
      by iIntros (???) "!> (%&%&%&%&%&%&%&%&%&(%&%&%&%&%&H&_)&_)". }
    { by iApply iThy_le_to_iThy_2. }
  Qed.
 
  Lemma brel_add_label_r_sem_sig e1 e2 l1 l1s l2 l2s L R :
    ⊢ spec_labels_frag l2 (DfracOwn 1) -∗
    BREL e1 ≤ e2 <|((l1s, l2 :: l2s, sem_sig_bottom l1 l2 : iThy Σ) :: L)|> {{R}} -∗
    BREL e1 ≤ e2 <|((l1s, l2s, sem_sig_bottom l1 l2 : iThy Σ) :: L)|> {{R}}.
  Proof.
    iIntros "Hl2 Hbrel
      [#Hvalid_l1s #Hvalid_l2s]
      [%Hdistinct_l1s %Hdistinct_l2s]".
    iDestruct (distinct_r_cons with "[$] [$] [//]") as %Hdistinct_cons_l2s.
    iMod (spec_label_persist with "Hl2") as "#Hl2". 
    iSpecialize ("Hbrel" with "[] []").
    { iSplit; [done|]. rewrite !/valid_r !labels_r_cons //=. by iSplit. }
    { by iSplit. }
    iApply (rel_introduction_mono with "Hbrel").
    iApply (iThy_le_trans _ (to_iThy L)).
    { iApply (iThy_le_trans _ (iThySum (iThyTraverse l1s (l2 :: l2s) (sem_sig_bottom l1 l2)) (to_iThy L))).
      { iApply iThy_le_to_iThy_sum. }
      iApply iThy_le_sum_1; last iApply iThy_le_refl. 
      by iIntros (???) "!> (%&%&%&%&%&%&%&%&%&(%&%&%&%&%&H&_)&_)". }
    { by iApply iThy_le_to_iThy_2. }
  Qed.

  (* Binder-general variant of [sem_typed_effect]: the proof is agnostic to
     the effect-declaration binders ([s1]/[s2] arbitrary) and to the in/out
     contexts ([Γ1]/[Γ2] may differ). *)
  Lemma sem_typed_effect_gen s1 s2 Γ1 Γ2 e1 e2 (ρ : sem_row Σ) τ :
    ⊢ (∀ l1 l2 : label, sem_typed Γ1 (lbl_subst s1 l1 e1) (lbl_subst s2 l2 e2) (sem_row_cons (sem_sig_bottom l1 l2) ρ) τ Γ2) -∗
    sem_typed Γ1 (effect s1 e1) (effect s2 e2) ρ τ Γ2.
  Proof.
    iIntros "#H !# % Hvs /=".
    iApply (brel_effect_l _ _ _ []). iIntros (l1) "!> Hl1 !>".
    iApply (brel_effect_r _ _ _ _ []). iIntros (l2) "Hl2 !>". simpl.
    iDestruct ("H" $! l1 l2 with "Hvs") as "He".
    iApply (brel_introduction_mono (([], [], sem_sig_bottom l1 l2 : iThy Σ) :: (iLblSig_to_iLblThy ρ))).
    { iSplit.
      - iApply (iThy_le_trans _ (iThySum (iThyTraverse [] [] (sem_sig_bottom l1 l2)) (to_iThy (iLblSig_to_iLblThy ρ)))).
        { simpl. iApply iThy_le_to_iThy_sum. }
        iIntros "!> %%% [(%&%&%&%&%&%&%&%&%&(%&%&%&%&%&H'&?)&?)|?]";[done|done].
      - iSplit; iModIntro.
        + iApply valid_submseteq'; [rewrite labels_l_cons | rewrite labels_r_cons]; done.
        + iIntros (Hd). iPureIntro. apply (distinct_submseteq' _ (iLblSig_to_iLblThy ρ)); done. }
    iApply (brel_add_label_l_sem_sig with "Hl1").
    iApply (brel_add_label_r_sem_sig with "Hl2").
    simpl.
    rewrite !subst_map_lbl_subst.
    iApply "He".
  Qed.

  Lemma sem_typed_do m τ ρ' op (A B : sem_ty Σ → sem_ty Σ) Γ1 Γ2 e1 e2 `{ m ₘ⪯ₑ Γ2 } :
    let σ := (⟨op.1, op.2⟩ : ∀ₛ α, (A α) =[ m ]=> (B α))%S in
    let ρ := (σ · ρ')%R in
    ⊢ sem_typed Γ1 e1 e2 ρ (A τ) Γ2 -∗
    sem_typed Γ1 (do: op.1 e1) (do: op.2 e2) ρ (B τ) Γ2.
  Proof.
    iIntros (σ ρ) "#He !# %γ HΓ1 //=".
    iApply (brel_bind [DoCtx _] [DoCtx _]); [iApply traversable_to_iThy|iApply to_iThy_le_refl|].
    iApply (brel_wand with "[HΓ1]"); first by iApply "He".
    iIntros "!# % % (HA & HΓ2) //=".
    iApply (brel_introduction _ _ _ (λ w1 w2, ∃ v1 v2, ⌜w1 = Val v1⌝ ∗ ⌜w2 = Val v2⌝ ∗ B τ v1 v2 ∗ Γ2 ⊨ₑ γ)
             with "[HA HΓ2]"); first apply list_elem_of_here.
    { destruct m eqn:case_m; simpl; iExists _,_,[],[], (λ w1 w2, ∃ v1 v2, ⌜w1 = Val v1⌝ ∗ ⌜w2 = Val v2⌝ ∗ B τ v1 v2 ∗ Γ2 ⊨ₑ γ);
                                            repeat (iSplit; first iPureIntro; try done; try apply NeutralEctx_nil); iSplit.
      - iExists (λ w1 w2, ∃ v1 v2, ⌜w1 = Val v1⌝ ∗ ⌜w2 = Val v2⌝ ∗ B τ v1 v2).
        iSplitR "HΓ2"; last (iIntros "!> % % H"; by iFrame).
        iExists τ,_,_. iFrame. repeat (iSplit; first iPureIntro; try done).
        iIntros "!# %%%% (-> & -> & H)". iExists _, _. iFrame. iSplit; done.
      - iIntros "!# % % HB". iApply "HB".
      - iExists τ,_,_. iFrame. repeat (iSplit; first iPureIntro; try done).
        iDestruct (mode_env_sub with "HΓ2") as "HΓ2 /=". simpl. iDestruct "HΓ2" as "#HΓ2".
        iIntros "!# %%%% (-> & -> & H)". iExists _,_. iFrame. repeat (iSplit; try done).
      - iIntros "!# % % HB". iApply "HB". }
    iIntros "!# !> % % [% [% (-> & -> & HB & HΓ2)]]".
    iApply brel_value.
    iIntros. by iFrame.
  Qed.

  (* [sem_typed_do] for a signature that does not quantify over a type. *)
  Corollary sem_typed_do_const m ρ' op (A B : sem_ty Σ) Γ1 Γ2 e1 e2 `{ m ₘ⪯ₑ Γ2 } :
    ⊢ sem_typed Γ1 e1 e2 ((⟨op.1, op.2⟩ : A =[ m ]=> B)%S · ρ') A Γ2 -∗
      sem_typed Γ1 (do: op.1 e1) (do: op.2 e2) ((⟨op.1, op.2⟩ : A =[ m ]=> B)%S · ρ') B Γ2.
  Proof. iApply (sem_typed_do m ⊤ ρ' op (λ _, A) (λ _, B)). Qed.

  Lemma sem_typed_shallow_handler_MS op (A B : sem_ty Σ → sem_ty Σ) m τ τ' (σ' : sem_sig Σ) ρ'' Γ1 Γ2 Γ3 (x y k : binder) e1 e2 h1 h2 r1 r2 `{!MultiE Γ3} :
    (match x with BNamed s => s ∉ env_dom Γ2 | BAnon => True end) →
    (match x with BNamed s => s ∉ env_dom Γ3 | BAnon => True end) →
    (match k with BNamed s => s ∉ env_dom Γ3 | BAnon => True end) →
    (match x, k with BNamed a, BNamed b => a ≠ b | _, _ => True end) →
    (match y with BNamed s => s ∉ env_dom Γ2 | BAnon => True end) →
    (match y with BNamed s => s ∉ env_dom Γ3 | BAnon => True end) →
    (sem_sig_labels Σ σ') = op →
    let σ := (⟨op.1, op.2⟩ : ∀ₛ α, A α =[m]=> B α)%S in
    let ρ := (σ · ρ'')%R in
    let ρ':= (σ'· ρ'')%R in
    ⊢
    sem_typed Γ1 e1 e2 ρ τ Γ2 -∗
    (∀ α, sem_typed
       (match x with BNamed sx => (sx, A α) :: match k with BNamed sk => (sk, B α -{ ρ }-[m]-> τ) :: Γ3 | BAnon => Γ3 end
                   | BAnon => match k with BNamed sk => (sk, B α -{ ρ }-[m]-> τ) :: Γ3 | BAnon => Γ3 end end)
       h1 h2 ρ' τ' Γ3) -∗
    sem_typed (match y with BNamed sy => (sy, τ) :: (Γ2 ++ Γ3) | BAnon => Γ2 ++ Γ3 end) r1 r2 ρ' τ' Γ3 -∗
    sem_typed (Γ1 ++ Γ3)
      (handle: e1 with
      | effect op.1 x, k as multi => h1
      | return y => r1 end)
      (handle: e2 with
      | effect op.2 x, k as multi => h2
      | return y => r2 end)
      ρ' τ' Γ3.
  Proof.
    iIntros (Hx2 Hx3 Hk3 Hxk Hy2 Hy3 Hop σ ρ ρ') "#He #Hh #Hr !# %γ HΓ1Γ3".
    iDestruct (env_sem_typed_app with "HΓ1Γ3") as "[HΓ1 #HΓ3]".
    iDestruct ("He" with "HΓ1") as "Hbrel".
    simpl. rewrite Hop.
    iApply (brel_exhaustion _ _ _ _ σ with "Hbrel").
    1,2: simpl; set_solver.
    iSplit.
    - iIntros (v1 v2) "!# (Hτ & HΓ2)". brel_pures_l. brel_pures_r.
      rewrite -!subst_map_binder_insert.
      assert (v1 = fst (v1, v2) ∧ v2 = snd (v1, v2)) as (-> & ->) by done.
      rewrite -!binder_insert_fmap /=.
      iDestruct ("Hr" $! (binder_insert y (v1,v2) γ) with "[Hτ HΓ2]") as "Hbrelr".
      { destruct y as [|sy]; simpl in *;
          [ iApply env_sem_typed_app; iFrame "#"; iFrame
          | solve_env; iApply env_sem_typed_app; iSplitL; solve_env ]. }
      subst ρ'. simpl. rewrite Hop.
      iApply (brel_wand with "Hbrelr").
      iIntros "!# % % ($ & _)". iFrame "#".
    - destruct m.
      + iIntros "!# % % % % % %Hk1' %Hk2' Hσ #Hkont". unfold σ.
        iDestruct "Hσ" as (Q') "(Hσ & HQ'Q)".
        iDestruct "Hσ" as (α v1 v2 -> ->) "(HA & #HBQ')".
        brel_pures_l; [apply neutral_ectx; set_solver|].
        brel_pures_r; [apply neutral_ectx; set_solver|].
        destruct x as [|sx], k as [|sk]; simpl in *.
        * (* x = BAnon, k = BAnon: continuation dropped, body typed at ρ'. *)
          brel_pures_l. brel_pures_r.
          rewrite <-(to_iThyIfMonoMS (([op.1], [op.2], σ' : iThy Σ) :: (iLblSig_to_iLblThy ρ''))) at 1.
          iApply (brel_mono MS _ _ (iLblSig_to_iLblThy ρ') with "[][HΓ3]").
          { subst ρ'. simpl. rewrite Hop. iApply to_iThy_le_refl. }
          2: { simpl. iIntros "!# % % H". iApply "H". }
          iDestruct ("Hh" $! α with "[HΓ3]") as "Hbrelh".
          { iFrame "#". }
          iApply (brel_wand with "Hbrelh"). by iIntros "!# % % ($ & _)".
        * (* x = BAnon, k = BNamed sk: only the continuation binder. *)
          brel_pures_l. brel_pures_r.
          rewrite -!subst_map_insert.
          assert (KontV k1' = fst (KontV k1', KontV k2') ∧ KontV k2' = snd (KontV k1', KontV k2')) as (-> & ->) by done.
          rewrite -!fmap_insert. simpl.
          rewrite <-(to_iThyIfMonoMS (([op.1], [op.2], σ' : iThy Σ) :: (iLblSig_to_iLblThy ρ''))) at 1.
          iApply (brel_mono MS _ _ (iLblSig_to_iLblThy ρ') with "[][HA HQ'Q]").
          { subst ρ'. simpl. rewrite Hop. iApply to_iThy_le_refl. }
          2: { simpl. iIntros "!# % % H". iApply "H". }
          iDestruct ("Hh" with "[HA HQ'Q]") as "Hbrelh".
          2 : { iApply (brel_wand with "Hbrelh").  by iIntros "!# % % ($ & _)". }
          rewrite env_sem_typed_cons.
          iSplitR "".
          2:{ by rewrite -env_sem_typed_insert; last done. }
          iExists _,_. iSplitR; first (iPureIntro; apply lookup_insert_eq).
          rewrite /sem_ty_arr /sem_ty_mbang /=.
          iIntros (??) "HB".
          brel_pures_l. brel_pures_r.
          iDestruct ("HBQ'" $! w1 w2 with "[HB]") as "HQ'"; first by iFrame.
          iDestruct ("HQ'Q" with "HQ'") as "HQ".
          iDestruct ("Hkont" with "HQ") as "Hbrelk".
          iApply (brel_wand with "Hbrelk"). iIntros "!# %% ($&_)".
        * (* x = BNamed sx, k = BAnon: continuation dropped, body typed at ρ'. *)
          brel_pures_l. brel_pures_r.
          rewrite -!subst_map_insert.
          assert (v1 = fst (v1, v2) ∧ v2 = snd (v1, v2)) as (-> & ->) by done.
          rewrite -!fmap_insert. simpl.
          rewrite <-(to_iThyIfMonoMS (([op.1], [op.2], σ' : iThy Σ) :: (iLblSig_to_iLblThy ρ''))) at 1.
          iApply (brel_mono MS _ _ (iLblSig_to_iLblThy ρ') with "[][HA]").
          { subst ρ'. simpl. rewrite Hop. iApply to_iThy_le_refl. }
          2: { simpl. iIntros "!# % % H". iApply "H". }
          iDestruct ("Hh" $! α (<[sx:=(v1,v2)]> γ) with "[HA]") as "Hbrelh".
          { solve_env. }
          iApply (brel_wand with "Hbrelh"). by iIntros "!# % % ($ & _)".
        * (* x = BNamed sx, k = BNamed sk: full multi-shot continuation. *)
          brel_pures_l. brel_pures_r.
          destruct (decide _) as [[]|[]]; [|].
          2: { split; eauto. intros ?. simplify_eq. }
          do 2 rewrite (delete_delete _ sk).
          rewrite -!subst_map_insert.
          do 2 (rewrite -delete_insert_ne; last done).
          rewrite -!subst_map_insert.
          assert (KontV k1' = fst (KontV k1', KontV k2') ∧ KontV k2' = snd (KontV k1', KontV k2') ∧ v1 = fst (v1, v2) ∧ v2 = snd (v1, v2)) as (-> & -> & -> & ->) by done.
          rewrite -!fmap_insert. simpl.
          rewrite <-(to_iThyIfMonoMS (([op.1], [op.2], σ' : iThy Σ) :: (iLblSig_to_iLblThy ρ''))) at 1.
          iApply (brel_mono MS _ _ (iLblSig_to_iLblThy ρ') with "[][HA HQ'Q]").
          { subst ρ'. simpl. rewrite Hop. iApply to_iThy_le_refl. }
          2: { simpl. iIntros "!# % % H". iApply "H". }
          iDestruct ("Hh" with "[HA HQ'Q]") as "Hbrelh".
          2 : { iApply (brel_wand with "Hbrelh").  by iIntros "!# % % ($ & _)". }
          solve_env; last (by do 2 (rewrite -env_sem_typed_insert; last done)).
          rewrite /sem_ty_arr /sem_ty_mbang /=.
          iIntros (??) "HB".
          brel_pures_l. brel_pures_r.
          iDestruct ("HBQ'" $! w1 w2 with "[HB]") as "HQ'"; first by iFrame.
          iDestruct ("HQ'Q" with "HQ'") as "HQ".
          iDestruct ("Hkont" with "HQ") as "Hbrelk".
          iApply (brel_wand with "Hbrelk"). iIntros "!# %% ($&_)".
      + iIntros "!# % % % % % %Hk1' %Hk2' Hσ #Hkont". unfold σ.
        iDestruct "Hσ" as (α v1 v2 -> ->) "(HA & #HBQ)".
        brel_pures_l; [apply neutral_ectx; set_solver|].
        brel_pures_r; [apply neutral_ectx; set_solver|].
        destruct x as [|sx], k as [|sk]; simpl in *.
        * (* x = BAnon, k = BAnon: continuation dropped, body typed at ρ'. *)
          brel_pures_l. brel_pures_r.
          rewrite <-(to_iThyIfMonoMS (([op.1], [op.2], σ' : iThy Σ) :: (iLblSig_to_iLblThy ρ''))) at 1.
          iApply (brel_mono MS _ _ (iLblSig_to_iLblThy ρ') with "[][HΓ3]").
          { subst ρ'. simpl. rewrite Hop. iApply to_iThy_le_refl. }
          2: { simpl. iIntros "!# % % H". iApply "H". }
          iDestruct ("Hh" $! α with "[HΓ3]") as "Hbrelh".
          { iFrame "#". }
          iApply (brel_wand with "Hbrelh"). by iIntros "!# % % ($ & _)".
        * (* x = BAnon, k = BNamed sk: only the continuation binder. *)
          brel_pures_l. brel_pures_r.
          rewrite -!subst_map_insert.
          assert (KontV k1' = fst (KontV k1', KontV k2') ∧ KontV k2' = snd (KontV k1', KontV k2')) as (-> & ->) by done.
          rewrite -!fmap_insert. simpl.
          rewrite <-(to_iThyIfMonoMS (([op.1], [op.2], σ' : iThy Σ) :: (iLblSig_to_iLblThy ρ''))) at 1.
          iApply (brel_mono MS _ _ (iLblSig_to_iLblThy ρ') with "[][HBQ]").
          { subst ρ'. simpl. rewrite Hop. iApply to_iThy_le_refl. }
          2: { simpl. iIntros "!# % % H". iApply "H". }
          iDestruct ("Hh" with "[HBQ]") as "Hbrelh".
          2 : { iApply (brel_wand with "Hbrelh").  by iIntros "!# % % ($ & _)". }
          rewrite env_sem_typed_cons.
          iSplitR "".
          2:{ by rewrite -env_sem_typed_insert; last done. }
          iExists _,_. iSplitR; first (iPureIntro; apply lookup_insert_eq).
          rewrite /sem_ty_arr /sem_ty_mbang /=.
          iIntros (??) "!# HB".
          brel_pures_l. brel_pures_r.
          iDestruct ("HBQ" $! w1 w2 with "[HB]") as "HQ"; first by iFrame.
          iDestruct ("Hkont" with "HQ") as "Hbrelk".
          iApply (brel_wand with "Hbrelk"). iIntros "!# %% ($&_)".
        * (* x = BNamed sx, k = BAnon: continuation dropped, body typed at ρ'. *)
          brel_pures_l. brel_pures_r.
          rewrite -!subst_map_insert.
          assert (v1 = fst (v1, v2) ∧ v2 = snd (v1, v2)) as (-> & ->) by done.
          rewrite -!fmap_insert. simpl.
          rewrite <-(to_iThyIfMonoMS (([op.1], [op.2], σ' : iThy Σ) :: (iLblSig_to_iLblThy ρ''))) at 1.
          iApply (brel_mono MS _ _ (iLblSig_to_iLblThy ρ') with "[][HA]").
          { subst ρ'. simpl. rewrite Hop. iApply to_iThy_le_refl. }
          2: { simpl. iIntros "!# % % H". iApply "H". }
          iDestruct ("Hh" $! α (<[sx:=(v1,v2)]> γ) with "[HA]") as "Hbrelh".
          { solve_env. }
          iApply (brel_wand with "Hbrelh"). by iIntros "!# % % ($ & _)".
        * (* x = BNamed sx, k = BNamed sk: full multi-shot continuation. *)
          brel_pures_l. brel_pures_r.
          destruct (decide _) as [[]|[]]; [|].
          2: { split; eauto. intros ?. simplify_eq. }
          do 2 rewrite (delete_delete _ sk).
          rewrite -!subst_map_insert.
          do 2 (rewrite -delete_insert_ne; last done).
          rewrite -!subst_map_insert.
          assert (KontV k1' = fst (KontV k1', KontV k2') ∧ KontV k2' = snd (KontV k1', KontV k2') ∧ v1 = fst (v1, v2) ∧ v2 = snd (v1, v2)) as (-> & -> & -> & ->) by done.
          rewrite -!fmap_insert. simpl.
          rewrite <-(to_iThyIfMonoMS (([op.1], [op.2], σ' : iThy Σ) :: (iLblSig_to_iLblThy ρ''))) at 1.
          iApply (brel_mono MS _ _ (iLblSig_to_iLblThy ρ') with "[][HA HBQ]").
          { subst ρ'. simpl. rewrite Hop. iApply to_iThy_le_refl. }
          2: { simpl. iIntros "!# % % H". iApply "H". }
          iDestruct ("Hh" with "[HA HBQ]") as "Hbrelh".
          2 : { iApply (brel_wand with "Hbrelh").  by iIntros "!# % % ($ & _)". }
          solve_env; last (by do 2 (rewrite -env_sem_typed_insert; last done)).
          rewrite /sem_ty_arr /sem_ty_mbang /=.
          iIntros (??) "!# HB".
          brel_pures_l. brel_pures_r.
          iDestruct ("HBQ" $! w1 w2 with "[HB]") as "HQ"; first by iFrame.
          iDestruct ("Hkont" with "HQ") as "Hbrelk".
          iApply (brel_wand with "Hbrelk"). iIntros "!# %% ($&_)".
  Qed.

 Lemma sem_typed_deep_handler_MS op (A B : sem_ty Σ → sem_ty Σ) m τ τ' (σ' : sem_sig Σ) ρ'' Γ1 Γ2 Γ3 (x y k : binder) e1 e2 h1 h2 r1 r2 `{!MultiE Γ3} :
    (match x with BNamed s => s ∉ env_dom Γ2 | BAnon => True end) →
    (match x with BNamed s => s ∉ env_dom Γ3 | BAnon => True end) →
    (match k with BNamed s => s ∉ env_dom Γ3 | BAnon => True end) →
    (match x, k with BNamed a, BNamed b => a ≠ b | _, _ => True end) →
    (match y with BNamed s => s ∉ env_dom Γ2 | BAnon => True end) →
    (match y with BNamed s => s ∉ env_dom Γ3 | BAnon => True end) →
    (sem_sig_labels Σ σ') = op →
    let σ := (⟨op.1, op.2⟩ : ∀ₛ α, A α =[m]=> B α)%S in
    let ρ := (σ · ρ'')%R in
    let ρ':= (σ'· ρ'')%R in
    ⊢
    sem_typed Γ1 e1 e2 ρ τ Γ2 -∗
    (∀ α, sem_typed
       (match x with BNamed sx => (sx, A α) :: match k with BNamed sk => (sk, B α -{ ρ' }-[m]-> τ') :: Γ3 | BAnon => Γ3 end
                   | BAnon => match k with BNamed sk => (sk, B α -{ ρ' }-[m]-> τ') :: Γ3 | BAnon => Γ3 end end)
       h1 h2 ρ' τ' Γ3) -∗
    sem_typed (match y with BNamed sy => (sy, τ) :: (Γ2 ++ Γ3) | BAnon => Γ2 ++ Γ3 end) r1 r2 ρ' τ' Γ3 -∗
    sem_typed (Γ1 ++ Γ3)
      (handle: e1 with
      | effect op.1 x, rec k as multi => h1
      | return y => r1 end)
      (handle: e2 with
      | effect op.2 x, rec k as multi => h2
      | return y => r2 end)
      ρ' τ' Γ3.
  Proof.
    iIntros (Hx2 Hx3 Hk3 Hxk Hy2 Hy3 Hop σ ρ ρ') "#He #Hh #Hr !# %γ HΓ1Γ3 /=".
    iDestruct (env_sem_typed_app with "HΓ1Γ3") as "[HΓ1 #HΓ3]".
    iDestruct ("He" with "HΓ1") as "Hbrel".
    simpl. rewrite Hop.
    iApply (brel_exhaustion _ _ _ _ σ with "Hbrel").
    1,2: simpl; set_solver.
    iSplit.
    - iIntros (v1 v2) "!# (Hτ & HΓ2)". brel_pures_l. brel_pures_r.
      rewrite -!subst_map_binder_insert.
      assert (v1 = fst (v1, v2) ∧ v2 = snd (v1, v2)) as (-> & ->) by done.
      rewrite -!binder_insert_fmap /=.
      iDestruct ("Hr" $! (binder_insert y (v1,v2) γ) with "[Hτ HΓ2]") as "Hbrelr".
      { destruct y as [|sy]; simpl in *;
          [ iApply env_sem_typed_app; iFrame "#"; iFrame
          | solve_env; iApply env_sem_typed_app; iSplitL; solve_env ]. }
      iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
      { simpl. rewrite Hop. iApply to_iThy_le_refl. }
      iApply (brel_wand with "Hbrelr"). iIntros "!# % % ($ & _)". iFrame "#".
    - destruct m.
      + iIntros "!# % % % % % %Hk1' %Hk2' Hσ #Hkont". unfold σ.
        iDestruct "Hσ" as (Q') "(Hσ & HQ'Q)".
        iDestruct "Hσ" as (α v1 v2 -> ->) "(HA & #HBQ')".
        brel_pures_l; [apply neutral_ectx; set_solver|].
        brel_pures_r; [apply neutral_ectx; set_solver|].
        destruct x as [|sx], k as [|sk]; simpl in *.
        * (* x = BAnon, k = BAnon: continuation dropped, body typed at ρ'. *)
          brel_pures_l. brel_pures_r.
          iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
          { simpl. rewrite Hop. iApply to_iThy_le_refl. }
          iDestruct ("Hh" $! α with "[HΓ3]") as "Hbrelh".
          { iFrame "#". }
          iApply (brel_wand with "Hbrelh"). by iIntros "!# % % ($ & _)".
        * (* x = BAnon, k = BNamed sk: only the continuation binder. *)
          brel_pures_l. brel_pures_r.
          rewrite -!subst_map_insert.
          eassert (KontV ((HandleCtx Deep MS op.1
            (λ: <> sk, subst_map (delete sk (fst <$> γ)) h1)
            (λ: y, subst_map (binder_delete y (fst <$> γ)) r1)) :: k1')
            = fst (KontV (_ :: _), KontV _) ∧
            KontV ((HandleCtx Deep MS op.2
            (λ: <> sk, subst_map (delete sk (snd <$> γ)) h2)
            (λ: y, subst_map (binder_delete y (snd <$> γ)) r2)) :: k2')
            = snd (KontV _, KontV (_ :: _))) as (Hkont1 & Hkont2) by done.
          rewrite Hkont1. rewrite Hkont2.
          rewrite -!fmap_insert. simpl.
          iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
          { simpl. rewrite Hop. iApply to_iThy_le_refl. }
          iDestruct ("Hh" with "[HQ'Q]") as "Hbrelh".
          2 : { iApply (brel_wand with "Hbrelh").
                by iIntros "!# % % ($ & _)". }
          rewrite env_sem_typed_cons.
          iSplitR "".
          2:{ by rewrite -env_sem_typed_insert; last done. }
          iExists _,_. iSplitR; first (iPureIntro; apply lookup_insert_eq).
          rewrite /sem_ty_arr /sem_ty_mbang /=. iIntros (??) "HB".
          brel_pures_l. brel_pures_r.
          iDestruct ("HBQ'" $! w1 w2 with "[HB]") as "HQ'"; first by iFrame.
          iDestruct ("HQ'Q" with "HQ'") as "HQ".
          iDestruct ("Hkont" with "HQ") as "Hbrelk".
          clear Hkont1 Hkont2.
          iLöb as "IH" forall (k1' k2' w1 w2 Hk1' Hk2' Q) "Hkont".
          rewrite Hop.
          iApply (brel_exhaustion _ _ _ _ σ with "Hbrelk").
          1,2: simpl; set_solver.
          iSplit.
          -- iIntros (v1'' v2'') "!# (Hτ & HΓ2)". brel_pures_l. brel_pures_r.
             rewrite -!subst_map_binder_insert.
             assert (v1'' = fst (v1'', v2'') ∧ v2'' = snd (v1'', v2''))
               as (-> & ->) by done.
             rewrite -!binder_insert_fmap /=.
             iDestruct ("Hr" $! (binder_insert y (v1'',v2'') γ) with "[Hτ HΓ2]")
               as "Hbrelr".
             { destruct y as [|sy]; simpl in *;
                 [ iApply env_sem_typed_app; iFrame "#"; iFrame
                 | solve_env; iApply env_sem_typed_app; iSplitL; solve_env ]. }
             iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')
               with "[][Hbrelr]").
             { simpl. rewrite Hop. iApply to_iThy_le_refl. }
             iApply (brel_wand with "Hbrelr"). iIntros "!# % % ($ & _)".
          -- iIntros "!# % % % % % %Hk1'' %Hk2'' Hσ #Hkont'". unfold σ.
             iDestruct "Hσ" as (Q'') "(Hσ & HQ'Q)".
             iDestruct "Hσ" as (α' v1'' v2'' -> ->) "(HA & #HBQ'')".
             brel_pures_l; [apply neutral_ectx; set_solver|].
             brel_pures_r; [apply neutral_ectx; set_solver|].
             rewrite -!subst_map_insert.
             eassert (KontV ((HandleCtx Deep MS op.1
               (λ: <> sk, subst_map (delete sk (fst <$> γ)) h1)
               (λ: y, subst_map (binder_delete y (fst <$> γ)) r1)) :: k1'0)
               = fst (KontV (_ :: _), KontV _) ∧
               KontV ((HandleCtx Deep MS op.2
               (λ: <> sk, subst_map (delete sk (snd <$> γ)) h2)
               (λ: y, subst_map (binder_delete y (snd <$> γ)) r2)) :: k2'0)
               = snd (KontV _, KontV (_ :: _))) as (Hkont1' & Hkont2') by done.
             rewrite Hkont1'. rewrite Hkont2'.
             rewrite -!fmap_insert. simpl.
             iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
             { simpl. rewrite Hop. iApply to_iThy_le_refl. }
             iDestruct ("Hh" with "[HQ'Q]") as "Hbrelh".
             2 : { iApply (brel_wand with "Hbrelh").
                   by iIntros "!# % % ($ & _)". }
             rewrite env_sem_typed_cons.
             iSplitL "HQ'Q";
               last (by rewrite -env_sem_typed_insert; last done).
             iExists _,_. iSplitR; first (iPureIntro; apply lookup_insert_eq).
             iIntros (??) "HB".
             brel_pures_l. brel_pures_r.
             iDestruct ("HBQ''" $! w0 w3 with "[HB]") as "HQ'";first by iFrame.
             iDestruct ("HQ'Q" with "HQ'") as "HQ".
             iDestruct ("Hkont'" with "HQ") as "Hbrelk".
             iApply ("IH" with "[][][Hbrelk]"); try done.
        * (* x = BNamed sx, k = BAnon: continuation dropped, body typed at ρ'. *)
          brel_pures_l. brel_pures_r.
          rewrite -!subst_map_insert.
          assert (v1 = fst (v1, v2) ∧ v2 = snd (v1, v2)) as (-> & ->) by done.
          rewrite -!fmap_insert. simpl.
          iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
          { simpl. rewrite Hop. iApply to_iThy_le_refl. }
          iDestruct ("Hh" $! α (<[sx:=(v1,v2)]> γ) with "[HA]") as "Hbrelh".
          { solve_env. }
          iApply (brel_wand with "Hbrelh"). by iIntros "!# % % ($ & _)".
        * (* x = BNamed sx, k = BNamed sk: full multi-shot continuation. *)
          brel_pures_l. brel_pures_r.
          destruct (decide _) as [[]|[]]; [|].
          2: { split; eauto. intros ?. simplify_eq. }
          do 2 rewrite (delete_delete _ sk).
          rewrite -!subst_map_insert.
          do 2 (rewrite -delete_insert_ne; last done).
          rewrite -!subst_map_insert.
          assert (v1 = fst (v1, v2) ∧ v2 = snd (v1, v2)) as (-> & ->) by done.
          eassert (KontV ((HandleCtx Deep MS op.1
            (λ: sx sk, subst_map (delete sx (delete sk (fst <$> γ))) h1)
            (λ: y, subst_map (binder_delete y (fst <$> γ)) r1)) :: k1')
            = fst (KontV (_ :: _), KontV _) ∧
            KontV ((HandleCtx Deep MS op.2
            (λ: sx sk, subst_map (delete sx (delete sk (snd <$> γ))) h2)
            (λ: y, subst_map (binder_delete y (snd <$> γ)) r2)) :: k2')
            = snd (KontV _, KontV (_ :: _))) as (Hkont1 & Hkont2) by done.
          rewrite Hkont1. rewrite Hkont2.
          rewrite -!fmap_insert. simpl.
          iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
          { simpl. rewrite Hop. iApply to_iThy_le_refl. }
          iDestruct ("Hh" with "[HA HQ'Q]") as "Hbrelh".
          2 : { iApply (brel_wand with "Hbrelh").
                by iIntros "!# % % ($ & _)". }
          solve_env; last (by do 2 (rewrite -env_sem_typed_insert; last done)).
          rewrite /sem_ty_arr /sem_ty_mbang /=.
          iIntros (??) "HB".
          brel_pures_l. brel_pures_r.
          iDestruct ("HBQ'" $! w1 w2 with "[HB]") as "HQ'"; first by iFrame.
          iDestruct ("HQ'Q" with "HQ'") as "HQ".
          iDestruct ("Hkont" with "HQ") as "Hbrelk".
          clear Hkont1 Hkont2.
          iLöb as "IH" forall (k1' k2' w1 w2 Hk1' Hk2' Q) "Hkont".
          rewrite Hop.
          iApply (brel_exhaustion _ _ _ _ σ with "Hbrelk").
          1,2: simpl; set_solver.
          iSplit.
          -- iIntros (v1'' v2'') "!# (Hτ & HΓ2)". brel_pures_l. brel_pures_r.
             rewrite -!subst_map_binder_insert.
             assert (v1'' = fst (v1'', v2'') ∧ v2'' = snd (v1'', v2''))
               as (-> & ->) by done.
             rewrite -!binder_insert_fmap /=.
             iDestruct ("Hr" $! (binder_insert y (v1'',v2'') γ) with "[Hτ HΓ2]")
               as "Hbrelr".
             { destruct y as [|sy]; simpl in *;
                 [ iApply env_sem_typed_app; iFrame "#"; iFrame
                 | solve_env; iApply env_sem_typed_app; iSplitL; solve_env ]. }
             iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')
               with "[][Hbrelr]").
             { simpl. rewrite Hop. iApply to_iThy_le_refl. }
             iApply (brel_wand with "Hbrelr"). iIntros "!# % % ($ & _)".
          -- iIntros "!# % % % % % %Hk1'' %Hk2'' Hσ #Hkont'". unfold σ.
             iDestruct "Hσ" as (Q'') "(Hσ & HQ'Q)".
             iDestruct "Hσ" as (α' v1'' v2'' -> ->) "(HA & #HBQ'')".
             brel_pures_l; [apply neutral_ectx; set_solver|].
             brel_pures_r; [apply neutral_ectx; set_solver|].
             destruct (decide _) as [[]|[]]; [|]; last done.
             rewrite -!subst_map_insert.
             do 2 (rewrite -delete_insert_ne; last done).
             rewrite -!subst_map_insert.
             assert (v1'' = fst (v1'', v2'') ∧ v2'' = snd (v1'', v2''))
               as (-> & ->) by done.
             eassert (KontV ((HandleCtx Deep MS op.1
               (λ: sx sk, subst_map (delete sx (delete sk (fst <$> γ))) h1)
               (λ: y, subst_map (binder_delete y (fst <$> γ)) r1)) :: k1'0)
               = fst (KontV (_ :: _), KontV _) ∧
               KontV ((HandleCtx Deep MS op.2
               (λ: sx sk, subst_map (delete sx (delete sk (snd <$> γ))) h2)
               (λ: y, subst_map (binder_delete y (snd <$> γ)) r2)) :: k2'0)
               = snd (KontV _, KontV (_ :: _))) as (Hkont1' & Hkont2') by done.
             rewrite Hkont1'. rewrite Hkont2'.
             rewrite -!fmap_insert. simpl.
             iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
             { simpl. rewrite Hop. iApply to_iThy_le_refl. }
             iDestruct ("Hh" with "[HA HQ'Q]") as "Hbrelh".
             2 : { iApply (brel_wand with "Hbrelh").
                   by iIntros "!# % % ($ & _)". }
             rewrite env_sem_typed_cons.
             iSplitL "HA"; [iFrame; iPureIntro|].
             { rewrite lookup_insert_ne; first apply lookup_insert_eq. done. }
             rewrite env_sem_typed_cons.
             iSplitL "HQ'Q";
               last (by do 2 (rewrite -env_sem_typed_insert; last done)).
             iExists _,_. iSplitR; first (iPureIntro; apply lookup_insert_eq).
             iIntros (??) "HB".
             brel_pures_l. brel_pures_r.
             iDestruct ("HBQ''" $! w0 w3 with "[HB]") as "HQ'";first by iFrame.
             iDestruct ("HQ'Q" with "HQ'") as "HQ".
             iDestruct ("Hkont'" with "HQ") as "Hbrelk".
             iApply ("IH" with "[][][Hbrelk]"); try done.
      + iIntros "!# % % % % % %Hk1' %Hk2' Hσ #Hkont". unfold σ.
        iDestruct "Hσ" as (α v1 v2 -> ->) "(HA & #HBQ)".
        brel_pures_l; [apply neutral_ectx; set_solver|].
        brel_pures_r; [apply neutral_ectx; set_solver|].
        destruct x as [|sx], k as [|sk]; simpl in *.
        * (* x = BAnon, k = BAnon: continuation dropped, body typed at ρ'. *)
          brel_pures_l. brel_pures_r.
          iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
          { simpl. rewrite Hop. iApply to_iThy_le_refl. }
          iDestruct ("Hh" $! α with "[HΓ3]") as "Hbrelh".
          { iFrame "#". }
          iApply (brel_wand with "Hbrelh"). by iIntros "!# % % ($ & _)".
        * (* x = BAnon, k = BNamed sk: only the continuation binder. *)
          brel_pures_l. brel_pures_r.
          rewrite -!subst_map_insert.
          eassert (KontV ((HandleCtx Deep MS op.1
            (λ: <> sk, subst_map (delete sk (fst <$> γ)) h1)
            (λ: y, subst_map (binder_delete y (fst <$> γ)) r1)) :: k1')
            = fst (KontV (_ :: _), KontV _) ∧
            KontV ((HandleCtx Deep MS op.2
            (λ: <> sk, subst_map (delete sk (snd <$> γ)) h2)
            (λ: y, subst_map (binder_delete y (snd <$> γ)) r2)) :: k2')
            = snd (KontV _, KontV (_ :: _))) as (Hkont1 & Hkont2) by done.
          rewrite Hkont1. rewrite Hkont2.
          rewrite -!fmap_insert. simpl.
          iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
          { simpl. rewrite Hop. iApply to_iThy_le_refl. }
          iDestruct ("Hh" with "[]") as "Hbrelh".
          2 : { iApply (brel_wand with "Hbrelh").
                by iIntros "!# % % ($ & _)". }
          rewrite env_sem_typed_cons.
          iSplitR "".
          2:{ by rewrite -env_sem_typed_insert; last done. }
          iExists _,_. iSplitR; first (iPureIntro; apply lookup_insert_eq).
          rewrite /sem_ty_arr /sem_ty_mbang /=. iIntros (??) "!# HB".
          brel_pures_l. brel_pures_r.
          iDestruct ("HBQ" $! w1 w2 with "[HB]") as "HQ"; first by iFrame.
          iDestruct ("Hkont" with "HQ") as "Hbrelk".
          clear Hkont1 Hkont2. iClear "HBQ".
          iLöb as "IH" forall (k1' k2' w1 w2 Hk1' Hk2' Q) "Hkont".
          rewrite Hop.
          iApply (brel_exhaustion _ _ _ _ σ with "Hbrelk").
          1,2: simpl; set_solver.
          iSplit.
          -- iIntros (v1'' v2'') "!# (Hτ & HΓ2)". brel_pures_l. brel_pures_r.
             rewrite -!subst_map_binder_insert.
             assert (v1'' = fst (v1'', v2'') ∧ v2'' = snd (v1'', v2''))
               as (-> & ->) by done.
             rewrite -!binder_insert_fmap /=.
             iDestruct ("Hr" $! (binder_insert y (v1'',v2'') γ) with "[Hτ HΓ2]")
               as "Hbrelr".
             { destruct y as [|sy]; simpl in *;
                 [ iApply env_sem_typed_app; iFrame "#"; iFrame
                 | solve_env; iApply env_sem_typed_app; iSplitL; solve_env ]. }
             iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')
               with "[][Hbrelr]").
             { simpl. rewrite Hop. iApply to_iThy_le_refl. }
             iApply (brel_wand with "Hbrelr"). iIntros "!# % % ($ & _)".
          -- iIntros "!# % % % % % %Hk1'' %Hk2'' Hσ #Hkont'". unfold σ.
             iDestruct "Hσ" as (α' v1'' v2'' -> ->) "(HA & #HBQ)".
             brel_pures_l; [apply neutral_ectx; set_solver|].
             brel_pures_r; [apply neutral_ectx; set_solver|].
             rewrite -!subst_map_insert.
             eassert (KontV ((HandleCtx Deep MS op.1
               (λ: <> sk, subst_map (delete sk (fst <$> γ)) h1)
               (λ: y, subst_map (binder_delete y (fst <$> γ)) r1)) :: k1'0)
               = fst (KontV (_ :: _), KontV _) ∧
               KontV ((HandleCtx Deep MS op.2
               (λ: <> sk, subst_map (delete sk (snd <$> γ)) h2)
               (λ: y, subst_map (binder_delete y (snd <$> γ)) r2)) :: k2'0)
               = snd (KontV _, KontV (_ :: _))) as (Hkont1' & Hkont2') by done.
             rewrite Hkont1'. rewrite Hkont2'.
             rewrite -!fmap_insert. simpl.
             iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
             { simpl. rewrite Hop. iApply to_iThy_le_refl. }
             iDestruct ("Hh" with "[]") as "Hbrelh".
             2 : { iApply (brel_wand with "Hbrelh").
                   by iIntros "!# % % ($ & _)". }
             rewrite env_sem_typed_cons.
             iSplitR "";
               last (by rewrite -env_sem_typed_insert; last done).
             iExists _,_. iSplitR; first (iPureIntro; apply lookup_insert_eq).
             iIntros (??) "!# HB".
             brel_pures_l. brel_pures_r.
             iDestruct ("HBQ" $! w0 w3 with "[HB]") as "HQ"; first by iFrame.
             iDestruct ("Hkont'" with "HQ") as "Hbrelk".
             iApply ("IH" with "[][][Hbrelk]"); done.
        * (* x = BNamed sx, k = BAnon: continuation dropped, body typed at ρ'. *)
          brel_pures_l. brel_pures_r.
          rewrite -!subst_map_insert.
          assert (v1 = fst (v1, v2) ∧ v2 = snd (v1, v2)) as (-> & ->) by done.
          rewrite -!fmap_insert. simpl.
          iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
          { simpl. rewrite Hop. iApply to_iThy_le_refl. }
          iDestruct ("Hh" $! α (<[sx:=(v1,v2)]> γ) with "[HA]") as "Hbrelh".
          { solve_env. }
          iApply (brel_wand with "Hbrelh"). by iIntros "!# % % ($ & _)".
        * (* x = BNamed sx, k = BNamed sk: full multi-shot continuation. *)
          brel_pures_l. brel_pures_r.
          destruct (decide _) as [[]|[]]; [|].
          2: { split; eauto. intros ?. simplify_eq. }
          do 2 rewrite (delete_delete _ sk).
          rewrite -!subst_map_insert.
          do 2 (rewrite -delete_insert_ne; last done).
          rewrite -!subst_map_insert.
          assert (v1 = fst (v1, v2) ∧ v2 = snd (v1, v2)) as (-> & ->) by done.
          eassert (KontV ((HandleCtx Deep MS op.1
            (λ: sx sk, subst_map (delete sx (delete sk (fst <$> γ))) h1)
            (λ: y, subst_map (binder_delete y (fst <$> γ)) r1)) :: k1')
            = fst (KontV (_ :: _), KontV _) ∧
            KontV ((HandleCtx Deep MS op.2
            (λ: sx sk, subst_map (delete sx (delete sk (snd <$> γ))) h2)
            (λ: y, subst_map (binder_delete y (snd <$> γ)) r2)) :: k2')
            = snd (KontV _, KontV (_ :: _))) as (Hkont1 & Hkont2) by done.
          rewrite Hkont1. rewrite Hkont2.
          rewrite -!fmap_insert. simpl.
          iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
          { simpl. rewrite Hop. iApply to_iThy_le_refl. }
          iDestruct ("Hh" with "[HA]") as "Hbrelh".
          2 : { iApply (brel_wand with "Hbrelh").
                by iIntros "!# % % ($ & _)". }
          solve_env; last (by do 2 (rewrite -env_sem_typed_insert; last done)).
          rewrite /sem_ty_arr /sem_ty_mbang /=.
          iIntros (??) "!# HB".
          brel_pures_l. brel_pures_r.
          iDestruct ("HBQ" $! w1 w2 with "[HB]") as "HQ"; first by iFrame.
          iDestruct ("Hkont" with "HQ") as "Hbrelk".
          clear Hkont1 Hkont2. iClear "HBQ".
          iLöb as "IH" forall (k1' k2' w1 w2 Hk1' Hk2' Q) "Hkont".
          rewrite Hop.
          iApply (brel_exhaustion _ _ _ _ σ with "Hbrelk").
          1,2: simpl; set_solver.
          iSplit.
          -- iIntros (v1'' v2'') "!# (Hτ & HΓ2)". brel_pures_l. brel_pures_r.
             rewrite -!subst_map_binder_insert.
             assert (v1'' = fst (v1'', v2'') ∧ v2'' = snd (v1'', v2''))
               as (-> & ->) by done.
             rewrite -!binder_insert_fmap /=.
             iDestruct ("Hr" $! (binder_insert y (v1'',v2'') γ) with "[Hτ HΓ2]")
               as "Hbrelr".
             { destruct y as [|sy]; simpl in *;
                 [ iApply env_sem_typed_app; iFrame "#"; iFrame
                 | solve_env; iApply env_sem_typed_app; iSplitL; solve_env ]. }
             iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')
               with "[][Hbrelr]").
             { simpl. rewrite Hop. iApply to_iThy_le_refl. }
             iApply (brel_wand with "Hbrelr"). iIntros "!# % % ($ & _)".
          -- iIntros "!# % % % % % %Hk1'' %Hk2'' Hσ #Hkont'". unfold σ.
             iDestruct "Hσ" as (α' v1'' v2'' -> ->) "(HA & #HBQ)".
             brel_pures_l; [apply neutral_ectx; set_solver|].
             brel_pures_r; [apply neutral_ectx; set_solver|].
             destruct (decide _) as [[]|[]]; [|]; last done.
             rewrite -!subst_map_insert.
             do 2 (rewrite -delete_insert_ne; last done).
             rewrite -!subst_map_insert.
             assert (v1'' = fst (v1'', v2'') ∧ v2'' = snd (v1'', v2''))
               as (-> & ->) by done.
             eassert (KontV ((HandleCtx Deep MS op.1
               (λ: sx sk, subst_map (delete sx (delete sk (fst <$> γ))) h1)
               (λ: y, subst_map (binder_delete y (fst <$> γ)) r1)) :: k1'0)
               = fst (KontV (_ :: _), KontV _) ∧
               KontV ((HandleCtx Deep MS op.2
               (λ: sx sk, subst_map (delete sx (delete sk (snd <$> γ))) h2)
               (λ: y, subst_map (binder_delete y (snd <$> γ)) r2)) :: k2'0)
               = snd (KontV _, KontV (_ :: _))) as (Hkont1' & Hkont2') by done.
             rewrite Hkont1'. rewrite Hkont2'.
             rewrite -!fmap_insert. simpl.
             iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
             { simpl. rewrite Hop. iApply to_iThy_le_refl. }
             iDestruct ("Hh" with "[HA]") as "Hbrelh".
             2 : { iApply (brel_wand with "Hbrelh").
                   by iIntros "!# % % ($ & _)". }
             rewrite env_sem_typed_cons.
             iSplitL "HA"; [iFrame; iPureIntro|].
             { rewrite lookup_insert_ne; first apply lookup_insert_eq. done. }
             rewrite env_sem_typed_cons.
             iSplitR "";
               last (by do 2 (rewrite -env_sem_typed_insert; last done)).
             iExists _,_. iSplitR; first (iPureIntro; apply lookup_insert_eq).
             iIntros (??) "!# HB".
             brel_pures_l. brel_pures_r.
             iDestruct ("HBQ" $! w0 w3 with "[HB]") as "HQ"; first by iFrame.
             iDestruct ("Hkont'" with "HQ") as "Hbrelk".
             iApply ("IH" with "[][][Hbrelk]"); done.
          Unshelve. all : try apply MS; try apply Deep.
  Qed.

  Lemma sem_typed_shallow_handler_OS op (A B : sem_ty Σ → sem_ty Σ) τ τ' (σ' : sem_sig Σ) ρ'' Γ1 Γ2 Γ3 (x y k : binder) e1 e2 h1 h2 r1 r2 `{!MultiE Γ3} :
    (match x with BNamed s => s ∉ env_dom Γ2 | BAnon => True end) →
    (match x with BNamed s => s ∉ env_dom Γ3 | BAnon => True end) →
    (match k with BNamed s => s ∉ env_dom Γ3 | BAnon => True end) →
    (match x, k with BNamed a, BNamed b => a ≠ b | _, _ => True end) →
    (match y with BNamed s => s ∉ env_dom Γ2 | BAnon => True end) →
    (match y with BNamed s => s ∉ env_dom Γ3 | BAnon => True end) →
    (sem_sig_labels Σ σ') = op →
    let σ := (⟨op.1, op.2⟩ : ∀ₛ α, A α =[OS]=> B α)%S in
    let ρ := (σ · ρ'')%R in
    let ρ':= (σ'· ρ'')%R in
    ⊢
    sem_typed Γ1 e1 e2 ρ τ Γ2 -∗
    (∀ α, sem_typed
       (match x with BNamed sx => (sx, A α) :: match k with BNamed sk => (sk, B α -{ ρ }-[OS]-> τ) :: Γ3 | BAnon => Γ3 end
                   | BAnon => match k with BNamed sk => (sk, B α -{ ρ }-[OS]-> τ) :: Γ3 | BAnon => Γ3 end end)
       h1 h2 ρ' τ' Γ3) -∗
    sem_typed (match y with BNamed sy => (sy, τ) :: (Γ2 ++ Γ3) | BAnon => Γ2 ++ Γ3 end) r1 r2 ρ' τ' Γ3 -∗
    sem_typed (Γ1 ++ Γ3)
      (handle: e1 with
      | effect op.1 x, k => h1
      | return y => r1 end)
      (handle: e2 with
      | effect op.2 x, k => h2
      | return y => r2 end)
      ρ' τ' Γ3.
  Proof.
    iIntros (Hx2 Hx3 Hk3 Hxk Hy2 Hy3 Hop σ ρ ρ') "#He #Hh #Hr !# %γ HΓ1Γ3 /=".
    iDestruct (env_sem_typed_app with "HΓ1Γ3") as "[HΓ1 #HΓ3]".
    iDestruct ("He" with "HΓ1") as "Hbrel".
    simpl. rewrite Hop.
    iApply (brel_exhaustion _ _ _ _ σ with "Hbrel").
    1,2: simpl; set_solver.
    iSplit.
    - iIntros (v1 v2) "!# (Hτ & HΓ2)". brel_pures_l. brel_pures_r.
      rewrite -!subst_map_binder_insert.
      assert (v1 = fst (v1, v2) ∧ v2 = snd (v1, v2)) as (-> & ->) by done.
      rewrite -!binder_insert_fmap /=.
      iDestruct ("Hr" $! (binder_insert y (v1,v2) γ) with "[Hτ HΓ2]") as "Hbrelr".
      { destruct y as [|sy]; simpl in *;
          [ iApply env_sem_typed_app; iFrame "#"; iFrame
          | solve_env; iApply env_sem_typed_app; iSplitL; solve_env ]. }
      simpl. rewrite Hop.
      iApply (brel_wand with "Hbrelr").
      iIntros "!# % % ($ & _)". iFrame "#".
    - iIntros "!# % % % % % %Hk1' %Hk2' Hσ #Hkont". unfold σ.
      iDestruct "Hσ" as (Q') "(Hσ & HQ'Q)".
      iDestruct "Hσ" as (α v1' v2' -> ->) "(HA & #HBQ')".
      iApply brel_handle_os_l; [apply neutral_ectx; set_solver|].
      iIntros "!> %f1 Hunshot".
      iApply brel_handle_os_r; [apply neutral_ectx; set_solver|].
      iIntros "%f2 Hunshots".
      destruct x as [|sx], k as [|sk]; simpl in *.
      + (* x = BAnon, k = BAnon: continuation dropped, body typed at ρ'. *)
        brel_pures_l. brel_pures_r.
        rewrite <-(to_iThyIfMonoMS
          (([op.1], [op.2], σ' : iThy Σ) :: (iLblSig_to_iLblThy ρ''))) at 1.
        iApply (brel_mono MS _ _ (iLblSig_to_iLblThy ρ')
          with "[][HΓ3]").
        { simpl. rewrite Hop. iApply to_iThy_le_refl. }
        2: { simpl. iIntros "!# % % H". iApply "H". }
        iDestruct ("Hh" $! α with "[HΓ3]") as "Hbrelh".
        { iFrame "#". }
        iApply (brel_wand with "Hbrelh"). by iIntros "!# % % ($ & _)".
      + (* x = BAnon, k = BNamed sk: only the continuation binder. *)
        brel_pures_l. brel_pures_r.
        rewrite -!subst_map_insert.
        assert (ContV f1 k1' = fst (ContV f1 k1', ContV f2 k2') ∧
          ContV f2 k2' = snd (ContV f1 k1', ContV f2 k2'))
          as (-> & ->) by done.
        rewrite -!fmap_insert. simpl.
        rewrite <-(to_iThyIfMonoMS
          (([op.1], [op.2], σ' : iThy Σ) :: (iLblSig_to_iLblThy ρ''))) at 1.
        iApply (brel_mono MS _ _ (iLblSig_to_iLblThy ρ')
          with "[][Hunshot Hunshots HQ'Q]").
        { simpl. rewrite Hop. iApply to_iThy_le_refl. }
        2: { simpl. iIntros "!# % % H". iApply "H". }
        iDestruct ("Hh" with "[Hunshot Hunshots HQ'Q]") as "Hbrelh".
        2 : { iApply (brel_wand with "Hbrelh").
              by iIntros "!# % % ($ & _)". }
        rewrite env_sem_typed_cons.
        iSplitR "".
        2:{ by rewrite -env_sem_typed_insert; last done. }
        iExists _,_. iSplitR; first (iPureIntro; apply lookup_insert_eq).
        rewrite /sem_ty_arr /sem_ty_mbang /=. iIntros (??) "HB".
        iApply (brel_cont_l with "Hunshot"). iModIntro.
        iApply (brel_cont_r with "Hunshots").
        iDestruct ("HBQ'" $! w1 w2 with "[HB]") as "HQ'"; first by iFrame.
        iDestruct ("HQ'Q" with "HQ'") as "HQ".
        iDestruct ("Hkont" with "HQ") as "Hbrelk".
        iApply (brel_wand with "Hbrelk"). iIntros "!# %% ($&_)".
      + (* x = BNamed sx, k = BAnon: continuation dropped, body typed at ρ'. *)
        brel_pures_l. brel_pures_r.
        rewrite -!subst_map_insert.
        assert (v1' = fst (v1', v2') ∧ v2' = snd (v1', v2')) as (-> & ->) by done.
        rewrite -!fmap_insert. simpl.
        rewrite <-(to_iThyIfMonoMS
          (([op.1], [op.2], σ' : iThy Σ) :: (iLblSig_to_iLblThy ρ''))) at 1.
        iApply (brel_mono MS _ _ (iLblSig_to_iLblThy ρ')
          with "[][HA]").
        { simpl. rewrite Hop. iApply to_iThy_le_refl. }
        2: { simpl. iIntros "!# % % H". iApply "H". }
        iDestruct ("Hh" $! α (<[sx:=(v1',v2')]> γ) with "[HA]") as "Hbrelh".
        { solve_env. }
        iApply (brel_wand with "Hbrelh"). by iIntros "!# % % ($ & _)".
      + (* x = BNamed sx, k = BNamed sk: full one-shot continuation. *)
        brel_pures_l. brel_pures_r.
        destruct (decide _) as [[]|[]]; [|].
        2: { split; eauto. intros ?. simplify_eq. }
        do 2 rewrite (delete_delete _ sk).
        rewrite -!subst_map_insert.
        do 2 (rewrite -delete_insert_ne; last done).
        rewrite -!subst_map_insert.
        assert (ContV f1 k1' = fst (ContV f1 k1', ContV f2 k2') ∧
          ContV f2 k2' = snd (ContV f1 k1', ContV f2 k2') ∧
          v1' = fst (v1', v2') ∧ v2' = snd (v1', v2'))
          as (-> & -> & -> & ->) by done.
        rewrite -!fmap_insert. simpl.
        rewrite <-(to_iThyIfMonoMS
          (([op.1], [op.2], σ' : iThy Σ) :: (iLblSig_to_iLblThy ρ''))) at 1.
        iApply (brel_mono MS _ _ (iLblSig_to_iLblThy ρ')
          with "[][Hunshot Hunshots HA HQ'Q]").
        { simpl. rewrite Hop. iApply to_iThy_le_refl. }
        2: { simpl. iIntros "!# % % H". iApply "H". }
        iDestruct ("Hh" with "[Hunshot Hunshots HA HQ'Q]") as "Hbrelh".
        2 : { iApply (brel_wand with "Hbrelh").
              by iIntros "!# % % ($ & _)". }
        solve_env; last (by do 2 (rewrite -env_sem_typed_insert; last done)).
        rewrite /sem_ty_arr /sem_ty_mbang /=.
        iIntros (??) "HB".
        iApply (brel_cont_l with "Hunshot"). iModIntro.
        iApply (brel_cont_r with "Hunshots").
        iDestruct ("HBQ'" $! w1 w2 with "[HB]") as "HQ'"; first by iFrame.
        iDestruct ("HQ'Q" with "HQ'") as "HQ".
        iDestruct ("Hkont" with "HQ") as "Hbrelk".
        iApply (brel_wand with "Hbrelk"). iIntros "!# %% ($&_)".
  Qed.

  Lemma sem_typed_deep_handler_OS op (A B : sem_ty Σ → sem_ty Σ) τ τ' (σ' : sem_sig Σ) ρ'' Γ1 Γ2 Γ3 (x y k : binder) e1 e2 h1 h2 r1 r2 `{!MultiE Γ3} :
    (match x with BNamed s => s ∉ env_dom Γ2 | BAnon => True end) →
    (match x with BNamed s => s ∉ env_dom Γ3 | BAnon => True end) →
    (match k with BNamed s => s ∉ env_dom Γ3 | BAnon => True end) →
    (match x, k with BNamed a, BNamed b => a ≠ b | _, _ => True end) →
    (match y with BNamed s => s ∉ env_dom Γ2 | BAnon => True end) →
    (match y with BNamed s => s ∉ env_dom Γ3 | BAnon => True end) →
    (sem_sig_labels Σ σ') = op →
    let σ := (⟨op.1, op.2⟩ : ∀ₛ α, A α =[OS]=> B α)%S in
    let ρ := (σ · ρ'')%R in
    let ρ':= (σ'· ρ'')%R in
    ⊢
    sem_typed Γ1 e1 e2 ρ τ Γ2 -∗
    (∀ α, sem_typed
       (match x with BNamed sx => (sx, A α) :: match k with BNamed sk => (sk, B α -{ ρ' }-[OS]-> τ') :: Γ3 | BAnon => Γ3 end
                   | BAnon => match k with BNamed sk => (sk, B α -{ ρ' }-[OS]-> τ') :: Γ3 | BAnon => Γ3 end end)
       h1 h2 ρ' τ' Γ3) -∗
    sem_typed (match y with BNamed sy => (sy, τ) :: (Γ2 ++ Γ3) | BAnon => Γ2 ++ Γ3 end) r1 r2 ρ' τ' Γ3 -∗
    sem_typed (Γ1 ++ Γ3)
      (handle: e1 with
      | effect op.1 x, rec k => h1
      | return y => r1 end)
      (handle: e2 with
      | effect op.2 x, rec k => h2
      | return y => r2 end)
      ρ' τ' Γ3.
  Proof.
    iIntros (Hx2 Hx3 Hk3 Hxk Hy2 Hy3 Hop σ ρ ρ') "#He #Hh #Hr !# %γ HΓ1Γ3 /=".
    iDestruct (env_sem_typed_app with "HΓ1Γ3") as "[HΓ1 #HΓ3]".
    iDestruct ("He" with "HΓ1") as "Hbrel".
    simpl. rewrite Hop.
    iApply (brel_exhaustion _ _ _ _ σ with "Hbrel").
    1,2: simpl; set_solver.
    iSplit.
    - iIntros (v1 v2) "!# (Hτ & HΓ2)". brel_pures_l. brel_pures_r.
      rewrite -!subst_map_binder_insert.
      assert (v1 = fst (v1, v2) ∧ v2 = snd (v1, v2)) as (-> & ->) by done.
      rewrite -!binder_insert_fmap /=.
      iDestruct ("Hr" $! (binder_insert y (v1,v2) γ) with "[Hτ HΓ2]") as "Hbrelr".
      { destruct y as [|sy]; simpl in *;
          [ iApply env_sem_typed_app; iFrame "#"; iFrame
          | solve_env; iApply env_sem_typed_app; iSplitL; solve_env ]. }
      iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
      { simpl. rewrite Hop. iApply to_iThy_le_refl. }
      iApply (brel_wand with "Hbrelr"). iIntros "!# % % ($ & _)". iFrame "#".
    - iIntros "!# % % % % % %Hk1' %Hk2' Hσ #Hkont". unfold σ.
      iDestruct "Hσ" as (Q') "(Hσ & HQ'Q)".
      iDestruct "Hσ" as (α v1' v2' -> ->) "(HA & #HBQ')".
      iApply brel_handle_os_l; [apply neutral_ectx; set_solver|].
      iIntros "!> %f1 Hunshot".
      iApply brel_handle_os_r; [apply neutral_ectx; set_solver|].
      iIntros "%f2 Hunshots".
      destruct x as [|sx], k as [|sk]; simpl in *.
      + (* x = BAnon, k = BAnon: continuation dropped, body typed at ρ'. *)
        brel_pures_l. brel_pures_r.
        iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
        { simpl. rewrite Hop. iApply to_iThy_le_refl. }
        iDestruct ("Hh" $! α with "[HΓ3]") as "Hbrelh".
        { iFrame "#". }
        iApply (brel_wand with "Hbrelh"). by iIntros "!# % % ($ & _)".
      + (* x = BAnon, k = BNamed sk: only the continuation binder. *)
        brel_pures_l. brel_pures_r.
        rewrite -!subst_map_insert.
        eassert (ContV f1 ((HandleCtx Deep OS op.1
          (λ: <> sk, subst_map (delete sk (fst <$> γ)) h1)
          (λ: y, subst_map (binder_delete y (fst <$> γ)) r1)) :: k1')
          = fst (ContV f1 (_ :: _), ContV f2 _) ∧
          ContV f2 ((HandleCtx Deep OS op.2
          (λ: <> sk, subst_map (delete sk (snd <$> γ)) h2)
          (λ: y, subst_map (binder_delete y (snd <$> γ)) r2)) :: k2')
          = snd (ContV f1 _, ContV f2 (_ :: _))) as (Hcont1 & Hcont2) by done.
        rewrite Hcont1. rewrite Hcont2.
        rewrite -!fmap_insert. simpl.
        iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
        { simpl. rewrite Hop. iApply to_iThy_le_refl. }
        iDestruct ("Hh" with "[Hunshot Hunshots HQ'Q]") as "Hbrelh".
        2 : { iApply (brel_wand with "Hbrelh").
              by iIntros "!# % % ($ & _)". }
        rewrite env_sem_typed_cons.
        iSplitR "".
        2:{ by rewrite -env_sem_typed_insert; last done. }
        iExists _,_. iSplitR; first (iPureIntro; apply lookup_insert_eq).
        rewrite /sem_ty_arr /sem_ty_mbang /=. iIntros (??) "HB".
        iApply (brel_cont_l with "Hunshot"). iModIntro.
        iApply (brel_cont_r with "Hunshots").
        iDestruct ("HBQ'" $! w1 w2 with "[HB]") as "HQ'"; first by iFrame.
        iDestruct ("HQ'Q" with "HQ'") as "HQ".
        iDestruct ("Hkont" with "HQ") as "Hbrelk".
        clear Hcont1 Hcont2. iClear "Hkont".
        iLöb as "IH" forall (k1' k2' w1 w2 Hk1' Hk2').
        rewrite Hop.
        iApply (brel_exhaustion _ _ _ _ σ with "Hbrelk").
        1,2: simpl; set_solver.
        iSplit.
        * iIntros (v1'' v2'') "!# (Hτ & HΓ2)". brel_pures_l. brel_pures_r.
          rewrite -!subst_map_binder_insert.
          assert (v1'' = fst (v1'', v2'') ∧ v2'' = snd (v1'', v2''))
            as (-> & ->) by done.
          rewrite -!binder_insert_fmap /=.
          iDestruct ("Hr" $! (binder_insert y (v1'',v2'') γ) with "[Hτ HΓ2]")
            as "Hbrelr".
          { destruct y as [|sy]; simpl in *;
              [ iApply env_sem_typed_app; iFrame "#"; iFrame
              | solve_env; iApply env_sem_typed_app; iSplitL; solve_env ]. }
          iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')
            with "[][Hbrelr]").
          { simpl. rewrite Hop. iApply to_iThy_le_refl. }
          iApply (brel_wand with "Hbrelr"). iIntros "!# % % ($ & _)".
        * iIntros "!# % % % % % %Hk1'' %Hk2'' Hσ #Hkont'". unfold σ.
          iDestruct "Hσ" as (Q'') "(Hσ & HQ'Q)".
          iDestruct "Hσ" as (α' v1'' v2'' -> ->) "(HA' & #HBQ'')".
          iApply brel_handle_os_l; [apply neutral_ectx; set_solver|].
          iIntros "!> %f1' Hunshot".
          iApply brel_handle_os_r; [apply neutral_ectx; set_solver|].
          iIntros "%f2' Hunshots".
          brel_pures_l. brel_pures_r.
          rewrite -!subst_map_insert.
          eassert (ContV f1' ((HandleCtx Deep OS op.1
            (λ: <> sk, subst_map (delete sk (fst <$> γ)) h1)
            (λ: y, subst_map (binder_delete y (fst <$> γ)) r1)) :: k1'0)
            = fst (ContV f1' (_ :: _), ContV f2' _) ∧
            ContV f2' ((HandleCtx Deep OS op.2
            (λ: <> sk, subst_map (delete sk (snd <$> γ)) h2)
            (λ: y, subst_map (binder_delete y (snd <$> γ)) r2)) :: k2'0)
            = snd (ContV f1' _, ContV f2' (_ :: _))) as (Hcont1 & Hcont2) by done.
          rewrite Hcont1. rewrite Hcont2.
          rewrite -!fmap_insert. simpl.
          iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
          { simpl. rewrite Hop. iApply to_iThy_le_refl. }
          iDestruct ("Hh" with "[Hunshot Hunshots HQ'Q]") as "Hbrelh".
          2 : { iApply (brel_wand with "Hbrelh").
                by iIntros "!# % % ($ & _)". }
          rewrite env_sem_typed_cons.
          iSplitR "".
          2:{ by rewrite -env_sem_typed_insert; last done. }
          iExists _,_. iSplitR; first (iPureIntro; apply lookup_insert_eq).
          iIntros (??) "HB".
          iApply (brel_cont_l with "Hunshot"). iModIntro.
          iApply (brel_cont_r with "Hunshots").
          iDestruct ("HBQ''" $! w0 w3 with "[HB]") as "HQ'";first by iFrame.
          iDestruct ("HQ'Q" with "HQ'") as "HQ".
          iDestruct ("Hkont'" with "HQ") as "Hbrelk".
          iApply ("IH" with "[][][Hbrelk]"); try done.
      + (* x = BNamed sx, k = BAnon: continuation dropped, body typed at ρ'. *)
        brel_pures_l. brel_pures_r.
        rewrite -!subst_map_insert.
        assert (v1' = fst (v1', v2') ∧ v2' = snd (v1', v2')) as (-> & ->) by done.
        rewrite -!fmap_insert. simpl.
        iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
        { simpl. rewrite Hop. iApply to_iThy_le_refl. }
        iDestruct ("Hh" $! α (<[sx:=(v1',v2')]> γ) with "[HA]") as "Hbrelh".
        { solve_env. }
        iApply (brel_wand with "Hbrelh"). by iIntros "!# % % ($ & _)".
      + (* x = BNamed sx, k = BNamed sk: full deep-handler continuation. *)
        brel_pures_l. brel_pures_r.
        destruct (decide _) as [[]|[]]; [|].
        2: { split; eauto. intros ?. simplify_eq. }
        do 2 rewrite (delete_delete _ sk).
        rewrite -!subst_map_insert.
        do 2 (rewrite -delete_insert_ne; last done).
        rewrite -!subst_map_insert.
        assert (v1' = fst (v1', v2') ∧ v2' = snd (v1', v2')) as (-> & ->)
          by done.
        eassert (ContV f1 ((HandleCtx Deep OS op.1
          (λ: sx sk, subst_map (delete sx (delete sk (fst <$> γ))) h1)
          (λ: y, subst_map (binder_delete y (fst <$> γ)) r1)) :: k1')
          = fst (ContV f1 (_ :: _), ContV f2 _) ∧
          ContV f2 ((HandleCtx Deep OS op.2
          (λ: sx sk, subst_map (delete sx (delete sk (snd <$> γ))) h2)
          (λ: y, subst_map (binder_delete y (snd <$> γ)) r2)) :: k2')
          = snd (ContV f1 _, ContV f2 (_ :: _))) as (Hcont1 & Hcont2) by done.
        rewrite Hcont1. rewrite Hcont2.
        rewrite -!fmap_insert. simpl.
        iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
        { simpl. rewrite Hop. iApply to_iThy_le_refl. }
        iDestruct ("Hh" with "[Hunshot Hunshots HA HQ'Q]") as "Hbrelh".
        2 : { iApply (brel_wand with "Hbrelh").
              by iIntros "!# % % ($ & _)". }
        solve_env; last (by do 2 (rewrite -env_sem_typed_insert; last done)).
        rewrite /sem_ty_arr /sem_ty_mbang /=.
        iIntros (??) "HB".
        iApply (brel_cont_l with "Hunshot"). iModIntro.
        iApply (brel_cont_r with "Hunshots").
        iDestruct ("HBQ'" $! w1 w2 with "[HB]") as "HQ'"; first by iFrame.
        iDestruct ("HQ'Q" with "HQ'") as "HQ".
        iDestruct ("Hkont" with "HQ") as "Hbrelk".
        clear Hcont1 Hcont2. iClear "Hkont".
        iLöb as "IH" forall (k1' k2' w1 w2 Hk1' Hk2').
        rewrite Hop.
        iApply (brel_exhaustion _ _ _ _ σ with "Hbrelk").
        1,2: simpl; set_solver.
        iSplit.
        * iIntros (v1'' v2'') "!# (Hτ & HΓ2)". brel_pures_l. brel_pures_r.
          rewrite -!subst_map_binder_insert.
          assert (v1'' = fst (v1'', v2'') ∧ v2'' = snd (v1'', v2''))
            as (-> & ->) by done.
          rewrite -!binder_insert_fmap /=.
          iDestruct ("Hr" $! (binder_insert y (v1'',v2'') γ) with "[Hτ HΓ2]")
            as "Hbrelr".
          { destruct y as [|sy]; simpl in *;
              [ iApply env_sem_typed_app; iFrame "#"; iFrame
              | solve_env; iApply env_sem_typed_app; iSplitL; solve_env ]. }
          iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')
            with "[][Hbrelr]").
          { simpl. rewrite Hop. iApply to_iThy_le_refl. }
          iApply (brel_wand with "Hbrelr"). iIntros "!# % % ($ & _)".
        * iIntros "!# % % % % % %Hk1'' %Hk2'' Hσ #Hkont'". unfold σ.
          iDestruct "Hσ" as (Q'') "(Hσ & HQ'Q)".
          iDestruct "Hσ" as (α' v1'' v2'' -> ->) "(HA & #HBQ'')".
          iApply brel_handle_os_l; [apply neutral_ectx; set_solver|].
          iIntros "!> %f1' Hunshot".
          iApply brel_handle_os_r; [apply neutral_ectx; set_solver|].
          iIntros "%f2' Hunshots".
          brel_pures_l. brel_pures_r.
          destruct (decide _) as [[]|[]]; [|done].
          rewrite -!subst_map_insert.
          do 2 (rewrite -delete_insert_ne; last done).
          rewrite -!subst_map_insert.
          assert (v1'' = fst (v1'', v2'') ∧ v2'' = snd (v1'', v2''))
            as (-> & ->) by done.
          eassert (ContV f1' ((HandleCtx Deep OS op.1
            (λ: sx sk, subst_map (delete sx (delete sk (fst <$> γ))) h1)
            (λ: y, subst_map (binder_delete y (fst <$> γ)) r1)) :: k1'0)
            = fst (ContV f1' (_ :: _), ContV f2' _) ∧
            ContV f2' ((HandleCtx Deep OS op.2
            (λ: sx sk, subst_map (delete sx (delete sk (snd <$> γ))) h2)
            (λ: y, subst_map (binder_delete y (snd <$> γ)) r2)) :: k2'0)
            = snd (ContV f1' _, ContV f2' (_ :: _))) as (Hcont1 & Hcont2) by done.
          rewrite Hcont1. rewrite Hcont2.
          rewrite -!fmap_insert. simpl.
          iApply (brel_introduction_mono (iLblSig_to_iLblThy ρ')).
          { simpl. rewrite Hop. iApply to_iThy_le_refl. }
          iDestruct ("Hh" with "[Hunshot Hunshots HA HQ'Q]") as "Hbrelh".
          2 : { iApply (brel_wand with "Hbrelh").
                by iIntros "!# % % ($ & _)". }
          rewrite env_sem_typed_cons.
          iSplitL "HA"; [iFrame; iPureIntro|].
          { rewrite lookup_insert_ne; first apply lookup_insert_eq. done. }
          rewrite env_sem_typed_cons.
          iSplitL; last (by do 2 (rewrite -env_sem_typed_insert; last done)).
          iExists _,_. iSplitR; first (iPureIntro; apply lookup_insert_eq).
          iIntros (??) "HB".
          iApply (brel_cont_l with "Hunshot"). iModIntro.
          iApply (brel_cont_r with "Hunshots").
          iDestruct ("HBQ''" $! w0 w3 with "[HB]") as "HQ'";first by iFrame.
          iDestruct ("HQ'Q" with "HQ'") as "HQ".
          iDestruct ("Hkont'" with "HQ") as "Hbrelk".
          iApply ("IH" with "[][][Hbrelk]"); try done.
          Unshelve. all : try apply OS; try apply Deep.
  Qed.

  (* TODO: should these lemmas and instances be moved to more appropriate files? *)

  (* [sem_typed] respects OFE-equivalence of the result type.  Needed by the
     fundamental theorem to rewrite interp-of-substitution ([≡]) inside a
     [sem_typed] goal.  Sound: [sem_typed] unfolds to a [brel] whose
     postcondition mentions [τ] only positively, and [brel] is [≡]-Proper. *)
  Global Instance sem_typed_type_proper Γ1 e1 e2 ρ Γ2 :
    Proper ((≡) ==> (≡)) (λ τ, sem_typed Γ1 e1 e2 ρ τ Γ2).
  Proof.
    intros τ τ' Hτ. rewrite /sem_typed /tc_opaque.
    f_equiv. f_equiv. intros vs. f_equiv. apply brel_proper; first done.
    intros v1 v2. f_equiv. exact (Hτ v1 v2).
  Qed.

  (* Entailment form of [sem_typed_type_proper], convenient for [iApply]:
     change the result type of a [sem_typed] goal along an OFE-equivalence
     without invoking [setoid_rewrite] under [envs_entails]. *)
  Lemma sem_typed_type_cong Γ1 e1 e2 ρ (τ τ' : sem_ty Σ) Γ2 :
    (τ ≡ τ')%stdpp →
    sem_typed Γ1 e1 e2 ρ τ' Γ2 ⊢ sem_typed Γ1 e1 e2 ρ τ Γ2.
  Proof. intros Hτ. by rewrite (sem_typed_type_proper _ _ _ _ _ _ _ Hτ). Qed.

  (* [sem_typed] respects OFE-equivalence of the effect ROW.  Mirror of
     [sem_typed_type_cong]: [sem_typed] unfolds to a [brel] over the
     row-erasure [iLblSig_to_iLblThy ρ], which is [≡]-Proper
     ([iLblSig_to_iLblThy_proper], sem_def.v), and [brel] is [≡]-Proper
     ([brel_proper], logic.v).  Used by the [Effect] fundamental case to
     reconcile the IH's row (taken at the extended [δ']) with the goal's row
     (at the outer [δ]). *)
  Lemma sem_typed_row_cong Γ1 e1 e2 (ρ ρ' : sem_row Σ) τ Γ2 :
    (ρ ≡ ρ')%stdpp →
    sem_typed Γ1 e1 e2 ρ' τ Γ2 ⊢ sem_typed Γ1 e1 e2 ρ τ Γ2.
  Proof.
    intros Hρ. rewrite /sem_typed /tc_opaque.
    do 2 f_equiv. intros vs. f_equiv.
    assert (Heq : (iLblSig_to_iLblThy (sem_row_car ρ') ≡ iLblSig_to_iLblThy (sem_row_car ρ))%stdpp) by (symmetry; exact Hρ).
    by rewrite Heq.
  Qed.

  (* Pointwise environment equivalence: two environments have the same binders
     in the same order, and pairwise [≡]-equivalent semantic types.  This is
     the equivalence that [env_sem_typed] (a structural list fold) actually
     respects -- unlike the set-based [≡] on [env]. *)
  Definition env_equiv_pw (Γ Γ' : env Σ) : Prop :=
    Forall2 (λ p q : string * sem_ty Σ, (p.1 = q.1 ∧ equiv p.2 q.2)%type) Γ Γ'.

  (* [env_sem_typed] respects pointwise environment equivalence. *)
  Lemma env_sem_typed_pw_equiv (Γ Γ' : env Σ) γ :
    env_equiv_pw Γ Γ' → (env_sem_typed Γ γ ≡ env_sem_typed Γ' γ)%stdpp.
  Proof.
    rewrite /env_equiv_pw. intros HF.
    induction HF as [| [x τ] [y τ'] Γ0 Γ0' [Hxy Hττ'] HF IH]; simpl.
    - done.
    - simpl in Hxy, Hττ'. subst y.
      rewrite !env_sem_typed_cons IH.
      f_equiv. f_equiv. intros v1. f_equiv. intros v2. f_equiv.
      exact (Hττ' v1 v2).
  Qed.

  (* [sem_typed] respects pointwise environment equivalence in BOTH the input
     ctx [Γ1] and the output ctx [Γ2].  Used by the [Effect] fundamental case
     to reconcile the IH's contexts (taken at the extended [δ']) with the
     goal's contexts (at the outer [δ]), which differ only in the [δ]-resolved
     types of pointwise [≡]-equivalent entries. *)
  Lemma sem_typed_env_cong Γ1 Γ1' e1 e2 ρ τ Γ2 Γ2' :
    env_equiv_pw Γ1 Γ1' → env_equiv_pw Γ2 Γ2' →
    sem_typed Γ1' e1 e2 ρ τ Γ2' ⊢ sem_typed Γ1 e1 e2 ρ τ Γ2.
  Proof.
    intros H1 H2. rewrite /sem_typed /tc_opaque.
    do 2 f_equiv. intros vs.
    setoid_rewrite (env_sem_typed_pw_equiv _ _ vs H1).
    iIntros "H HΓ". iApply (brel_wand with "[H HΓ]"); [by iApply "H"|].
    iIntros "!> %v1 %v2 [$ HΓ2]".
    by rewrite -(env_sem_typed_pw_equiv _ _ vs H2).
  Qed.

End compatibility.

    

(* ------------------------------------------------------------------ *)
(* Tactics for deriving [sem_typed] judgements from the lemmas above.  *)
(*                                                                      *)
(* They are meant to be used with the hint modes of [typed_hint_modes]  *)
(* active ([Import typed_hint_modes.] inside a section scopes them to   *)
(* that section), so that instance search never instantiates an open    *)
(* type, row or context: without them, [ρ ᵣ⪯ₜ ?τ] can be solved by       *)
(* picking any [MultiT] type, [ρ ᵣ⪯ₑ ?Γ] by [?Γ := []], and [OnceR ?ρ]    *)
(* search diverges.  The modes are not global because other             *)
(* developments rely on the eager behaviour.                            *)
(* ------------------------------------------------------------------ *)

Module typed_hint_modes.
  #[export] Hint Mode MultiT - ! : typeclass_instances.
  #[export] Hint Mode RowTypeSub - ! ! : typeclass_instances.
  #[export] Hint Mode RowEnvSub - ! ! : typeclass_instances.
  #[export] Hint Mode OnceR - - ! : typeclass_instances.
  #[export] Hint Mode OnceS - ! : typeclass_instances.
End typed_hint_modes.

(* Binder side conditions [x ∉ env_dom Γ], also for [x : binder].  Once
   [env_dom] is computed the goal only mentions strings; the context is
   cleared first because [set_solver] generalizes over all hypotheses, which
   would make the proof depend on unrelated section variables. *)
Ltac solve_env_dom :=
  rewrite ?env_dom_cons ?env_dom_app ?env_dom_nil;
  try lazymatch goal with |- ¬ @elem_of binder _ _ _ _ => unfold elem_of at 1, elem_binder_string end;
  repeat match goal with H : _ |- _ => clear H end;
  set_solver.

(* [iApplyT lem] applies [lem] and shelves its non-proofmode premises
   (binder side conditions, instances); after the derivation has fixed
   all contexts and types, [Unshelve. all: solve_typed_side.] closes them. *)
Ltac shelve_typed_side :=
  lazymatch goal with
  | |- environments.envs_entails _ _ => fail
  | |- _ => shelve
  end.
Tactic Notation "iApplyT" open_constr(lem) := iApply lem; try shelve_typed_side.
Ltac solve_typed_side := first [ apply _ | solve_env_dom | done ].

(* Premises of the position-indexed lemmas: shelve the instance, compute
   the lookup. *)
Ltac typed_pick_side :=
  lazymatch goal with
  | |- MultiT _ => shelve | |- nth_error _ _ = _ => done | |- _ => idtac
  end.
Ltac typed_try_positions lem :=
  first [ iApply (lem 0%nat); typed_pick_side | iApply (lem 1%nat); typed_pick_side
        | iApply (lem 2%nat); typed_pick_side | iApply (lem 3%nat); typed_pick_side
        | iApply (lem 4%nat); typed_pick_side | iApply (lem 5%nat); typed_pick_side
        | iApply (lem 6%nat); typed_pick_side | iApply (lem 7%nat); typed_pick_side ];
  simpl.

(* Variable rules, finding the variable in the context: [typed_var]
   consumes the entry, [typed_var_copy] keeps it ([MultiT]). *)
Ltac typed_var := typed_try_positions uconstr:(sem_typed_var_at _).
Ltac typed_var_copy := typed_try_positions uconstr:(sem_typed_var_copy_at _).

(* A row inclusion that is a sub-multiset of row components. *)
Ltac row_le_submseteq :=
  iApply to_iThy_le_intro'; simpl; rewrite ?iLblSig_to_iLblThy_app; solve_submseteq.

(* Function position: a multi-shot function copied from the context and used
   once at the flipped row ([typed_leak_fun]), or a one-shot continuation
   consumed from the context ([typed_cont]). *)
Ltac typed_leak_fun :=
  iApplyT sem_typed_sub_ty; [iApply ty_le_uarr_mfbang|typed_var_copy].
Ltac typed_cont := iApplyT sem_typed_sub_ty; [iApply ty_le_mbang_elim|typed_var].

(* [Γ ≤ₑ Γ'] for a concrete [Γ']: build [Γ'] entry by entry from [Γ],
   consuming entries, or copying [MultiT] ones when they are needed again. *)
Ltac env_pick := typed_try_positions uconstr:(env_le_pick _ _).
Ltac env_pick_copy := typed_try_positions uconstr:(env_le_pick_copy _ _).
Ltac env_solve :=
  simpl;
  lazymatch goal with
  | |- environments.envs_entails _ (_ ≤ₑ []) => iApply env_le_nil
  | |- environments.envs_entails _ (_ ≤ₑ _ :: _) =>
      first [ env_pick; env_solve | env_pick_copy; env_solve ]
  end.
