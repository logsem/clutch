(* Oblivious transfer with a corrupted receiver, as modules.

   The protocol is in [ot.v].  The receiver is corrupted, so its code is
   absent and the adversary plays it.  In the real world the sender talks
   to the adversary directly: a channel with a corrupted end adds nothing
   to what the adversary can do.  In the ideal world the functionality
   asks the adversary for the receiver's choice ([choose]) when the sender
   acts, and hands it the chosen message ([output]): the corrupted
   receiver's input comes in as the result of a call, its output goes out
   as the argument of another.  The simulator extracts the choice from the
   receiver's message when asked for it, keeps the message, and on
   [output] runs the real sender on it, with the chosen message in the
   chosen slot and a dummy in the other.

   The functionality pulls the choice instead of the simulator pushing it
   (as in the pen-and-paper proof): the real sender pulls the receiver's
   message too ([recv] returns when the adversary decides), so the
   simulator is asked at the moment the adversary produces that message.

   The components, their interfaces, the real and ideal modules, and the
   security statement [ot_r_secure], which is proved in
   [ot_corrupted_receiver_proof.v]. *)

From clutch.prob_eff_lang.probblaze Require Export notation valgroup.
From clutch.prob_eff_lang.probblaze Require Import class_instances.
From clutch.prob_eff_lang.probblaze Require Import logic adequacy sem_def sem_types sem_row sem_judgement.
From clutch.prob_eff_lang.probblaze.uc Require Import advantage.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules ot.
From Stdlib Require Import Reals.

Import fingroup.
Import valgroup_notation.

Section ot_corrupted_receiver.
  Context {vg : val_group}.
  Context {cg : clutch_group_struct}.
  Context {vgg : @val_group_generator vg}.

  (* ---------------------------------------------------------------- *)
  (* The ideal oblivious transfer, receiver corrupted.                  *)
  (* ---------------------------------------------------------------- *)

  (* It takes the adversary's operations [choose], which returns the
     receiver's choice, and [output], which hands the receiver its message,
     and returns the sender's port, which takes the messages, asks for
     the choice and hands the chosen message to the receiver. *)
  Definition F_OT_R : val :=
    λ: "adv",
      let, ("choose", "output") := "adv" in
      λ: "mm",
        let, ("m0", "m1") := "mm" in
        let: "b" := "choose" #()%V in
        "output" (if: "b" then "m1" else "m0").

  (* ---------------------------------------------------------------- *)
  (* The simulator.                                                     *)
  (* ---------------------------------------------------------------- *)

  (* It publishes a reference string with a trapdoor [(t1, t0)].  Asked
     for the choice, it reads the receiver's message [(u, v)], keeps it,
     and extracts the choice with [t0]; given the chosen message, it runs
     the real sender on the kept message, with the chosen message in the
     chosen slot and a dummy in the other. *)
  Definition S_OT_R : val :=
    λ: "adv",
      let, ("publish", "net") := "adv" in
      let, ("recv", "send") := "net" in

      (* a reference string with a trapdoor *)
      let: "g1" := g^(sample #()%V) in
      let: "t0" := sample #()%V in
      let: "t1" := sample #()%V in
      let, ("h0", "h1") := (g^"t0", "g1"^"t1") in
      let: "crs" := ("h1", "h0", "g1", g) in
      "publish" "crs";;

      (* state: the receiver's message *)
      let: "uv" := ref NONE in

      (* choose *)
      (λ: <>,
         let, ("u", "v") := "recv" #()%V in
         "uv" <- SOME ("u", "v");;
         ~ (veq "v" ("u"^"t0")),

      (* output *)
       λ: "m",
         match: !"uv" with
           NONE => loop #()%V
         | SOME "p" =>
             let, ("u", "v") := "p" in
             let: "b" := ~ (veq "v" ("u"^"t0")) in
             OT_S ((λ: <>, "crs"), ((λ: <>, ("u", "v")), "send"))
               (if: "b" then (g ^ #(Z.of_nat 1), "m") else ("m", g ^ #(Z.of_nat 1)))
         end).

  (* The real and the ideal module. *)
  Definition REAL_OT_R : val := (OT_S ⊳ (F_CRS ⊗ id_mod))%md.
  Definition IDEAL_OT_R : val := (F_OT_R ⊳ S_OT_R)%md.

End ot_corrupted_receiver.

Section ot_corrupted_receiver_types.
  Context `{!probblazeRGS Σ}.
  Context {vg : val_group}.
  Context {cg : clutch_group_struct}.
  Context {vgg : @val_group_generator vg}.

  (* The network of the corrupted receiver: its message to the sender, and
     the sender's reply. *)
  Definition RNet (θ : sem_row Σ) : sem_ty Σ :=
    ((𝟙 -{ θ }-> 𝔾 × 𝔾) × (((𝔾 × 𝔾) × (𝔾 × 𝔾)) -{ θ }-> 𝟙))%T.
  (* The adversarial interface of the ideal oblivious transfer: the
     receiver's choice, and the delivery of the chosen message.  One-shot:
     only the functionality calls them, once each. *)
  Definition OTAdv (θ : sem_row Σ) : sem_ty Σ :=
    ((𝟙 -{ ¡ θ }-∘ 𝔹) × (𝔾 -{ ¡ θ }-∘ 𝟙))%T.

  (* The typings of the components:
       F_CRS  : Mod Pub CrsPort           OT_S   : Mod (IProd CrsPort RNet) SPort
       F_OT_R : Mod OTAdv SPort           S_OT_R : Mod (IProd Pub RNet) OTAdv
     so that  REAL_OT_R, IDEAL_OT_R : Mod (IProd Pub RNet) SPort. *)

End ot_corrupted_receiver_types.

(* The security statement, for a group of order [n]: an environment that
   instantiates the module once tells the real from the ideal module with
   advantage at most [2/n]. *)
Definition ot_r_secure `{!probblazeRGpreS Σ}
    {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg} : Prop :=
  ∀ A : val,
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (ModA (IProd Pub RNet) SPort → 𝔹)%T) →
    (advantage A REAL_OT_R IDEAL_OT_R #true <= 2 / S (S n''))%R.
