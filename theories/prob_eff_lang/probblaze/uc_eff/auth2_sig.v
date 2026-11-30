(* DHKE's two-way authenticated channel [F_AUTH = F_OAUTH ⊗ F_OAUTH] from
   signatures and one registration service shared by both parties: each
   party has one key, registered when the world is instantiated; Alice
   signs her messages to Bob, Bob his to Alice; each receiver verifies under
   the sender's key, retrieved from the registry.

     module AUTH2_SIG (Reg : REG2) (SigA : SIG) (SigB : SIG) (NetAB) (NetBA) = struct
       let () = Reg.registerA SigA.vk; Reg.registerB SigB.vk
       (* A to B *)
       let sendAB m = NetAB.send (m, SigA.sign m)
       let recvAB () = match Reg.retrieve A with
         | None -> loop ()
         | Some vk -> let rec rcv () = let (m, s) = NetAB.recv () in
                                       if SigA.verify vk m s then m else rcv () in rcv ()
       (* B to A: the same, with B's key *)
     end

   A receiver verifies with the sender's signature module: in the real
   world every module's verification is the public algorithm; in the
   hybrid world where the sender's module is ideal, it accepts under the
   sender's key only what the sender signed.

   The simulator does both parties' steps with its own keys, which it
   registers in the same order, as the one-channel simulator [S_AUTH] does
   (it cannot call the parties' one-shot ports from [F_OAUTH]'s multi-use
   operations).

   The bound: four forging advantages, one per key on each side
   (auth2_sig_proof.v). *)

From clutch.prob_eff_lang.probblaze Require Export notation valgroup.
From clutch.prob_eff_lang.probblaze Require Import class_instances.
From clutch.prob_eff_lang.probblaze Require Import logic adequacy sem_def sem_types sem_row sem_judgement.
From clutch.prob_eff_lang.probblaze.uc Require Import advantage.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules auth sig reg auth_sig.
From Stdlib Require Import Reals.

Import valgroup_notation.

Section auth2_sig.
  Context `{SIG_scheme} {vg : val_group} {cg : clutch_group_struct}.

  (* The protocol: it takes the registry, the two parties' signature
     modules, and the two networks, and returns [F_AUTH]'s endpoints. *)
  Definition AUTH2_SIG : val :=
    λ: "res",
      let, ("rs", "nets") := "res" in
      let, ("reg", "sigs") := "rs" in
      let, ("regs", "retrieve") := "reg" in
      let, ("registerA", "registerB") := "regs" in
      let, ("sigA", "sigB") := "sigs" in
      let, ("signerA", "verifyA") := "sigA" in
      let, ("vkA", "signA") := "signerA" in
      let, ("signerB", "verifyB") := "sigB" in
      let, ("vkB", "signB") := "signerB" in
      let, ("netAB", "netBA") := "nets" in
      let, ("sendAB", "recvAB") := "netAB" in
      let, ("sendBA", "recvBA") := "netBA" in

      "registerA" "vkA";;
      "registerB" "vkB";;

      (* A to B: Alice signs; Bob verifies under A's registered key *)
      ((λ: "m", "sendAB" ("m", "signA" "m"),
        λ: <>,
          match: "retrieve" #true with
            NONE => loop #()%V
          | SOME "vk" =>
              (rec: "rcv" <> :=
                 let, ("m", "s") := "recvAB" #()%V in
                 if: "verifyA" "vk" "m" "s" then "m" else "rcv" #()%V) #()%V
          end),

      (* B to A: Bob signs; Alice verifies under B's registered key *)
       (λ: "m", "sendBA" ("m", "signB" "m"),
        λ: <>,
          match: "retrieve" #false with
            NONE => loop #()%V
          | SOME "vk" =>
              (rec: "rcv" <> :=
                 let, ("m", "s") := "recvBA" #()%V in
                 if: "verifyB" "vk" "m" "s" then "m" else "rcv" #()%V) #()%V
          end)).

  (* The hybrid world, for the two parties' signature modules. *)
  Definition HYB2 (sA sB : val) : val :=
    (AUTH2_SIG ⊳ ((F_REG2 ⊗ (sA ⊗ sB)) ⊗ id_mod))%md.
  Definition HYB2_app : val :=
    λ: "a" "b", comp_app AUTH2_SIG (tens_app (tens_app F_REG2 (tens_app "a" "b")) id_mod).

  (* The simulator, for its two signature modules: it takes the hybrid
     world's adversarial interface and returns [F_AUTH]'s. *)
  Definition S2_body (sA sB : expr) : expr :=
    let, ("rs", "nets") := "adv" in
    let, ("regadv", "us") := "rs" in
    let, ("registered", "retrieving") := "regadv" in
    let, ("uA", "uB") := "us" in
    let, ("netAB", "netBA") := "nets" in
    let, ("sendAB", "recvAB") := "netAB" in
    let, ("sendBA", "recvBA") := "netBA" in
    let, ("signerA", "verifyA") := sA "uA" in
    let, ("vkA", "signA") := "signerA" in
    let, ("signerB", "verifyB") := sB "uB" in
    let, ("vkB", "signB") := "signerB" in

    "registered" (#true, "vkA");;
    "registered" (#false, "vkB");;
    let: "sentAB" := ref #false in
    let: "sentBA" := ref #false in

    (* A to B: Alice's message signed, once; Bob's retrieval and receiving *)
    ((λ: "m", if: !"sentAB" then #()%V else ("sentAB" <- #true;; "sendAB" ("m", "signA" "m")),
      λ: <>,
        "retrieving" #true;;
        (rec: "rcv" <> :=
           let, ("m", "s") := "recvAB" #()%V in
           if: "verifyA" "vkA" "m" "s" then #()%V else "rcv" #()%V) #()%V),

    (* B to A *)
     (λ: "m", if: !"sentBA" then #()%V else ("sentBA" <- #true;; "sendBA" ("m", "signB" "m")),
      λ: <>,
        "retrieving" #false;;
        (rec: "rcv" <> :=
           let, ("m", "s") := "recvBA" #()%V in
           if: "verifyB" "vkB" "m" "s" then #()%V else "rcv" #()%V) #()%V)).

  Definition S2 (sA sB : val) : val := (λ: "adv", S2_body sA sB)%V.
  Definition S2_app : val := (λ: "sA" "sB" "adv", S2_body "sA" "sB")%V.

  Definition REAL_AUTH2 : val := HYB2 SIG_real SIG_real.
  Definition IDEAL_AUTH2 : val := (F_AUTH ⊳ S2 SIG_real SIG_real)%md.

  (* The forgers: the rest of the hybrid world around Alice's, then Bob's
     signature module; then [F_AUTH] and the simulator around Alice's, then
     Bob's. *)
  Definition RED2_A (A : val) : val := λ: "v", A (HYB2_app "v" SIG_real).
  Definition RED2_B (A : val) : val := λ: "v", A (HYB2_app SIG_ideal "v").
  Definition DENV2_A (A : val) : val := λ: "v", A (comp_app F_AUTH (S2_app "v" SIG_ideal)).
  Definition DENV2_B (A : val) : val := λ: "v", A (comp_app F_AUTH (S2_app SIG_real "v")).

End auth2_sig.

Section auth2_sig_types.
  Context `{!probblazeRGS Σ} `{SIG_scheme} {vg : val_group}.

  (* The hybrid world's adversarial interface: the registry's, nothing for
     the signature modules, and the two networks.  The endpoints are
     [F_AUTH]'s, [Eps]; the simulator's output is [F_AUTH]'s adversarial
     interface, [Net]. *)
  Definition AuthNet2 : sem_row Σ → sem_ty Σ :=
    IProd (IProd (RegAdv2 VK) (IProd NoAdv NoAdv)) (IProd SNet SNet).

End auth2_sig_types.

(* The two signed channels over one registry realise [F_AUTH], up to four
   forging advantages. *)
Definition auth2_sig_secure `{!probblazeRGpreS Σ} `{SIG_scheme}
    {vg : val_group} {cg : clutch_group_struct} : Prop :=
  ∀ A : val,
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (Mod AuthNet2 Eps → 𝔹)%T) →
    (advantage A REAL_AUTH2 IDEAL_AUTH2 #true
       <= ε_sig (RED2_A A) + ε_sig (RED2_B A) + ε_sig (DENV2_A A) + ε_sig (DENV2_B A))%R.
