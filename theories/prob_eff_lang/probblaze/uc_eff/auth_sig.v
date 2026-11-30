(* The one-way authenticated channel [F_OAUTH] (auth.v) from a signature
   and a registration service for keys: Alice registers her verification
   key when the world is instantiated, signs her message, and sends it with
   the signature over the network, which is the adversary; Bob retrieves
   Alice's key and accepts the first message that verifies under it.

     module AUTH_SIG (Reg : REG) (Sig : SIG) (Net : sig val send : msg * sig -> unit
                                                    val recv : unit -> msg * sig end) = struct
       let () = Reg.register Sig.vk                  (* at instantiation *)
       let send m = Net.send (m, Sig.sign m)          (* Alice *)
       let recv () =                                 (* Bob *)
         match Reg.retrieve () with
         | None -> loop ()
         | Some vk ->
             let rec rcv () = let (m, s) = Net.recv () in
                              if Sig.verify vk m s then m else rcv () in
             rcv ()
     end

   The hybrid world is [AUTH_SIG] on the registration service, the real
   signature module, and the network.  The simulator does what the hybrid
   world does, with its own key, which it registers itself: [F_OAUTH] leaks
   the message, and [leak m] signs [m] and sends it as Alice would;
   [deliver] announces Bob's retrieval and receives until a message
   verifies, as Bob would.

     module S_AUTH (Sig : SIG) (Adv : AUTHNET) = struct
       let () = Adv.registered Sig.vk
       let sent = ref false
       let leak m = if not !sent then (sent := true; Adv.send (m, Sig.sign m))
       let deliver () =
         Adv.retrieving ();
         let rec rcv () = let (m, s) = Adv.recv () in
                          if Sig.verify Sig.vk m s then () else rcv () in
         rcv ()
     end

   It does not call the parties' ports: [leak] and [deliver] are
   operations of row [θ] that may be resumed more than once, the ports are
   one-shot, of row [¡ θ], and [¡ θ ≤ θ] does not hold for a general row.
   The one signature is guarded by a flag.

   The bound: the forging advantages of two environments, [RED_AUTH A]
   with the rest of the hybrid world around the signature module, and
   [DENV_AUTH A] with [F_OAUTH] and the simulator around it
   (auth_sig_proof.v). *)

From clutch.prob_eff_lang.probblaze Require Export notation valgroup.
From clutch.prob_eff_lang.probblaze Require Import class_instances.
From clutch.prob_eff_lang.probblaze Require Import logic adequacy sem_def sem_types sem_row sem_judgement.
From clutch.prob_eff_lang.probblaze.uc Require Import advantage.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules auth sig reg.
From Stdlib Require Import Reals.

Import valgroup_notation.

Section auth_sig.
  Context `{SIG_scheme} {vg : val_group}.

  (* The protocol: it takes the registration service, the signature
     module, and the network, and returns Alice's and Bob's endpoints. *)
  Definition AUTH_SIG : val :=
    λ: "res",
      let, ("rs", "net") := "res" in
      let, ("reg", "sig") := "rs" in
      let, ("register", "retrieve") := "reg" in
      let, ("signer", "verify") := "sig" in
      let, ("vk", "sign") := "signer" in
      let, ("send", "recv") := "net" in

      "register" "vk";;

      (* Alice *)
      (λ: "m", "send" ("m", "sign" "m"),

      (* Bob *)
       λ: <>,
         match: "retrieve" #()%V with
           NONE => loop #()%V
         | SOME "vk'" =>
             (rec: "rcv" <> :=
                let, ("m", "s") := "recv" #()%V in
                if: "verify" "vk'" "m" "s" then "m" else "rcv" #()%V) #()%V
         end).

  (* The hybrid world, for a signature module [sig]. *)
  Definition HYB_AUTH (sig : val) : val := (AUTH_SIG ⊳ ((F_REG ⊗ sig) ⊗ id_mod))%md.

  (* The simulator, for a signature module [sig]: it takes the hybrid
     world's adversarial interface and returns [F_OAUTH]'s. *)
  Definition S_AUTH_body (sig : expr) : expr :=
    let, ("ru", "net") := "adv" in
    let, ("regadv", "u") := "ru" in
    let, ("registered", "retrieving") := "regadv" in
    let, ("send", "recv") := "net" in
    let, ("signer", "verify") := sig "u" in
    let, ("vk", "sign") := "signer" in

    "registered" "vk";;
    let: "sent" := ref #false in

    (* leak: Alice's signature and message *)
    (λ: "m", if: !"sent" then #()%V else ("sent" <- #true;; "send" ("m", "sign" "m")),

    (* deliver: Bob's retrieval, and his receiving until a message verifies *)
     λ: <>,
       "retrieving" #()%V;;
       (rec: "rcv" <> :=
          let, ("m", "s") := "recv" #()%V in
          if: "verify" "vk" "m" "s" then #()%V else "rcv" #()%V) #()%V).

  Definition S_AUTH (sig : val) : val := (λ: "adv", S_AUTH_body sig)%V.
  Definition S_AUTH_app : val := (λ: "sig" "adv", S_AUTH_body "sig")%V.

  Definition REAL_AUTH : val := HYB_AUTH SIG_real.
  Definition IDEAL_AUTH : val := (F_OAUTH ⊳ S_AUTH SIG_real)%md.

  (* The environment with the rest of the hybrid world around the
     signature module: a forger. *)
  Definition RED_AUTH (A : val) : val :=
    λ: "v", A (comp_app AUTH_SIG (tens_app (tens_app F_REG "v") id_mod)).

  (* The environment with [F_OAUTH] and the simulator around the signature
     module: a forger too. *)
  Definition DENV_AUTH (A : val) : val :=
    λ: "v", A (comp_app F_OAUTH (S_AUTH_app "v")).

End auth_sig.

Section auth_sig_types.
  Context `{!probblazeRGS Σ} `{SIG_scheme} {vg : val_group}.

  (* The network: Alice's send, Bob's receive. *)
  Definition SNet (θ : sem_row Σ) : sem_ty Σ :=
    (((𝔾 × SG) -{ θ }-> 𝟙) × (𝟙 -{ θ }-> (𝔾 × SG)))%T.

  (* The hybrid world's adversarial interface: the registration service's,
     nothing for the signature module, and the network.  The endpoints are
     [F_OAUTH]'s, [OEp]. *)
  Definition AuthNet : sem_row Σ → sem_ty Σ := IProd (IProd (RegAdv VK) NoAdv) SNet.

End auth_sig_types.

(* The signed channel realises the authenticated channel, up to two
   forging advantages. *)
Definition auth_sig_secure `{!probblazeRGpreS Σ} `{SIG_scheme} {vg : val_group} {cg : clutch_group_struct} : Prop :=
  ∀ A : val,
    (∀ `{probblazeRGS Σ}, ⊢ sem_val_typed A A (Mod AuthNet OEp → 𝔹)%T) →
    (advantage A REAL_AUTH IDEAL_AUTH #true
       <= ε_sig (RED_AUTH A) + ε_sig (DENV_AUTH A))%R.
