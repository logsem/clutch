(* A registration service for public keys, local to a world (Canetti and
   Herzog, "Universally composable symbolic security analysis", Fig. 15;
   Canetti, "Universally composable signature, certification, and
   authentication", 2004).

     module F_REG (Adv : sig val registered : key -> unit
                             val retrieving : unit -> unit end) = struct
       let key = ref None
       let register k = key := Some k; Adv.registered k     (* the owner *)
       let retrieve () = Adv.retrieving (); !key           (* anyone *)
     end

   It has one owner, who registers once, when the world is instantiated;
   the adversary learns the key then.  A retrieval is announced to the
   adversary, who may delay it, and returns the key the owner registered:
   no one else can register under the owner's name.  Being local, it is
   simulated by the simulator in the ideal world, which therefore chooses
   the owner's key.  Under a global registration service, shared with the
   environment, the simulator could not (DESIGN.md, section 12). *)

From clutch.prob_eff_lang.probblaze Require Export notation.
From clutch.prob_eff_lang.probblaze Require Import class_instances.
From clutch.prob_eff_lang.probblaze Require Import logic adequacy sem_def sem_types sem_row sem_judgement.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules.

Definition F_REG : val :=
  λ: "adv",
    let, ("registered", "retrieving") := "adv" in

    (* state: the owner's key *)
    let: "key" := ref NONE in

    (* register, for the owner; retrieve, for anyone *)
    (λ: "k", "key" <- SOME "k";; "registered" "k",
     λ: <>, "retrieving" #()%V;; !"key").

Section reg_types.
  Context `{!probblazeRGS Σ}.

  (* For keys of type [K]: the adversary learns the key at registration,
     which happens when the world is instantiated (row [⟨⟩]), and is told of
     each retrieval. *)
  Definition RegAdv (K : sem_ty Σ) (θ : sem_row Σ) : sem_ty Σ :=
    ((K → 𝟙) × (𝟙 -{ θ }-> 𝟙))%T.
  (* The owner registers once, while the world is instantiated; the
     retriever retrieves once, from a port. *)
  Definition RegPorts (K : sem_ty Σ) (θ : sem_row Σ) : sem_ty Σ :=
    ((K -{ ⟨⟩ }-∘ 𝟙) × (𝟙 -{ ¡ θ }-∘ Option K))%T.

End reg_types.

(* A registration service shared by two owners, A ([#true]) and B
   ([#false]): each registers once, when the world is instantiated, and
   the adversary learns each key with its owner; anyone retrieves an
   owner's key, announced to the adversary.

     module F_REG2 (Adv : sig val registered : bool * key -> unit
                              val retrieving : bool -> unit end) = struct
       let keyA = ref None and keyB = ref None
       let registerA k = keyA := Some k; Adv.registered (true, k)
       let registerB k = keyB := Some k; Adv.registered (false, k)
       let retrieve p = Adv.retrieving p; if p then !keyA else !keyB
     end *)
Definition F_REG2 : val :=
  λ: "adv",
    let, ("registered", "retrieving") := "adv" in
    let: "keyA" := ref NONE in
    let: "keyB" := ref NONE in
    ((λ: "k", "keyA" <- SOME "k";; "registered" (#true, "k"),
      λ: "k", "keyB" <- SOME "k";; "registered" (#false, "k")),
     λ: "p", "retrieving" "p";; if: "p" then !"keyA" else !"keyB").

Section reg2_types.
  Context `{!probblazeRGS Σ}.

  (* The adversary learns each key with its owner at instantiation, and
     is told of each retrieval. *)
  Definition RegAdv2 (K : sem_ty Σ) (θ : sem_row Σ) : sem_ty Σ :=
    (((𝔹 × K) → 𝟙) × (𝔹 -{ θ }-> 𝟙))%T.
  (* Each owner registers once; retrieval, by any party, any number of
     times. *)
  Definition RegPorts2 (K : sem_ty Σ) (θ : sem_row Σ) : sem_ty Σ :=
    (((K -{ ⟨⟩ }-∘ 𝟙) × (K -{ ⟨⟩ }-∘ 𝟙)) × (𝔹 -{ θ }-> Option K))%T.

End reg2_types.
