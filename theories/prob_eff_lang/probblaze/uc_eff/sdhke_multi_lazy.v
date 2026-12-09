(* The hybrids of the last step of [sdh_multi_secure] (sdhke_multi.v):

     W (DH_LIB_rr DH_rand) (Sig SIGM_ideal SIGM_ideal)      [H0]
     ≈ H1_Q q                                               exact
     ≤ IL_Q q                                               (2q² + q + 1) / N
     ≈ IDEAL_SDH_Q q                                        exact

   A shared secret of [DH_LIB_rr DH_rand] is g^(x y + d r t), for the
   initiator's half key g^x and exponent r, the responder's half key g^y
   and exponent t, and d = c - ab.  The ideal world gives the initiator's
   key, sampled when its session starts.  The two cannot be coupled where
   they are sampled: which responder becomes the initiator's partner is
   decided later, by the adversary.  So both sides sample late, when the
   key is first output:

   * [H1_Q]: the DH library [DH_LIB_lz] samples d, each initiator's r and
     x, and each responder's y directly; a responder's t is on a tape and
     read when a key is first output.  A shared secret is a thunk, and the
     bound [QBF] forces the key that a port outputs.
   * [IL_Q]: the functionality [F_KE_LZ] keeps each initiator's key on a
     tape, read when the key is first output.

   Then the last step but one couples, when a key is first output, the
   responder's t with the initiator's key: t ↦ x y + d r t is a bijection
   when d r ≠ 0, in a group of prime order. *)

From clutch.prob_eff_lang.probblaze Require Export notation valgroup.
From clutch.prob_eff_lang.probblaze Require Import class_instances.
From clutch.prob_eff_lang.probblaze Require Import logic adequacy sem_def sem_types sem_row sem_judgement.
From iris.bi Require Import monpred.
From clutch.prob_eff_lang.probblaze.examples.dhke Require Import dhke_def.
From clutch.prob_eff_lang.probblaze.uc_eff Require Import modules sig sigm sdhke sdhke_multi.

Import valgroup_notation.

Section lazy.
  Context `{WIRE} `{SIGM_scheme}.
  Context {vg : val_group} {cg : clutch_group_struct} {vgg : @val_group_generator vg}.
  #[local] Notation n := (S n'').

  (* ================================================================ *)
  (* The DH library with late responder exponents                      *)
  (* ================================================================ *)

  (* The value of a tape, read once and kept in [tc]. *)
  Definition lz_force : val :=
    λ: "α" "tc",
      match: !"tc" with
        NONE => let: "t" := rand("α") #n in "tc" <- SOME "t";; "t"
      | SOME "t" => "t"
      end.

  (* The shared secret of an initiator's entry [(r, x)] and a responder's
     entry [((α, tc), y)], as a thunk: g^(x y) (g^d)^(r t), with t read
     late. *)
  Definition lz_key : val :=
    λ: "gd" "rx" "ey",
      let, ("r", "x") := "rx" in
      let, ("e", "y") := "ey" in
      let, ("α", "tc") := "e" in
      λ: <>, (g ^ ("x" * "y")) · (("gd" ^ "r") ^ (lz_force "α" "tc")).

  (* A new initiator session: its index, and its entry [(r, x)]. *)
  Definition lz_freshA : val :=
    λ: "c" "n",
      let: "i" := !"c" in
      "c" <- "i" + #1;;
      let: "r" := rand #n in
      let: "x" := rand #n in
      let: "ns" := !"n" in
      "n" <- (λ: "i'", if: "i'" = "i" then SOME ("r", "x") else "ns" "i'");;
      "i".

  (* A new responder session: its index, and its entry [((α, tc), y)] with
     an empty tape [α] for its t. *)
  Definition lz_freshB : val :=
    λ: "c" "n",
      let: "j" := !"c" in
      "c" <- "j" + #1;;
      let: "α" := alloc #n in
      let: "tc" := ref NONE in
      let: "y" := rand #n in
      let: "ns" := !"n" in
      "n" <- (λ: "i'", if: "i'" = "j" then SOME (("α", "tc"), "y") else "ns" "i'");;
      "j".

  (* Session [i]'s half key g^(Snd entry), registered in [h]. *)
  Definition lz_half : val :=
    λ: "n" "h" "i",
      let: "ns" := !"n" in
      match: "ns" "i" with
        NONE => g
      | SOME "e" =>
          let: "x" := g ^ (Snd "e") in
          let: "hs" := !"h" in
          "h" <- (λ: "x'", if: veq "x'" "x" then SOME "e" else "hs" "x'");;
          "x"
      end.

  (* Session [i]'s secret with the half key [y], looked up in [h'], as a
     thunk; a half key that no session made gives itself. *)
  Definition lz_secret : val :=
    λ: "gd" "n" "h'" "mine_first" "i" "y",
      let: "ns" := !"n" in
      let: "hs" := !"h'" in
      match: "ns" "i" with
        NONE => λ: <>, "y"
      | SOME "mine" =>
          match: "hs" "y" with
            NONE => λ: <>, "y"
          | SOME "theirs" =>
              if: "mine_first" then lz_key "gd" "mine" "theirs"
              else lz_key "gd" "theirs" "mine"
          end
      end.

  Definition DH_LIB_lz : val :=
    λ: <>,
      let: "d" := rand #n in
      let: "gd" := g ^ "d" in
      let: "cA" := ref #0 in
      let: "cB" := ref #0 in
      let: "nA" := ref (λ: <>, NONE) in          (* i ↦ (r, x) *)
      let: "nB" := ref (λ: <>, NONE) in          (* j ↦ ((α, tc), y) *)
      let: "hA" := ref (λ: <>, NONE) in          (* X ↦ (r, x) *)
      let: "hB" := ref (λ: <>, NONE) in          (* Y ↦ ((α, tc), y) *)
      ((λ: <>, lz_freshA "cA" "nA",
        λ: "i", lz_half "nA" "hA" "i",
        λ: "i" "y", lz_secret "gd" "nA" "hB" #true "i" "y"),
       (λ: <>, lz_freshB "cB" "nB",
        λ: "i", lz_half "nB" "hB" "i",
        λ: "i" "y", lz_secret "gd" "nB" "hA" #false "i" "y")).

  (* The bound, forcing the key that a port outputs. *)
  Definition QBF (q : nat) : val :=
    λ: "ports",
      let, ("pA", "pB") := "ports" in
      let: "used" := ref #0 in
      let: "start" := λ: "p" "net",
        let: "u" := !"used" in
        if: "u" < #(Z.of_nat q) then
          "used" <- "u" + #1;;
          match: "p" "net" with
            NONE => NONE
          | SOME "k" => SOME ("k" #()%V)
          end
        else NONE in
      ("start" "pA", "start" "pB").

  Definition H1_Q (q : nat) : val :=
    (QBF q ⊳ WORLD_M DH_LIB_lz (SIG_LIB SIGM_ideal SIGM_ideal))%md.

  (* ================================================================ *)
  (* The functionality with late keys                                  *)
  (* ================================================================ *)

  (* The key of an entry [(β, kc)]: the value of the tape [β], read once
     and kept in [kc]. *)
  Definition getkey : val :=
    λ: "e",
      let, ("β", "kc") := "e" in
      match: !"kc" with
        NONE => let: "k" := g ^ (rand("β") #n) in "kc" <- SOME "k";; "k"
      | SOME "k" => "k"
      end.

  (* As [F_KE_MULTI], with an initiator's key on a tape. *)
  Definition F_KE_LZ : val :=
    λ: "adv",
      let, ("run_a", "run_b") := "adv" in
      let: "cA" := ref #0 in
      let: "cB" := ref #0 in
      let: "keys" := ref (λ: <>, NONE) in        (* session ↦ (β, kc) *)
      let: "used" := ref (λ: <>, #false) in      (* already a partner *)
      (λ: "net",
         let: "i" := !"cA" in
         "cA" <- "i" + #1;;
         let: "β" := alloc #n in
         let: "kc" := ref NONE in
         let: "ks" := !"keys" in
         "keys" <- (λ: "i'", if: "i'" = "i" then SOME ("β", "kc") else "ks" "i'");;
         if: "run_a" ("i", "net") then SOME (getkey ("β", "kc")) else NONE,
       λ: "net",
         let: "j" := !"cB" in
         "cB" <- "j" + #1;;
         match: "run_b" ("j", "net") with
           NONE => NONE
         | SOME "i" =>
             let: "us" := !"used" in
             if: "us" "i" then NONE
             else
               "used" <- (λ: "i'", ("i'" = "i") || ("us" "i'"));;
               let: "ks" := !"keys" in
               match: "ks" "i" with
                 NONE => NONE
               | SOME "e" => SOME (getkey "e")
               end
         end).

  Definition IL_Q (q : nat) : val := (QB q ⊳ (F_KE_LZ ⊳ S_SDH_M))%md.
End lazy.
