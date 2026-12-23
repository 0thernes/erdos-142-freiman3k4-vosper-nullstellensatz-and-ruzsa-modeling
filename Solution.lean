import Challenge
import InverseFrontier

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Palomar-grade Solutions, Non-Vacuity Witnesses, and Adversarial Boundary Controls
(`Solution.lean`) for `0thernes/erdos-142-freiman3k4-vosper-nullstellensatz-and-ruzsa-modeling`.
Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

namespace Solution

open InverseFrontier
open InverseFrontier.NullstellensatzCW
open InverseFrontier.FreimanVosperPollard
open InverseFrontier.RuzsaModelingAndEnergy

/-! ## Section 1: Complete Discharges of All Four Challenges (`C1`–`C4`) -/

theorem solve_C1 : Challenge.C1_NullstellensatzChevalleyWarningEGZ :=
  ⟨fun {_} hp {_} f t S => multivariate_combinatorial_nullstellensatz hp f t S,
   fun {_} hp A B C => cauchy_davenport_via_nullstellensatz hp A B C,
   fun {_} hp A C => erdos_heilbronn_restricted_sumset hp A C,
   fun {_} hp {_} fs ds hlen => chevalley_warning_count_dvd hp fs ds hlen,
   fun n hn L hlen => erdos_ginzburg_ziv_all_n n hn L hlen⟩

theorem solve_C2 : Challenge.C2_PollardVosperKneserFreiman3k4 :=
  ⟨fun {_} hp k A B t => pollard_t_fold_sumset hp k A B t,
   fun {_} hp k A B => vosper_inverse_cauchy_davenport hp k A B,
   fun N m hm A B => kneser_zmod N m hm A B,
   fun A S => freiman_3k_minus_4_integer A S⟩

theorem solve_C3 : Challenge.C3_RuzsaModelingKatzKoesterShkredov :=
  ⟨fun {_ _ _} hs hq hM A D => ruzsa_modeling_lemma_all_s hs hq hM A D,
   fun {_ _ _} hk hs hM {_ _} hiso hfree => ruzsa_model_preserves_kAP_free hk hs hM hiso hfree,
   fun {_} hm A =>
     let kk := katz_koester_inclusion_and_energy_boost hm A
     let sh := shkredov_higher_energy_hierarchy hm A
     ⟨kk.2.2.2.1, kk.2.2.2.2, sh.1, sh.2.1, sh.2.2.1, sh.2.2.2⟩,
   fun {_ _ _} hq hM A D => erdos142_ruzsa_km_bridge_reduction hq hM A D⟩

theorem solve_C4 : Challenge.C4_AffineOvalsQvistAndPositionalGames := by
  have h4 := mb_4ap_cyclic_nonmonotonic_inversion_z7_z8_z9
  have hf := mb_fano_skewed_vs_4ap_triple_phase_inversion
  have h3 := mb_3ap_f3sq_and_cyclic_exact
  exact ⟨fun {_} hp h3p => ag2p_exact_arc_number_all_odd_primes hp h3p,
         fun {_} hp h3p {_} hK hlen => qvist_tangent_parity_all_odd_primes hp h3p hK hlen,
         mb_3ap_breaker_first_exact_10,
         ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1⟩,
         ⟨hf.1.2.1, hf.2.1.2.1, hf.2.2.2.1⟩,
         ⟨h3.1, h3.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩⟩

theorem solve_all_inverse_frontier :
    Challenge.C1_NullstellensatzChevalleyWarningEGZ ∧
    Challenge.C2_PollardVosperKneserFreiman3k4 ∧
    Challenge.C3_RuzsaModelingKatzKoesterShkredov ∧
    Challenge.C4_AffineOvalsQvistAndPositionalGames :=
  ⟨solve_C1, solve_C2, solve_C3, solve_C4⟩

/-! ## Section 2: Non-Vacuity Witnesses & Sharp Adversarial Controls -/

namespace NonVacuity

theorem all_four_pillars_nonvacuity :
    (∃ S : List Nat, S.Sublist [0, 1, 2, 3, 1, 2, 3] ∧ S.length = 4 ∧ 4 ∣ listSum S) ∧
    (∃ (a₀ : Int) (d L : Nat), 1 ≤ d ∧ L ≤ 5 ∧
      ∀ a ∈ ([0, 2, 4, 8] : List Int), ∃ j : Nat, j < L ∧ a = a₀ + (↑(j * d) : Int)) ∧
    (Is3APFreeInt [0, 1, 3, 4] ∧ ([0, 1, 3, 4] : List Int).length ≤ 2 * 4) ∧
    (∃ K : List Pt, IsArcAG2 5 K ∧ K.length = 6 ∧
      (∀ A ∈ K, tangentsThrough 5 K A = 1 ∧ secantsThrough 5 K A = 5) ∧
      (∀ Y : Pt, InAG2 5 Y → Y ∉ K → tangentsThrough 5 K Y % 2 = 0)) :=
  nonvacuity_all_four_pillars

end NonVacuity

namespace AdversarialTests

theorem vosper_p_minus_1_sharp :
    let A : Nat → Bool := fun x => x == 0 || x == 1 || x == 3
    let B : Nat → Bool := fun x => x == 0 || x == 1 || x == 2 || x == 4
    cardZ 7 A = 3 ∧
    cardZ 7 B = 4 ∧
    cardZ 7 (sumsetZ 7 A B) = 6 ∧
    ¬ ∃ a₀ d : Nat, a₀ < 7 ∧ 1 ≤ d ∧ d < 7 ∧ IsAPZ 7 A a₀ d :=
  control_vosper_sharp_p_minus_1

theorem freiman_3k_minus_3_sharp :
    let A : List Int := [0, 1, 2, 10]
    let S : List Int := [0, 1, 2, 3, 4, 10, 11, 12, 20]
    A.Nodup ∧ A.length = 4 ∧ S.length = 3 * A.length - 3 ∧
    (∀ a ∈ A, ∀ b ∈ A, a + b ∈ S) ∧
    ¬ ∃ (a₀ : Int) (d L : Nat), 1 ≤ d ∧ L ≤ S.length - A.length + 1 ∧
      ∀ a ∈ A, ∃ j : Nat, j < L ∧ a = a₀ + (↑(j * d) : Int) :=
  control_freiman_sharp_3k_minus_3

theorem chevalley_warning_deg_eq_n_sharp :
    let f : MPoly 2 :=
      MPoly.poly [MPoly.poly [MPoly.const 0, MPoly.const 0, MPoly.const 1],
                  MPoly.poly [],
                  MPoly.poly [MPoly.const 1]]
    mDegLe 3 f 2 ∧
    mEval 3 f (fun _ => 0) = 0 ∧
    (∀ v : Fin 2 → Nat, (∀ i, v i < 3) → mEval 3 f v = 0 → v = fun _ => 0) ∧
    ((allTuples 3 2).filter (fun v => decide (mEval 3 f v = 0))).length = 1 :=
  control_chevalley_warning_degree_sharp

theorem erdos_heilbronn_tight :
    let A : List Nat := [0, 1, 2]
    let C : List Nat := [1, 2, 3]
    (A.map (· % 7)).Nodup ∧
    C.length = 2 * A.length - 3 ∧
    (∀ a ∈ A, ∀ b ∈ A, a % 7 ≠ b % 7 → ∃ c ∈ C, (a + b) % 7 = c % 7) ∧
    min 7 (2 * A.length - 3) = C.length :=
  control_erdos_heilbronn_tight

theorem egz_2n_minus_2_all_n_sharp (n : Nat) (hn : 2 ≤ n) :
    let L : List Nat := List.replicate (n - 1) 0 ++ List.replicate (n - 1) 1
    L.length = 2 * n - 2 ∧
    ¬ ∃ S : List Nat, S.Sublist L ∧ S.length = n ∧ n ∣ listSum S :=
  control_egz_tight_2n_minus_2 n hn

theorem ag2_2_char2_hyperoval_contrast :
    let K : List Pt := [(0, 0), (0, 1), (1, 0), (1, 1)]
    IsArcAG2 2 K ∧ K.length = 4 ∧ (∀ K' : List Pt, IsArcAG2 2 K' → K'.length ≤ 4) :=
  ag2_2_hyperoval

end AdversarialTests

end Solution
