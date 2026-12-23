import InverseFrontier
import Solution

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Exhaustive Kernel Axiom Audit (`VerifyAxioms.lean`) for
`0thernes/erdos-142-freiman3k4-vosper-nullstellensatz-and-ruzsa-modeling`.
Every exported theorem, Palomar Challenge discharge, Non-Vacuity witness, and
Adversarial boundary control must depend strictly on Lean's standard axioms
`⊆ {propext, Classical.choice, Quot.sound}` — ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
ZERO `Lean.trustCompiler`, and ZERO custom axioms.
-/

-- Master Palomar Challenge Discharges
#print axioms Solution.solve_C1
#print axioms Solution.solve_C2
#print axioms Solution.solve_C3
#print axioms Solution.solve_C4
#print axioms Solution.solve_all_inverse_frontier

-- Pillar 1: Multivariate Combinatorial Nullstellensatz, Erdős–Heilbronn, Chevalley–Warning, EGZ
#print axioms InverseFrontier.NullstellensatzCW.multivariate_combinatorial_nullstellensatz
#print axioms InverseFrontier.NullstellensatzCW.cauchy_davenport_via_nullstellensatz
#print axioms InverseFrontier.NullstellensatzCW.erdos_heilbronn_distinct_sets
#print axioms InverseFrontier.NullstellensatzCW.erdos_heilbronn_restricted_sumset
#print axioms InverseFrontier.NullstellensatzCW.chevalley_warning_count_dvd
#print axioms InverseFrontier.NullstellensatzCW.chevalley_warning_all_degree_system
#print axioms InverseFrontier.NullstellensatzCW.erdos_ginzburg_ziv_prime
#print axioms InverseFrontier.NullstellensatzCW.erdos_ginzburg_ziv_all_n

-- Pillar 2: Pollard t-Fold Sumsets, Vosper Inverse CD, Kneser Cyclic Theorem, Freiman 3k-4
#print axioms InverseFrontier.FreimanVosperPollard.pollard_t_fold_sumset
#print axioms InverseFrontier.FreimanVosperPollard.cauchy_davenport_zmod
#print axioms InverseFrontier.FreimanVosperPollard.vosper_inverse_cauchy_davenport
#print axioms InverseFrontier.FreimanVosperPollard.kneser_zmod
#print axioms InverseFrontier.FreimanVosperPollard.freiman_3k_minus_4_integer

-- Pillar 3: Ruzsa All-s Modeling, Universal k-AP Transfer, Katz–Koester, Schoen–Shkredov, Bridge
#print axioms InverseFrontier.RuzsaModelingAndEnergy.ruzsa_modeling_lemma_all_s
#print axioms InverseFrontier.RuzsaModelingAndEnergy.ruzsa_model_preserves_3ap_free
#print axioms InverseFrontier.RuzsaModelingAndEnergy.ruzsa_model_preserves_kAP_free
#print axioms InverseFrontier.RuzsaModelingAndEnergy.katz_koester_inclusion_and_energy_boost
#print axioms InverseFrontier.RuzsaModelingAndEnergy.shkredov_higher_energy_hierarchy
#print axioms InverseFrontier.RuzsaModelingAndEnergy.erdos142_ruzsa_km_bridge_reduction

-- Pillar 4: All-Odd-Prime Affine Ovals, Qvist Tangent Parity, Pairing Strategy & Positional Games
#print axioms InverseFrontier.ag2p_exact_arc_number_all_odd_primes
#print axioms InverseFrontier.qvist_tangent_parity_all_odd_primes
#print axioms InverseFrontier.ag2_2_hyperoval
#print axioms InverseFrontier.maker_breaker_exclusive
#print axioms InverseFrontier.breakerWins_of_pairing
#print axioms InverseFrontier.mb_3ap_breaker_first_exact_10
#print axioms InverseFrontier.mb_4ap_cyclic_nonmonotonic_inversion_z7_z8_z9
#print axioms InverseFrontier.mb_fano_skewed_vs_4ap_triple_phase_inversion
#print axioms InverseFrontier.mb_3ap_f3sq_and_cyclic_exact

-- Non-Vacuity Witnesses & Sharp Adversarial Controls
#print axioms Solution.NonVacuity.all_four_pillars_nonvacuity
#print axioms Solution.AdversarialTests.vosper_p_minus_1_sharp
#print axioms Solution.AdversarialTests.freiman_3k_minus_3_sharp
#print axioms Solution.AdversarialTests.chevalley_warning_deg_eq_n_sharp
#print axioms Solution.AdversarialTests.erdos_heilbronn_tight
#print axioms Solution.AdversarialTests.egz_2n_minus_2_all_n_sharp
#print axioms Solution.AdversarialTests.ag2_2_char2_hyperoval_contrast
