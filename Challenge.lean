import InverseFrontier

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Palomar-grade Problem Specification (`Challenge.lean`) for
`0thernes/erdos-142-freiman3k4-vosper-nullstellensatz-and-ruzsa-modeling`.
Contains ONLY pure `Prop` definitions (`C1`–`C4`) — ZERO `sorry`, ZERO custom axioms —
discharged completely in `Solution.lean`.
-/

namespace Challenge

open InverseFrontier
open InverseFrontier.NullstellensatzCW
open InverseFrontier.FreimanVosperPollard
open InverseFrontier.RuzsaModelingAndEnergy

/-- **Challenge C1 (Pillar 1 — Polynomial Method & Zero-Sum Combinatorics)**:
    Multivariate Combinatorial Nullstellensatz (all primes `p`, all dimensions `n`),
    Cauchy–Davenport, Erdős–Heilbronn distinct & restricted sumsets, Chevalley–Warning
    count divisibility & non-trivial root existence, and Erdős–Ginzburg–Ziv for all `n ≥ 1`. -/
def C1_NullstellensatzChevalleyWarningEGZ : Prop :=
  (∀ {p : Nat} (_hp : IsPrime p) {n : Nat} (f : MPoly n) (t : Fin n → Nat) (S : Fin n → List Nat),
    mDegLe p f (expSum t) → mCoeff p f t ≠ 0 →
    (∀ i, ((S i).map (· % p)).Nodup) → (∀ i, t i < (S i).length) →
    ∃ v : Fin n → Nat, (∀ i, v i ∈ S i) ∧ mEval p f v ≠ 0) ∧
  (∀ {p : Nat} (_hp : IsPrime p) (A B C : List Nat),
    1 ≤ A.length → 1 ≤ B.length →
    (A.map (· % p)).Nodup → (B.map (· % p)).Nodup →
    (∀ a ∈ A, ∀ b ∈ B, ∃ c ∈ C, (a + b) % p = c % p) →
    min p (A.length + B.length - 1) ≤ C.length) ∧
  (∀ {p : Nat} (_hp : IsPrime p) (A C : List Nat),
    (A.map (· % p)).Nodup →
    (∀ a ∈ A, ∀ b ∈ A, a % p ≠ b % p → ∃ c ∈ C, (a + b) % p = c % p) →
    min p (2 * A.length - 3) ≤ C.length) ∧
  (∀ {p : Nat} (_hp : IsPrime p) {n : Nat} (fs : List (MPoly n)) (ds : List Nat)
    (hlen : fs.length = ds.length),
    (∀ (j : Nat) (hj : j < fs.length), mDegLe p (fs[j]'hj) (ds[j]'(hlen ▸ hj))) →
    listSum ds < n →
    p ∣ ((allTuples p n).filter (fun v => decide (∀ f ∈ fs, mEval p f v = 0))).length) ∧
  (∀ (n : Nat), 1 ≤ n → ∀ (L : List Nat), L.length = 2 * n - 1 →
    ∃ S : List Nat, S.Sublist L ∧ S.length = n ∧ n ∣ listSum S)

/-- **Challenge C2 (Pillar 2 — Inverse Additive Number Theory)**:
    Pollard's `t`-fold sumset theorem (all primes `p`), Vosper's inverse Cauchy–Davenport
    theorem (all primes `p`), Kneser's cyclic sumset theorem (all `m ≥ 1`), and
    Freiman's `3k - 4` theorem over `ℤ`. -/
def C2_PollardVosperKneserFreiman3k4 : Prop :=
  (∀ {p : Nat} (_hp : IsPrime p) (k : Nat) (A B : Nat → Bool) (t : Nat),
    cardZ p B = k → 1 ≤ t → t ≤ cardZ p A → t ≤ cardZ p B →
    t * min p (cardZ p A + cardZ p B - t) ≤ pollardCount p A B t) ∧
  (∀ {p : Nat} (_hp : IsPrime p) (k : Nat) (A B : Nat → Bool),
    cardZ p B = k → 2 ≤ cardZ p A → 2 ≤ cardZ p B →
    cardZ p (sumsetZ p A B) = cardZ p A + cardZ p B - 1 →
    cardZ p (sumsetZ p A B) ≤ p - 2 →
    ∃ a₀ b₀ d : Nat, a₀ < p ∧ b₀ < p ∧ 1 ≤ d ∧ d < p ∧ IsAPZ p A a₀ d ∧ IsAPZ p B b₀ d) ∧
  (∀ (N m : Nat), 1 ≤ m → ∀ (A B : Nat → Bool),
    cardZ m (sumsetZ m A B) + cardZ m A ≤ N →
    1 ≤ cardZ m A → 1 ≤ cardZ m B →
    cardZ m (sumsetZ m A (stabZ m (sumsetZ m A B))) +
    cardZ m (sumsetZ m B (stabZ m (sumsetZ m A B))) ≤
    cardZ m (sumsetZ m A B) + cardZ m (stabZ m (sumsetZ m A B))) ∧
  (∀ (A S : List Int), A.Nodup → 2 ≤ A.length →
    (∀ a ∈ A, ∀ b ∈ A, a + b ∈ S) → S.length ≤ 3 * A.length - 4 →
    ∃ (a₀ : Int) (d L : Nat), 1 ≤ d ∧ L ≤ S.length - A.length + 1 ∧
      ∀ a ∈ A, ∃ j : Nat, j < L ∧ a = a₀ + (↑(j * d) : Int))

/-- **Challenge C3 (Pillar 3 — Ruzsa Modeling, Katz–Koester & Schoen–Shkredov Energy)**:
    Ruzsa's all-`s` modeling lemma over `ℤ`, universal `k`-AP-free transfer, Katz–Koester
    inclusion & energy boost, Schoen–Shkredov all-`k` higher-energy hierarchy, and the
    explicit `REDUCTION_ONLY` Erdős #142 Ruzsa–KM bridge reduction. -/
def C3_RuzsaModelingKatzKoesterShkredov : Prop :=
  (∀ {s q M : Nat}, 2 ≤ s → IsPrime q → 1 ≤ M → ∀ (A D : List Int), A.Nodup →
    (∀ (xs ys : List Int), xs.length = s → ys.length = s →
      (∀ x ∈ xs, x ∈ A) → (∀ y ∈ ys, y ∈ A) →
      listSumInt xs ≠ listSumInt ys → listSumInt xs - listSumInt ys ∈ D) →
    (∀ d ∈ D, ¬ ((↑q : Int) ∣ d)) → D.length < M →
    ∃ (A' : List Int) (φ : Int → Nat),
      A'.Nodup ∧ (∀ a ∈ A', a ∈ A) ∧ A.length ≤ s * A'.length ∧ IsFreimanIsoZ s M A' φ) ∧
  (∀ {k s M : Nat}, 3 ≤ k → k - 1 ≤ s → 1 ≤ M → ∀ {A' : List Int} {φ : Int → Nat},
    IsFreimanIsoZ s M A' φ → IsKAPFreeInt k A' → IsKAPFreeZ k M (imgZ M A' φ)) ∧
  (∀ {m : Nat}, 0 < m → ∀ (A : Nat → Bool),
    cardZ m A ^ 4 ≤ cardZ m (sumsetZ m A A) * higherEnergyZ m 2 A ∧
    cardZ m A ^ 4 ≤ cardZ m (diffsetZ m A) * higherEnergyZ m 2 A ∧
    (∀ k : Nat, 1 ≤ k →
      cardZ m A ^ (2 * k) ≤ cardZ m (diffsetZ m A) ^ (k - 1) * higherEnergyZ m k A) ∧
    higherEnergyZ m 2 A * higherEnergyZ m 2 A ≤ cardZ m A ^ 2 * higherEnergyZ m 3 A ∧
    cardZ m A ^ 2 * higherEnergyZ m 2 A ≤ cardZ m (diffsetZ m A) * higherEnergyZ m 3 A ∧
    higherEnergyZ m 2 A * higherEnergyZ m 2 A ≤ cardZ m (diffsetZ m A) * higherEnergyZ m 4 A) ∧
  (∀ {q M bound : Nat}, IsPrime q → 1 ≤ M → ∀ (A D : List Int),
    A.Nodup → Is3APFreeInt A →
    (∀ (xs ys : List Int), xs.length = 2 → ys.length = 2 →
      (∀ x ∈ xs, x ∈ A) → (∀ y ∈ ys, y ∈ A) →
      listSumInt xs ≠ listSumInt ys → listSumInt xs - listSumInt ys ∈ D) →
    (∀ d ∈ D, ¬ ((↑q : Int) ∣ d)) → D.length < M →
    (∀ B : Nat → Bool, Is3APFreeZ M B → cardZ M B ≤ bound) →
    A.length ≤ 2 * bound)

/-- **Challenge C4 (Pillar 4 — All-Prime Affine Ovals, Qvist Parity & Positional Phase Inversions)**:
    Exact arc number `arc(AG(2, p)) = p + 1` and Qvist tangent parity for EVERY odd prime `p`,
    characteristic-2 hyperoval contrast `arc(AG(2, 2)) = 4`, general Pairing Strategy Theorem,
    exact `M_BF(3) = 10`, cyclic 4-AP `7 → 8 → 9` non-monotonicity, and the `Z/7Z–Z/8Z–Z/9Z`
    Fano-skewed vs 4-AP triple phase inversion & density paradox. -/
def C4_AffineOvalsQvistAndPositionalGames : Prop :=
  (∀ {p : Nat}, IsPrime p → 3 ≤ p →
    (∃ K : List Pt, IsArcAG2 p K ∧ K.length = p + 1) ∧
    (∀ K : List Pt, IsArcAG2 p K → K.length ≤ p + 1)) ∧
  (∀ {p : Nat}, IsPrime p → 3 ≤ p → ∀ {K : List Pt}, IsArcAG2 p K → K.length = p + 1 →
    (∀ A ∈ K, tangentsThrough p K A = 1 ∧ secantsThrough p K A = p) ∧
    (∀ Y : Pt, InAG2 p Y → Y ∉ K →
      tangentsThrough p K Y + 2 * secantsThrough p K Y = p + 1 ∧
      tangentsThrough p K Y % 2 = 0)) ∧
  (BreakerWinsBF 9 (int3APLines 9) ∧ MakerWinsBF 10 (int3APLines 10)) ∧
  (MakerWinsMF 7 (znPatternLines 7 [0, 1, 2, 3]) ∧
   BreakerWinsBF 7 (znPatternLines 7 [0, 1, 2, 3]) ∧
   MakerWinsBF 8 (znPatternLines 8 [0, 1, 2, 3]) ∧
   BreakerWinsBF 9 (znPatternLines 9 [0, 1, 2, 3])) ∧
  (BreakerWinsMF 7 (znPatternLines 7 [0, 1, 2, 4]) ∧
   BreakerWinsMF 8 (znPatternLines 8 [0, 1, 2, 4]) ∧
   MakerWinsBF 9 (znPatternLines 9 [0, 1, 2, 4])) ∧
  (MakerWinsMF 9 f3sq3APLines ∧ MakerWinsBF 9 f3sq3APLines ∧
   MakerWinsMF 5 (znPatternLines 5 [0, 1, 2]) ∧
   BreakerWinsBF 5 (znPatternLines 5 [0, 1, 2]) ∧
   MakerWinsBF 7 (znPatternLines 7 [0, 1, 2]))

end Challenge
