import InverseFrontier.Core
import InverseFrontier.GameCerts

/-!
# InverseFrontier.AffineOvalsAndPositionalGames — Pillar 4:
# All-Prime Affine Ovals (`arc(AG(2,p)) = p + 1`), Qvist Tangent Parity,
# Combinatorial Pairing Strategy Theorem & Pure-Kernel Positional-Game Phase Inversions

Zero-Mathlib Lean 4.36.0 formalization (`autoImplicit = false`, `warningAsError = true`,
zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).

## Flagship Theorems
1. `ag2p_exact_arc_number_all_odd_primes`: For EVERY odd prime `p`, the maximum size of
   a no-3-collinear subset (arc) in `AG(2, p) = F_p^2` is exact: `p + 1` (Bose 1947 /
   Segre 1955 conic oval `x^2 - d y^2 ≡ 1 (mod p)` + exterior-point parity upper bound).
2. `qvist_tangent_parity_all_odd_primes`: For EVERY odd prime `p` and EVERY `(p + 1)`-arc
   `K ⊆ AG(2, p)`, every interior point `A ∈ K` lies on a unique tangent line (`t(A) = 1`),
   and every exterior point `Y ∈ AG(2, p) \ K` satisfies `t(Y) + 2 s(Y) = p + 1` and
   `t(Y) % 2 = 0` (Qvist 1952 tangent parity theorem).
3. `ag2_2_hyperoval`: Exact characteristic-2 contrast `arc(AG(2, 2)) = 4 = p + 2`.
4. `maker_breaker_exclusive` & `breakerWins_of_pairing`: General mutual exclusion and the
   Hales–Jewett / Beck Combinatorial Pairing Strategy Theorem for arbitrary finite hypergraphs.
5. `mb_3ap_breaker_first_exact_10`: Exact integer 3-AP Breaker-first threshold `M_BF(3) = 10`.
6. `mb_4ap_cyclic_nonmonotonic_inversion_z7_z8_z9`: Non-monotonic cyclic 4-AP Breaker-first
   inversion `Z/7Z (Breaker, 21 lines) → Z/8Z (Maker, 18 lines) → Z/9Z (Breaker, 27 lines)`.
7. `mb_fano_skewed_vs_4ap_triple_phase_inversion`: Complete triple phase inversion between
   the 4-AP affine orbit `{0,1,2,3}` and the Fano-complement skewed orbit `{0,1,2,4}` across
   `Z/7Z` (MF flip), `Z/8Z` (density-paradox double flip: Breaker wins MF on 32 skewed lines
   via antipodal pairing while Maker wins BF on 18 4-AP lines), and `Z/9Z` (BF flip).
8. `mb_3ap_f3sq_and_cyclic_exact`: Exact `F_3^2` (`MF` & `BF` Maker) vs `Z/5Z` (`MF` Maker,
   `BF` Breaker) and `Z/7Z` (`BF` Maker) 3-AP positional outcomes.
-/

namespace InverseFrontier

/-! ## Part A: All-Prime Affine Ovals & Qvist Tangent Parity in `AG(2, p)` -/

/-- A point in the affine plane `AG(2, p) = {0, ..., p - 1} × {0, ..., p - 1}`. -/
abbrev Pt := Nat × Nat

/-- Membership in the canonical affine plane `AG(2, p)`. -/
def InAG2 (p : Nat) (P : Pt) : Prop := P.1 < p ∧ P.2 < p

/-- Incidence of `P = (x, y)` on the affine line `a x + b y ≡ c (mod p)`. -/
def OnLineMod (p a b c : Nat) (P : Pt) : Prop :=
  (a * P.1 + b * P.2) % p = c % p

/-- Three points are collinear in `AG(2, p)` iff they lie on a common affine line
    `a x + b y ≡ c (mod p)` with `(a, b) ≠ (0, 0)` and `a, b, c < p`. -/
def CollinearMod (p : Nat) (P Q R : Pt) : Prop :=
  ∃ a b c : Nat, a < p ∧ b < p ∧ c < p ∧ (a ≠ 0 ∨ b ≠ 0) ∧
    OnLineMod p a b c P ∧ OnLineMod p a b c Q ∧ OnLineMod p a b c R

/-- An arc (no-3-collinear set) in `AG(2, p)`: nodup list of points in `AG(2, p)`
    with no three pairwise distinct collinear points. -/
def IsArcAG2 (p : Nat) (K : List Pt) : Prop :=
  K.Nodup ∧ (∀ P ∈ K, InAG2 p P) ∧
    ∀ P ∈ K, ∀ Q ∈ K, ∀ R ∈ K, P ≠ Q → P ≠ R → Q ≠ R → ¬ CollinearMod p P Q R

/-- Odd prime predicate (`p ≥ 3`, prime). -/
theorem odd_prime_mod_two {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) : p % 2 = 1 := by
  by_cases he : p % 2 = 0
  · have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero he
    rcases hp.2 2 hd with h1 | h2
    · omega
    · omega
  · omega

/-- Modular subtraction in `Z/pZ`. -/
def modSub (p a b : Nat) : Nat := (a % p + (p - b % p)) % p

theorem modSub_lt {p a b : Nat} (hp : 0 < p) : modSub p a b < p :=
  Nat.mod_lt _ hp

theorem add_modSub_cancel {p a b : Nat} (hp : 0 < p) :
    (b + modSub p a b) % p = a % p := by
  unfold modSub
  have hb : b % p < p := Nat.mod_lt b hp
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hre : b + (a % p + (p - b % p)) = a % p + (b / p) * p + p := by
    have hdiv := Nat.div_add_mod b p
    have hcomm : p * (b / p) = (b / p) * p := Nat.mul_comm p (b / p)
    omega
  rw [hre]
  have hre2 : a % p + (b / p) * p + p = a % p + (b / p + 1) * p := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [hre2, Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem modSub_eq_zero_iff {p a b : Nat} (hp : 0 < p) :
    modSub p a b = 0 ↔ a % p = b % p := by
  constructor
  · intro h
    have h1 := add_modSub_cancel (p := p) (a := a) (b := b) hp
    rw [h, Nat.add_zero] at h1
    exact h1.symm
  · intro h
    unfold modSub
    rw [h]
    have hb : b % p < p := Nat.mod_lt b hp
    have hsum : b % p + (p - b % p) = p := by omega
    rw [hsum, Nat.mod_self]

theorem int_sub_mod_zero_eq_nat {p x y : Nat} (hx : x < p) (hy : y < p)
    (h : ((↑x : Int) - (↑y : Int)) % (↑p : Int) = 0) : x = y := by
  by_cases hge : y ≤ x
  · have hpos : (↑x : Int) - (↑y : Int) = (↑(x - y) : Int) := by omega
    rw [hpos] at h
    have hm : (↑(x - y) : Int) % (↑p : Int) = (↑(x - y) : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    omega
  · have hlt : x < y := by omega
    have hadd : (((↑x : Int) - (↑y : Int)) + (↑p : Int)) % (↑p : Int) = 0 := by
      rw [Int.add_emod, h, Int.emod_self]; simp
    have hpos : ((↑x : Int) - (↑y : Int)) + (↑p : Int) = (↑(p + x - y) : Int) := by omega
    rw [hpos] at hadd
    have hm : (↑(p + x - y) : Int) % (↑p : Int) = (↑(p + x - y) : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    omega

/-- Elementary existence of a quadratic non-residue `d ∈ {1, ..., p - 1}` for every odd prime `p`. -/
theorem exists_non_qr_all_odd_primes {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) :
    ∃ d : Nat, 1 ≤ d ∧ d < p ∧ ∀ t : Nat, (t * t) % p ≠ d := by
  have hodd := odd_prime_mod_two hp h3
  let h := (p - 1) / 2
  let sqs : List Nat := (List.range h).map (fun k => ((k + 1) * (k + 1)) % p)
  have hlen : sqs.length < (nzList p).length := by
    simp only [sqs, List.length_map, List.length_range, length_nzList]
    omega
  rcases exists_not_mem_of_nodup_lt (nodup_nzList p) hlen with ⟨d, hd_mem, hd_not⟩
  have hd_bounds := mem_nzList.mp hd_mem
  refine ⟨d, hd_bounds.1, hd_bounds.2, fun t ht => ?_⟩
  let r := t % p
  have hr_lt : r < p := Nat.mod_lt t (isPrime_pos hp)
  have hsq_mod : (r * r) % p = d := by
    rw [← ht]
    exact (Nat.mul_mod t t p).symm
  by_cases hr0 : r = 0
  · rw [hr0, Nat.zero_mul, Nat.zero_mod] at hsq_mod; omega
  · by_cases hrle : r ≤ h
    · apply hd_not
      refine List.mem_map.mpr ⟨r - 1, List.mem_range.mpr (by omega), ?_⟩
      have hr1 : r - 1 + 1 = r := by omega
      rw [hr1]; exact hsq_mod
    · let r' := p - r
      have hr'_pos : 1 ≤ r' := by omega
      have hr'_le : r' ≤ h := by omega
      have hsq_eq : (r' * r') % p = (r * r) % p := by
        have hid : r' * r' + 2 * p * r = p * p + r * r := by
          dsimp only [r']
          have hle : r ≤ p := by omega
          have ha : (p - r) * (p - r) + (p - r) * r = (p - r) * p := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hle]
          have hb : (p - r) * r + r * r = p * r := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hle]
          have hc : (p - r) * p + r * p = p * p := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hle]
          have hd1 : r * p = p * r := Nat.mul_comm r p
          have h2pr : 2 * p * r = p * r + p * r := by
            rw [Nat.mul_assoc, Nat.two_mul]
          omega
        have hm1 : (r' * r' + 2 * p * r) % p = (r' * r') % p := by
          have : 2 * p * r = (2 * r) * p := by
            rw [Nat.mul_assoc, Nat.mul_comm p r, ← Nat.mul_assoc]
          rw [this, Nat.add_mul_mod_self_right]
        have hm2 : (p * p + r * r) % p = (r * r) % p := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right]
        rw [← hm1, hid, hm2]
      apply hd_not
      refine List.mem_map.mpr ⟨r' - 1, List.mem_range.mpr (by omega), ?_⟩
      have hr1 : r' - 1 + 1 = r' := by omega
      rw [hr1, hsq_eq]; exact hsq_mod

/-- Integer congruence helper: if `p` is prime and `p ∣ (a * b)` in `Int`, then `p ∣ a` or `p ∣ b`. -/
theorem prime_int_dvd_mul {p : Nat} (hp : IsPrime p) {a b : Int}
    (h : (a * b) % (↑p : Int) = 0) : a % (↑p : Int) = 0 ∨ b % (↑p : Int) = 0 := by
  have hpos : 0 < p := isPrime_pos hp
  have ha0 : 0 ≤ a % (↑p : Int) := Int.emod_nonneg a (by omega)
  have hb0 : 0 ≤ b % (↑p : Int) := Int.emod_nonneg b (by omega)
  let na : Nat := (a % (↑p : Int)).toNat
  let nb : Nat := (b % (↑p : Int)).toNat
  have hna : (↑na : Int) = a % (↑p : Int) := Int.toNat_of_nonneg ha0
  have hnb : (↑nb : Int) = b % (↑p : Int) := Int.toNat_of_nonneg hb0
  have hprod : ((↑(na * nb) : Int) % (↑p : Int)) = 0 := by
    rw [Int.natCast_mul, hna, hnb, ← Int.mul_emod]
    exact h
  have hnat : (na * nb) % p = 0 := by
    have hc : (↑((na * nb) % p) : Int) = 0 := by
      rw [Int.natCast_emod]; exact hprod
    omega
  rcases mul_mod_eq_zero_of_prime hp hnat with ha | hb
  · left
    have hlt : a % (↑p : Int) < (↑p : Int) := Int.emod_lt_of_pos a (by omega)
    have hna_lt : na < p := by omega
    rw [Nat.mod_eq_of_lt hna_lt] at ha
    omega
  · right
    have hlt : b % (↑p : Int) < (↑p : Int) := Int.emod_lt_of_pos b (by omega)
    have hnb_lt : nb < p := by omega
    rw [Nat.mod_eq_of_lt hnb_lt] at hb
    omega

/-- In `Z/pZ` (`p` prime), if `A2 ≢ 0 (mod p)`, a quadratic `A2 x^2 + A1 x + A0 ≡ 0 (mod p)`
    has at most 2 distinct roots mod `p`. -/
theorem quad_mod_prime_at_most_two_roots {p : Nat} (hp : IsPrime p)
    {A2 A1 A0 x1 x2 x3 : Int}
    (hA2 : A2 % (↑p : Int) ≠ 0)
    (hr1 : (A2 * (x1 * x1) + A1 * x1 + A0) % (↑p : Int) = 0)
    (hr2 : (A2 * (x2 * x2) + A1 * x2 + A0) % (↑p : Int) = 0)
    (hr3 : (A2 * (x3 * x3) + A1 * x3 + A0) % (↑p : Int) = 0) :
    (x1 - x2) % (↑p : Int) = 0 ∨ (x1 - x3) % (↑p : Int) = 0 ∨ (x2 - x3) % (↑p : Int) = 0 := by
  have hsub12 : ((x1 - x2) * (A2 * (x1 + x2) + A1)) % (↑p : Int) = 0 := by
    have hid : (x1 - x2) * (A2 * (x1 + x2) + A1) =
        (A2 * (x1 * x1) + A1 * x1 + A0) - (A2 * (x2 * x2) + A1 * x2 + A0) := by
      have h1 : (x1 - x2) * (A2 * (x1 + x2) + A1) =
          (x1 - x2) * (A2 * (x1 + x2)) + (x1 - x2) * A1 := Int.mul_add _ _ _
      have h2 : (x1 - x2) * (A2 * (x1 + x2)) = A2 * ((x1 - x2) * (x1 + x2)) := by
        rw [← Int.mul_assoc, Int.mul_comm (x1 - x2) A2, Int.mul_assoc]
      have h3 : (x1 - x2) * (x1 + x2) = x1 * x1 - x2 * x2 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x2 x1]; omega
      have h4 : A2 * (x1 * x1 - x2 * x2) = A2 * (x1 * x1) - A2 * (x2 * x2) := Int.mul_sub _ _ _
      have h5 : (x1 - x2) * A1 = A1 * x1 - A1 * x2 := by
        rw [Int.sub_mul, Int.mul_comm x1 A1, Int.mul_comm x2 A1]
      rw [h1, h2, h3, h4, h5]; omega
    rw [hid, Int.sub_emod, hr1, hr2]; simp
  have hsub13 : ((x1 - x3) * (A2 * (x1 + x3) + A1)) % (↑p : Int) = 0 := by
    have hid : (x1 - x3) * (A2 * (x1 + x3) + A1) =
        (A2 * (x1 * x1) + A1 * x1 + A0) - (A2 * (x3 * x3) + A1 * x3 + A0) := by
      have h1 : (x1 - x3) * (A2 * (x1 + x3) + A1) =
          (x1 - x3) * (A2 * (x1 + x3)) + (x1 - x3) * A1 := Int.mul_add _ _ _
      have h2 : (x1 - x3) * (A2 * (x1 + x3)) = A2 * ((x1 - x3) * (x1 + x3)) := by
        rw [← Int.mul_assoc, Int.mul_comm (x1 - x3) A2, Int.mul_assoc]
      have h3 : (x1 - x3) * (x1 + x3) = x1 * x1 - x3 * x3 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x3 x1]; omega
      have h4 : A2 * (x1 * x1 - x3 * x3) = A2 * (x1 * x1) - A2 * (x3 * x3) := Int.mul_sub _ _ _
      have h5 : (x1 - x3) * A1 = A1 * x1 - A1 * x3 := by
        rw [Int.sub_mul, Int.mul_comm x1 A1, Int.mul_comm x3 A1]
      rw [h1, h2, h3, h4, h5]; omega
    rw [hid, Int.sub_emod, hr1, hr3]; simp
  rcases prime_int_dvd_mul hp hsub12 with h12 | hl12
  · exact Or.inl h12
  · rcases prime_int_dvd_mul hp hsub13 with h13 | hl13
    · exact Or.inr (Or.inl h13)
    · right; right
      have hdiff : (A2 * (x2 - x3)) % (↑p : Int) = 0 := by
        have hid : A2 * (x2 - x3) = (A2 * (x1 + x2) + A1) - (A2 * (x1 + x3) + A1) := by
          rw [Int.mul_sub, Int.mul_add, Int.mul_add]; omega
        rw [hid, Int.sub_emod, hl12, hl13]; simp
      rcases prime_int_dvd_mul hp hdiff with hA | h23
      · exact absurd hA hA2
      · exact h23

theorem int_sq_mul_sq (a b : Int) : (a * a) * (b * b) = (a * b) * (a * b) := by
  rw [Int.mul_assoc a a (b * b), ← Int.mul_assoc a b b, Int.mul_comm (a * b) b,
      ← Int.mul_assoc a b (a * b)]

/-- Any line `a x + b y ≡ c (mod p)` intersects the non-QR conic `x^2 - d y^2 ≡ 1 (mod p)`
    in at most 2 distinct points of `AG(2, p)`. -/
theorem conic_no_three_collinear {p d : Nat} (hp : IsPrime p) (hd_lt : d < p)
    (hd_nqr : ∀ t : Nat, (t * t) % p ≠ d)
    {P1 P2 P3 : Pt}
    (h1_in : InAG2 p P1) (h2_in : InAG2 p P2) (h3_in : InAG2 p P3)
    (hc1 : (((↑P1.1 : Int) * (↑P1.1 : Int) - (↑d : Int) * ((↑P1.2 : Int) * (↑P1.2 : Int))) - 1) % (↑p : Int) = 0)
    (hc2 : (((↑P2.1 : Int) * (↑P2.1 : Int) - (↑d : Int) * ((↑P2.2 : Int) * (↑P2.2 : Int))) - 1) % (↑p : Int) = 0)
    (hc3 : (((↑P3.1 : Int) * (↑P3.1 : Int) - (↑d : Int) * ((↑P3.2 : Int) * (↑P3.2 : Int))) - 1) % (↑p : Int) = 0)
    (h12 : P1 ≠ P2) (h13 : P1 ≠ P3) (h23 : P2 ≠ P3) :
    ¬ CollinearMod p P1 P2 P3 := by
  rintro ⟨a, b, c, ha_lt, hb_lt, _hc_lt, hab_nz, hl1, hl2, hl3⟩
  have hpos : 0 < p := isPrime_pos hp
  have onLineInt : ∀ P : Pt, OnLineMod p a b c P →
      ((↑a : Int) * (↑P.1 : Int) + (↑b : Int) * (↑P.2 : Int) - (↑c : Int)) % (↑p : Int) = 0 := by
    intro P hL
    unfold OnLineMod at hL
    have hnat : (↑((a * P.1 + b * P.2) % p) : Int) = (↑(c % p) : Int) := by rw [hL]
    rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at hnat
    rw [Int.sub_emod, hnat]; simp
  have hi1 := onLineInt P1 hl1
  have hi2 := onLineInt P2 hl2
  have hi3 := onLineInt P3 hl3
  by_cases ha0 : a = 0
  · have hb0 : b ≠ 0 := by rcases hab_nz with h | h; exact absurd ha0 h; exact h
    have hb_mod : ((↑b : Int) % (↑p : Int)) ≠ 0 := by
      have : (↑b : Int) % (↑p : Int) = (↑b : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      omega
    have hy_eq : ∀ P Q : Pt, InAG2 p P → InAG2 p Q →
        ((↑a : Int) * (↑P.1 : Int) + (↑b : Int) * (↑P.2 : Int) - (↑c : Int)) % (↑p : Int) = 0 →
        ((↑a : Int) * (↑Q.1 : Int) + (↑b : Int) * (↑Q.2 : Int) - (↑c : Int)) % (↑p : Int) = 0 →
        P.2 = Q.2 := by
      intro P Q hP hQ hLP hLQ
      rw [ha0] at hLP hLQ
      have hdiff : ((↑b : Int) * ((↑P.2 : Int) - (↑Q.2 : Int))) % (↑p : Int) = 0 := by
        have hid : (↑b : Int) * ((↑P.2 : Int) - (↑Q.2 : Int)) =
            ((↑(0 : Nat) : Int) * (↑P.1 : Int) + (↑b : Int) * (↑P.2 : Int) - (↑c : Int)) -
            ((↑(0 : Nat) : Int) * (↑Q.1 : Int) + (↑b : Int) * (↑Q.2 : Int) - (↑c : Int)) := by
          rw [Int.mul_sub]; simp; omega
        rw [hid, Int.sub_emod, hLP, hLQ]; simp
      rcases prime_int_dvd_mul hp hdiff with hbm | hdy
      · exact absurd hbm hb_mod
      · exact int_sub_mod_zero_eq_nat hP.2 hQ.2 hdy
    have hy12 : P1.2 = P2.2 := hy_eq P1 P2 h1_in h2_in hi1 hi2
    have hy13 : P1.2 = P3.2 := hy_eq P1 P3 h1_in h3_in hi1 hi3
    let C0 : Int := -((↑d : Int) * ((↑P1.2 : Int) * (↑P1.2 : Int)) + 1)
    have hq1 : (1 * ((↑P1.1 : Int) * (↑P1.1 : Int)) + 0 * (↑P1.1 : Int) + C0) % (↑p : Int) = 0 := by
      have hid : 1 * ((↑P1.1 : Int) * (↑P1.1 : Int)) + 0 * (↑P1.1 : Int) + C0 =
          ((↑P1.1 : Int) * (↑P1.1 : Int) - (↑d : Int) * ((↑P1.2 : Int) * (↑P1.2 : Int))) - 1 := by
        dsimp only [C0]; omega
      rw [hid]; exact hc1
    have hq2 : (1 * ((↑P2.1 : Int) * (↑P2.1 : Int)) + 0 * (↑P2.1 : Int) + C0) % (↑p : Int) = 0 := by
      have hid : 1 * ((↑P2.1 : Int) * (↑P2.1 : Int)) + 0 * (↑P2.1 : Int) + C0 =
          ((↑P2.1 : Int) * (↑P2.1 : Int) - (↑d : Int) * ((↑P2.2 : Int) * (↑P2.2 : Int))) - 1 := by
        dsimp only [C0]; rw [hy12]; omega
      rw [hid]; exact hc2
    have hq3 : (1 * ((↑P3.1 : Int) * (↑P3.1 : Int)) + 0 * (↑P3.1 : Int) + C0) % (↑p : Int) = 0 := by
      have hid : 1 * ((↑P3.1 : Int) * (↑P3.1 : Int)) + 0 * (↑P3.1 : Int) + C0 =
          ((↑P3.1 : Int) * (↑P3.1 : Int) - (↑d : Int) * ((↑P3.2 : Int) * (↑P3.2 : Int))) - 1 := by
        dsimp only [C0]; rw [hy13]; omega
      rw [hid]; exact hc3
    have h1nz : (1 : Int) % (↑p : Int) ≠ 0 := by
      have : (1 : Int) % (↑p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by have := hp.1; omega)
      omega
    rcases quad_mod_prime_at_most_two_roots hp h1nz hq1 hq2 hq3 with h | h | h
    · exact h12 (Prod.ext (int_sub_mod_zero_eq_nat h1_in.1 h2_in.1 h) hy12)
    · exact h13 (Prod.ext (int_sub_mod_zero_eq_nat h1_in.1 h3_in.1 h) hy13)
    · exact h23 (Prod.ext (int_sub_mod_zero_eq_nat h2_in.1 h3_in.1 h) (hy12.symm.trans hy13))
  · have ha_nd : ¬ p ∣ a := by
      intro hd; have : p ≤ a := Nat.le_of_dvd (by omega) hd; omega
    have ha_mod : ((↑a : Int) % (↑p : Int)) ≠ 0 := by
      have : (↑a : Int) % (↑p : Int) = (↑a : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      omega
    let A2 : Int := (↑b : Int) * (↑b : Int) - (↑d : Int) * ((↑a : Int) * (↑a : Int))
    let A1 : Int := -(2 * (↑b : Int) * (↑c : Int))
    let A0 : Int := (↑c : Int) * (↑c : Int) - (↑a : Int) * (↑a : Int)
    have hA2_nz : A2 % (↑p : Int) ≠ 0 := by
      intro h0
      have hcop := coprime_of_prime_not_dvd hp ha_nd
      have hinv := mul_modInv_eq_one hp.1 hcop
      let t := (b * modInv p a) % p
      have hinvI : ((↑a : Int) * (↑(modInv p a) : Int)) % (↑p : Int) = 1 := by
        have hc : (↑((a * modInv p a) % p) : Int) = 1 := by rw [hinv]; rfl
        rw [Int.natCast_emod, Int.natCast_mul] at hc; exact hc
      have ht_sq : ((↑t : Int) * (↑t : Int) - (↑d : Int)) % (↑p : Int) = 0 := by
        have htI : (↑t : Int) % (↑p : Int) = ((↑b : Int) * (↑(modInv p a) : Int)) % (↑p : Int) := by
          have hc : (↑t : Int) = (↑((b * modInv p a) % p) : Int) := rfl
          rw [hc, Int.natCast_emod, Int.natCast_mul, Int.emod_emod]
        have hstep : (((↑b : Int) * (↑(modInv p a) : Int)) * ((↑b : Int) * (↑(modInv p a) : Int)) -
            (↑d : Int) * (((↑a : Int) * (↑(modInv p a) : Int)) * ((↑a : Int) * (↑(modInv p a) : Int)))) % (↑p : Int) = 0 := by
          have hid : ((↑b : Int) * (↑(modInv p a) : Int)) * ((↑b : Int) * (↑(modInv p a) : Int)) -
              (↑d : Int) * (((↑a : Int) * (↑(modInv p a) : Int)) * ((↑a : Int) * (↑(modInv p a) : Int))) =
              A2 * ((↑(modInv p a) : Int) * (↑(modInv p a) : Int)) := by
            dsimp only [A2]
            rw [Int.sub_mul]
            have hL : ((↑b : Int) * (↑(modInv p a) : Int)) * ((↑b : Int) * (↑(modInv p a) : Int)) =
                (↑b : Int) * (↑b : Int) * ((↑(modInv p a) : Int) * (↑(modInv p a) : Int)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (↑(modInv p a) : Int) (↑b : Int),
                  Int.mul_comm (↑(modInv p a) : Int) (↑b : Int), Int.mul_assoc, ← Int.mul_assoc]
            have hR : (↑d : Int) * (((↑a : Int) * (↑(modInv p a) : Int)) * ((↑a : Int) * (↑(modInv p a) : Int))) =
                (↑d : Int) * ((↑a : Int) * (↑a : Int)) * ((↑(modInv p a) : Int) * (↑(modInv p a) : Int)) := by
              have hinner : ((↑a : Int) * (↑(modInv p a) : Int)) * ((↑a : Int) * (↑(modInv p a) : Int)) =
                  ((↑a : Int) * (↑a : Int)) * ((↑(modInv p a) : Int) * (↑(modInv p a) : Int)) := by
                rw [Int.mul_assoc, ← Int.mul_assoc (↑(modInv p a) : Int) (↑a : Int),
                    Int.mul_comm (↑(modInv p a) : Int) (↑a : Int), Int.mul_assoc, ← Int.mul_assoc]
              rw [hinner, ← Int.mul_assoc]
            rw [hL, hR]
          rw [hid, Int.mul_emod, h0, Int.zero_mul, Int.zero_emod]
        have h1 : (((↑b : Int) * (↑(modInv p a) : Int)) * ((↑b : Int) * (↑(modInv p a) : Int))) % (↑p : Int) =
            ((↑t : Int) * (↑t : Int)) % (↑p : Int) := by
          rw [Int.mul_emod, ← htI, ← Int.mul_emod]
        have h2 : ((↑d : Int) * (((↑a : Int) * (↑(modInv p a) : Int)) * ((↑a : Int) * (↑(modInv p a) : Int)))) % (↑p : Int) =
            (↑d : Int) % (↑p : Int) := by
          rw [Int.mul_emod, Int.mul_emod ((↑a : Int) * _), hinvI, Int.mul_one, ← Int.mul_emod, Int.mul_one]
        rw [Int.sub_emod, ← h1, ← h2, ← Int.sub_emod]
        exact hstep
      have hsq_eq : (t * t) % p = d := by
        have h1 : ((↑((t * t) % p) : Int) - (↑d : Int)) % (↑p : Int) = 0 := by
          rw [Int.sub_emod, Int.natCast_emod, Int.emod_emod, ← Int.sub_emod, Int.natCast_mul]
          exact ht_sq
        exact int_sub_mod_zero_eq_nat (Nat.mod_lt _ hpos) hd_lt h1
      exact hd_nqr t hsq_eq
    have elimQuad : ∀ P : Pt,
        ((↑a : Int) * (↑P.1 : Int) + (↑b : Int) * (↑P.2 : Int) - (↑c : Int)) % (↑p : Int) = 0 →
        (((↑P.1 : Int) * (↑P.1 : Int) - (↑d : Int) * ((↑P.2 : Int) * (↑P.2 : Int))) - 1) % (↑p : Int) = 0 →
        (A2 * ((↑P.2 : Int) * (↑P.2 : Int)) + A1 * (↑P.2 : Int) + A0) % (↑p : Int) = 0 := by
      intro P hLP hCP
      let x : Int := ↑P.1
      let y : Int := ↑P.2
      let aI : Int := ↑a
      let bI : Int := ↑b
      let cI : Int := ↑c
      let dI : Int := ↑d
      let L : Int := aI * x + bI * y - cI
      let C : Int := (x * x - dI * (y * y)) - 1
      have hid : A2 * (y * y) + A1 * y + A0 = L * (L - 2 * (aI * x)) + (aI * aI) * C := by
        dsimp only [A2, A1, A0, L, C, aI, bI, cI, dI, x, y]
        have he1 : (bI * bI - dI * (aI * aI)) * (y * y) =
            (bI * y) * (bI * y) - (aI * aI) * (dI * (y * y)) := by
          rw [Int.sub_mul, int_sq_mul_sq bI y]
          have t2 : dI * (aI * aI) * (y * y) = (aI * aI) * (dI * (y * y)) := by
            rw [Int.mul_comm dI (aI * aI), Int.mul_assoc]
          rw [t2]
        have he2 : -(2 * bI * cI) * y = -(2 * ((bI * y) * cI)) := by
          rw [Int.neg_mul]; congr 1
          rw [Int.mul_assoc 2, Int.mul_assoc 2, Int.mul_assoc bI cI, Int.mul_comm cI y, ← Int.mul_assoc bI]
        have he3 : (aI * x + bI * y - cI) * (aI * x + bI * y - cI - 2 * (aI * x)) =
            (bI * y - cI) * (bI * y - cI) - (aI * x) * (aI * x) := by
          have ha : aI * x + bI * y - cI = (bI * y - cI) + aI * x := by omega
          have hb : ((bI * y - cI) + aI * x) - 2 * (aI * x) = (bI * y - cI) - aI * x := by omega
          rw [ha, hb, Int.add_mul, Int.mul_sub (bI * y - cI), Int.mul_sub (aI * x),
              Int.mul_comm (aI * x) (bI * y - cI)]
          omega
        have he4 : (bI * y - cI) * (bI * y - cI) =
            (bI * y) * (bI * y) - 2 * ((bI * y) * cI) + cI * cI := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm cI (bI * y)]; omega
        have he5 : (aI * x) * (aI * x) = (aI * aI) * (x * x) := (int_sq_mul_sq aI x).symm
        have he6 : (aI * aI) * ((x * x - dI * (y * y)) - 1) =
            (aI * aI) * (x * x) - (aI * aI) * (dI * (y * y)) - (aI * aI) := by
          rw [Int.mul_sub, Int.mul_sub, Int.mul_one]
        have hcI : cI = (↑c : Int) := rfl
        have haI : aI = (↑a : Int) := rfl
        rw [he1, he2, he3, he4, he5, he6, hcI, haI]; omega
      rw [hid, Int.add_emod, Int.mul_emod L, Int.mul_emod (aI * aI)]
      change ((L % (↑p : Int) * ((L - 2 * (aI * x)) % (↑p : Int))) % (↑p : Int) +
          ((aI * aI) % (↑p : Int) * (C % (↑p : Int))) % (↑p : Int)) % (↑p : Int) = 0
      rw [hLP, hCP]
      simp
    have hq1 := elimQuad P1 hi1 hc1
    have hq2 := elimQuad P2 hi2 hc2
    have hq3 := elimQuad P3 hi3 hc3
    have hpair_eq : ∀ P Q : Pt, InAG2 p P → InAG2 p Q →
        ((↑a : Int) * (↑P.1 : Int) + (↑b : Int) * (↑P.2 : Int) - (↑c : Int)) % (↑p : Int) = 0 →
        ((↑a : Int) * (↑Q.1 : Int) + (↑b : Int) * (↑Q.2 : Int) - (↑c : Int)) % (↑p : Int) = 0 →
        ((↑P.2 : Int) - (↑Q.2 : Int)) % (↑p : Int) = 0 → P = Q := by
      intro P Q hP hQ hLP hLQ hdy
      have hy : P.2 = Q.2 := int_sub_mod_zero_eq_nat hP.2 hQ.2 hdy
      have hdx : ((↑a : Int) * ((↑P.1 : Int) - (↑Q.1 : Int))) % (↑p : Int) = 0 := by
        have hid : (↑a : Int) * ((↑P.1 : Int) - (↑Q.1 : Int)) =
            ((↑a : Int) * (↑P.1 : Int) + (↑b : Int) * (↑P.2 : Int) - (↑c : Int)) -
            ((↑a : Int) * (↑Q.1 : Int) + (↑b : Int) * (↑Q.2 : Int) - (↑c : Int)) := by
          rw [hy, Int.mul_sub]; omega
        rw [hid, Int.sub_emod, hLP, hLQ]; simp
      rcases prime_int_dvd_mul hp hdx with ham | hxm
      · exact absurd ham ha_mod
      · exact Prod.ext (int_sub_mod_zero_eq_nat hP.1 hQ.1 hxm) hy
    rcases quad_mod_prime_at_most_two_roots hp hA2_nz hq1 hq2 hq3 with h | h | h
    · exact h12 (hpair_eq P1 P2 h1_in h2_in hi1 hi2 h)
    · exact h13 (hpair_eq P1 P3 h1_in h3_in hi1 hi3 h)
    · exact h23 (hpair_eq P2 P3 h2_in h3_in hi2 hi3 h)

/-- Conic denominator `1 - d t^2 (mod p)`. -/
def conicDen (p d t : Nat) : Nat := modSub p 1 (d * (t * t))

/-- Rational parameterization point `((1 + d t^2)/(1 - d t^2), 2t/(1 - d t^2))` on `x^2 - d y^2 ≡ 1`. -/
def conicPt (p d t : Nat) : Pt :=
  let inv := modInv p (conicDen p d t)
  (((1 + d * (t * t)) * inv) % p, ((2 * t) * inv) % p)

/-- The `(p + 1)`-st point `(-1, 0) = (p - 1, 0)` completing the conic oval. -/
def conicOval (p d : Nat) : List Pt :=
  (p - 1, 0) :: (List.range p).map (conicPt p d)

theorem conicDen_ne_zero {p d t : Nat} (hp : IsPrime p) (hd_lt : d < p)
    (hd_nqr : ∀ u : Nat, (u * u) % p ≠ d) : conicDen p d t ≠ 0 := by
  intro h0
  have hpos : 0 < p := isPrime_pos hp
  have heq : 1 % p = (d * (t * t)) % p := (modSub_eq_zero_iff hpos).mp h0
  have h1m : 1 % p = 1 := Nat.mod_eq_of_lt hp.1
  rw [h1m] at heq
  have ht_nd : ¬ p ∣ t := by
    intro hdt
    have ht0 : t % p = 0 := Nat.mod_eq_zero_of_dvd hdt
    have hzero : (d * (t * t)) % p = 0 := by
      rw [Nat.mul_mod, Nat.mul_mod t t, ht0, Nat.zero_mul, Nat.zero_mod, Nat.mul_zero, Nat.zero_mod]
    omega
  have hcop := coprime_of_prime_not_dvd hp ht_nd
  have hinv := mul_modInv_eq_one hp.1 hcop
  let u := modInv p t
  have hsq : (u * u) % p = d := by
    have h1 : (d * ((t * u) * (t * u))) % p = d % p := by
      rw [Nat.mul_mod, Nat.mul_mod (t * u), hinv, Nat.mul_one, ← Nat.mul_mod, Nat.mul_one]
    have h2 : (d * ((t * u) * (t * u))) % p = ((d * (t * t)) * (u * u)) % p := by
      congr 1
      have hre : (t * u) * (t * u) = (t * t) * (u * u) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc u t, Nat.mul_comm u t, Nat.mul_assoc, ← Nat.mul_assoc]
      rw [hre, ← Nat.mul_assoc]
    rw [h2, Nat.mul_mod, ← heq, Nat.one_mul, Nat.mod_mod] at h1
    rw [Nat.mod_eq_of_lt hd_lt] at h1
    exact h1
  exact hd_nqr u hsq

/-- **Bose (1947) / Segre (1955) Conic Oval Construction for EVERY odd prime `p`**:
    There exists a `(p + 1)`-arc in `AG(2, p)`. -/
theorem conic_oval_all_odd_primes {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) :
    ∃ K : List Pt, IsArcAG2 p K ∧ K.length = p + 1 := by
  rcases exists_non_qr_all_odd_primes hp h3 with ⟨d, _hd1, hd_lt, hd_nqr⟩
  have hpos : 0 < p := isPrime_pos hp
  have hodd := odd_prime_mod_two hp h3
  have h2nz : (2 : Int) % (↑p : Int) ≠ 0 := by
    have : (2 : Int) % (↑p : Int) = 2 := Int.emod_eq_of_lt (by omega) (by omega)
    omega
  have hD_prop : ∀ t : Nat,
      let D : Int := 1 - (↑d : Int) * ((↑t : Int) * (↑t : Int))
      D % (↑p : Int) ≠ 0 ∧
      (D * (↑(conicPt p d t).1 : Int) - (1 + (↑d : Int) * ((↑t : Int) * (↑t : Int)))) % (↑p : Int) = 0 ∧
      (D * (↑(conicPt p d t).2 : Int) - 2 * (↑t : Int)) % (↑p : Int) = 0 := by
    intro t
    dsimp only
    let D : Int := 1 - (↑d : Int) * ((↑t : Int) * (↑t : Int))
    let den := conicDen p d t
    have hden_nz : den ≠ 0 := conicDen_ne_zero hp hd_lt hd_nqr
    have hden_lt : den < p := modSub_lt hpos
    have hden_mod : D % (↑p : Int) = (↑den : Int) := by
      have hadd := add_modSub_cancel (p := p) (a := 1) (b := d * (t * t)) hpos
      change (d * (t * t) + den) % p = 1 % p at hadd
      have hnat : (↑((d * (t * t) + den) % p) : Int) = (↑(1 % p) : Int) := by rw [hadd]
      rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
          Int.natCast_one] at hnat
      have hsub : (D - (↑den : Int)) % (↑p : Int) = 0 := by
        have hid : D - (↑den : Int) = (1 : Int) - ((↑d : Int) * ((↑t : Int) * (↑t : Int)) + (↑den : Int)) := by
          dsimp only [D]; omega
        rw [hid, Int.sub_emod, hnat]; simp
      have hD_eq : D % (↑p : Int) = (↑den : Int) % (↑p : Int) := by
        have hs := Int.sub_emod D (↑den : Int) (↑p : Int)
        rw [hsub] at hs
        have h1 : 0 ≤ D % (↑p : Int) := Int.emod_nonneg _ (by omega)
        have h2 : D % (↑p : Int) < (↑p : Int) := Int.emod_lt_of_pos _ (by omega)
        have h3' : (↑den : Int) % (↑p : Int) = (↑den : Int) := Int.emod_eq_of_lt (by omega) (by omega)
        rw [h3'] at hs ⊢
        have hne : ((D % (↑p : Int)).toNat) = den := by
          refine int_sub_mod_zero_eq_nat (by omega) hden_lt ?_
          rw [Int.toNat_of_nonneg h1]
          exact hs.symm
        omega
      rw [hD_eq]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hD_nz : D % (↑p : Int) ≠ 0 := by rw [hden_mod]; omega
    have hcop : Nat.gcd den p = 1 :=
      coprime_of_prime_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
    have hinv := mul_modInv_eq_one hp.1 hcop
    let inv := modInv p den
    have hDinv : (D * (↑inv : Int)) % (↑p : Int) = 1 := by
      have hden_m : (↑den : Int) % (↑p : Int) = (↑den : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.mul_emod, hden_mod, ← hden_m, ← Int.mul_emod, ← Int.natCast_mul, ← Int.natCast_emod]
      change (↑((den * inv) % p) : Int) = 1
      rw [hinv]; rfl
    refine ⟨hD_nz, ?_, ?_⟩
    · have hx : (↑(conicPt p d t).1 : Int) % (↑p : Int) =
          ((1 + (↑d : Int) * ((↑t : Int) * (↑t : Int))) * (↑inv : Int)) % (↑p : Int) := by
        unfold conicPt; dsimp only
        rw [Int.natCast_emod, Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
            Int.emod_emod]
        rfl
      rw [Int.sub_emod, Int.mul_emod D, hx, ← Int.mul_emod]
      have hre : D * ((1 + (↑d : Int) * ((↑t : Int) * (↑t : Int))) * (↑inv : Int)) =
          (1 + (↑d : Int) * ((↑t : Int) * (↑t : Int))) * (D * (↑inv : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm D, Int.mul_assoc]
      rw [hre, Int.mul_emod, hDinv, Int.mul_one, Int.emod_emod, Int.sub_self, Int.zero_emod]
    · have hy : (↑(conicPt p d t).2 : Int) % (↑p : Int) =
          ((2 * (↑t : Int)) * (↑inv : Int)) % (↑p : Int) := by
        unfold conicPt; dsimp only
        rw [Int.natCast_emod, Int.natCast_mul, Int.natCast_mul, Int.emod_emod]
        rfl
      rw [Int.sub_emod, Int.mul_emod D, hy, ← Int.mul_emod]
      have hre : D * ((2 * (↑t : Int)) * (↑inv : Int)) = (2 * (↑t : Int)) * (D * (↑inv : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm D, Int.mul_assoc]
      rw [hre, Int.mul_emod, hDinv, Int.mul_one, Int.emod_emod, Int.sub_self, Int.zero_emod]
  have hconic_all : ∀ P ∈ conicOval p d,
      InAG2 p P ∧
      (((↑P.1 : Int) * (↑P.1 : Int) - (↑d : Int) * ((↑P.2 : Int) * (↑P.2 : Int))) - 1) % (↑p : Int) = 0 := by
    intro P hP
    unfold conicOval at hP
    rcases List.mem_cons.mp hP with rfl | hmem
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      have h1 : (↑(p - 1) : Int) = (↑p : Int) - 1 := by omega
      rw [h1]
      have hid : (((↑p : Int) - 1) * ((↑p : Int) - 1) - (↑d : Int) * ((↑(0 : Nat) : Int) * (↑(0 : Nat) : Int))) - 1 =
          (↑p : Int) * ((↑p : Int) - 2) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]; simp; omega
      rw [hid, Int.mul_emod_right]
    · rcases List.mem_map.mp hmem with ⟨t, _ht, rfl⟩
      refine ⟨⟨Nat.mod_lt _ hpos, Nat.mod_lt _ hpos⟩, ?_⟩
      rcases hD_prop t with ⟨hD_nz, hDx, hDy⟩
      let D : Int := 1 - (↑d : Int) * ((↑t : Int) * (↑t : Int))
      let x : Int := ↑(conicPt p d t).1
      let y : Int := ↑(conicPt p d t).2
      let A : Int := 1 + (↑d : Int) * ((↑t : Int) * (↑t : Int))
      let B : Int := 2 * (↑t : Int)
      have hDx_eq : (D * x) % (↑p : Int) = A % (↑p : Int) := by
        have hsub : (D * x - A) % (↑p : Int) = 0 := hDx
        have h1 : ((D * x - A) + A) % (↑p : Int) = A % (↑p : Int) := by
          rw [Int.add_emod, hsub, Int.zero_add, Int.emod_emod]
        have h2 : (D * x - A) + A = D * x := by omega
        rw [h2] at h1; exact h1
      have hDy_eq : (D * y) % (↑p : Int) = B % (↑p : Int) := by
        have hsub : (D * y - B) % (↑p : Int) = 0 := hDy
        have h1 : ((D * y - B) + B) % (↑p : Int) = B % (↑p : Int) := by
          rw [Int.add_emod, hsub, Int.zero_add, Int.emod_emod]
        have h2 : (D * y - B) + B = D * y := by omega
        rw [h2] at h1; exact h1
      have hmul : ((D * D) * ((x * x - (↑d : Int) * (y * y)) - 1)) % (↑p : Int) = 0 := by
        have hid1 : (D * D) * ((x * x - (↑d : Int) * (y * y)) - 1) =
            (D * x) * (D * x) - (↑d : Int) * ((D * y) * (D * y)) - D * D := by
          rw [Int.mul_sub, Int.mul_sub, Int.mul_one]
          have t1 : (D * D) * (x * x) = (D * x) * (D * x) := int_sq_mul_sq D x
          have t2 : (D * D) * ((↑d : Int) * (y * y)) = (↑d : Int) * ((D * y) * (D * y)) := by
            rw [← Int.mul_assoc, Int.mul_comm (D * D) (↑d : Int), Int.mul_assoc, int_sq_mul_sq D y]
          rw [t1, t2]
        have hid2 : A * A - (↑d : Int) * (B * B) - D * D = 0 := by
          let u : Int := (↑d : Int) * ((↑t : Int) * (↑t : Int))
          have hA : A = 1 + u := rfl
          have hD : D = 1 - u := rfl
          have hB2 : (↑d : Int) * (B * B) = 4 * u := by
            dsimp only [B, u]
            have h1 : (2 * (↑t : Int)) * (2 * (↑t : Int)) = 4 * ((↑t : Int) * (↑t : Int)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (↑t : Int) 2, Int.mul_comm (↑t : Int) 2,
                  Int.mul_assoc, ← Int.mul_assoc]; omega
            rw [h1, ← Int.mul_assoc, Int.mul_comm (↑d : Int) 4, Int.mul_assoc]
          rw [hA, hD, hB2]
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
          omega
        have h1 : ((D * x) * (D * x)) % (↑p : Int) = (A * A) % (↑p : Int) := by
          rw [Int.mul_emod, hDx_eq, ← Int.mul_emod]
        have h2 : ((↑d : Int) * ((D * y) * (D * y))) % (↑p : Int) = ((↑d : Int) * (B * B)) % (↑p : Int) := by
          rw [Int.mul_emod (↑d : Int), Int.mul_emod (D * y), hDy_eq, ← Int.mul_emod B, ← Int.mul_emod (↑d : Int)]
        rw [hid1, Int.sub_emod, Int.sub_emod ((D * x) * _), h1, h2,
            ← Int.sub_emod (A * A), ← Int.sub_emod (A * A - _), hid2, Int.zero_emod]
      rcases prime_int_dvd_mul hp hmul with hDD | hC
      · rcases prime_int_dvd_mul hp hDD with hD0 | hD0
        · exact absurd hD0 hD_nz
        · exact absurd hD0 hD_nz
      · exact hC
  have hnodup : (conicOval p d).Nodup := by
    unfold conicOval
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨t, _ht, heq⟩
      rcases hD_prop t with ⟨_hD_nz, hDx, _hDy⟩
      let D : Int := 1 - (↑d : Int) * ((↑t : Int) * (↑t : Int))
      have hx1 : (conicPt p d t).1 = p - 1 := congrArg Prod.fst heq
      rw [hx1] at hDx
      have h2m : (2 : Int) % (↑p : Int) = 0 := by
        have hDxp : (D * ((↑(p - 1) : Int) + 1) - 2) % (↑p : Int) = 0 := by
          have hid : D * ((↑(p - 1) : Int) + 1) - 2 =
              D * (↑(p - 1) : Int) - (1 + (↑d : Int) * ((↑t : Int) * (↑t : Int))) := by
            rw [Int.mul_add, Int.mul_one]; dsimp only [D]; omega
          rw [hid]; exact hDx
        have hp1 : (↑(p - 1) : Int) + 1 = (↑p : Int) := by omega
        rw [hp1] at hDxp
        have h2eq : (D * (↑p : Int) - (D * (↑p : Int) - 2)) % (↑p : Int) = (2 : Int) % (↑p : Int) := by
          congr 1; omega
        rw [Int.sub_emod, Int.mul_emod_left, hDxp] at h2eq
        simp at h2eq
        exact h2eq.symm
      exact h2nz h2m
    · refine nodup_map_on ?_ List.nodup_range
      intro t1 ht1 t2 ht2 heq
      have ht1_lt : t1 < p := List.mem_range.mp ht1
      have ht2_lt : t2 < p := List.mem_range.mp ht2
      have hrel : ∀ t : Nat,
          ((↑(conicPt p d t).2 : Int) - (↑t : Int) * ((↑(conicPt p d t).1 : Int) + 1)) % (↑p : Int) = 0 ∧
          ((↑(conicPt p d t).1 : Int) + 1) % (↑p : Int) ≠ 0 := by
        intro t
        rcases hD_prop t with ⟨hD_nz, hDx, hDy⟩
        let D : Int := 1 - (↑d : Int) * ((↑t : Int) * (↑t : Int))
        let x : Int := ↑(conicPt p d t).1
        let y : Int := ↑(conicPt p d t).2
        have hDx2 : (D * (x + 1) - 2) % (↑p : Int) = 0 := by
          have hid : D * (x + 1) - 2 = D * x - (1 + (↑d : Int) * ((↑t : Int) * (↑t : Int))) := by
            rw [Int.mul_add, Int.mul_one]; dsimp only [D]; omega
          rw [hid]; exact hDx
        constructor
        · have hmul : (D * (y - (↑t : Int) * (x + 1))) % (↑p : Int) = 0 := by
            have hid : D * (y - (↑t : Int) * (x + 1)) =
                (D * y - 2 * (↑t : Int)) - (↑t : Int) * (D * (x + 1) - 2) := by
              rw [Int.mul_sub, Int.mul_sub, ← Int.mul_assoc D (↑t : Int),
                  Int.mul_comm D (↑t : Int), Int.mul_assoc, Int.mul_comm (↑t : Int) 2]
              omega
            rw [hid, Int.sub_emod, hDy, Int.mul_emod, hDx2, Int.mul_zero, Int.zero_emod]; simp
          rcases prime_int_dvd_mul hp hmul with hD0 | hr
          · exact absurd hD0 hD_nz
          · exact hr
        · intro hx0
          have h20 : (2 : Int) % (↑p : Int) = 0 := by
            have h2eq : (D * (x + 1) - (D * (x + 1) - 2)) % (↑p : Int) = (2 : Int) % (↑p : Int) := by
              congr 1; omega
            rw [Int.sub_emod, Int.mul_emod D, hx0, Int.mul_zero, Int.zero_emod, hDx2] at h2eq
            simp at h2eq
            exact h2eq.symm
          exact h2nz h20
      rcases hrel t1 with ⟨hr1, hx1_nz⟩
      rcases hrel t2 with ⟨hr2, _⟩
      rw [← heq] at hr2
      have hdiff : (((↑t2 : Int) - (↑t1 : Int)) * ((↑(conicPt p d t1).1 : Int) + 1)) % (↑p : Int) = 0 := by
        have hid : ((↑t2 : Int) - (↑t1 : Int)) * ((↑(conicPt p d t1).1 : Int) + 1) =
            ((↑(conicPt p d t1).2 : Int) - (↑t1 : Int) * ((↑(conicPt p d t1).1 : Int) + 1)) -
            ((↑(conicPt p d t1).2 : Int) - (↑t2 : Int) * ((↑(conicPt p d t1).1 : Int) + 1)) := by
          rw [Int.sub_mul]; omega
        rw [hid, Int.sub_emod, hr1, hr2]; simp
      rcases prime_int_dvd_mul hp hdiff with ht_eq | hx0
      · exact (int_sub_mod_zero_eq_nat ht2_lt ht1_lt ht_eq).symm
      · exact absurd hx0 hx1_nz
  refine ⟨conicOval p d, ⟨hnodup, fun P hP => (hconic_all P hP).1, ?_⟩, ?_⟩
  · intro P hP Q hQ R hR hPQ hPR hQR
    exact conic_no_three_collinear hp hd_lt hd_nqr
      (hconic_all P hP).1 (hconic_all Q hQ).1 (hconic_all R hR).1
      (hconic_all P hP).2 (hconic_all Q hQ).2 (hconic_all R hR).2
      hPQ hPR hQR
  · simp [conicOval]

/-- Canonical direction (`0..p-1` = slope, `p` = vertical) from `O` to `Q` in `AG(2, p)`. -/
def dirAG2 (p : Nat) (O Q : Pt) : Nat :=
  if Q.1 = O.1 then p
  else (modSub p Q.2 O.2 * modInv p (modSub p Q.1 O.1)) % p

/-- Boolean incidence of `Q` on the line through `O` in direction `dir ∈ {0, ..., p}`. -/
def onDirLineBool (p : Nat) (O : Pt) (dir : Nat) (Q : Pt) : Bool :=
  if dir == p then Q.1 == O.1
  else modSub p Q.2 O.2 == (dir * modSub p Q.1 O.1) % p

theorem onDirLineBool_self {p : Nat} (hp : 0 < p) (O : Pt) (dir : Nat) :
    onDirLineBool p O dir O = true := by
  unfold onDirLineBool
  by_cases hdp : dir = p
  · simp [hdp]
  · simp only [beq_iff_eq, hdp, ↓reduceIte]
    have h0 : modSub p O.1 O.1 = 0 := (modSub_eq_zero_iff hp).mpr rfl
    have h1 : modSub p O.2 O.2 = 0 := (modSub_eq_zero_iff hp).mpr rfl
    rw [h0, h1, Nat.mul_zero, Nat.zero_mod]

theorem dirAG2_lt {p : Nat} (hp : 0 < p) (O Q : Pt) : dirAG2 p O Q < p + 1 := by
  unfold dirAG2
  split
  · omega
  · have := Nat.mod_lt (modSub p Q.2 O.2 * modInv p (modSub p Q.1 O.1)) hp
    omega

theorem onDirLineBool_iff_dirAG2 {p : Nat} (hp : IsPrime p) {O Q : Pt}
    (hO : InAG2 p O) (hQ : InAG2 p Q) (hne : Q ≠ O) {dir : Nat} (hdir : dir < p + 1) :
    onDirLineBool p O dir Q = true ↔ dirAG2 p O Q = dir := by
  have hpos : 0 < p := isPrime_pos hp
  unfold onDirLineBool dirAG2
  by_cases hx : Q.1 = O.1
  · simp only [hx, ↓reduceIte]
    by_cases hdp : dir = p
    · simp [hdp]
    · simp only [beq_iff_eq, hdp, ↓reduceIte]
      have h0 : modSub p O.1 O.1 = 0 := (modSub_eq_zero_iff hpos).mpr rfl
      rw [h0, Nat.mul_zero, Nat.zero_mod]
      constructor
      · intro hdy
        have hy : Q.2 % p = O.2 % p := (modSub_eq_zero_iff hpos).mp hdy
        rw [Nat.mod_eq_of_lt hQ.2, Nat.mod_eq_of_lt hO.2] at hy
        exact absurd (Prod.ext hx hy) hne
      · intro hpeq; exact absurd hpeq.symm hdp
  · simp only [hx, ↓reduceIte]
    have hdx_nz : modSub p Q.1 O.1 ≠ 0 := by
      intro h0
      have hm := (modSub_eq_zero_iff hpos).mp h0
      rw [Nat.mod_eq_of_lt hQ.1, Nat.mod_eq_of_lt hO.1] at hm
      exact hx hm
    have hdx_lt : modSub p Q.1 O.1 < p := modSub_lt hpos
    have hcop : Nat.gcd (modSub p Q.1 O.1) p = 1 :=
      coprime_of_prime_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
    have hinv := mul_modInv_eq_one hp.1 hcop
    by_cases hdp : dir = p
    · simp only [hdp, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
      constructor
      · intro h; exact absurd h hx
      · intro h; have := Nat.mod_lt (modSub p Q.2 O.2 * modInv p (modSub p Q.1 O.1)) hpos; omega
    · simp only [beq_iff_eq, hdp, ↓reduceIte]
      have hdir_lt : dir < p := by omega
      constructor
      · intro heq
        rw [heq]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
            Nat.mul_mod dir, hinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hdir_lt]
      · intro heq
        rw [← heq]
        have hdy_lt : modSub p Q.2 O.2 < p := modSub_lt hpos
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
            Nat.mul_comm (modInv p (modSub p Q.1 O.1)) (modSub p Q.1 O.1),
            Nat.mul_mod (modSub p Q.2 O.2), hinv, Nat.mul_one, Nat.mod_mod,
            Nat.mod_eq_of_lt hdy_lt]

theorem collinear_of_onDirLine {p : Nat} (hp : IsPrime p) {O Q1 Q2 : Pt}
    (hO : InAG2 p O) (_h1 : InAG2 p Q1) (_h2 : InAG2 p Q2) {dir : Nat} (hdir : dir < p + 1)
    (ho1 : onDirLineBool p O dir Q1 = true) (ho2 : onDirLineBool p O dir Q2 = true) :
    CollinearMod p O Q1 Q2 := by
  have hpos : 0 < p := isPrime_pos hp
  unfold onDirLineBool at ho1 ho2
  by_cases hdp : dir = p
  · simp only [hdp, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at ho1 ho2
    refine ⟨1, 0, O.1, hp.1, hpos, hO.1, Or.inl (by omega), ?_, ?_, ?_⟩
    · unfold OnLineMod; simp [Nat.mod_eq_of_lt hO.1]
    · unfold OnLineMod; simp [ho1, Nat.mod_eq_of_lt hO.1]
    · unfold OnLineMod; simp [ho2, Nat.mod_eq_of_lt hO.1]
  · simp only [beq_iff_eq, hdp, ↓reduceIte] at ho1 ho2
    have hdir_lt : dir < p := by omega
    let a := modNeg p dir
    let c := (a * O.1 + O.2) % p
    have ha_lt : a < p := modNeg_lt hpos
    have hc_lt : c < p := Nat.mod_lt _ hpos
    have hOn : ∀ Q : Pt, modSub p Q.2 O.2 = (dir * modSub p Q.1 O.1) % p →
        OnLineMod p a 1 c Q := by
      intro Q hQ
      unfold OnLineMod
      simp only [Nat.one_mul, c, Nat.mod_mod]
      have hQ2 : Q.2 % p = (O.2 + modSub p Q.2 O.2) % p := (add_modSub_cancel hpos).symm
      have hQ1 : Q.1 % p = (O.1 + modSub p Q.1 O.1) % p := (add_modSub_cancel hpos).symm
      have ha_dir : (a + dir) % p = 0 := by rw [Nat.add_comm]; exact add_modNeg hpos
      have hLHS : (a * Q.1 + Q.2) % p =
          (a * (O.1 + modSub p Q.1 O.1) + (O.2 + dir * modSub p Q.1 O.1)) % p := by
        rw [Nat.add_mod, Nat.mul_mod a Q.1, hQ1, ← Nat.mul_mod, hQ2,
            Nat.add_mod O.2, hQ, Nat.mod_mod, ← Nat.add_mod O.2, ← Nat.add_mod]
      rw [hLHS]
      have hre : a * (O.1 + modSub p Q.1 O.1) + (O.2 + dir * modSub p Q.1 O.1) =
          (a * O.1 + O.2) + (a + dir) * modSub p Q.1 O.1 := by
        rw [Nat.mul_add, Nat.add_mul]; omega
      rw [hre, Nat.add_mod, Nat.mul_mod (a + dir), ha_dir, Nat.zero_mul, Nat.zero_mod,
          Nat.add_zero, Nat.mod_mod]
    refine ⟨a, 1, c, ha_lt, hp.1, hc_lt, Or.inr (by omega), ?_, hOn Q1 ho1, hOn Q2 ho2⟩
    unfold OnLineMod; simp [c]

theorem onDirLineBool_symm {p : Nat} (hp : IsPrime p) {A B Q : Pt}
    {dir : Nat} (_hdir : dir < p + 1) (hAB : onDirLineBool p A dir B = true) :
    onDirLineBool p A dir Q = onDirLineBool p B dir Q := by
  have hpos : 0 < p := isPrime_pos hp
  unfold onDirLineBool at hAB ⊢
  by_cases hdp : dir = p
  · simp only [hdp, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hAB ⊢
    rw [hAB]
  · simp only [beq_iff_eq, hdp, ↓reduceIte] at hAB ⊢
    have hsub_add : ∀ u v w : Nat, (modSub p u v + modSub p v w) % p = modSub p u w := by
      intro u v w
      have h1 : (w + (modSub p u v + modSub p v w)) % p = u % p := by
        have hre : w + (modSub p u v + modSub p v w) = (w + modSub p v w) + modSub p u v := by omega
        rw [hre, Nat.add_mod, add_modSub_cancel hpos, ← Nat.add_mod, add_modSub_cancel hpos]
      have h2 : (w + modSub p u w) % p = u % p := add_modSub_cancel hpos
      have hdiff : ((↑((modSub p u v + modSub p v w) % p) : Int) - (↑(modSub p u w) : Int)) % (↑p : Int) = 0 := by
        have hm1 : (↑((w + (modSub p u v + modSub p v w)) % p) : Int) =
            (↑((w + modSub p u w) % p) : Int) := by rw [h1, h2]
        rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_add w, Int.natCast_add w] at hm1
        have hs : (((↑w : Int) + (↑(modSub p u v + modSub p v w) : Int)) -
            ((↑w : Int) + (↑(modSub p u w) : Int))) % (↑p : Int) = 0 := by
          rw [Int.sub_emod, hm1]; simp
        have hcancel : ((↑w : Int) + (↑(modSub p u v + modSub p v w) : Int)) -
            ((↑w : Int) + (↑(modSub p u w) : Int)) =
            (↑(modSub p u v + modSub p v w) : Int) - (↑(modSub p u w) : Int) := by omega
        rw [hcancel] at hs
        rw [Int.sub_emod, Int.natCast_emod, Int.emod_emod, ← Int.sub_emod]
        exact hs
      exact int_sub_mod_zero_eq_nat (Nat.mod_lt _ hpos) (modSub_lt hpos) hdiff
    have hY : modSub p Q.2 A.2 = (modSub p Q.2 B.2 + modSub p B.2 A.2) % p := (hsub_add Q.2 B.2 A.2).symm
    have hX : modSub p Q.1 A.1 = (modSub p Q.1 B.1 + modSub p B.1 A.1) % p := (hsub_add Q.1 B.1 A.1).symm
    have hRHS : (dir * modSub p Q.1 A.1) % p =
        ((dir * modSub p Q.1 B.1) % p + modSub p B.2 A.2) % p := by
      rw [hX, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod, ← hAB]
    have hiff : (modSub p Q.2 A.2 = (dir * modSub p Q.1 A.1) % p) ↔
        (modSub p Q.2 B.2 = (dir * modSub p Q.1 B.1) % p) := by
      rw [hY, hRHS]
      constructor
      · intro heq
        have hdiff : ((↑(modSub p Q.2 B.2) : Int) - (↑((dir * modSub p Q.1 B.1) % p) : Int)) % (↑p : Int) = 0 := by
          have hm : (↑((modSub p Q.2 B.2 + modSub p B.2 A.2) % p) : Int) =
              (↑(((dir * modSub p Q.1 B.1) % p + modSub p B.2 A.2) % p) : Int) := by rw [heq]
          rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_add, Int.natCast_add] at hm
          have hs : (((↑(modSub p Q.2 B.2) : Int) + (↑(modSub p B.2 A.2) : Int)) -
              ((↑((dir * modSub p Q.1 B.1) % p) : Int) + (↑(modSub p B.2 A.2) : Int))) % (↑p : Int) = 0 := by
            rw [Int.sub_emod, hm]; simp
          have hcancel : ((↑(modSub p Q.2 B.2) : Int) + (↑(modSub p B.2 A.2) : Int)) -
              ((↑((dir * modSub p Q.1 B.1) % p) : Int) + (↑(modSub p B.2 A.2) : Int)) =
              (↑(modSub p Q.2 B.2) : Int) - (↑((dir * modSub p Q.1 B.1) % p) : Int) := by omega
          rw [hcancel] at hs; exact hs
        exact int_sub_mod_zero_eq_nat (modSub_lt hpos) (Nat.mod_lt _ hpos) hdiff
      · intro heq; rw [heq]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact hiff)

/-- Points of `K` lying on the line through `O` in direction `dir`. -/
def lineHits (p : Nat) (K : List Pt) (O : Pt) (dir : Nat) : List Pt :=
  K.filter (onDirLineBool p O dir)

/-- Number of tangent lines (`|ℓ ∩ K| = 1`) through `O`. -/
def tangentsThrough (p : Nat) (K : List Pt) (O : Pt) : Nat :=
  ((List.range (p + 1)).filter (fun dir => (lineHits p K O dir).length == 1)).length

/-- Number of secant lines (`|ℓ ∩ K| = 2`) through `O`. -/
def secantsThrough (p : Nat) (K : List Pt) (O : Pt) : Nat :=
  ((List.range (p + 1)).filter (fun dir => (lineHits p K O dir).length == 2)).length

/-- Partition identity: summing sizes of fibers over a nodup domain equals the list length. -/
theorem listSum_filter_partition {α β : Type} [DecidableEq β]
    (D : List β) (hD : D.Nodup) (L : List α) (f : α → β) (hf : ∀ x ∈ L, f x ∈ D) :
    listSum (D.map (fun d => (L.filter (fun x => f x == d)).length)) = L.length := by
  induction L with
  | nil =>
    simp only [List.filter_nil, List.length_nil]
    have : listSum (D.map (fun _ => (0 : Nat))) = D.length * 0 := listSum_map_const D 0
    omega
  | cons a t ih =>
    have ha : f a ∈ D := hf a (List.mem_cons_self ..)
    have hrec := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    have hstep : ∀ d : β,
        ((a :: t).filter (fun x => f x == d)).length =
        (if f a == d then 1 else 0) + (t.filter (fun x => f x == d)).length := by
      intro d
      simp only [List.filter_cons]
      cases hfa : (f a == d) <;> simp [Nat.add_comm]
    have hmap : D.map (fun d => ((a :: t).filter (fun x => f x == d)).length) =
        D.map (fun d => (if f a == d then 1 else 0) + (t.filter (fun x => f x == d)).length) := by
      congr 1; funext d; exact hstep d
    rw [hmap, listSum_map_add, hrec]
    have hind : listSum (D.map (fun d => if f a == d then 1 else 0)) = 1 := by
      have hperm := List.perm_cons_erase ha
      have hnd' : (f a :: D.erase (f a)).Nodup := hperm.nodup_iff.mp hD
      have hnot : f a ∉ D.erase (f a) := (List.nodup_cons.mp hnd').1
      rw [listSum_perm (hperm.map _), List.map_cons, listSum_cons]
      have h0 : ∀ d ∈ D.erase (f a), (if f a == d then 1 else 0) = 0 := by
        intro d hd
        have hne : f a ≠ d := fun h => hnot (h ▸ hd)
        simp [hne]
      have hzero : listSum ((D.erase (f a)).map (fun d => if f a == d then 1 else 0)) = 0 := by
        have hle := listSum_map_le (D.erase (f a)) (fun d => if f a == d then 1 else 0) (fun _ => 0)
          (fun d hd => by rw [h0 d hd]; omega)
        have hc := listSum_map_const (D.erase (f a)) 0
        omega
      rw [beq_self_eq_true]; simp only [↓reduceIte]; rw [hzero, Nat.add_zero]
    rw [hind, List.length_cons, Nat.add_comm]

/-- For a list of values `f(d) ∈ {0, 1, 2}`, its sum equals `#{f=1} + 2 * #{f=2}`. -/
theorem listSum_012 {α : Type} (D : List α) (f : α → Nat) (hb : ∀ d ∈ D, f d ≤ 2) :
    listSum (D.map f) =
      (D.filter (fun d => f d == 1)).length + 2 * (D.filter (fun d => f d == 2)).length := by
  induction D with
  | nil => simp [listSum_nil]
  | cons a t ih =>
    have ha := hb a (List.mem_cons_self ..)
    have hrec := ih (fun d hd => hb d (List.mem_cons_of_mem a hd))
    simp only [List.map_cons, listSum_cons, List.filter_cons]
    have hcases : f a = 0 ∨ f a = 1 ∨ f a = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · simp [h0, hrec]
    · simp [h1, hrec]; omega
    · simp [h2, hrec]; omega

/-- Any line through any point `O` meets an arc `K` in at most 2 points. -/
theorem arc_lineHits_le_two {p : Nat} (hp : IsPrime p) {K : List Pt} (hK : IsArcAG2 p K)
    {O : Pt} (_hO : InAG2 p O) {dir : Nat} (hdir : dir < p + 1) :
    (lineHits p K O dir).length ≤ 2 := by
  by_cases hle : (lineHits p K O dir).length ≤ 2
  · exact hle
  · exfalso
    have hnd : (lineHits p K O dir).Nodup := hK.1.filter _
    match hL : lineHits p K O dir with
    | [] => simp [hL] at hle
    | [_] => simp [hL] at hle
    | [_, _] => simp [hL] at hle
    | P1 :: P2 :: P3 :: _ =>
      have hm1 : P1 ∈ lineHits p K O dir := by rw [hL]; exact List.mem_cons_self ..
      have hm2 : P2 ∈ lineHits p K O dir := by rw [hL]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have hm3 : P3 ∈ lineHits p K O dir := by rw [hL]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rw [hL] at hnd
      have h12 : P1 ≠ P2 := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
      have h13 : P1 ≠ P3 := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h23 : P2 ≠ P3 := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (h ▸ List.mem_cons_self ..)
      have hf1 := List.mem_filter.mp hm1
      have hf2 := List.mem_filter.mp hm2
      have hf3 := List.mem_filter.mp hm3
      have h12_on : onDirLineBool p P1 dir P2 = true := by
        rw [← onDirLineBool_symm hp hdir hf1.2]; exact hf2.2
      have h13_on : onDirLineBool p P1 dir P3 = true := by
        rw [← onDirLineBool_symm hp hdir hf1.2]; exact hf3.2
      have hcol : CollinearMod p P1 P2 P3 :=
        collinear_of_onDirLine hp (hK.2.1 P1 hf1.1) (hK.2.1 P2 hf2.1) (hK.2.1 P3 hf3.1) hdir h12_on h13_on
      exact hK.2.2 P1 hf1.1 P2 hf2.1 P3 hf3.1 h12 h13 h23 hcol

/-- For an interior point `A ∈ K` of an arc `K`, every line through `A` hits `K` in 1 or 2 points,
    and `secantsThrough p K A = K.length - 1`, `tangentsThrough p K A + secantsThrough p K A = p + 1`. -/
theorem arc_interior_line_counts {p : Nat} (hp : IsPrime p) {K : List Pt} (hK : IsArcAG2 p K)
    {A : Pt} (hA : A ∈ K) :
    secantsThrough p K A = K.length - 1 ∧
    tangentsThrough p K A + secantsThrough p K A = p + 1 := by
  have hpos : 0 < p := isPrime_pos hp
  have hA_in : InAG2 p A := hK.2.1 A hA
  let K' := K.erase A
  have hperm : K.Perm (A :: K') := List.perm_cons_erase hA
  have hnd' : (A :: K').Nodup := hperm.nodup_iff.mp hK.1
  have hA_not : A ∉ K' := (List.nodup_cons.mp hnd').1
  have hlenK' : K'.length = K.length - 1 := by
    have := hperm.length_eq; simp only [List.length_cons] at this; omega
  have hhit_eq : ∀ dir < p + 1,
      (lineHits p K A dir).length = 1 + (K'.filter (fun Q => dirAG2 p A Q == dir)).length := by
    intro dir hdir
    have hfp := (hperm.filter (onDirLineBool p A dir)).length_eq
    change (lineHits p K A dir).length = ((A :: K').filter (onDirLineBool p A dir)).length at hfp
    rw [hfp, List.filter_cons, onDirLineBool_self hpos A dir]
    simp only [↓reduceIte, List.length_cons]
    have hfilt : K'.filter (onDirLineBool p A dir) = K'.filter (fun Q => dirAG2 p A Q == dir) := by
      refine List.filter_congr (fun Q hQ => ?_)
      have hQ_K : Q ∈ K := hperm.symm.subset (List.mem_cons_of_mem A hQ)
      have hne : Q ≠ A := fun h => hA_not (h ▸ hQ)
      have hiff := onDirLineBool_iff_dirAG2 hp hA_in (hK.2.1 Q hQ_K) hne hdir
      by_cases hb : onDirLineBool p A dir Q = true
      · rw [hb]; symm; exact beq_iff_eq.mpr (hiff.mp hb)
      · have hne_d : dirAG2 p A Q ≠ dir := fun h => hb (hiff.mpr h)
        have hbf : onDirLineBool p A dir Q = false := by cases h : onDirLineBool p A dir Q <;> simp_all
        rw [hbf]; simp [hne_d]
    rw [hfilt, Nat.add_comm]
  have hsum_part : listSum ((List.range (p + 1)).map (fun dir => (K'.filter (fun Q => dirAG2 p A Q == dir)).length)) =
      K'.length := by
    refine listSum_filter_partition (List.range (p + 1)) List.nodup_range K' (dirAG2 p A) ?_
    intro Q _hQ; exact List.mem_range.mpr (dirAG2_lt hpos A Q)
  have hsum_hits : listSum ((List.range (p + 1)).map (fun dir => (lineHits p K A dir).length)) =
      (p + 1) + K'.length := by
    have hmap : (List.range (p + 1)).map (fun dir => (lineHits p K A dir).length) =
        (List.range (p + 1)).map (fun dir => 1 + (K'.filter (fun Q => dirAG2 p A Q == dir)).length) := by
      refine List.map_congr_left (fun dir hdir => hhit_eq dir (List.mem_range.mp hdir))
    rw [hmap, listSum_map_add, listSum_map_const, List.length_range, Nat.mul_one, hsum_part]
  have h012 := listSum_012 (List.range (p + 1)) (fun dir => (lineHits p K A dir).length)
    (fun dir hdir => arc_lineHits_le_two hp hK hA_in (List.mem_range.mp hdir))
  have hge1 : ∀ dir ∈ List.range (p + 1), 1 ≤ (lineHits p K A dir).length := by
    intro dir hdir; rw [hhit_eq dir (List.mem_range.mp hdir)]; omega
  have htot : tangentsThrough p K A + secantsThrough p K A = p + 1 := by
    have haux : ∀ D : List Nat, (∀ d ∈ D, 1 ≤ (lineHits p K A d).length ∧ (lineHits p K A d).length ≤ 2) →
        (D.filter (fun d => (lineHits p K A d).length == 1)).length +
        (D.filter (fun d => (lineHits p K A d).length == 2)).length = D.length := by
      intro D hD
      induction D with
      | nil => simp
      | cons d t ih =>
        have hd := hD d (List.mem_cons_self ..)
        have ht := ih (fun x hx => hD x (List.mem_cons_of_mem d hx))
        simp only [List.filter_cons, List.length_cons]
        have h12 : (lineHits p K A d).length = 1 ∨ (lineHits p K A d).length = 2 := by omega
        rcases h12 with h1 | h2
        · simp [h1]; omega
        · simp [h2]; omega
    have hr := haux (List.range (p + 1)) (fun d hd => ⟨hge1 d hd, arc_lineHits_le_two hp hK hA_in (List.mem_range.mp hd)⟩)
    rw [List.length_range] at hr
    exact hr
  unfold tangentsThrough secantsThrough at htot ⊢
  rw [hsum_hits] at h012
  omega

/-- For an exterior point `Y ∉ K` of an arc `K`, `tangentsThrough + 2 * secantsThrough = |K|`. -/
theorem arc_exterior_line_equation {p : Nat} (hp : IsPrime p) {K : List Pt} (hK : IsArcAG2 p K)
    {Y : Pt} (hY : InAG2 p Y) (hY_not : Y ∉ K) :
    tangentsThrough p K Y + 2 * secantsThrough p K Y = K.length := by
  have hpos : 0 < p := isPrime_pos hp
  have hhit_eq : ∀ dir < p + 1,
      lineHits p K Y dir = K.filter (fun Q => dirAG2 p Y Q == dir) := by
    intro dir hdir
    refine List.filter_congr (fun Q hQ => ?_)
    have hne : Q ≠ Y := fun h => hY_not (h ▸ hQ)
    have hiff := onDirLineBool_iff_dirAG2 hp hY (hK.2.1 Q hQ) hne hdir
    by_cases hb : onDirLineBool p Y dir Q = true
    · rw [hb]; symm; exact beq_iff_eq.mpr (hiff.mp hb)
    · have hne_d : dirAG2 p Y Q ≠ dir := fun h => hb (hiff.mpr h)
      have hbf : onDirLineBool p Y dir Q = false := by cases h : onDirLineBool p Y dir Q <;> simp_all
      rw [hbf]; simp [hne_d]
  have hsum_part : listSum ((List.range (p + 1)).map (fun dir => (lineHits p K Y dir).length)) = K.length := by
    have hmap : (List.range (p + 1)).map (fun dir => (lineHits p K Y dir).length) =
        (List.range (p + 1)).map (fun dir => (K.filter (fun Q => dirAG2 p Y Q == dir)).length) := by
      refine List.map_congr_left (fun dir hdir => by rw [hhit_eq dir (List.mem_range.mp hdir)])
    rw [hmap]
    refine listSum_filter_partition (List.range (p + 1)) List.nodup_range K (dirAG2 p Y) ?_
    intro Q _hQ; exact List.mem_range.mpr (dirAG2_lt hpos Y Q)
  have h012 := listSum_012 (List.range (p + 1)) (fun dir => (lineHits p K Y dir).length)
    (fun dir hdir => arc_lineHits_le_two hp hK hY (List.mem_range.mp hdir))
  rw [hsum_part] at h012
  exact h012.symm

/-- Canonical full point list of `AG(2, p)` of length `p * p`. -/
def ag2Points (p : Nat) : List Pt :=
  (List.range p).flatMap (fun x => (List.range p).map (fun y => (x, y)))

theorem ag2Points_length (p : Nat) : (ag2Points p).length = p * p := by
  unfold ag2Points
  have haux : ∀ l : List Nat, (l.flatMap (fun x => (List.range p).map (fun y => (x, y)))).length =
      l.length * p := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
                 ih, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [haux, List.length_range]

theorem ag2Points_nodup (p : Nat) : (ag2Points p).Nodup := by
  unfold ag2Points
  have haux : ∀ l : List Nat, l.Nodup →
      (l.flatMap (fun x => (List.range p).map (fun y => (x, y)))).Nodup := by
    intro l hl
    induction l with
    | nil => exact List.nodup_nil
    | cons a t ih =>
      have ha_not : a ∉ t := (List.nodup_cons.mp hl).1
      have ht_nd : t.Nodup := (List.nodup_cons.mp hl).2
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_, ih ht_nd, ?_⟩
      · exact nodup_map_on (fun x _ y _ h => congrArg Prod.snd h) List.nodup_range
      · intro P hP1 Q hP2 hPQ
        subst hPQ
        rcases List.mem_map.mp hP1 with ⟨y, _, rfl⟩
        rcases List.mem_flatMap.mp hP2 with ⟨x, hx, hxy⟩
        rcases List.mem_map.mp hxy with ⟨y', _, heq⟩
        have hxa : x = a := congrArg Prod.fst heq
        exact ha_not (hxa ▸ hx)
  exact haux (List.range p) List.nodup_range

theorem mem_ag2Points {p : Nat} {P : Pt} : P ∈ ag2Points p ↔ InAG2 p P := by
  unfold ag2Points InAG2
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨hx, hy⟩
  · intro ⟨h1, h2⟩; exact ⟨P.1, h1, P.2, h2, rfl⟩

/-- **Upper bound for ALL odd primes `p`**: Every arc `K ⊆ AG(2, p)` has `|K| ≤ p + 1`. -/
theorem arc_card_le_p_plus_one_all_odd_primes {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p)
    {K : List Pt} (hK : IsArcAG2 p K) : K.length ≤ p + 1 := by
  by_cases hle : K.length ≤ p + 1
  · exact hle
  · exfalso
    have hpos : 0 < p := isPrime_pos hp
    have hodd := odd_prime_mod_two hp h3
    cases hKeq : K with
    | nil => simp [hKeq] at hle
    | cons A0 rest =>
      have hA0 : A0 ∈ K := by rw [hKeq]; exact List.mem_cons_self ..
      have hc0 := arc_interior_line_counts hp hK hA0
      have hK_eq : K.length = p + 2 := by omega
      -- Since `p ≥ 3`, `p + 2 < p * p`, so an exterior point `Y ∈ AG(2, p) \ K` exists
      have hlt_plane : K.length < (ag2Points p).length := by
        rw [ag2Points_length, hK_eq]
        have h3p : 3 * p ≤ p * p := Nat.mul_le_mul_right p h3
        omega
      rcases exists_not_mem_of_nodup_lt (ag2Points_nodup p) hlt_plane with ⟨Y, hY_in, hY_not⟩
      have hY : InAG2 p Y := mem_ag2Points.mp hY_in
      -- Every line through `Y` has 0 or 2 points of `K` (never 1!), so `tangentsThrough p K Y = 0`
      have htan0 : tangentsThrough p K Y = 0 := by
        unfold tangentsThrough
        by_cases hne : ((List.range (p + 1)).filter (fun dir => (lineHits p K Y dir).length == 1)).length = 0
        · exact hne
        · exfalso
          cases hfilt : (List.range (p + 1)).filter (fun dir => (lineHits p K Y dir).length == 1) with
          | nil => simp [hfilt] at hne
          | cons d _ =>
            have hd_mem : d ∈ (List.range (p + 1)).filter (fun dir => (lineHits p K Y dir).length == 1) := by
              rw [hfilt]; exact List.mem_cons_self ..
            have hd_f := List.mem_filter.mp hd_mem
            have hd_lt : d < p + 1 := List.mem_range.mp hd_f.1
            have hd_len1 : (lineHits p K Y d).length = 1 := beq_iff_eq.mp hd_f.2
            cases hlh : lineHits p K Y d with
            | nil => simp [hlh] at hd_len1
            | cons A tail =>
              have hA_hit : A ∈ lineHits p K Y d := by rw [hlh]; exact List.mem_cons_self ..
              have hA_f := List.mem_filter.mp hA_hit
              have hA_K : A ∈ K := hA_f.1
              have hA_on : onDirLineBool p Y d A = true := hA_f.2
              -- Line through `A` in direction `d` is the EXACT SAME line as through `Y`!
              have hsame : lineHits p K A d = lineHits p K Y d := by
                unfold lineHits
                refine List.filter_congr (fun Q _hQ => ?_)
                exact (onDirLineBool_symm hp hd_lt hA_on).symm
              have hlenA1 : (lineHits p K A d).length = 1 := by rw [hsame, hd_len1]
              -- Yet `A ∈ K` with `|K| = p + 2` has `tangentsThrough p K A = 0`!
              have hcA := arc_interior_line_counts hp hK hA_K
              have htanA0 : tangentsThrough p K A = 0 := by omega
              have hd_in_tan : d ∈ (List.range (p + 1)).filter (fun dir => (lineHits p K A dir).length == 1) := by
                refine List.mem_filter.mpr ⟨List.mem_range.mpr hd_lt, beq_iff_eq.mpr hlenA1⟩
              have hpos_len : 0 < tangentsThrough p K A := List.length_pos_of_mem hd_in_tan
              omega
      have heqY := arc_exterior_line_equation hp hK hY hY_not
      rw [htan0, hK_eq] at heqY
      omega

/-- **Flagship Pillar 4A Theorem 1 (Bose 1947 / Segre 1955 — ALL Odd Primes `p`)**:
    For every odd prime `p`, the exact maximum cardinality of an arc in `AG(2, p)` is `p + 1`. -/
theorem ag2p_exact_arc_number_all_odd_primes {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) :
    (∃ K : List Pt, IsArcAG2 p K ∧ K.length = p + 1) ∧
    (∀ K : List Pt, IsArcAG2 p K → K.length ≤ p + 1) :=
  ⟨conic_oval_all_odd_primes hp h3, fun _ hK => arc_card_le_p_plus_one_all_odd_primes hp h3 hK⟩

/-- **Flagship Pillar 4A Theorem 2 (Qvist 1952 Tangent Parity — ALL Odd Primes `p`)**:
    For every odd prime `p` and every `(p + 1)`-arc `K ⊆ AG(2, p)`:
    1. Every point `A ∈ K` lies on a unique tangent line (`t(A) = 1`) and `p` secants (`s(A) = p`);
    2. Every exterior point `Y ∈ AG(2, p) \ K` satisfies `t(Y) + 2 s(Y) = p + 1` and `t(Y) % 2 = 0`. -/
theorem qvist_tangent_parity_all_odd_primes {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p)
    {K : List Pt} (hK : IsArcAG2 p K) (hlen : K.length = p + 1) :
    (∀ A ∈ K, tangentsThrough p K A = 1 ∧ secantsThrough p K A = p) ∧
    (∀ Y : Pt, InAG2 p Y → Y ∉ K →
      tangentsThrough p K Y + 2 * secantsThrough p K Y = p + 1 ∧
      tangentsThrough p K Y % 2 = 0) := by
  have hodd := odd_prime_mod_two hp h3
  refine ⟨fun A hA => ?_, fun Y hY hY_not => ?_⟩
  · have hc := arc_interior_line_counts hp hK hA
    omega
  · have heq := arc_exterior_line_equation hp hK hY hY_not
    rw [hlen] at heq
    exact ⟨heq, by omega⟩

/-- **Characteristic-2 Contrast (`AG(2, 2)` Hyperoval)**:
    In `AG(2, 2)`, all 4 points form a 4-arc (`p + 2 = 4`), sharply contrasting all odd primes. -/
theorem ag2_2_hyperoval :
    let K : List Pt := [(0, 0), (0, 1), (1, 0), (1, 1)]
    IsArcAG2 2 K ∧ K.length = 4 ∧ (∀ K' : List Pt, IsArcAG2 2 K' → K'.length ≤ 4) := by
  dsimp only
  refine ⟨⟨by decide, ?_, ?_⟩, rfl, ?_⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
  · intro P hP Q hQ R hR hPQ hPR hQR hcol
    rcases hcol with ⟨a, b, c, ha, hb, hc, hab, hl1, hl2, hl3⟩
    unfold OnLineMod at hl1 hl2 hl3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP hQ hR
    rcases hP with rfl | rfl | rfl | rfl <;>
    rcases hQ with rfl | rfl | rfl | rfl <;>
    rcases hR with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact hPQ rfl
      | exact hPR rfl
      | exact hQR rfl
      | omega
  · intro K' hK'
    have hsub : ∀ P ∈ K', P ∈ ag2Points 2 := fun P hP => mem_ag2Points.mpr (hK'.2.1 P hP)
    have hle := length_le_of_nodup_subset hK'.1 hsub
    rw [ag2Points_length] at hle
    exact hle


/-! ## Part B: Pure-Kernel Positional Games, Pairing Strategy Theorem & Exact Phase Inversions -/

/-- Maker holds a complete winning line `L ∈ lines`. -/
def MakerHasLine (lines : List (List Nat)) (M : List Nat) : Prop :=
  ∃ L ∈ lines, ∀ x ∈ L, x ∈ M

/-- Exact alternating game semantics: Maker has a winning strategy from `(turn, M, B)`
    (`turn = false` means Maker to move; `turn = true` means Breaker to move). -/
inductive MakerWinsFrom (N : Nat) (lines : List (List Nat)) : Bool → List Nat → List Nat → Prop
  | win_now {turn M B} :
      MakerHasLine lines M →
      MakerWinsFrom N lines turn M B
  | maker_move {M B} (x : Nat) :
      x < N → x ∉ M → x ∉ B →
      MakerWinsFrom N lines true (x :: M) B →
      MakerWinsFrom N lines false M B
  | breaker_all {M B} :
      (∃ y : Nat, y < N ∧ y ∉ M ∧ y ∉ B) →
      (∀ x : Nat, x < N → x ∉ M → x ∉ B → MakerWinsFrom N lines false M (x :: B)) →
      MakerWinsFrom N lines true M B

/-- Exact alternating game semantics: Breaker has a winning strategy from `(turn, M, B)`. -/
inductive BreakerWinsFrom (N : Nat) (lines : List (List Nat)) : Bool → List Nat → List Nat → Prop
  | full_board {turn M B} :
      ¬ MakerHasLine lines M →
      (∀ x : Nat, x < N → x ∈ M ∨ x ∈ B) →
      BreakerWinsFrom N lines turn M B
  | maker_all {M B} :
      ¬ MakerHasLine lines M →
      (∀ x : Nat, x < N → x ∉ M → x ∉ B → BreakerWinsFrom N lines true (x :: M) B) →
      BreakerWinsFrom N lines false M B
  | breaker_move {M B} (x : Nat) :
      ¬ MakerHasLine lines M →
      x < N → x ∉ M → x ∉ B →
      BreakerWinsFrom N lines false M (x :: B) →
      BreakerWinsFrom N lines true M B

/-- Maker-first (`MF`) and Breaker-first (`BF`) game outcomes. -/
def MakerWinsMF (N : Nat) (lines : List (List Nat)) : Prop :=
  MakerWinsFrom N lines false [] []

def MakerWinsBF (N : Nat) (lines : List (List Nat)) : Prop :=
  MakerWinsFrom N lines true [] []

def BreakerWinsMF (N : Nat) (lines : List (List Nat)) : Prop :=
  BreakerWinsFrom N lines false [] []

def BreakerWinsBF (N : Nat) (lines : List (List Nat)) : Prop :=
  BreakerWinsFrom N lines true [] []

/-- **Mutual Exclusion Theorem**: Maker and Breaker cannot both have winning strategies. -/
theorem maker_breaker_exclusive {N : Nat} {lines : List (List Nat)}
    {turn : Bool} {M B : List Nat}
    (hM : MakerWinsFrom N lines turn M B) : ¬ BreakerWinsFrom N lines turn M B := by
  induction hM with
  | win_now hwin =>
    intro hBr
    cases hBr with
    | full_board hnw _ => exact hnw hwin
    | maker_all hnw _ => exact hnw hwin
    | breaker_move _ hnw _ _ _ _ => exact hnw hwin
  | maker_move x hx hnotM hnotB _ ih =>
    intro hBr
    cases hBr with
    | full_board _ hfull =>
      rcases hfull x hx with hm | hb
      · exact hnotM hm
      · exact hnotB hb
    | maker_all _ hall =>
      exact ih (hall x hx hnotM hnotB)
  | breaker_all hex _ ih =>
    intro hBr
    cases hBr with
    | full_board _ hfull =>
      rcases hex with ⟨y, hy, hyM, hyB⟩
      rcases hfull y hy with hm | hb
      · exact hyM hm
      · exact hyB hb
    | breaker_move x _ hx hnotM hnotB hrec =>
      exact ih x hx hnotM hnotB hrec

/-- Number of unclaimed squares in `{0, ..., N - 1}`. -/
def unclaimedCount (N : Nat) (M B : List Nat) : Nat :=
  ((List.range N).filter (fun x => !M.contains x && !B.contains x)).length

theorem filter_len_lt_add_elem {N x : Nat} {M B : List Nat}
    (hx : x < N) (hM : x ∉ M) (hB : x ∉ B) :
    unclaimedCount N (x :: M) B < unclaimedCount N M B ∧
    unclaimedCount N M (x :: B) < unclaimedCount N M B := by
  have haux : ∀ (l : List Nat) (p q : Nat → Bool),
      (∀ z ∈ l, p z = true → q z = true) →
      (∃ z ∈ l, p z = false ∧ q z = true) →
      (l.filter p).length < (l.filter q).length := by
    intro l p q hsub hex
    induction l with
    | nil => rcases hex with ⟨_, hm, _⟩; cases hm
    | cons a t ih =>
      simp only [List.filter_cons]
      have hle : ∀ (u : List Nat), (∀ z ∈ u, p z = true → q z = true) →
          (u.filter p).length ≤ (u.filter q).length := by
        intro u hu
        induction u with
        | nil => exact Nat.zero_le _
        | cons c s ihs =>
          simp only [List.filter_cons]
          have hc := hu c (List.mem_cons_self ..)
          have hs := ihs (fun z hz => hu z (List.mem_cons_of_mem c hz))
          cases hp : p c <;> cases hq : q c <;> simp_all <;> omega
      rcases hex with ⟨z, hz, hpz, hqz⟩
      rcases List.mem_cons.mp hz with rfl | hzt
      · rw [hpz, hqz]
        have hs := hle t (fun y hy => hsub y (List.mem_cons_of_mem z hy))
        simp; omega
      · have hrec := ih (fun y hy => hsub y (List.mem_cons_of_mem a hy)) ⟨z, hzt, hpz, hqz⟩
        have ha := hsub a (List.mem_cons_self ..)
        cases hpa : p a <;> cases hqa : q a <;> simp_all <;> omega
  have hmem_x : x ∈ List.range N := List.mem_range.mpr hx
  have hnot_mc : M.contains x = false := by
    cases hc : M.contains x
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) hM
  have hnot_bc : B.contains x = false := by
    cases hc : B.contains x
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) hB
  constructor
  · refine haux (List.range N)
      (fun z => !(x :: M).contains z && !B.contains z)
      (fun z => !M.contains z && !B.contains z) ?_ ?_
    · intro z _ hz
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz ⊢
      refine ⟨?_, hz.2⟩
      cases hmc : M.contains z
      · rfl
      · have hzM : z ∈ M := List.contains_iff_mem.mp hmc
        have hxm : (x :: M).contains z = true := List.contains_iff_mem.mpr (List.mem_cons_of_mem x hzM)
        rw [hxm] at hz; cases hz.1
    · refine ⟨x, hmem_x, ?_, ?_⟩
      · simp
      · simp [hM, hB]
  · refine haux (List.range N)
      (fun z => !M.contains z && !(x :: B).contains z)
      (fun z => !M.contains z && !B.contains z) ?_ ?_
    · intro z _ hz
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz ⊢
      refine ⟨hz.1, ?_⟩
      cases hbc : B.contains z
      · rfl
      · have hzB : z ∈ B := List.contains_iff_mem.mp hbc
        have hxb : (x :: B).contains z = true := List.contains_iff_mem.mpr (List.mem_cons_of_mem x hzB)
        rw [hxb] at hz; cases hz.2
    · refine ⟨x, hmem_x, ?_, ?_⟩
      · simp
      · simp [hM, hB]

/-- A valid disjoint pairing certificate for Breaker at state `(M, B)`:
    1. Every pair `(u, v) ∈ ps` consists of two distinct unclaimed squares in `{0, ..., N - 1}`;
    2. All pair endpoints are pairwise distinct (disjoint pairs);
    3. Every winning line `L ∈ lines` either already intersects `B` or contains some pair `{u, v} ∈ ps`. -/
def ValidPairing (N : Nat) (lines : List (List Nat)) (M B : List Nat) (ps : List (Nat × Nat)) : Prop :=
  (∀ x, x ∈ M → x ∉ B) ∧
  (ps.flatMap (fun p => [p.1, p.2])).Nodup ∧
  (∀ p ∈ ps, p.1 < N ∧ p.2 < N ∧ p.1 ≠ p.2 ∧ p.1 ∉ M ∧ p.1 ∉ B ∧ p.2 ∉ M ∧ p.2 ∉ B) ∧
  (∀ L ∈ lines, (∃ b ∈ L, b ∈ B) ∨ (∃ p ∈ ps, p.1 ∈ L ∧ p.2 ∈ L))

/-- Permutations are preserved by `List.flatMap`. -/
theorem perm_flatMap {α β : Type} (f : α → List β) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons a _ ih => rw [List.flatMap_cons, List.flatMap_cons]; exact ih.append_left (f a)
  | swap a b l =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
        ← List.append_assoc, ← List.append_assoc]
    exact (List.perm_append_comm (l₁ := f b) (l₂ := f a)).append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Combinatorial Pairing Strategy Theorem (Hales–Jewett / Beck)**:
    Whenever a valid disjoint pairing exists at `(M, B)`, Breaker wins from `(M, B)`
    regardless of whose turn it is (`turn = false` or `turn = true`). -/
theorem breakerWins_of_pairing {N : Nat} {lines : List (List Nat)} :
    ∀ (k : Nat) (turn : Bool) (M B : List Nat) (ps : List (Nat × Nat)),
      unclaimedCount N M B ≤ k →
      ValidPairing N lines M B ps →
      BreakerWinsFrom N lines turn M B := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro turn M B ps hcnt hvp
    rcases hvp with ⟨hdisj, hnd, hp_ok, hcov⟩
    have hnotWin : ¬ MakerHasLine lines M := by
      rintro ⟨L, hL, hLM⟩
      rcases hcov L hL with ⟨b, hbL, hbB⟩ | ⟨p, hp, hp1, _⟩
      · exact hdisj b (hLM b hbL) hbB
      · exact (hp_ok p hp).2.2.2.1 (hLM p.1 hp1)
    by_cases hfull : ∀ x : Nat, x < N → x ∈ M ∨ x ∈ B
    · exact BreakerWinsFrom.full_board hnotWin hfull
    · have hex : ∃ y : Nat, y < N ∧ y ∉ M ∧ y ∉ B := by
        by_cases h : ∃ y : Nat, y < N ∧ y ∉ M ∧ y ∉ B
        · exact h
        · exfalso; apply hfull; intro x hx
          by_cases hm : x ∈ M
          · exact Or.inl hm
          · by_cases hb : x ∈ B
            · exact Or.inr hb
            · exact absurd ⟨x, hx, hm, hb⟩ h
      have hdrop_pair : ∀ (x : Nat) (ps' : List (Nat × Nat)),
          (ps.flatMap (fun p => [p.1, p.2])).Nodup →
          ps' = ps.filter (fun p => !(p.1 == x || p.2 == x)) →
          (ps'.flatMap (fun p => [p.1, p.2])).Nodup := by
        intro x ps' hnd0 hps'
        rw [hps']
        clear hps' hdisj hnd hp_ok hcov hnotWin hfull hex hcnt ih turn M B
        induction ps with
        | nil => exact List.nodup_nil
        | cons p rest ihr =>
          rw [List.flatMap_cons] at hnd0
          have h1 := List.nodup_append.mp hnd0
          simp only [List.filter_cons]
          cases hb : !(p.1 == x || p.2 == x)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ihr h1.2.1
          · simp only [↓reduceIte, List.flatMap_cons]
            refine List.nodup_append.mpr ⟨h1.1, ihr h1.2.1, ?_⟩
            intro z hz1 z' hz2 heq
            subst heq
            rcases List.mem_flatMap.mp hz2 with ⟨q, hq, hzq⟩
            have hqr : q ∈ rest := (List.mem_filter.mp hq).1
            exact h1.2.2 z hz1 z (List.mem_flatMap.mpr ⟨q, hqr, hzq⟩) rfl
      cases turn with
      | true =>
        -- Breaker to move: play any unclaimed square `y`; drop any pair containing `y`
        rcases hex with ⟨y, hy, hyM, hyB⟩
        refine BreakerWinsFrom.breaker_move y hnotWin hy hyM hyB ?_
        let ps' := ps.filter (fun p => !(p.1 == y || p.2 == y))
        have hcnt' : unclaimedCount N M (y :: B) < k := by
          have := (filter_len_lt_add_elem hy hyM hyB).2; omega
        refine ih (unclaimedCount N M (y :: B)) hcnt' false M (y :: B) ps' (Nat.le_refl _) ?_
        refine ⟨?_, hdrop_pair y ps' hnd rfl, ?_, ?_⟩
        · intro z hzM hzB
          rcases List.mem_cons.mp hzB with rfl | hzB'
          · exact hyM hzM
          · exact hdisj z hzM hzB'
        · intro p hp
          have hpf := List.mem_filter.mp hp
          have hok := hp_ok p hpf.1
          have hne : p.1 ≠ y ∧ p.2 ≠ y := by
            simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hpf
            exact hpf.2
          refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, ?_, hok.2.2.2.2.2.1, ?_⟩
          · intro hm; rcases List.mem_cons.mp hm with h1 | h2; exact hne.1 h1; exact hok.2.2.2.2.1 h2
          · intro hm; rcases List.mem_cons.mp hm with h1 | h2; exact hne.2 h1; exact hok.2.2.2.2.2.2 h2
        · intro L hL
          rcases hcov L hL with ⟨b, hbL, hbB⟩ | ⟨p, hp, hp1, hp2⟩
          · exact Or.inl ⟨b, hbL, List.mem_cons_of_mem y hbB⟩
          · by_cases hy1 : p.1 = y
            · exact Or.inl ⟨y, hy1 ▸ hp1, List.mem_cons_self ..⟩
            · by_cases hy2 : p.2 = y
              · exact Or.inl ⟨y, hy2 ▸ hp2, List.mem_cons_self ..⟩
              · refine Or.inr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, hp1, hp2⟩
                simp [hy1, hy2]
      | false =>
        -- Maker to move: for every unclaimed move `x`, either reply with partner `y` or keep `ps`!
        refine BreakerWinsFrom.maker_all hnotWin (fun x hx hxM hxB => ?_)
        have hcnt1 : unclaimedCount N (x :: M) B < k := by
          have := (filter_len_lt_add_elem hx hxM hxB).1; omega
        by_cases hhit : ∃ p ∈ ps, p.1 = x ∨ p.2 = x
        · rcases hhit with ⟨p0, hp0, hp0x⟩
          have hok0 := hp_ok p0 hp0
          let y : Nat := if p0.1 = x then p0.2 else p0.1
          have hy_lt : y < N := by
            by_cases h1 : p0.1 = x
            · simp only [y, h1, ↓reduceIte]; exact hok0.2.1
            · simp only [y, h1, ↓reduceIte]; exact hok0.1
          have hy_ne : y ≠ x := by
            by_cases h1 : p0.1 = x
            · simp only [y, h1, ↓reduceIte]; intro h; exact hok0.2.2.1 (h1.trans h.symm)
            · simp only [y, h1, ↓reduceIte]; exact h1
          have hy_notM : y ∉ M := by
            by_cases h1 : p0.1 = x
            · simp only [y, h1, ↓reduceIte]; exact hok0.2.2.2.2.2.1
            · simp only [y, h1, ↓reduceIte]; exact hok0.2.2.2.1
          have hy_notB : y ∉ B := by
            by_cases h1 : p0.1 = x
            · simp only [y, h1, ↓reduceIte]; exact hok0.2.2.2.2.2.2
            · simp only [y, h1, ↓reduceIte]; exact hok0.2.2.2.2.1
          have hy_pair : (p0.1 = x ∧ p0.2 = y) ∨ (p0.2 = x ∧ p0.1 = y) := by
            by_cases h1 : p0.1 = x
            · exact Or.inl ⟨h1, by simp only [y, h1, ↓reduceIte]⟩
            · have h2 : p0.2 = x := by rcases hp0x with h | h; exact absurd h h1; exact h
              exact Or.inr ⟨h2, by simp only [y, h1, ↓reduceIte]⟩
          have hy_notM' : y ∉ (x :: M) := by
            intro hm; rcases List.mem_cons.mp hm with h | h
            · exact hy_ne h
            · exact hy_notM h
          have hdisj_xy : ∀ q ∈ ps, q ≠ p0 → q.1 ≠ x ∧ q.2 ≠ x ∧ q.1 ≠ y ∧ q.2 ≠ y := by
            intro q hq hqne
            have hperm0 := List.perm_cons_erase hp0
            have hnd_e : ((p0 :: ps.erase p0).flatMap (fun p => [p.1, p.2])).Nodup :=
              (perm_flatMap (fun p => [p.1, p.2]) hperm0).nodup_iff.mp hnd
            rw [List.flatMap_cons] at hnd_e
            have hsp := List.nodup_append.mp hnd_e
            have hq_er : q ∈ ps.erase p0 := by
              have hq1 : q ∈ p0 :: ps.erase p0 := hperm0.subset hq
              rcases List.mem_cons.mp hq1 with h | h
              · exact absurd h hqne
              · exact h
            have hx_in0 : x ∈ [p0.1, p0.2] := by
              rcases hy_pair with ⟨h1, _⟩ | ⟨h2, _⟩
              · rw [← h1]; exact List.mem_cons_self ..
              · rw [← h2]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
            have hy_in0 : y ∈ [p0.1, p0.2] := by
              rcases hy_pair with ⟨_, h2⟩ | ⟨_, h1⟩
              · rw [← h2]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
              · rw [← h1]; exact List.mem_cons_self ..
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro h; exact hsp.2.2 x hx_in0 x (List.mem_flatMap.mpr ⟨q, hq_er, by simp [h]⟩) rfl
            · intro h; exact hsp.2.2 x hx_in0 x (List.mem_flatMap.mpr ⟨q, hq_er, by simp [h]⟩) rfl
            · intro h; exact hsp.2.2 y hy_in0 y (List.mem_flatMap.mpr ⟨q, hq_er, by simp [h]⟩) rfl
            · intro h; exact hsp.2.2 y hy_in0 y (List.mem_flatMap.mpr ⟨q, hq_er, by simp [h]⟩) rfl
          have hnotWin1 : ¬ MakerHasLine lines (x :: M) := by
            rintro ⟨L, hL, hLM⟩
            rcases hcov L hL with ⟨b, hbL, hbB⟩ | ⟨q, hq, hq1, hq2⟩
            · rcases List.mem_cons.mp (hLM b hbL) with rfl | hbM
              · exact hxB hbB
              · exact hdisj b hbM hbB
            · by_cases hqp : q = p0
              · subst hqp
                have hyL : y ∈ L := by
                  rcases hy_pair with ⟨_, h2⟩ | ⟨_, h1⟩
                  · exact h2 ▸ hq2
                  · exact h1 ▸ hq1
                exact hy_notM' (hLM y hyL)
              · have hdq := hdisj_xy q hq hqp
                rcases List.mem_cons.mp (hLM q.1 hq1) with h1 | h2
                · exact hdq.1 h1
                · exact (hp_ok q hq).2.2.2.1 h2
          refine BreakerWinsFrom.breaker_move y hnotWin1 hy_lt hy_notM' hy_notB ?_
          let ps' := ps.filter (fun p => !(p.1 == x || p.2 == x))
          have hcnt2 : unclaimedCount N (x :: M) (y :: B) < k := by
            have hlt2 := (filter_len_lt_add_elem hy_lt hy_notM' hy_notB).2
            omega
          refine ih (unclaimedCount N (x :: M) (y :: B)) hcnt2 false (x :: M) (y :: B) ps' (Nat.le_refl _) ?_
          refine ⟨?_, hdrop_pair x ps' hnd rfl, ?_, ?_⟩
          · intro z hzM hzB
            rcases List.mem_cons.mp hzM with rfl | hzM'
            · rcases List.mem_cons.mp hzB with hxy | hxB'
              · exact hy_ne hxy.symm
              · exact hxB hxB'
            · rcases List.mem_cons.mp hzB with rfl | hzB'
              · exact hy_notM hzM'
              · exact hdisj z hzM' hzB'
          · intro q hq
            have hqf := List.mem_filter.mp hq
            have hok := hp_ok q hqf.1
            have hqne : q ≠ p0 := by
              intro heq; subst heq
              simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hqf
              rcases hp0x with h1 | h2
              · exact hqf.2.1 h1
              · exact hqf.2.2 h2
            have hdq := hdisj_xy q hqf.1 hqne
            refine ⟨hok.1, hok.2.1, hok.2.2.1, ?_, ?_, ?_, ?_⟩
            · intro h; rcases List.mem_cons.mp h with h1 | h2; exact hdq.1 h1; exact hok.2.2.2.1 h2
            · intro h; rcases List.mem_cons.mp h with h1 | h2; exact hdq.2.2.1 h1; exact hok.2.2.2.2.1 h2
            · intro h; rcases List.mem_cons.mp h with h1 | h2; exact hdq.2.1 h1; exact hok.2.2.2.2.2.1 h2
            · intro h; rcases List.mem_cons.mp h with h1 | h2; exact hdq.2.2.2 h1; exact hok.2.2.2.2.2.2 h2
          · intro L hL
            rcases hcov L hL with ⟨b, hbL, hbB⟩ | ⟨q, hq, hq1, hq2⟩
            · exact Or.inl ⟨b, hbL, List.mem_cons_of_mem y hbB⟩
            · by_cases hqp : q = p0
              · subst hqp
                have hyL : y ∈ L := by
                  rcases hy_pair with ⟨_, h2⟩ | ⟨_, h1⟩
                  · exact h2 ▸ hq2
                  · exact h1 ▸ hq1
                exact Or.inl ⟨y, hyL, List.mem_cons_self ..⟩
              · have hdq := hdisj_xy q hq hqp
                refine Or.inr ⟨q, List.mem_filter.mpr ⟨hq, ?_⟩, hq1, hq2⟩
                simp [hdq.1, hdq.2.1]
        · -- `x` is not in any pair: `ps` remains 100% valid for `(x :: M, B)`!
          refine ih (unclaimedCount N (x :: M) B) hcnt1 true (x :: M) B ps (Nat.le_refl _) ?_
          refine ⟨?_, hnd, ?_, hcov⟩
          · intro z hzM hzB
            rcases List.mem_cons.mp hzM with rfl | hzM'
            · exact hxB hzB
            · exact hdisj z hzM' hzB
          · intro q hq
            have hok := hp_ok q hq
            have hqx1 : q.1 ≠ x := fun h => hhit ⟨q, hq, Or.inl h⟩
            have hqx2 : q.2 ≠ x := fun h => hhit ⟨q, hq, Or.inr h⟩
            refine ⟨hok.1, hok.2.1, hok.2.2.1, ?_, hok.2.2.2.2.1, ?_, hok.2.2.2.2.2.2⟩
            · intro h; rcases List.mem_cons.mp h with h1 | h2; exact hqx1 h1; exact hok.2.2.2.1 h2
            · intro h; rcases List.mem_cons.mp h with h1 | h2; exact hqx2 h1; exact hok.2.2.2.2.2.1 h2

/-- **Automorphism / Symmetry Reduction Theorem for Positional Games**:
    Any board bijection `f` preserving winning lines preserves `MakerWinsFrom`. -/
theorem makerWinsFrom_map_bij {N : Nat} {lines : List (List Nat)} (f g : Nat → Nat)
    (hf_lt : ∀ x < N, f x < N)
    (hg_lt : ∀ y < N, g y < N)
    (hfg : ∀ y < N, f (g y) = y)
    (hgf : ∀ x < N, g (f x) = x)
    (hlines : ∀ L ∈ lines, ∃ L' ∈ lines, ∀ y ∈ L', ∃ x ∈ L, f x = y) :
    ∀ {turn : Bool} {M B : List Nat},
      MakerWinsFrom N lines turn M B →
      (∀ x ∈ M, x < N) → (∀ x ∈ B, x < N) →
      MakerWinsFrom N lines turn (M.map f) (B.map f) := by
  intro turn M B hW
  induction hW with
  | win_now hwin =>
    intro _ _
    apply MakerWinsFrom.win_now
    rcases hwin with ⟨L, hL, hLM⟩
    rcases hlines L hL with ⟨L', hL', hmap⟩
    refine ⟨L', hL', fun y hy => ?_⟩
    rcases hmap y hy with ⟨x, hxL, rfl⟩
    exact List.mem_map.mpr ⟨x, hLM x hxL, rfl⟩
  | maker_move x hx hnotM hnotB _ ih =>
    intro hMlt hBlt
    have hf_inj : ∀ a < N, ∀ b < N, f a = f b → a = b := by
      intro a ha b hb h; have := congrArg g h; rw [hgf a ha, hgf b hb] at this; exact this
    refine MakerWinsFrom.maker_move (f x) (hf_lt x hx) ?_ ?_ ?_
    · intro hm; rcases List.mem_map.mp hm with ⟨z, hz, hfz⟩
      exact hnotM ((hf_inj z (hMlt z hz) x hx hfz) ▸ hz)
    · intro hb; rcases List.mem_map.mp hb with ⟨z, hz, hfz⟩
      exact hnotB ((hf_inj z (hBlt z hz) x hx hfz) ▸ hz)
    · have hrec := ih (fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact hx; exact hMlt z hz') hBlt
      simpa only [List.map_cons] using hrec
  | breaker_all hex _ ih =>
    intro hMlt hBlt
    have hf_inj : ∀ a < N, ∀ b < N, f a = f b → a = b := by
      intro a ha b hb h; have := congrArg g h; rw [hgf a ha, hgf b hb] at this; exact this
    refine MakerWinsFrom.breaker_all ?_ ?_
    · rcases hex with ⟨y, hy, hyM, hyB⟩
      refine ⟨f y, hf_lt y hy, ?_, ?_⟩
      · intro hm; rcases List.mem_map.mp hm with ⟨z, hz, hfz⟩
        exact hyM ((hf_inj z (hMlt z hz) y hy hfz) ▸ hz)
      · intro hb; rcases List.mem_map.mp hb with ⟨z, hz, hfz⟩
        exact hyB ((hf_inj z (hBlt z hz) y hy hfz) ▸ hz)
    · intro y hy hyM hyB
      let x := g y
      have hx : x < N := hg_lt y hy
      have hfx : f x = y := hfg y hy
      have hxM : x ∉ _ := fun h => hyM (List.mem_map.mpr ⟨x, h, hfx⟩)
      have hxB : x ∉ _ := fun h => hyB (List.mem_map.mpr ⟨x, h, hfx⟩)
      have hrec := ih x hx hxM hxB hMlt
        (fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact hx; exact hBlt z hz')
      rw [List.map_cons, hfx] at hrec
      exact hrec

/-- Pure-kernel nodup check for `List Nat`. -/
def listNodupBool : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNodupBool xs

theorem listNodupBool_sound : ∀ l : List Nat, listNodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, listNodupBool_sound xs h.2⟩
    intro hm
    have hc : xs.contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at h; cases h.1

/-- Helper: lookup in an association list `(Nat × α)`. -/
def assocLookup {α : Type} (k : Nat) : List (Nat × α) → Option α
  | [] => none
  | (k', v) :: rest => if k == k' then some v else assocLookup k rest

/-- Pure-kernel Maker certificate checker (structurally recursive on `fuel`, ZERO `native_decide`). -/
def checkMakerCert (N : Nat) (lines : List (List Nat)) :
    Nat → Bool → List Nat → List Nat → MakerCert → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, M, _, .win L =>
      L.all (fun x => M.contains x) &&
      lines.any (fun L' => L'.all (fun u => L.contains u))
  | fuel + 1, false, M, B, .play x sub =>
      decide (x < N) && !M.contains x && !B.contains x &&
      checkMakerCert N lines fuel true (x :: M) B sub
  | _ + 1, true, M, B, .doubleThreat x1 x2 L1 L2 =>
      decide (x1 < N) && decide (x2 < N) && (x1 != x2) &&
      !M.contains x1 && !B.contains x1 &&
      !M.contains x2 && !B.contains x2 &&
      L1.all (fun u => (x1 :: M).contains u) &&
      lines.any (fun L' => L'.all (fun u => L1.contains u)) &&
      L2.all (fun u => (x2 :: M).contains u) &&
      lines.any (fun L' => L'.all (fun u => L2.contains u))
  | fuel + 1, true, M, B, .branch subs =>
      (List.range N).any (fun y => !M.contains y && !B.contains y) &&
      (List.range N).all (fun x =>
        if M.contains x || B.contains x then true
        else match assocLookup x subs with
          | none => false
          | some sub => checkMakerCert N lines fuel false M (x :: B) sub)
  | _ + 1, _, _, _, _ => false

theorem checkMakerCert_sound (N : Nat) (lines : List (List Nat)) :
    ∀ (fuel : Nat) (turn : Bool) (M B : List Nat) (c : MakerCert),
      checkMakerCert N lines fuel turn M B c = true →
      MakerWinsFrom N lines turn M B
  | 0, _, _, _, _, h => by cases h
  | _ + 1, turn, M, B, .win L, h => by
    simp only [checkMakerCert, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
    rcases h with ⟨hLM, ⟨L', hL', hL'L⟩⟩
    refine MakerWinsFrom.win_now ⟨L', hL', fun u hu => ?_⟩
    exact List.contains_iff_mem.mp (hLM u (List.contains_iff_mem.mp (hL'L u hu)))
  | fuel + 1, false, M, B, .play x sub, h => by
    simp only [checkMakerCert, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨hx, hxM⟩, hxB⟩, hsub⟩
    have hnotM : x ∉ M := fun hm => by rw [List.contains_iff_mem.mpr hm] at hxM; cases hxM
    have hnotB : x ∉ B := fun hb => by rw [List.contains_iff_mem.mpr hb] at hxB; cases hxB
    exact MakerWinsFrom.maker_move x hx hnotM hnotB
      (checkMakerCert_sound N lines fuel true (x :: M) B sub hsub)
  | _ + 1, true, _, _, .play _ _, h => by cases h
  | _ + 1, true, M, B, .doubleThreat x1 x2 L1 L2, h => by
    simp only [checkMakerCert, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
               bne_iff_ne, List.all_eq_true, List.any_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx1, hx2⟩, hne⟩, hx1M⟩, hx1B⟩, hx2M⟩, hx2B⟩, hL1M⟩, ⟨L1', hL1', hL1s⟩⟩, hL2M⟩, ⟨L2', hL2', hL2s⟩⟩
    have hn1M : x1 ∉ M := fun hm => by rw [List.contains_iff_mem.mpr hm] at hx1M; cases hx1M
    have hn1B : x1 ∉ B := fun hb => by rw [List.contains_iff_mem.mpr hb] at hx1B; cases hx1B
    have hn2M : x2 ∉ M := fun hm => by rw [List.contains_iff_mem.mpr hm] at hx2M; cases hx2M
    have hn2B : x2 ∉ B := fun hb => by rw [List.contains_iff_mem.mpr hb] at hx2B; cases hx2B
    refine MakerWinsFrom.breaker_all ⟨x1, hx1, hn1M, hn1B⟩ (fun b _hb _hbM _hbB => ?_)
    by_cases hb1 : b = x1
    · rw [hb1]
      have hne2 : x2 ∉ (x1 :: B) := by
        intro hm; rcases List.mem_cons.mp hm with h1 | h2
        · exact hne h1.symm
        · exact hn2B h2
      refine MakerWinsFrom.maker_move x2 hx2 hn2M hne2 ?_
      refine MakerWinsFrom.win_now ⟨L2', hL2', fun u hu => ?_⟩
      exact List.contains_iff_mem.mp (hL2M u (List.contains_iff_mem.mp (hL2s u hu)))
    · have hne1 : x1 ∉ (b :: B) := by
        intro hm; rcases List.mem_cons.mp hm with h1 | h2
        · exact hb1 h1.symm
        · exact hn1B h2
      refine MakerWinsFrom.maker_move x1 hx1 hn1M hne1 ?_
      refine MakerWinsFrom.win_now ⟨L1', hL1', fun u hu => ?_⟩
      exact List.contains_iff_mem.mp (hL1M u (List.contains_iff_mem.mp (hL1s u hu)))
  | _ + 1, false, _, _, .doubleThreat _ _ _ _, h => by cases h
  | fuel + 1, true, M, B, .branch subs, h => by
    simp only [checkMakerCert, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨y, hy, hyok⟩, hall⟩
    simp only [Bool.not_eq_true'] at hyok
    have hyM : y ∉ M := fun hm => by rw [List.contains_iff_mem.mpr hm] at hyok; cases hyok.1
    have hyB : y ∉ B := fun hb => by rw [List.contains_iff_mem.mpr hb] at hyok; cases hyok.2
    refine MakerWinsFrom.breaker_all ⟨y, List.mem_range.mp hy, hyM, hyB⟩ (fun x hx hxM hxB => ?_)
    have hch := hall x (List.mem_range.mpr hx)
    have hmc : M.contains x = false := by cases hc : M.contains x; rfl; exact absurd (List.contains_iff_mem.mp hc) hxM
    have hbc : B.contains x = false := by cases hc : B.contains x; rfl; exact absurd (List.contains_iff_mem.mp hc) hxB
    simp only [hmc, hbc, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hch
    cases hl : assocLookup x subs with
    | none => rw [hl] at hch; cases hch
    | some sub =>
      rw [hl] at hch
      exact checkMakerCert_sound N lines fuel false M (x :: B) sub hch
  | _ + 1, false, _, _, .branch _, h => by cases h

/-- Pure-kernel Breaker certificate checker (structurally recursive on `fuel`, ZERO `native_decide`). -/
def checkBreakerCert (N : Nat) (lines : List (List Nat)) :
    Nat → Bool → List Nat → List Nat → BreakerCert → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, M, B, .pairing ps =>
      M.all (fun x => !B.contains x) &&
      listNodupBool (ps.flatMap (fun p => [p.1, p.2])) &&
      ps.all (fun p =>
        decide (p.1 < N) && decide (p.2 < N) && (p.1 != p.2) &&
        !M.contains p.1 && !B.contains p.1 && !M.contains p.2 && !B.contains p.2) &&
      lines.all (fun L =>
        L.any (fun b => B.contains b) ||
        ps.any (fun p => L.contains p.1 && L.contains p.2))
  | fuel + 1, true, M, B, .play x sub =>
      !lines.any (fun L => L.all (fun u => M.contains u)) &&
      decide (x < N) && !M.contains x && !B.contains x &&
      checkBreakerCert N lines fuel false M (x :: B) sub
  | fuel + 1, false, M, B, .branch subs =>
      !lines.any (fun L => L.all (fun u => M.contains u)) &&
      (List.range N).all (fun x =>
        if M.contains x || B.contains x then true
        else match assocLookup x subs with
          | none => false
          | some sub => checkBreakerCert N lines fuel true (x :: M) B sub)
  | _ + 1, _, _, _, _ => false

theorem checkBreakerCert_sound (N : Nat) (lines : List (List Nat)) :
    ∀ (fuel : Nat) (turn : Bool) (M B : List Nat) (c : BreakerCert),
      checkBreakerCert N lines fuel turn M B c = true →
      BreakerWinsFrom N lines turn M B
  | 0, _, _, _, _, h => by cases h
  | _ + 1, turn, M, B, .pairing ps, h => by
    simp only [checkBreakerCert, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨⟨hdisj, hnd⟩, hp_ok⟩, hcov⟩
    refine breakerWins_of_pairing (unclaimedCount N M B) turn M B ps (Nat.le_refl _) ?_
    refine ⟨?_, listNodupBool_sound _ hnd, ?_, ?_⟩
    · intro x hxM hxB
      have h1 := hdisj x hxM
      simp only [Bool.not_eq_true'] at h1
      rw [List.contains_iff_mem.mpr hxB] at h1; cases h1
    · intro p hp
      have h1 := hp_ok p hp
      simp only [decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at h1
      rcases h1 with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
      refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_⟩
      · intro hm; rw [List.contains_iff_mem.mpr hm] at h4; cases h4
      · intro hm; rw [List.contains_iff_mem.mpr hm] at h5; cases h5
      · intro hm; rw [List.contains_iff_mem.mpr hm] at h6; cases h6
      · intro hm; rw [List.contains_iff_mem.mpr hm] at h7; cases h7
    · intro L hL
      have h1 := hcov L hL
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h1
      rcases h1 with ⟨b, hbL, hbB⟩ | ⟨p, hp, hp1, hp2⟩
      · exact Or.inl ⟨b, hbL, List.contains_iff_mem.mp hbB⟩
      · exact Or.inr ⟨p, hp, List.contains_iff_mem.mp hp1, List.contains_iff_mem.mp hp2⟩
  | fuel + 1, true, M, B, .play x sub, h => by
    simp only [checkBreakerCert, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hnw, hx⟩, hxM⟩, hxB⟩, hsub⟩
    have hnotWin : ¬ MakerHasLine lines M := by
      rintro ⟨L, hL, hLM⟩
      have ha : lines.any (fun L => L.all (fun u => M.contains u)) = true :=
        List.any_eq_true.mpr ⟨L, hL, List.all_eq_true.mpr (fun u hu => List.contains_iff_mem.mpr (hLM u hu))⟩
      rw [ha] at hnw; cases hnw
    have hnotM : x ∉ M := fun hm => by rw [List.contains_iff_mem.mpr hm] at hxM; cases hxM
    have hnotB : x ∉ B := fun hb => by rw [List.contains_iff_mem.mpr hb] at hxB; cases hxB
    exact BreakerWinsFrom.breaker_move x hnotWin hx hnotM hnotB
      (checkBreakerCert_sound N lines fuel false M (x :: B) sub hsub)
  | _ + 1, false, _, _, .play _ _, h => by cases h
  | fuel + 1, false, M, B, .branch subs, h => by
    simp only [checkBreakerCert, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    rcases h with ⟨hnw, hall⟩
    have hnotWin : ¬ MakerHasLine lines M := by
      rintro ⟨L, hL, hLM⟩
      have ha : lines.any (fun L => L.all (fun u => M.contains u)) = true :=
        List.any_eq_true.mpr ⟨L, hL, List.all_eq_true.mpr (fun u hu => List.contains_iff_mem.mpr (hLM u hu))⟩
      rw [ha] at hnw; cases hnw
    refine BreakerWinsFrom.maker_all hnotWin (fun x hx hxM hxB => ?_)
    have hch := hall x (List.mem_range.mpr hx)
    have hmc : M.contains x = false := by cases hc : M.contains x; rfl; exact absurd (List.contains_iff_mem.mp hc) hxM
    have hbc : B.contains x = false := by cases hc : B.contains x; rfl; exact absurd (List.contains_iff_mem.mp hc) hxB
    simp only [hmc, hbc, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hch
    cases hl : assocLookup x subs with
    | none => rw [hl] at hch; cases hch
    | some sub =>
      rw [hl] at hch
      exact checkBreakerCert_sound N lines fuel true (x :: M) B sub hch
  | _ + 1, true, _, _, .branch _, h => by cases h

/-! ### Exact Algebraic Winning-Line Families (Zero Hardcoded Tables) -/

/-- Simple insertion sort on `List Nat` for canonical deduplicated hypergraph lines. -/
def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

/-- Linear-pass tail-recursive list deduplication (`O(n^2)`, no exponential blowup). -/
def dedupListAux {α : Type} [BEq α] (acc : List α) : List α → List α
  | [] => acc.reverse
  | x :: xs => if acc.contains x then dedupListAux acc xs else dedupListAux (x :: acc) xs

def dedupList {α : Type} [BEq α] (l : List α) : List α := dedupListAux [] l

/-- Integer 3-AP lines `{a, a + d, a + 2d} ⊆ {0, ..., N - 1}` with `d ≥ 1`. -/
def int3APLines (N : Nat) : List (List Nat) :=
  (List.range N).flatMap (fun a =>
    ((List.range N).filter (fun d => 0 < d && a + 2 * d < N)).map (fun d => [a, a + d, a + 2 * d]))

/-- Cyclic affine orbit `O_N(pat)` in `Z/NZ`: all distinct `|pat|`-element subsets of the form
    `{(a + d * o) % N : o ∈ pat}` with `a ∈ Z/NZ` and `1 ≤ d < N`. -/
def znPatternLines (N : Nat) (pat : List Nat) : List (List Nat) :=
  dedupList <| (List.range N).flatMap (fun a =>
    ((List.range N).filter (fun d => 0 < d)).filterMap (fun d =>
      let pts := pat.map (fun o => (a + d * o) % N)
      if listNodupBool pts then some (sortNat pts) else none))

/-- Affine lines (3-APs) of `F_3^2` encoded as `3 * x + y ∈ {0, ..., 8}`. -/
def f3sq3APLines : List (List Nat) :=
  dedupList <| (List.range 3).flatMap (fun x =>
    (List.range 3).flatMap (fun y =>
      (List.range 3).flatMap (fun dx =>
        (List.range 3).filterMap (fun dy =>
          if dx == 0 && dy == 0 then none
          else
            let p0 := 3 * x + y
            let p1 := 3 * ((x + dx) % 3) + (y + dy) % 3
            let p2 := 3 * ((x + 2 * dx) % 3) + (y + 2 * dy) % 3
            some (sortNat [p0, p1, p2])))))

/-- Helper: check line-family invariance under a board map `f` in pure kernel. -/
def checkBijPreservesLines (N : Nat) (lines : List (List Nat)) (f g : Nat → Nat) : Bool :=
  (List.range N).all (fun x => decide (f x < N) && decide (g x < N) && (f (g x) == x) && (g (f x) == x)) &&
  lines.all (fun L => lines.any (fun L' => L'.all (fun y => L.any (fun x => f x == y))))

theorem makerWinsFrom_of_bij_check {N : Nat} {lines : List (List Nat)} (f g : Nat → Nat)
    {turn : Bool} {M B : List Nat}
    (hcheck : checkBijPreservesLines N lines f g = true)
    (hMlt : ∀ x ∈ M, x < N) (hBlt : ∀ x ∈ B, x < N)
    (hW : MakerWinsFrom N lines turn M B) :
    MakerWinsFrom N lines turn (M.map f) (B.map f) := by
  simp only [checkBijPreservesLines, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
             decide_eq_true_eq, beq_iff_eq] at hcheck
  rcases hcheck with ⟨hbij, hpres⟩
  refine makerWinsFrom_map_bij f g
    (fun x hx => (hbij x (List.mem_range.mpr hx)).1.1.1)
    (fun y hy => (hbij y (List.mem_range.mpr hy)).1.1.2)
    (fun y hy => (hbij y (List.mem_range.mpr hy)).1.2)
    (fun x hx => (hbij x (List.mem_range.mpr hx)).2)
    (fun L hL => ?_) hW hMlt hBlt
  rcases hpres L hL with ⟨L', hL', hall⟩
  exact ⟨L', hL', fun y hy => hall y hy⟩

/-- Helper: lift `MakerWinsFrom N lines false [] [0]` to `MakerWinsBF N lines` using
    a family of pure-kernel-verified automorphisms sending `0 ↦ b` for every `b < N`. -/
theorem makerWinsBF_of_trans_b0 {N : Nat} {lines : List (List Nat)}
    (hpos : 0 < N)
    (f g : Nat → Nat → Nat)
    (hf0 : ∀ b < N, f b 0 = b)
    (hcheck : (List.range N).all (fun b => checkBijPreservesLines N lines (f b) (g b)) = true)
    (hb0 : MakerWinsFrom N lines false [] [0]) :
    MakerWinsBF N lines := by
  refine MakerWinsFrom.breaker_all ⟨0, hpos, by simp, by simp⟩ (fun b hb _ _ => ?_)
  have hcb : checkBijPreservesLines N lines (f b) (g b) = true :=
    (List.all_eq_true.mp hcheck) b (List.mem_range.mpr hb)
  have hw := makerWinsFrom_of_bij_check (f b) (g b) hcb (by simp)
    (fun z hz => by simp at hz; omega) hb0
  simp only [List.map_nil, List.map_cons, hf0 b hb] at hw
  exact hw

/-! ### Flagship Pure-Kernel Positional-Game Theorems (`0 native_decide`) -/

private theorem check_int3ap_9_bf :
    checkBreakerCert 9 (int3APLines 9) 12 true [] [] cert_int3ap_9_bf = true := by decide

private theorem check_int3ap_10_bf_b0 :
    checkMakerCert 10 (int3APLines 10) 12 false [] [0] cert_int3ap_10_bf_b0 = true := by decide

private theorem check_int3ap_10_bf_b1 :
    checkMakerCert 10 (int3APLines 10) 12 false [] [1] cert_int3ap_10_bf_b1 = true := by decide

private theorem check_int3ap_10_bf_b2 :
    checkMakerCert 10 (int3APLines 10) 12 false [] [2] cert_int3ap_10_bf_b2 = true := by decide

private theorem check_int3ap_10_bf_b3 :
    checkMakerCert 10 (int3APLines 10) 12 false [] [3] cert_int3ap_10_bf_b3 = true := by decide

private theorem check_int3ap_10_bf_b4 :
    checkMakerCert 10 (int3APLines 10) 12 false [] [4] cert_int3ap_10_bf_b4 = true := by decide

private theorem check_int3ap_10_refl :
    checkBijPreservesLines 10 (int3APLines 10) (fun x => 9 - x) (fun x => 9 - x) = true := by decide

/-- **Flagship Pillar 4B Theorem 1**: Exact integer 3-AP Breaker-first threshold `M_BF(3) = 10`
    (`BreakerWinsBF 9` and `MakerWinsBF 10`, pure Lean kernel, zero `native_decide`). -/
theorem mb_3ap_breaker_first_exact_10 :
    BreakerWinsBF 9 (int3APLines 9) ∧ MakerWinsBF 10 (int3APLines 10) := by
  refine ⟨checkBreakerCert_sound 9 (int3APLines 9) 12 true [] [] cert_int3ap_9_bf check_int3ap_9_bf, ?_⟩
  refine MakerWinsFrom.breaker_all ⟨0, by omega, by simp, by simp⟩ (fun b hb _ _ => ?_)
  have hb0 : MakerWinsFrom 10 (int3APLines 10) false [] [0] :=
    checkMakerCert_sound 10 (int3APLines 10) 12 false [] [0] cert_int3ap_10_bf_b0 check_int3ap_10_bf_b0
  have hb1 : MakerWinsFrom 10 (int3APLines 10) false [] [1] :=
    checkMakerCert_sound 10 (int3APLines 10) 12 false [] [1] cert_int3ap_10_bf_b1 check_int3ap_10_bf_b1
  have hb2 : MakerWinsFrom 10 (int3APLines 10) false [] [2] :=
    checkMakerCert_sound 10 (int3APLines 10) 12 false [] [2] cert_int3ap_10_bf_b2 check_int3ap_10_bf_b2
  have hb3 : MakerWinsFrom 10 (int3APLines 10) false [] [3] :=
    checkMakerCert_sound 10 (int3APLines 10) 12 false [] [3] cert_int3ap_10_bf_b3 check_int3ap_10_bf_b3
  have hb4 : MakerWinsFrom 10 (int3APLines 10) false [] [4] :=
    checkMakerCert_sound 10 (int3APLines 10) 12 false [] [4] cert_int3ap_10_bf_b4 check_int3ap_10_bf_b4
  have hrefl : ∀ a < 10, MakerWinsFrom 10 (int3APLines 10) false [] [a] →
      MakerWinsFrom 10 (int3APLines 10) false [] [9 - a] := by
    intro a ha hw
    have h := makerWinsFrom_of_bij_check (fun x => 9 - x) (fun x => 9 - x) check_int3ap_10_refl
      (by simp) (fun z hz => by simp at hz; omega) hw
    simpa only [List.map_nil, List.map_cons] using h
  have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hb0
  · exact hb1
  · exact hb2
  · exact hb3
  · exact hb4
  · exact hrefl 4 (by omega) hb4
  · exact hrefl 3 (by omega) hb3
  · exact hrefl 2 (by omega) hb2
  · exact hrefl 1 (by omega) hb1
  · exact hrefl 0 (by omega) hb0

private theorem check_z7_4ap_mf :
    checkMakerCert 7 (znPatternLines 7 [0, 1, 2, 3]) 12 false [] [] cert_z7_4ap_mf = true := by decide

private theorem check_z7_4ap_bf :
    checkBreakerCert 7 (znPatternLines 7 [0, 1, 2, 3]) 12 true [] [] cert_z7_4ap_bf = true := by decide

private theorem check_z8_4ap_bf_b0 :
    checkMakerCert 8 (znPatternLines 8 [0, 1, 2, 3]) 12 false [] [0] cert_z8_4ap_bf_b0 = true := by decide

private theorem check_z8_4ap_trans :
    (List.range 8).all (fun b =>
      checkBijPreservesLines 8 (znPatternLines 8 [0, 1, 2, 3])
        (fun x => (x + b) % 8) (fun y => (y + (8 - b)) % 8)) = true := by decide

private theorem check_z9_4ap_bf :
    checkBreakerCert 9 (znPatternLines 9 [0, 1, 2, 3]) 12 true [] [] cert_z9_4ap_bf = true := by decide

/-- **Flagship Pillar 4B Theorem 2**: Non-monotonic cyclic 4-AP Breaker-first inversion
    across `Z/7Z → Z/8Z → Z/9Z`:
    - `Z/7Z` (`21` lines): Maker wins MF, Breaker wins BF;
    - `Z/8Z` (`18` lines — FEWER lines!): **Maker wins BF**;
    - `Z/9Z` (`27` lines — MORE lines!): **Breaker wins BF again**! -/
theorem mb_4ap_cyclic_nonmonotonic_inversion_z7_z8_z9 :
    MakerWinsMF 7 (znPatternLines 7 [0, 1, 2, 3]) ∧
    BreakerWinsBF 7 (znPatternLines 7 [0, 1, 2, 3]) ∧
    MakerWinsBF 8 (znPatternLines 8 [0, 1, 2, 3]) ∧
    BreakerWinsBF 9 (znPatternLines 9 [0, 1, 2, 3]) ∧
    (znPatternLines 7 [0, 1, 2, 3]).length = 21 ∧
    (znPatternLines 8 [0, 1, 2, 3]).length = 18 ∧
    (znPatternLines 9 [0, 1, 2, 3]).length = 27 := by
  refine ⟨checkMakerCert_sound 7 _ 12 false [] [] cert_z7_4ap_mf check_z7_4ap_mf,
          checkBreakerCert_sound 7 _ 12 true [] [] cert_z7_4ap_bf check_z7_4ap_bf,
          ?_,
          checkBreakerCert_sound 9 _ 12 true [] [] cert_z9_4ap_bf check_z9_4ap_bf,
          by decide, by decide, by decide⟩
  exact makerWinsBF_of_trans_b0 (by omega)
    (fun b x => (x + b) % 8) (fun b y => (y + (8 - b)) % 8)
    (fun b hb => by rw [Nat.zero_add, Nat.mod_eq_of_lt hb])
    check_z8_4ap_trans
    (checkMakerCert_sound 8 _ 12 false [] [0] cert_z8_4ap_bf_b0 check_z8_4ap_bf_b0)

private theorem check_z7_skew4_mf :
    checkBreakerCert 7 (znPatternLines 7 [0, 1, 2, 4]) 12 false [] [] cert_z7_skew4_mf = true := by decide

private theorem check_z8_skew4_mf :
    checkBreakerCert 8 (znPatternLines 8 [0, 1, 2, 4]) 12 false [] [] cert_z8_skew4_mf = true := by decide

private theorem check_z9_skew4_bf_b0 :
    checkMakerCert 9 (znPatternLines 9 [0, 1, 2, 4]) 12 false [] [0] cert_z9_skew4_bf_b0 = true := by decide

private theorem check_z9_skew4_trans :
    (List.range 9).all (fun b =>
      checkBijPreservesLines 9 (znPatternLines 9 [0, 1, 2, 4])
        (fun x => (x + b) % 9) (fun y => (y + (9 - b)) % 9)) = true := by decide

/-- **Flagship Pillar 4B Theorem 3 (Triple Phase Inversion & Density Paradox)**:
    Comparing the 4-AP affine orbit `{0, 1, 2, 3}` against the Fano-complement skewed orbit
    `{0, 1, 2, 4}` across `Z/7Z`, `Z/8Z`, and `Z/9Z`:
    - On `Z/7Z` (MF flip): Maker wins 4-AP MF (`21` lines), Breaker wins Skew-4 MF (`14` lines);
    - On `Z/8Z` (Density-Paradox Double Flip): Maker wins 4-AP **going second** on only `18` lines,
      yet Breaker wins Skew-4 **going second** on **`32` lines** (1.78× more lines!) via the exact
      4-pair antipodal pairing `[(0,4), (1,5), (2,6), (3,7)]`;
    - On `Z/9Z` (BF flip): Breaker wins 4-AP BF (`27` lines), Maker wins Skew-4 BF (`54` lines). -/
theorem mb_fano_skewed_vs_4ap_triple_phase_inversion :
    (MakerWinsMF 7 (znPatternLines 7 [0, 1, 2, 3]) ∧
     BreakerWinsMF 7 (znPatternLines 7 [0, 1, 2, 4]) ∧
     (znPatternLines 7 [0, 1, 2, 4]).length = 14) ∧
    (MakerWinsBF 8 (znPatternLines 8 [0, 1, 2, 3]) ∧
     BreakerWinsMF 8 (znPatternLines 8 [0, 1, 2, 4]) ∧
     (znPatternLines 8 [0, 1, 2, 3]).length = 18 ∧
     (znPatternLines 8 [0, 1, 2, 4]).length = 32) ∧
    (BreakerWinsBF 9 (znPatternLines 9 [0, 1, 2, 3]) ∧
     MakerWinsBF 9 (znPatternLines 9 [0, 1, 2, 4]) ∧
     (znPatternLines 9 [0, 1, 2, 4]).length = 54) := by
  have h4ap := mb_4ap_cyclic_nonmonotonic_inversion_z7_z8_z9
  refine ⟨⟨h4ap.1,
           checkBreakerCert_sound 7 _ 12 false [] [] cert_z7_skew4_mf check_z7_skew4_mf,
           by decide⟩,
          ⟨h4ap.2.2.1,
           checkBreakerCert_sound 8 _ 12 false [] [] cert_z8_skew4_mf check_z8_skew4_mf,
           h4ap.2.2.2.2.2.1,
           by decide⟩,
          ⟨h4ap.2.2.2.1, ?_, by decide⟩⟩
  exact makerWinsBF_of_trans_b0 (by omega)
    (fun b x => (x + b) % 9) (fun b y => (y + (9 - b)) % 9)
    (fun b hb => by rw [Nat.zero_add, Nat.mod_eq_of_lt hb])
    check_z9_skew4_trans
    (checkMakerCert_sound 9 _ 12 false [] [0] cert_z9_skew4_bf_b0 check_z9_skew4_bf_b0)

private theorem check_f3sq_3ap_mf :
    checkMakerCert 9 f3sq3APLines 12 false [] [] cert_f3sq_3ap_mf = true := by decide

private theorem check_f3sq_3ap_bf_b0 :
    checkMakerCert 9 f3sq3APLines 12 false [] [0] cert_f3sq_3ap_bf_b0 = true := by decide

private theorem check_f3sq_3ap_trans :
    (List.range 9).all (fun b =>
      checkBijPreservesLines 9 f3sq3APLines
        (fun z => 3 * ((z / 3 + b / 3) % 3) + (z % 3 + b % 3) % 3)
        (fun z => 3 * ((z / 3 + (3 - b / 3)) % 3) + (z % 3 + (3 - b % 3)) % 3)) = true := by decide

private theorem check_z5_3ap_mf :
    checkMakerCert 5 (znPatternLines 5 [0, 1, 2]) 12 false [] [] cert_z5_3ap_mf = true := by decide

private theorem check_z5_3ap_bf :
    checkBreakerCert 5 (znPatternLines 5 [0, 1, 2]) 12 true [] [] cert_z5_3ap_bf = true := by decide

private theorem check_z7_3ap_bf_b0 :
    checkMakerCert 7 (znPatternLines 7 [0, 1, 2]) 12 false [] [0] cert_z7_3ap_bf_b0 = true := by decide

private theorem check_z7_3ap_trans :
    (List.range 7).all (fun b =>
      checkBijPreservesLines 7 (znPatternLines 7 [0, 1, 2])
        (fun x => (x + b) % 7) (fun y => (y + (7 - b)) % 7)) = true := by decide

/-- **Flagship Pillar 4B Theorem 4**: Exact 3-AP positional outcomes across `F_3^2` (`12` affine
    lines: Maker wins both MF and BF), `Z/5Z` (`10` lines: MF Maker, BF Breaker), and `Z/7Z`
    (`21` lines: BF Maker). -/
theorem mb_3ap_f3sq_and_cyclic_exact :
    MakerWinsMF 9 f3sq3APLines ∧
    MakerWinsBF 9 f3sq3APLines ∧
    f3sq3APLines.length = 12 ∧
    MakerWinsMF 5 (znPatternLines 5 [0, 1, 2]) ∧
    BreakerWinsBF 5 (znPatternLines 5 [0, 1, 2]) ∧
    MakerWinsBF 7 (znPatternLines 7 [0, 1, 2]) := by
  refine ⟨checkMakerCert_sound 9 _ 12 false [] [] cert_f3sq_3ap_mf check_f3sq_3ap_mf,
          ?_,
          by decide,
          checkMakerCert_sound 5 _ 12 false [] [] cert_z5_3ap_mf check_z5_3ap_mf,
          checkBreakerCert_sound 5 _ 12 true [] [] cert_z5_3ap_bf check_z5_3ap_bf,
          ?_⟩
  · exact makerWinsBF_of_trans_b0 (by omega)
      (fun b z => 3 * ((z / 3 + b / 3) % 3) + (z % 3 + b % 3) % 3)
      (fun b z => 3 * ((z / 3 + (3 - b / 3)) % 3) + (z % 3 + (3 - b % 3)) % 3)
      (fun b hb => by omega)
      check_f3sq_3ap_trans
      (checkMakerCert_sound 9 _ 12 false [] [0] cert_f3sq_3ap_bf_b0 check_f3sq_3ap_bf_b0)
  · exact makerWinsBF_of_trans_b0 (by omega)
      (fun b x => (x + b) % 7) (fun b y => (y + (7 - b)) % 7)
      (fun b hb => by rw [Nat.zero_add, Nat.mod_eq_of_lt hb])
      check_z7_3ap_trans
      (checkMakerCert_sound 7 _ 12 false [] [0] cert_z7_3ap_bf_b0 check_z7_3ap_bf_b0)

end InverseFrontier
