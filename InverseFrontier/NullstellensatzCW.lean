import InverseFrontier.Core

/-!
# InverseFrontier.NullstellensatzCW — Pillar 1:
# All-Variable Multivariate Alon Combinatorial Nullstellensatz,
# Erdős–Heilbronn Restricted Sumsets, All-Degree Chevalley–Warning,
# and Unconditional All-n Erdős–Ginzburg–Ziv (1961)

Zero-Mathlib Lean 4.36.0 formalization of:
1. Univariate polynomial factor theorem & root bound over `F_p` (via 5-line synthetic division)
2. Power-sum vanishing `∑_{x ∈ F_p} x^k ≡ 0 (mod p)` for `0 ≤ k < p - 1` (without primitive roots)
3. **Multivariate Alon Combinatorial Nullstellensatz (1999)** for all primes `p` and all `n ≥ 1`
4. **Cauchy–Davenport** & **Erdős–Heilbronn Restricted Sumset Theorem** (`|A +^ B| ≥ min(p, |A|+|B|-2)`
   for `|A| ≠ |B|`, and `|A +^ A| ≥ min(p, 2|A|-3)` for all nonempty `A ⊆ F_p`)
5. **All-Degree Chevalley–Warning Theorem** for arbitrary polynomial systems `∑ deg(f_j) < n`
6. **Erdős–Ginzburg–Ziv (1961) Theorem** for all `n ≥ 1` (prime case via CW + multiplicative lift)

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

namespace InverseFrontier.NullstellensatzCW

open InverseFrontier

/-! ## Section 1: Univariate Polynomials over `F_p` & Root Bound -/

/-- Coefficient of `X^k` in univariate polynomial `P` modulo `p`. -/
def uCoeff (p : Nat) (P : List Nat) (k : Nat) : Nat :=
  P.getD k 0 % p

/-- Horner evaluation of `P` at `x` modulo `p`. -/
def uEval (p : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | a :: cs, x => (a + x * uEval p cs x) % p

theorem uEval_mod (p : Nat) (P : List Nat) (x : Nat) :
    uEval p P x % p = uEval p P x := by
  cases P with
  | nil => simp [uEval]
  | cons a cs => simp [uEval]

theorem uEval_congr_x (p : Nat) (P : List Nat) {x y : Nat} (h : x % p = y % p) :
    uEval p P x = uEval p P y := by
  induction P with
  | nil => rfl
  | cons a cs ih =>
    simp only [uEval, ih]
    rw [Nat.add_mod, Nat.mul_mod x, h, ← Nat.mul_mod y, ← Nat.add_mod]

/-- Degree bound: all coefficients above `d` vanish mod `p`. -/
def uDegLe (p : Nat) (P : List Nat) (d : Nat) : Prop :=
  ∀ k : Nat, d < k → uCoeff p P k = 0

/-- Exact synthetic division `Q(X) = (P(X) - P(r)) / (X - r)`. -/
def uDivLin (p r : Nat) : List Nat → List Nat
  | [] => []
  | _ :: cs => uEval p cs r :: uDivLin p r cs

theorem uDivLin_length (p r : Nat) (P : List Nat) : (uDivLin p r P).length = P.length := by
  induction P with
  | nil => rfl
  | cons _ cs ih => simp [uDivLin, ih]

theorem uCoeff_zero_cons (p a : Nat) (cs : List Nat) : uCoeff p (a :: cs) 0 = a % p := rfl

theorem uCoeff_succ_cons (p a : Nat) (cs : List Nat) (k : Nat) :
    uCoeff p (a :: cs) (k + 1) = uCoeff p cs k := rfl

theorem uCoeff_nil (p k : Nat) : uCoeff p [] k = 0 := by
  simp [uCoeff]

theorem uEval_eq_zero_of_all_coeff_zero (p : Nat) (P : List Nat)
    (h : ∀ k, uCoeff p P k = 0) (x : Nat) : uEval p P x = 0 := by
  induction P with
  | nil => rfl
  | cons a cs ih =>
    simp only [uEval]
    have ha : a % p = 0 := h 0
    have hcs : uEval p cs x = 0 := ih (fun k => h (k + 1))
    rw [hcs, Nat.mul_zero, Nat.add_zero, ha]

/-- Exact remainder identity for `uDivLin`:
    `(x * Q(x) + P(r)) % p = (r * Q(x) + P(x)) % p`, i.e. `(x - r) Q(x) ≡ P(x) - P(r) (mod p)`. -/
theorem uDivLin_eval_eq (p r x : Nat) (P : List Nat) :
    (x * uEval p (uDivLin p r P) x + uEval p P r) % p =
    (r * uEval p (uDivLin p r P) x + uEval p P x) % p := by
  induction P with
  | nil => simp [uDivLin, uEval]
  | cons a cs ih =>
    simp only [uDivLin, uEval]
    -- Let Q := uEval p (uDivLin p r cs) x, E_r := uEval p cs r, E_x := uEval p cs x
    -- LHS = (x * ((E_r + x * Q) % p) + (a + r * E_r) % p) % p
    --     = (a + x * E_r + x * (x * Q) + r * E_r) % p
    -- RHS = (r * ((E_r + x * Q) % p) + (a + x * E_x) % p) % p
    --     = (a + r * E_r + r * (x * Q) + x * E_x) % p
    -- Since by IH: (x * Q + E_r) % p = (r * Q + E_x) % p, multiply by x and add a + r * E_r!
    have h1 : (x * ((uEval p cs r + x * uEval p (uDivLin p r cs) x) % p) +
        (a + r * uEval p cs r) % p) % p =
        (a + r * uEval p cs r + x * (x * uEval p (uDivLin p r cs) x + uEval p cs r)) % p := by
      rw [Nat.add_mod, Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod x, Nat.mod_mod, ← Nat.add_mod]
      congr 1
      rw [Nat.mul_add, Nat.mul_add]; omega
    have h2 : (r * ((uEval p cs r + x * uEval p (uDivLin p r cs) x) % p) +
        (a + x * uEval p cs x) % p) % p =
        (a + r * uEval p cs r + x * (r * uEval p (uDivLin p r cs) x + uEval p cs x)) % p := by
      rw [Nat.add_mod, Nat.mul_mod r, Nat.mod_mod, ← Nat.mul_mod r, Nat.mod_mod, ← Nat.add_mod]
      congr 1
      have hcomm : r * (x * uEval p (uDivLin p r cs) x) = x * (r * uEval p (uDivLin p r cs) x) := by
        rw [← Nat.mul_assoc, Nat.mul_comm r x, Nat.mul_assoc]
      rw [Nat.mul_add, Nat.mul_add, hcomm]; omega
    rw [h1, h2]
    rw [Nat.add_mod, Nat.mul_mod x, ih, ← Nat.mul_mod x, ← Nat.add_mod]

/-- When `uEval p P r = 0` and `uEval p P x = 0` with `x % p ≠ r % p`, `uEval p (uDivLin p r P) x = 0`. -/
theorem uDivLin_eval_zero_of_root {p r x : Nat} (hp : IsPrime p) {P : List Nat}
    (hPr : uEval p P r = 0) (hPx : uEval p P x = 0) (hne : x % p ≠ r % p) :
    uEval p (uDivLin p r P) x = 0 := by
  have h := uDivLin_eval_eq p r x P
  rw [hPr, hPx, Nat.add_zero, Nat.add_zero] at h
  -- (x * Q) % p = (r * Q) % p => ((x + modNeg p r) * Q) % p = 0
  have hneg := add_modNeg (isPrime_pos hp) (a := r)
  have h0 : ((x + modNeg p r) * uEval p (uDivLin p r P) x) % p = 0 := by
    rw [Nat.add_mul, Nat.add_mod, h, ← Nat.add_mod, ← Nat.add_mul]
    rw [Nat.mul_mod, hneg, Nat.zero_mul, Nat.zero_mod]
  rcases mul_mod_eq_zero_of_prime hp h0 with hxr | hQ
  · exfalso
    have hEq : x % p = r % p := by
      have hsum1 : (x + modNeg p r + r) % p = (r + 0) % p := by
        rw [Nat.add_mod (x + modNeg p r), hxr, Nat.zero_add, Nat.add_zero, Nat.mod_mod]
      have hsum2 : (x + modNeg p r + r) % p = x % p := by
        rw [Nat.add_assoc, Nat.add_comm (modNeg p r) r, Nat.add_mod, hneg, Nat.add_zero, Nat.mod_mod]
      rw [hsum2, Nat.add_zero] at hsum1
      exact hsum1
    exact hne hEq
  · rw [uEval_mod] at hQ
    exact hQ

theorem uCoeff_uDivLin_of_degLe {p r d : Nat} {P : List Nat} (hd : uDegLe p P (d + 1)) :
    uDegLe p (uDivLin p r P) d ∧ uCoeff p (uDivLin p r P) d = uCoeff p P (d + 1) := by
  induction P generalizing d with
  | nil =>
    refine ⟨fun k _ => uCoeff_nil p k, by simp [uDivLin, uCoeff]⟩
  | cons a cs ih =>
    cases d with
    | zero =>
      -- P = a :: cs has degree ≤ 1, so cs has degree ≤ 0 (i.e. all k ≥ 1 vanish)
      have hcs0 : ∀ k, 0 < k → uCoeff p cs k = 0 := fun k hk => hd (k + 1) (by omega)
      have hEval_cs : uEval p cs r = uCoeff p cs 0 := by
        cases cs with
        | nil => simp [uEval, uCoeff]
        | cons b ts =>
          simp only [uEval, uCoeff_zero_cons]
          have hts : uEval p ts r = 0 :=
            uEval_eq_zero_of_all_coeff_zero p ts (fun k => hcs0 (k + 1) (by omega)) r
          rw [hts, Nat.mul_zero, Nat.add_zero]
      have hDiv_zero : ∀ k, uCoeff p (uDivLin p r cs) k = 0 := by
        intro k
        have hdrop : ∀ (L : List Nat) (m : Nat),
            (∀ j, uCoeff p L j = 0) → uCoeff p (uDivLin p r L) m = 0 := by
          intro L
          induction L with
          | nil => intro m _; exact uCoeff_nil p m
          | cons c us ihu =>
            intro m hL
            cases m with
            | zero =>
              simp only [uDivLin, uCoeff_zero_cons]
              have hus := uEval_eq_zero_of_all_coeff_zero p us (fun j => hL (j + 1)) r
              rw [hus, Nat.zero_mod]
            | succ m => exact ihu m (fun j => hL (j + 1))
        cases cs with
        | nil => exact uCoeff_nil p k
        | cons b ts =>
          cases k with
          | zero =>
            simp only [uDivLin, uCoeff_zero_cons]
            have hts := uEval_eq_zero_of_all_coeff_zero p ts (fun j => hcs0 (j + 1) (by omega)) r
            rw [hts, Nat.zero_mod]
          | succ k => exact hdrop ts k (fun j => hcs0 (j + 1) (by omega))
      refine ⟨fun k hk => ?_, ?_⟩
      · cases k with
        | zero => omega
        | succ k => exact hDiv_zero k
      · simp only [uDivLin, uCoeff_zero_cons, hEval_cs, uCoeff_succ_cons]
        exact Nat.mod_mod _ _
    | succ d =>
      have hcs : uDegLe p cs (d + 1) := fun k hk => hd (k + 1) (by omega)
      have hrec := ih hcs
      refine ⟨fun k hk => ?_, ?_⟩
      · cases k with
        | zero => omega
        | succ k => exact hrec.1 k (by omega)
      · exact hrec.2

/-- **Univariate Root Bound over `F_p`**: a polynomial of degree `≤ d` with a nonzero
    coefficient in `0..d` has at most `d` roots pairwise distinct modulo `p`. -/
theorem upoly_roots_le_deg {p : Nat} (hp : IsPrime p) :
    ∀ (d : Nat) (P : List Nat) (S : List Nat),
      uDegLe p P d →
      (∃ k, k ≤ d ∧ uCoeff p P k ≠ 0) →
      (S.map (· % p)).Nodup →
      (∀ r ∈ S, uEval p P r = 0) →
      S.length ≤ d := by
  intro d
  induction d with
  | zero =>
    intro P S hdeg ⟨k, hk, hnz⟩ _ hroots
    have hk0 : k = 0 := by omega
    subst hk0
    cases S with
    | nil => exact Nat.zero_le 0
    | cons r rs =>
      exfalso
      have hr : uEval p P r = 0 := hroots r (List.mem_cons_self ..)
      cases P with
      | nil => exact hnz (uCoeff_nil p 0)
      | cons a cs =>
        have hcs : uEval p cs r = 0 :=
          uEval_eq_zero_of_all_coeff_zero p cs (fun j => hdeg (j + 1) (by omega)) r
        simp only [uEval, hcs, Nat.mul_zero, Nat.add_zero] at hr
        exact hnz hr
  | succ d ih =>
    intro P S hdeg ⟨k, hk, hnz⟩ hnd hroots
    by_cases htop : uCoeff p P (d + 1) = 0
    · have hdeg' : uDegLe p P d := by
        intro j hj
        by_cases hj1 : j = d + 1
        · subst hj1; exact htop
        · exact hdeg j (by omega)
      have hk' : k ≤ d := by
        by_cases hkeq : k = d + 1
        · subst hkeq; exact absurd htop hnz
        · omega
      exact Nat.le_trans (ih P S hdeg' ⟨k, hk', hnz⟩ hnd hroots) (Nat.le_succ d)
    · cases S with
      | nil => exact Nat.zero_le _
      | cons r rs =>
        have hr_root : uEval p P r = 0 := hroots r (List.mem_cons_self ..)
        have hnd' : (r % p :: rs.map (· % p)).Nodup := by rw [List.map_cons] at hnd; exact hnd
        have hnd_cons := List.nodup_cons.mp hnd'
        have hr_not_in : r % p ∉ rs.map (· % p) := hnd_cons.1
        have hrs_nd : (rs.map (· % p)).Nodup := hnd_cons.2
        have hdiv := uCoeff_uDivLin_of_degLe (p := p) (r := r) hdeg
        have hQ_roots : ∀ x ∈ rs, uEval p (uDivLin p r P) x = 0 := by
          intro x hx
          have hne : x % p ≠ r % p := by
            intro heq
            exact hr_not_in (heq ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
          exact uDivLin_eval_zero_of_root hp hr_root (hroots x (List.mem_cons_of_mem r hx)) hne
        have hQ_nz : ∃ j, j ≤ d ∧ uCoeff p (uDivLin p r P) j ≠ 0 :=
          ⟨d, Nat.le_refl d, by rw [hdiv.2]; exact htop⟩
        have hlen := ih (uDivLin p r P) rs hdiv.1 hQ_nz hrs_nd hQ_roots
        simp only [List.length_cons]
        omega

/-- Helper polynomial `X^k - 1` modulo `p` (for `k ≥ 1`). -/
def xPowSubOne (p k : Nat) : List Nat :=
  (p - 1) :: (List.replicate (k - 1) 0 ++ [1])

theorem uEval_xPowSubOne {p k : Nat} (_hp : IsPrime p) (hk : 1 ≤ k) (x : Nat) :
    uEval p (xPowSubOne p k) x = (x ^ k + (p - 1)) % p := by
  have hrep : ∀ m : Nat, uEval p (List.replicate m 0 ++ [1]) x = x ^ m % p := by
    intro m
    induction m with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, uEval, Nat.mul_zero, Nat.add_zero, Nat.pow_zero]
    | succ m ihm =>
      simp only [List.replicate_succ, List.cons_append, uEval, ihm, Nat.zero_add]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ, Nat.mul_comm]
  unfold xPowSubOne
  simp only [uEval, hrep (k - 1)]
  rw [Nat.add_mod, Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod x]
  have hpow : x * x ^ (k - 1) = x ^ k := by
    cases k with
    | zero => omega
    | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, ← Nat.add_mod, Nat.add_comm]

/-- For every prime `p` and `1 ≤ k < p - 1`, there exists `a ∈ [1..p-1]` with `a^k % p ≠ 1`. -/
theorem exists_pow_ne_one {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hk2 : k < p - 1) :
    ∃ a : Nat, 1 ≤ a ∧ a < p ∧ a ^ k % p ≠ 1 := by
  by_cases hex : ∃ a ∈ nzList p, a ^ k % p ≠ 1
  · rcases hex with ⟨a, ha, hne⟩
    have ha' := mem_nzList.mp ha
    exact ⟨a, ha'.1, ha'.2, hne⟩
  · exfalso
    have hall : ∀ a ∈ nzList p, uEval p (xPowSubOne p k) a = 0 := by
      intro a ha
      have ha1 : a ^ k % p = 1 := by
        by_cases h : a ^ k % p = 1
        · exact h
        · exact absurd ⟨a, ha, h⟩ hex
      rw [uEval_xPowSubOne hp hk1, Nat.add_mod, ha1]
      have hsum : (1 + (p - 1) % p) % p = 0 := by
        have hlt : p - 1 < p := by have := hp.1; omega
        rw [Nat.mod_eq_of_lt hlt]
        have : 1 + (p - 1) = p := by have := hp.1; omega
        rw [this, Nat.mod_self]
      exact hsum
    have hdeg : uDegLe p (xPowSubOne p k) k := by
      intro j hj
      unfold uCoeff xPowSubOne
      have hlen : ((p - 1) :: (List.replicate (k - 1) 0 ++ [1])).length = k + 1 := by
        simp; omega
      have hget : ((p - 1) :: (List.replicate (k - 1) 0 ++ [1])).getD j 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [hget, Nat.zero_mod]
    have htop : uCoeff p (xPowSubOne p k) k ≠ 0 := by
      unfold uCoeff xPowSubOne
      have hget : ((p - 1) :: (List.replicate (k - 1) 0 ++ [1])).getD k 0 = 1 := by
        cases k with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel, List.getD_cons_succ]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
          simp
      rw [hget, Nat.mod_eq_of_lt hp.1]; omega
    have hnd : ((nzList p).map (· % p)).Nodup := by
      refine nodup_map_on ?_ (nodup_nzList p)
      intro x hx y hy hxy
      have hx' := mem_nzList.mp hx
      have hy' := mem_nzList.mp hy
      rw [Nat.mod_eq_of_lt hx'.2, Nat.mod_eq_of_lt hy'.2] at hxy
      exact hxy
    have hle := upoly_roots_le_deg hp k (xPowSubOne p k) (nzList p) hdeg ⟨k, Nat.le_refl k, htop⟩ hnd hall
    rw [length_nzList] at hle
    omega

/-- **Power-Sum Vanishing Lemma over `F_p`**:
    for every prime `p` and every `0 ≤ k < p - 1`, `∑_{x=0}^{p-1} x^k ≡ 0 (mod p)`. -/
theorem sum_pow_mod_prime {p k : Nat} (hp : IsPrime p) (hk : k < p - 1) :
    listSum ((List.range p).map (fun x => x ^ k)) % p = 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    have h1 : (List.range p).map (fun x => x ^ 0) = (List.range p).map (fun _ => 1) := by
      congr 1
    rw [h1, listSum_map_const, List.length_range, Nat.mul_one, Nat.mod_self]
  · have hk1 : 1 ≤ k := by omega
    rcases exists_pow_ne_one hp hk1 hk with ⟨a, ha1, hap, hne⟩
    have ha_nd : ¬ p ∣ a := by
      intro hd; have : p ≤ a := Nat.le_of_dvd (by omega) hd; omega
    -- Multiplication by a permutes List.range p mod p!
    let L := List.range p
    let M := L.map (fun x => (a * x) % p)
    have hM_nodup : M.Nodup := by
      refine nodup_map_on ?_ List.nodup_range
      intro x hx y hy hxy
      have hxp : x < p := List.mem_range.mp hx
      have hyp : y < p := List.mem_range.mp hy
      have hinv := mul_modInv_eq_one hp.1 (coprime_of_prime_not_dvd hp ha_nd)
      have hm : ∀ z, (modInv p a * ((a * z) % p)) % p = z % p := by
        intro z
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have : modInv p a * (a * z) = (a * modInv p a) * z := by
          rw [← Nat.mul_assoc, Nat.mul_comm (modInv p a) a]
        rw [this, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod]
      have hEq : x % p = y % p := by rw [← hm x, hxy, hm y]
      rw [Nat.mod_eq_of_lt hxp, Nat.mod_eq_of_lt hyp] at hEq
      exact hEq
    have hM_sub : ∀ z ∈ M, z ∈ L := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
      exact List.mem_range.mpr (Nat.mod_lt _ (isPrime_pos hp))
    have hperm : M.Perm L :=
      perm_of_nodup_subset_eq_len hM_nodup List.nodup_range (by simp [M]) hM_sub
    have hsum_perm : listSum (M.map (fun x => x ^ k)) = listSum (L.map (fun x => x ^ k)) :=
      listSum_perm (hperm.map _)
    have hpow_mod : ∀ x : Nat, ((a * x) % p) ^ k % p = (a ^ k * x ^ k) % p := by
      intro x
      have hbase : ∀ m : Nat, ((a * x) % p) ^ m % p = (a * x) ^ m % p := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihm, Nat.mod_mod, ← Nat.mul_mod]
      rw [hbase k, Nat.mul_pow]
    have hL_eq : listSum (M.map (fun x => x ^ k)) % p =
        (a ^ k * listSum (L.map (fun x => x ^ k))) % p := by
      rw [← listSum_map_mod p M (fun x => x ^ k)]
      have hmap : M.map (fun x => x ^ k % p) = L.map (fun x => (a ^ k * x ^ k) % p) := by
        simp only [M, List.map_map]
        apply List.map_congr_left
        intro x _; exact hpow_mod x
      rw [hmap, listSum_map_mod p L (fun x => a ^ k * x ^ k), listSum_map_mul_left]
    rw [hsum_perm] at hL_eq
    -- S % p = (a^k * S) % p, with a^k % p ≠ 1 => ((a^k + modNeg p 1) * S) % p = 0
    let S := listSum (L.map (fun x => x ^ k))
    have hneg1 := add_modNeg (isPrime_pos hp) (a := 1)
    have hzero : ((a ^ k + modNeg p 1) * S) % p = 0 := by
      rw [Nat.add_mul, Nat.add_mod, ← hL_eq, ← Nat.add_mod]
      have h2 : (S + modNeg p 1 * S) % p = ((1 + modNeg p 1) * S) % p := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [h2, Nat.mul_mod, hneg1, Nat.zero_mul, Nat.zero_mod]
    rcases mul_mod_eq_zero_of_prime hp hzero with hak | hS
    · exfalso
      have h1 : a ^ k % p = 1 % p := by
        have hA : (a ^ k + modNeg p 1 + 1) % p = 1 % p := by
          rw [Nat.add_mod (a ^ k + modNeg p 1), hak, Nat.zero_add, Nat.mod_mod]
        have hB : (a ^ k + modNeg p 1 + 1) % p = a ^ k % p := by
          rw [Nat.add_assoc, Nat.add_comm (modNeg p 1) 1, Nat.add_mod, hneg1, Nat.add_zero, Nat.mod_mod]
        rw [hB] at hA; exact hA
      rw [Nat.mod_eq_of_lt hp.1] at h1
      exact hne h1
    · exact hS

/-! ## Section 2: Recursive Multivariate Polynomials `MPoly n` over `F_p` -/

inductive MPoly0 : Type
  | const : Nat → MPoly0

inductive MPolyS (α : Type) : Type
  | poly : List α → MPolyS α

/-- Recursive `n`-variable polynomial with `Nat` coefficients (interpreted modulo `p`).
    `MPoly 0 = MPoly0`, `MPoly (n + 1) = MPolyS (MPoly n)`. -/
abbrev MPoly : Nat → Type
  | 0 => MPoly0
  | n + 1 => MPolyS (MPoly n)

@[match_pattern] abbrev MPoly.const (c : Nat) : MPoly 0 := MPoly0.const c
@[match_pattern] abbrev MPoly.poly {n : Nat} (cs : List (MPoly n)) : MPoly (n + 1) := MPolyS.poly cs

/-- Zero polynomial in `n` variables. -/
def mZero : (n : Nat) → MPoly n
  | 0 => MPoly.const 0
  | _ + 1 => MPoly.poly []

/-- Constant polynomial `c` in `n` variables. -/
def mConst : (n : Nat) → Nat → MPoly n
  | 0, c => MPoly.const c
  | n + 1, c => MPoly.poly [mConst n c]

/-- Evaluation of `MPoly n` at `v : Fin n → Nat` modulo `p` (structural recursion on `n`). -/
def mEval (p : Nat) : {n : Nat} → MPoly n → (Fin n → Nat) → Nat
  | 0, MPoly.const c, _ => c % p
  | _ + 1, MPoly.poly cs, v =>
      uEval p (cs.map (fun c => mEval p c (fun i => v i.castSucc))) (v (Fin.last _))

abbrev mEvalList (p : Nat) {n : Nat} (v0 : Fin n → Nat) (xn : Nat) (cs : List (MPoly n)) : Nat :=
  uEval p (cs.map (fun c => mEval p c v0)) xn

theorem mEval_mod (p : Nat) {n : Nat} (f : MPoly n) (v : Fin n → Nat) :
    mEval p f v % p = mEval p f v := by
  cases n with
  | zero =>
    cases f with | const c => simp [mEval]
  | succ n =>
    cases f with | poly cs =>
    simp only [mEval]
    exact uEval_mod p _ _

theorem mEval_poly_eq_uEval (p : Nat) {n : Nat} (cs : List (MPoly n)) (v : Fin (n + 1) → Nat) :
    mEval p (MPoly.poly cs) v =
    uEval p (cs.map (fun c => mEval p c (fun i => v i.castSucc))) (v (Fin.last n)) := rfl

theorem mEval_zero (p : Nat) {n : Nat} (v : Fin n → Nat) : mEval p (mZero n) v = 0 := by
  cases n with
  | zero => simp [mZero, mEval]
  | succ n => simp [mZero, mEval, uEval]

theorem mEval_const (p : Nat) {n : Nat} (c : Nat) (v : Fin n → Nat) :
    mEval p (mConst n c) v = c % p := by
  induction n with
  | zero => simp [mConst, mEval]
  | succ n ih =>
    simp only [mConst, mEval, List.map_cons, List.map_nil, uEval, ih, Nat.mul_zero, Nat.add_zero, Nat.mod_mod]

/-- Coefficient of monomial `∏_i x_i^(e i)` modulo `p`. -/
def mCoeff (p : Nat) : {n : Nat} → MPoly n → (Fin n → Nat) → Nat
  | 0, MPoly.const c, _ => c % p
  | n + 1, MPoly.poly cs, e =>
      mCoeff p (cs.getD (e (Fin.last n)) (mZero n)) (fun i => e i.castSucc)

theorem mCoeff_zero (p : Nat) {n : Nat} (e : Fin n → Nat) : mCoeff p (mZero n) e = 0 := by
  induction n with
  | zero => simp [mZero, mCoeff]
  | succ n ih =>
    simp only [mZero, mCoeff, List.getD_nil]
    exact ih _

theorem mCoeff_mod (p : Nat) {n : Nat} (f : MPoly n) (e : Fin n → Nat) :
    mCoeff p f e % p = mCoeff p f e := by
  induction n with
  | zero =>
    cases f with | const c => simp [mCoeff]
  | succ n ih =>
    cases f with | poly cs =>
    simp only [mCoeff]
    exact ih _ _

/-- Sum of exponents `∑_{i : Fin n} e i`. -/
def expSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, e => expSum (fun i : Fin n => e i.castSucc) + e (Fin.last n)

/-- Total degree bound: every monomial of total degree `> d` has zero coefficient mod `p`. -/
def mDegLe (p : Nat) {n : Nat} (f : MPoly n) (d : Nat) : Prop :=
  ∀ e : Fin n → Nat, d < expSum e → mCoeff p f e = 0

theorem mDegLe_mono {p : Nat} {n : Nat} {f : MPoly n} {d₁ d₂ : Nat}
    (h : mDegLe p f d₁) (hle : d₁ ≤ d₂) : mDegLe p f d₂ :=
  fun e he => h e (by omega)

theorem mDegLe_zero (p : Nat) (n d : Nat) : mDegLe p (mZero n) d :=
  fun e _ => mCoeff_zero p e

/-- Scalar multiplication of `MPoly n`. -/
def mScale (p s : Nat) : {n : Nat} → MPoly n → MPoly n
  | 0, MPoly.const c => MPoly.const ((s * c) % p)
  | _ + 1, MPoly.poly cs => MPoly.poly (cs.map (mScale p s))

theorem mEval_scale (p s : Nat) {n : Nat} (f : MPoly n) (v : Fin n → Nat) :
    mEval p (mScale p s f) v = (s * mEval p f v) % p := by
  induction n with
  | zero =>
    cases f with | const c =>
    simp only [mScale, mEval, Nat.mod_mod]
    rw [Nat.mul_mod s (c % p), Nat.mod_mod, ← Nat.mul_mod]
  | succ n ih =>
    cases f with | poly cs =>
    simp only [mScale]
    rw [mEval_poly_eq_uEval, mEval_poly_eq_uEval]
    induction cs with
    | nil => simp [uEval]
    | cons c rest ihr =>
      simp only [List.map_cons, uEval]
      rw [ih c (fun i => v i.castSucc), ihr]
      rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod (v (Fin.last n)), Nat.mod_mod, ← Nat.mul_mod (v (Fin.last n)),
          ← Nat.add_mod]
      rw [Nat.mul_mod s, Nat.mod_mod, ← Nat.mul_mod s, Nat.mul_add]
      congr 1
      have hcomm : v (Fin.last n) * (s * uEval p (List.map (fun c => mEval p c (fun i => v i.castSucc)) rest) (v (Fin.last n))) =
          s * (v (Fin.last n) * uEval p (List.map (fun c => mEval p c (fun i => v i.castSucc)) rest) (v (Fin.last n))) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (v (Fin.last n)) s, Nat.mul_assoc]
      rw [hcomm]

theorem mCoeff_scale (p s : Nat) {n : Nat} (f : MPoly n) (e : Fin n → Nat) :
    mCoeff p (mScale p s f) e = (s * mCoeff p f e) % p := by
  induction n with
  | zero =>
    cases f with | const c =>
    simp only [mScale, mCoeff, Nat.mod_mod]
    rw [Nat.mul_mod s (c % p), Nat.mod_mod, ← Nat.mul_mod]
  | succ n ih =>
    cases f with | poly cs =>
    simp only [mScale, mCoeff]
    by_cases hlt : e (Fin.last n) < cs.length
    · have hget1 : (cs.map (mScale p s)).getD (e (Fin.last n)) (mZero n) =
          mScale p s (cs[e (Fin.last n)]'hlt) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hlt)]
        simp
      have hget2 : cs.getD (e (Fin.last n)) (mZero n) = cs[e (Fin.last n)]'hlt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
      rw [hget1, hget2]
      exact ih (cs[e (Fin.last n)]'hlt) _
    · have hget1 : (cs.map (mScale p s)).getD (e (Fin.last n)) (mZero n) = mZero n := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
      have hget2 : cs.getD (e (Fin.last n)) (mZero n) = mZero n := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hget1, hget2, mCoeff_zero, Nat.mul_zero, Nat.zero_mod]

/-- Pointwise list addition with zero padding. -/
def zipAdd {α : Type} (f : α → α → α) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => f x y :: zipAdd f xs ys

/-- Addition of `MPoly n` (structural recursion on `n`). -/
def mAdd (p : Nat) : {n : Nat} → MPoly n → MPoly n → MPoly n
  | 0, MPoly.const a, MPoly.const b => MPoly.const ((a + b) % p)
  | _ + 1, MPoly.poly cs, MPoly.poly ds => MPoly.poly (zipAdd (mAdd p) cs ds)

abbrev mAddList (p : Nat) {n : Nat} : List (MPoly n) → List (MPoly n) → List (MPoly n) :=
  zipAdd (mAdd p)

theorem mEval_add (p : Nat) {n : Nat} (f g : MPoly n) (v : Fin n → Nat) :
    mEval p (mAdd p f g) v = (mEval p f v + mEval p g v) % p := by
  induction n with
  | zero =>
    cases f; cases g
    simp only [mAdd, mEval, Nat.mod_mod]
    rw [Nat.add_mod]
  | succ n ih =>
    cases f with | poly cs =>
    cases g with | poly ds =>
    simp only [mAdd]
    rw [mEval_poly_eq_uEval, mEval_poly_eq_uEval, mEval_poly_eq_uEval]
    induction cs generalizing ds with
    | nil =>
      simp only [zipAdd, List.map_nil, uEval, Nat.zero_add]
      rw [uEval_mod]
    | cons c rest ihr =>
      cases ds with
      | nil =>
        simp only [zipAdd, List.map_nil, uEval, Nat.add_zero]
        rw [uEval_mod]
      | cons d rest' =>
        simp only [zipAdd, List.map_cons, uEval]
        rw [ih c d (fun i => v i.castSucc), ihr rest']
        rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod (v (Fin.last n)), Nat.mod_mod,
            ← Nat.mul_mod (v (Fin.last n)), ← Nat.add_mod]
        have hR : ((mEval p c (fun i => v i.castSucc) +
            v (Fin.last n) * uEval p (rest.map (fun c => mEval p c (fun i => v i.castSucc))) (v (Fin.last n))) % p +
            (mEval p d (fun i => v i.castSucc) +
            v (Fin.last n) * uEval p (rest'.map (fun c => mEval p c (fun i => v i.castSucc))) (v (Fin.last n))) % p) % p =
            (mEval p c (fun i => v i.castSucc) +
            v (Fin.last n) * uEval p (rest.map (fun c => mEval p c (fun i => v i.castSucc))) (v (Fin.last n)) +
            (mEval p d (fun i => v i.castSucc) +
            v (Fin.last n) * uEval p (rest'.map (fun c => mEval p c (fun i => v i.castSucc))) (v (Fin.last n)))) % p := by
          rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hR]; congr 1; rw [Nat.mul_add]; omega

theorem mCoeff_add (p : Nat) {n : Nat} (f g : MPoly n) (e : Fin n → Nat) :
    mCoeff p (mAdd p f g) e = (mCoeff p f e + mCoeff p g e) % p := by
  induction n with
  | zero =>
    cases f; cases g
    simp only [mAdd, mCoeff, Nat.mod_mod]
    rw [Nat.add_mod]
  | succ n ih =>
    cases f with | poly cs =>
    cases g with | poly ds =>
    simp only [mAdd, mCoeff]
    generalize e (Fin.last n) = k
    induction cs generalizing ds k with
    | nil =>
      simp only [zipAdd, List.getD_nil, mCoeff_zero, Nat.zero_add, mCoeff_mod]
    | cons c rest ihr =>
      cases ds with
      | nil =>
        simp only [zipAdd, List.getD_nil, mCoeff_zero, Nat.add_zero, mCoeff_mod]
      | cons d rest' =>
        cases k with
        | zero =>
          simp only [zipAdd, List.getD_cons_zero]
          exact ih c d _
        | succ k =>
          simp only [zipAdd, List.getD_cons_succ]
          exact ihr rest' k

theorem mDegLe_add {p : Nat} {n d : Nat} {f g : MPoly n}
    (hf : mDegLe p f d) (hg : mDegLe p g d) : mDegLe p (mAdd p f g) d := by
  intro e he
  rw [mCoeff_add, hf e he, hg e he, Nat.add_zero, Nat.zero_mod]

theorem mDegLe_scale {p s : Nat} {n d : Nat} {f : MPoly n}
    (hf : mDegLe p f d) : mDegLe p (mScale p s f) d := by
  intro e he
  rw [mCoeff_scale, hf e he, Nat.mul_zero, Nat.zero_mod]

/-- Shift `MPoly (n + 1)` by multiplying by `x_n^k`. -/
def mShiftTop {n : Nat} (k : Nat) : MPoly (n + 1) → MPoly (n + 1)
  | MPoly.poly cs => MPoly.poly (List.replicate k (mZero n) ++ cs)

theorem mEval_shiftTop (p : Nat) {n : Nat} (k : Nat) (f : MPoly (n + 1)) (v : Fin (n + 1) → Nat) :
    mEval p (mShiftTop k f) v = (v (Fin.last n) ^ k * mEval p f v) % p := by
  cases f with | poly cs =>
  simp only [mShiftTop]
  rw [mEval_poly_eq_uEval, mEval_poly_eq_uEval]
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.pow_zero, Nat.one_mul, uEval_mod]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, List.map_cons, uEval, mEval_zero, Nat.zero_add, ih]
    rw [Nat.mul_mod (v (Fin.last n)), Nat.mod_mod, ← Nat.mul_mod (v (Fin.last n)), Nat.pow_succ]
    congr 1
    rw [← Nat.mul_assoc, Nat.mul_comm (v (Fin.last n)) (v (Fin.last n) ^ k), Nat.mul_assoc]

theorem mCoeff_shiftTop (p : Nat) {n : Nat} (k : Nat) (f : MPoly (n + 1)) (e : Fin (n + 1) → Nat) :
    mCoeff p (mShiftTop k f) e =
      if e (Fin.last n) < k then 0
      else mCoeff p f (fun i => if _ : i.val = n then e (Fin.last n) - k else e i) := by
  cases f with | poly cs =>
  simp only [mShiftTop, mCoeff]
  by_cases hlt : e (Fin.last n) < k
  · simp only [hlt, ↓reduceIte]
    have hget : (List.replicate k (mZero n) ++ cs).getD (e (Fin.last n)) (mZero n) = mZero n := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; exact hlt)]
      simp [hlt]
    rw [hget, mCoeff_zero]
  · simp only [hlt, ↓reduceIte]
    have hget : (List.replicate k (mZero n) ++ cs).getD (e (Fin.last n)) (mZero n) =
        cs.getD (e (Fin.last n) - k) (mZero n) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), List.length_replicate]
      rw [List.getD_eq_getElem?_getD]
    rw [hget]
    have hlast : (Fin.last n).val = n := rfl
    simp only [hlast, ↓reduceDIte]
    congr 1
    funext i
    have hne : i.castSucc.val ≠ n := Nat.ne_of_lt i.isLt
    simp only [hne, ↓reduceDIte]

/-- Multiply `MPoly n` by a scalar `MPoly (n + 1)` lifted from a lower polynomial `c : MPoly n`. -/
def mMulBase (p : Nat) {n : Nat} (c : MPoly n) (g : List Nat) : MPoly (n + 1) :=
  MPoly.poly (g.map (fun a => mScale p a c))

theorem mEval_mMulBase (p : Nat) {n : Nat} (c : MPoly n) (g : List Nat) (v : Fin (n + 1) → Nat) :
    mEval p (mMulBase p c g) v =
      (mEval p c (fun i => v i.castSucc) * uEval p g (v (Fin.last n))) % p := by
  unfold mMulBase
  rw [mEval_poly_eq_uEval]
  induction g with
  | nil => simp [uEval]
  | cons a rest ih =>
    simp only [List.map_cons, uEval, mEval_scale, ih]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod (v (Fin.last n)), Nat.mod_mod,
        ← Nat.mul_mod (v (Fin.last n)), ← Nat.add_mod]
    rw [Nat.mul_mod (mEval p c _), Nat.mod_mod, ← Nat.mul_mod (mEval p c _), Nat.mul_add]
    congr 1
    rw [Nat.mul_comm a (mEval p c _)]
    have hcomm : v (Fin.last n) * (mEval p c (fun i => v i.castSucc) * uEval p rest (v (Fin.last n))) =
        mEval p c (fun i => v i.castSucc) * (v (Fin.last n) * uEval p rest (v (Fin.last n))) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (v (Fin.last n)), Nat.mul_assoc]
    rw [hcomm]

theorem mCoeff_mMulBase (p : Nat) {n : Nat} (c : MPoly n) (g : List Nat) (e : Fin (n + 1) → Nat) :
    mCoeff p (mMulBase p c g) e = (uCoeff p g (e (Fin.last n)) * mCoeff p c (fun i => e i.castSucc)) % p := by
  unfold mMulBase
  simp only [mCoeff, uCoeff]
  by_cases hlt : e (Fin.last n) < g.length
  · have h1 : (g.map (fun a => mScale p a c)).getD (e (Fin.last n)) (mZero n) =
        mScale p (g[e (Fin.last n)]'hlt) c := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hlt)]; simp
    have h2 : g.getD (e (Fin.last n)) 0 = g[e (Fin.last n)]'hlt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    rw [h1, h2, mCoeff_scale, Nat.mul_mod (g[e (Fin.last n)]'hlt % p), Nat.mod_mod, ← Nat.mul_mod]
  · have h1 : (g.map (fun a => mScale p a c)).getD (e (Fin.last n)) (mZero n) = mZero n := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    have h2 : g.getD (e (Fin.last n)) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [h1, h2, mCoeff_zero, Nat.zero_mod, Nat.zero_mul, Nat.zero_mod]

/-- Univariate polynomial multiplication modulo `p`. -/
def uAdd (p : Nat) : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) % p :: uAdd p xs ys

def uMulLin (p r : Nat) (g : List Nat) : List Nat :=
  -- Computes (X - r) * g = (-r) * g + X * g
  uAdd p (g.map (fun a => (modNeg p r * a) % p)) (0 :: g)

theorem uEval_uAdd (p : Nat) (f g : List Nat) (x : Nat) :
    uEval p (uAdd p f g) x = (uEval p f x + uEval p g x) % p := by
  induction f generalizing g with
  | nil => simp [uAdd, uEval, uEval_mod]
  | cons a xs ih =>
    cases g with
    | nil => simp [uAdd, uEval]
    | cons b ys =>
      simp only [uAdd, uEval, ih]
      rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod x, ← Nat.add_mod]
      have hR : ((a + x * uEval p xs x) % p + (b + x * uEval p ys x) % p) % p =
          ((a + x * uEval p xs x) + (b + x * uEval p ys x)) % p := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hR]; congr 1; rw [Nat.mul_add]; omega

theorem uEval_uMulLin {p : Nat} (_hp : IsPrime p) (r : Nat) (g : List Nat) (x : Nat) :
    uEval p (uMulLin p r g) x = ((x + modNeg p r) * uEval p g x) % p := by
  unfold uMulLin
  rw [uEval_uAdd]
  have hscale : uEval p (g.map (fun a => (modNeg p r * a) % p)) x = (modNeg p r * uEval p g x) % p := by
    induction g with
    | nil => simp [uEval]
    | cons a rest ih =>
      simp only [List.map_cons, uEval, ih]
      rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod x, ← Nat.add_mod]
      rw [Nat.mul_mod (modNeg p r), Nat.mod_mod, ← Nat.mul_mod (modNeg p r), Nat.mul_add]
      congr 1
      rw [← Nat.mul_assoc, Nat.mul_comm x (modNeg p r), Nat.mul_assoc]
  rw [hscale]
  simp only [uEval, Nat.zero_add]
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm (modNeg p r * _), ← Nat.add_mul]

/-- Monic vanishing polynomial `∏_{s ∈ S} (X - s)` of degree `S.length`. -/
def vanishPoly (p : Nat) : List Nat → List Nat
  | [] => [1 % p]
  | s :: ss => uMulLin p s (vanishPoly p ss)

theorem vanishPoly_length (p : Nat) (S : List Nat) : (vanishPoly p S).length = S.length + 1 := by
  have hAddLen : ∀ l₁ l₂ : List Nat, (uAdd p l₁ l₂).length = max l₁.length l₂.length := by
    intro l₁
    induction l₁ with
    | nil => intro l₂; simp [uAdd]
    | cons a xs ih =>
      intro l₂
      cases l₂ with
      | nil => simp [uAdd]
      | cons b ys => simp [uAdd, ih]
  induction S with
  | nil => rfl
  | cons s ss ih =>
    simp only [vanishPoly, uMulLin, hAddLen, List.length_map, List.length_cons, ih]
    exact Nat.max_eq_right (Nat.le_succ _)

theorem vanishPoly_top_coeff {p : Nat} (hp : IsPrime p) (S : List Nat) :
    uCoeff p (vanishPoly p S) S.length = 1 := by
  have hAddCoeff : ∀ (l₁ l₂ : List Nat) (k : Nat),
      uCoeff p (uAdd p l₁ l₂) k = (uCoeff p l₁ k + uCoeff p l₂ k) % p := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ k; simp [uAdd, uCoeff]
    | cons a xs ih =>
      intro l₂ k
      cases l₂ with
      | nil => simp [uAdd, uCoeff]
      | cons b ys =>
        cases k with
        | zero =>
          simp only [uAdd, uCoeff_zero_cons, Nat.mod_mod]
          rw [Nat.add_mod]
        | succ k => exact ih ys k
  induction S with
  | nil =>
    simp only [vanishPoly, List.length_nil, uCoeff_zero_cons, Nat.mod_eq_of_lt hp.1]
  | cons s ss ih =>
    simp only [vanishPoly, uMulLin, List.length_cons, hAddCoeff]
    have hmap0 : uCoeff p ((vanishPoly p ss).map (fun a => (modNeg p s * a) % p)) (ss.length + 1) = 0 := by
      unfold uCoeff
      have hlen : ((vanishPoly p ss).map (fun a => (modNeg p s * a) % p)).length = ss.length + 1 := by
        rw [List.length_map, vanishPoly_length]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
    rw [hmap0, Nat.zero_add, uCoeff_succ_cons, ih, Nat.mod_eq_of_lt hp.1]

theorem vanishPoly_eval_zero {p : Nat} (hp : IsPrime p) (S : List Nat) {r : Nat} (hr : r ∈ S) :
    uEval p (vanishPoly p S) r = 0 := by
  induction S with
  | nil => cases hr
  | cons s ss ih =>
    simp only [vanishPoly]
    rw [uEval_uMulLin hp]
    rcases List.mem_cons.mp hr with rfl | hmem
    · rw [Nat.mul_mod, add_modNeg (isPrime_pos hp), Nat.zero_mul, Nat.zero_mod]
    · rw [ih hmem, Nat.mul_zero, Nat.zero_mod]

/-- Monic top-variable reduction of `MPoly (n + 1)` modulo `g = vanishPoly p S` (degree `t + 1`).
    Reduces `MPoly.poly cs` from top-index downward so every coefficient at index `≥ t + 1` vanishes. -/
def mReduceStep (p : Nat) {n : Nat} (g : List Nat) (t : Nat) (k : Nat) (f : MPoly (n + 1)) : MPoly (n + 1) :=
  match f with
  | MPoly.poly cs =>
    if k ≤ t then f
    else
      let ck := cs.getD k (mZero n)
      -- Subtract ck * X^(k - (t + 1)) * g(X) by adding (p - 1) * ck * X^(k - (t + 1)) * g(X)
      mAdd p f (mShiftTop (k - (t + 1)) (mMulBase p (mScale p (p - 1) ck) g))

def mReduceTop (p : Nat) {n : Nat} (g : List Nat) (t : Nat) : Nat → MPoly (n + 1) → MPoly (n + 1)
  | 0, f => f
  | k + 1, f => mReduceTop p g t k (mReduceStep p g t (k + 1) f)

theorem mEval_mReduceStep {p : Nat} (_hp : IsPrime p) {n : Nat} (g : List Nat) (t k : Nat)
    (f : MPoly (n + 1)) (v : Fin (n + 1) → Nat) (hg : uEval p g (v (Fin.last n)) = 0) :
    mEval p (mReduceStep p g t k f) v = mEval p f v := by
  cases f with | poly cs =>
  unfold mReduceStep
  by_cases hle : k ≤ t
  · simp [hle]
  · simp only [hle, ↓reduceIte]
    rw [mEval_add, mEval_shiftTop, mEval_mMulBase, hg, Nat.mul_zero, Nat.zero_mod,
        Nat.mul_zero, Nat.zero_mod, Nat.add_zero, mEval_mod]

theorem mEval_mReduceTop {p : Nat} (hp : IsPrime p) {n : Nat} (g : List Nat) (t : Nat) :
    ∀ (m : Nat) (f : MPoly (n + 1)) (v : Fin (n + 1) → Nat),
      uEval p g (v (Fin.last n)) = 0 →
      mEval p (mReduceTop p g t m f) v = mEval p f v := by
  intro m
  induction m with
  | zero => intro f v _; rfl
  | succ m ih =>
    intro f v hg
    simp only [mReduceTop]
    rw [ih _ v hg, mEval_mReduceStep hp g t (m + 1) f v hg]

/-- Key invariance lemma for one reduction step `mReduceStep`:
    if `g` has length `t + 2` and leading coeff `uCoeff p g (t + 1) = 1`, and `f` has total degree `≤ D`
    and zero coefficients at top-degree `> k`, then `f' = mReduceStep p g t k f`:
    1. Still has total degree `≤ D`;
    2. Has zero coefficients at top-degree `≥ k` (when `k > t`);
    3. Preserves `mCoeff p f' e = mCoeff p f e` on EVERY monomial `e` with `expSum e = D` and `e_last ≤ t`! -/
theorem mReduceStep_invariants {p : Nat} (hp : IsPrime p) {n : Nat} (g : List Nat) (t k D : Nat)
    (hglen : g.length = t + 2) (hgtop : uCoeff p g (t + 1) = 1)
    {f : MPoly (n + 1)} (hdeg : mDegLe p f D)
    (hhi : ∀ e : Fin (n + 1) → Nat, k < e (Fin.last n) → mCoeff p f e = 0) :
    mDegLe p (mReduceStep p g t k f) D ∧
    (t < k → ∀ e : Fin (n + 1) → Nat, k ≤ e (Fin.last n) → mCoeff p (mReduceStep p g t k f) e = 0) ∧
    (∀ e : Fin (n + 1) → Nat, expSum e = D → e (Fin.last n) ≤ t →
      mCoeff p (mReduceStep p g t k f) e = mCoeff p f e) := by
  cases f with | poly cs =>
  unfold mReduceStep
  by_cases hle : k ≤ t
  · simp only [hle, ↓reduceIte]
    exact ⟨hdeg, fun h => by omega, fun _ _ _ => trivial⟩
  · simp only [hle, ↓reduceIte]
    have htk : t < k := by omega
    -- Helper: coeff of the subtracted term at any exponent e
    have hsub_coeff : ∀ e : Fin (n + 1) → Nat,
        mCoeff p (mShiftTop (k - (t + 1)) (mMulBase p (mScale p (p - 1) (cs.getD k (mZero n))) g)) e =
        if e (Fin.last n) < k - (t + 1) then 0
        else (uCoeff p g (e (Fin.last n) - (k - (t + 1))) *
              ((p - 1) * mCoeff p (cs.getD k (mZero n)) (fun i => e i.castSucc) % p)) % p := by
      intro e
      rw [mCoeff_shiftTop]
      by_cases hlt : e (Fin.last n) < k - (t + 1)
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        rw [mCoeff_mMulBase, mCoeff_scale]
        have hlast : (Fin.last n).val = n := rfl
        simp only [hlast, ↓reduceDIte]
        have hfun : (fun i : Fin n => if _ : i.castSucc.val = n then e (Fin.last n) - (k - (t + 1)) else e i.castSucc) =
            (fun i : Fin n => e i.castSucc) := by
          funext i
          have hne : i.castSucc.val ≠ n := Nat.ne_of_lt i.isLt
          simp only [hne, ↓reduceDIte]
        rw [hfun]
    -- Helper: mCoeff p (cs.getD k (mZero n)) e0 = 0 whenever expSum e0 + k > D!
    have hck_deg : ∀ e0 : Fin n → Nat, D < expSum e0 + k →
        mCoeff p (cs.getD k (mZero n)) e0 = 0 := by
      intro e0 he0
      let efull : Fin (n + 1) → Nat := fun i =>
        if h : i.val < n then e0 ⟨i.val, h⟩ else k
      have hlast : efull (Fin.last n) = k := by simp [efull]
      have hcast : (fun i : Fin n => efull i.castSucc) = e0 := by
        funext i; simp [efull, i.isLt]
      have hsum : expSum efull = expSum e0 + k := by
        simp only [expSum, hlast, hcast]
      have hz := hdeg efull (by omega)
      simp only [mCoeff, hlast, hcast] at hz
      exact hz
    have hg_zero_above : ∀ j : Nat, t + 1 < j → uCoeff p g j = 0 := by
      intro j hj
      unfold uCoeff
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
    refine ⟨?_, ?_, ?_⟩
    · -- 1. mDegLe p f' D
      intro e he
      rw [mCoeff_add, hdeg e he, Nat.zero_add, hsub_coeff]
      by_cases hlt : e (Fin.last n) < k - (t + 1)
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        by_cases hgt : t + 1 < e (Fin.last n) - (k - (t + 1))
        · rw [hg_zero_above _ hgt, Nat.zero_mul, Nat.zero_mod, Nat.zero_mod]
        · have hle_el : e (Fin.last n) ≤ k := by omega
          have he0 : D < expSum (fun i : Fin n => e i.castSucc) + k := by
            simp only [expSum] at he; omega
          rw [hck_deg _ he0, Nat.mul_zero, Nat.zero_mod, Nat.mul_zero, Nat.zero_mod, Nat.zero_mod]
    · -- 2. Vanishes at all e with k ≤ e (Fin.last n)
      intro _ e hek
      rw [mCoeff_add, hsub_coeff]
      have hnotlt : ¬ e (Fin.last n) < k - (t + 1) := by omega
      simp only [hnotlt, ↓reduceIte]
      by_cases heq : e (Fin.last n) = k
      · have hdiff : e (Fin.last n) - (k - (t + 1)) = t + 1 := by omega
        rw [hdiff, hgtop, Nat.one_mul, Nat.mod_mod]
        -- Goal: (mCoeff p (poly cs) e + (p - 1) * mCoeff p (cs.getD k _) e0 % p) % p = 0
        have hmc : mCoeff p (MPoly.poly cs) e = mCoeff p (cs.getD k (mZero n)) (fun i => e i.castSucc) := by
          simp only [mCoeff, heq]
        rw [hmc]
        let c := mCoeff p (cs.getD k (mZero n)) (fun i => e i.castSucc)
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsum : c + (p - 1) * c = p * c := by
          have : 1 + (p - 1) = p := by have := hp.1; omega
          calc
            c + (p - 1) * c = 1 * c + (p - 1) * c := by rw [Nat.one_mul]
            _ = (1 + (p - 1)) * c := (Nat.add_mul 1 (p - 1) c).symm
            _ = p * c := by rw [this]
        rw [hsum, Nat.mul_mod_right]
      · have hgt : k < e (Fin.last n) := by omega
        have hgt2 : t + 1 < e (Fin.last n) - (k - (t + 1)) := by omega
        rw [hhi e hgt, hg_zero_above _ hgt2, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.zero_mod]
    · -- 3. Preserves coeff on expSum e = D ∧ e (Fin.last n) ≤ t!
      intro e hsumD hlet
      rw [mCoeff_add, hsub_coeff]
      by_cases hlt : e (Fin.last n) < k - (t + 1)
      · simp only [hlt, ↓reduceIte, Nat.add_zero, mCoeff_mod]
      · simp only [hlt, ↓reduceIte]
        -- Since e (Fin.last n) ≤ t < k and expSum e0 + e (Fin.last n) = D, we have expSum e0 + k > D!
        have he0 : D < expSum (fun i : Fin n => e i.castSucc) + k := by
          simp only [expSum] at hsumD; omega
        rw [hck_deg _ he0, Nat.mul_zero, Nat.zero_mod, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, mCoeff_mod]

/-- Clean top-variable reduction spec. -/
theorem mReduceTop_full {p : Nat} (hp : IsPrime p) {n : Nat} (g : List Nat) (t D : Nat)
    (hglen : g.length = t + 2) (hgtop : uCoeff p g (t + 1) = 1) :
    ∀ (m : Nat) (f : MPoly (n + 1)),
      mDegLe p f D →
      (∀ e : Fin (n + 1) → Nat, max m t < e (Fin.last n) → mCoeff p f e = 0) →
      mDegLe p (mReduceTop p g t m f) D ∧
      (∀ e : Fin (n + 1) → Nat, t < e (Fin.last n) → mCoeff p (mReduceTop p g t m f) e = 0) ∧
      (∀ e : Fin (n + 1) → Nat, expSum e = D → e (Fin.last n) ≤ t →
        mCoeff p (mReduceTop p g t m f) e = mCoeff p f e) := by
  intro m
  induction m with
  | zero =>
    intro f hdeg hhi
    simp only [mReduceTop]
    exact ⟨hdeg, fun e he => hhi e (by omega), fun _ _ _ => trivial⟩
  | succ m ih =>
    intro f hdeg hhi
    simp only [mReduceTop]
    by_cases htm : t < m + 1
    · have hhi_step : ∀ e : Fin (n + 1) → Nat, m + 1 < e (Fin.last n) → mCoeff p f e = 0 :=
        fun e he => hhi e (by omega)
      have hstep := mReduceStep_invariants hp g t (m + 1) D hglen hgtop hdeg hhi_step
      have hhi' : ∀ e : Fin (n + 1) → Nat, max m t < e (Fin.last n) →
          mCoeff p (mReduceStep p g t (m + 1) f) e = 0 :=
        fun e he => hstep.2.1 htm e (by omega)
      have hrec := ih _ hstep.1 hhi'
      refine ⟨hrec.1, hrec.2.1, fun e hsum hle => ?_⟩
      rw [hrec.2.2 e hsum hle, hstep.2.2 e hsum hle]
    · -- m + 1 ≤ t: mReduceStep is literally identity!
      have hid : mReduceStep p g t (m + 1) f = f := by
        cases f; simp [mReduceStep, show m + 1 ≤ t by omega]
      rw [hid]
      have hhi' : ∀ e : Fin (n + 1) → Nat, max m t < e (Fin.last n) → mCoeff p f e = 0 :=
        fun e he => hhi e (by omega)
      exact ih f hdeg hhi'

/-- Helper: if `mCoeff p f e = 0` for all `e`, then `mEval p f v = 0` for all `v`. -/
theorem mEval_zero_of_all_coeff_zero (p : Nat) {n : Nat} (f : MPoly n)
    (h : ∀ e, mCoeff p f e = 0) (v : Fin n → Nat) : mEval p f v = 0 := by
  induction n with
  | zero =>
    cases f with | const c =>
    have hc := h (fun i => Fin.elim0 i)
    simpa [mEval, mCoeff] using hc
  | succ n ih =>
    cases f with | poly cs =>
    rw [mEval_poly_eq_uEval]
    apply uEval_eq_zero_of_all_coeff_zero
    intro k
    unfold uCoeff
    by_cases hlt : k < cs.length
    · have h1 : (cs.map (fun c => mEval p c (fun i => v i.castSucc))).getD k 0 =
          mEval p (cs[k]'hlt) (fun i => v i.castSucc) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hlt)]; simp
      rw [h1]
      have hcz : ∀ e0 : Fin n → Nat, mCoeff p (cs[k]'hlt) e0 = 0 := by
        intro e0
        let ef : Fin (n + 1) → Nat := fun i => if hi : i.val < n then e0 ⟨i.val, hi⟩ else k
        have hlast : ef (Fin.last n) = k := by simp [ef]
        have hcast : (fun i : Fin n => ef i.castSucc) = e0 := by funext i; simp [ef, i.isLt]
        have h0 := h ef
        simp only [mCoeff, hlast, hcast] at h0
        have hget : cs.getD k (mZero n) = cs[k]'hlt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
        rw [hget] at h0
        exact h0
      rw [ih (cs[k]'hlt) hcz _, Nat.zero_mod]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      simp

/-- **THEOREM 1.1 — MULTIVARIATE ALON COMBINATORIAL NULLSTELLENSATZ (1999)**
    For EVERY prime `p`, EVERY dimension `n`, EVERY multivariate polynomial `f : MPoly n`
    of total degree `≤ expSum t` whose leading monomial `t` has nonzero coefficient `mCoeff p f t ≠ 0`,
    and EVERY family of finite subsets `S : Fin n → List Nat` (nodup mod `p`) with `t i < (S i).length`,
    there exists `v : Fin n → Nat` with `∀ i, v i ∈ S i` such that `mEval p f v ≠ 0`. -/
theorem multivariate_combinatorial_nullstellensatz {p : Nat} (hp : IsPrime p) :
    ∀ {n : Nat} (f : MPoly n) (t : Fin n → Nat) (S : Fin n → List Nat),
      mDegLe p f (expSum t) →
      mCoeff p f t ≠ 0 →
      (∀ i, ((S i).map (· % p)).Nodup) →
      (∀ i, t i < (S i).length) →
      ∃ v : Fin n → Nat, (∀ i, v i ∈ S i) ∧ mEval p f v ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro f t S _ hnz _ _
    cases f with | const c =>
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simpa [mEval, mCoeff] using hnz⟩
  | succ n ih =>
    intro f t S hdeg hnz hnd hlen
    by_cases hex : ∃ v : Fin (n + 1) → Nat, (∀ i, v i ∈ S i) ∧ mEval p f v ≠ 0
    · exact hex
    · exfalso
      have hall0 : ∀ v : Fin (n + 1) → Nat, (∀ i, v i ∈ S i) → mEval p f v = 0 := by
        intro v hv
        by_cases h0 : mEval p f v = 0
        · exact h0
        · exact absurd ⟨v, hv, h0⟩ hex
      let tLast := t (Fin.last n)
      let t0 : Fin n → Nat := fun i => t i.castSucc
      let S0 : Fin n → List Nat := fun i => S i.castSucc
      let SLast := (S (Fin.last n)).take (tLast + 1)
      have hSLast_len : SLast.length = tLast + 1 := by
        have := hlen (Fin.last n)
        simp only [SLast, List.length_take]; omega
      have hSLast_sub : ∀ x ∈ SLast, x ∈ S (Fin.last n) :=
        fun x hx => List.mem_of_mem_take hx
      have hSLast_nd : (SLast.map (· % p)).Nodup := by
        have hsub : (SLast.map (· % p)).Sublist ((S (Fin.last n)).map (· % p)) :=
          (List.take_sublist _ _).map _
        exact hsub.nodup (hnd (Fin.last n))
      let g := vanishPoly p SLast
      have hglen : g.length = tLast + 2 := by
        simp only [g, vanishPoly_length, hSLast_len]
      have hgtop : uCoeff p g (tLast + 1) = 1 := by
        have := vanishPoly_top_coeff hp SLast
        rw [hSLast_len] at this; exact this
      let D := expSum t
      have hhi0 : ∀ e : Fin (n + 1) → Nat, max D tLast < e (Fin.last n) → mCoeff p f e = 0 := by
        intro e he
        apply hdeg e
        simp only [D, tLast, expSum] at he ⊢; omega
      let r := mReduceTop p g tLast D f
      have hr_spec := mReduceTop_full hp g tLast D hglen hgtop D f hdeg hhi0
      -- Extract top-coefficient list of r
      cases hr_eq : r with
      | poly rcs =>
        let rTop : MPoly n := rcs.getD tLast (mZero n)
        -- Show rTop vanishes on all v0 ∈ ∏ S0
        have hrTop_zero : ∀ v0 : Fin n → Nat, (∀ i, v0 i ∈ S0 i) → mEval p rTop v0 = 0 := by
          intro v0 hv0
          let P : List Nat := rcs.map (fun c => mEval p c v0)
          have hP_roots : ∀ x ∈ SLast, uEval p P x = 0 := by
            intro x hx
            let v : Fin (n + 1) → Nat := fun i =>
              if hi : i.val < n then v0 ⟨i.val, hi⟩ else x
            have hv_in : ∀ i, v i ∈ S i := by
              intro i
              by_cases hi : i.val < n
              · simp only [v, hi, ↓reduceDIte]
                have hS : S i = S0 ⟨i.val, hi⟩ := congrArg S (Fin.ext rfl).symm
                rw [hS]; exact hv0 ⟨i.val, hi⟩
              · simp only [v, hi, ↓reduceDIte]
                have hS : S i = S (Fin.last n) := congrArg S (Fin.ext (show i.val = n by have := i.isLt; omega))
                rw [hS]; exact hSLast_sub x hx
            have hv_last : v (Fin.last n) = x := by simp [v]
            have hv_cast : (fun i : Fin n => v i.castSucc) = v0 := by funext i; simp [v, i.isLt]
            have hg0 : uEval p g (v (Fin.last n)) = 0 := by
              rw [hv_last]; exact vanishPoly_eval_zero hp SLast hx
            have hr0 : mEval p r v = 0 := by
              rw [mEval_mReduceTop hp g tLast D f v hg0]
              exact hall0 v hv_in
            rw [hr_eq, mEval_poly_eq_uEval, hv_last, hv_cast] at hr0
            exact hr0
          have hP_deg : uDegLe p P tLast := by
            intro k hk
            unfold uCoeff P
            by_cases hlt : k < rcs.length
            · have h1 : (rcs.map (fun c => mEval p c v0)).getD k 0 = mEval p (rcs[k]'hlt) v0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hlt)]; simp
              rw [h1]
              have hcz : ∀ e0 : Fin n → Nat, mCoeff p (rcs[k]'hlt) e0 = 0 := by
                intro e0
                let ef : Fin (n + 1) → Nat := fun i => if hi : i.val < n then e0 ⟨i.val, hi⟩ else k
                have hlast : ef (Fin.last n) = k := by simp [ef]
                have hcast : (fun i : Fin n => ef i.castSucc) = e0 := by funext i; simp [ef, i.isLt]
                have h0 : mCoeff p r ef = 0 := hr_spec.2.1 ef (by rw [hlast]; exact hk)
                rw [hr_eq] at h0
                simp only [mCoeff, hlast, hcast] at h0
                have hget : rcs.getD k (mZero n) = rcs[k]'hlt := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
                rw [hget] at h0; exact h0
              rw [mEval_zero_of_all_coeff_zero p (rcs[k]'hlt) hcz v0, Nat.zero_mod]
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; simp
          -- By univariate root bound, ALL coefficients of P in 0..tLast vanish!
          have hP_all0 : uCoeff p P tLast = 0 := by
            by_cases h0 : uCoeff p P tLast = 0
            · exact h0
            · exfalso
              have hle := upoly_roots_le_deg hp tLast P SLast hP_deg ⟨tLast, Nat.le_refl tLast, h0⟩ hSLast_nd hP_roots
              omega
          unfold uCoeff P at hP_all0
          by_cases hlt : tLast < rcs.length
          · have h1 : (rcs.map (fun c => mEval p c v0)).getD tLast 0 = mEval p (rcs[tLast]'hlt) v0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hlt)]; simp
            have h2 : rTop = rcs[tLast]'hlt := by
              unfold rTop; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
            rw [h1, mEval_mod] at hP_all0
            rw [h2]; exact hP_all0
          · have h2 : rTop = mZero n := by
              unfold rTop; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            rw [h2, mEval_zero]
        -- Show rTop has degree ≤ expSum t0 and nonzero coeff at t0!
        have hrTop_deg : mDegLe p rTop (expSum t0) := by
          intro e0 he0
          let ef : Fin (n + 1) → Nat := fun i => if hi : i.val < n then e0 ⟨i.val, hi⟩ else tLast
          have hlast : ef (Fin.last n) = tLast := by simp [ef]
          have hcast : (fun i : Fin n => ef i.castSucc) = e0 := by funext i; simp [ef, i.isLt]
          have hsum_gt : D < expSum ef := by
            simp only [D, expSum, hlast, hcast]
            change expSum t0 + tLast < expSum e0 + tLast
            omega
          have h0 : mCoeff p r ef = 0 := hr_spec.1 ef hsum_gt
          rw [hr_eq] at h0
          simp only [mCoeff, hlast, hcast] at h0
          exact h0
        have hrTop_nz : mCoeff p rTop t0 ≠ 0 := by
          have hEq : mCoeff p r t = mCoeff p f t := hr_spec.2.2 t rfl (Nat.le_refl tLast)
          rw [hr_eq] at hEq
          simp only [mCoeff] at hEq
          change mCoeff p (rcs.getD tLast (mZero n)) t0 ≠ 0
          rw [hEq]; exact hnz
        rcases ih rTop t0 S0 hrTop_deg hrTop_nz (fun i => hnd i.castSucc) (fun i => hlen i.castSucc) with
          ⟨v0, hv0, hne0⟩
        exact hne0 (hrTop_zero v0 hv0)

/-! ## Section 3: Cauchy–Davenport & Erdős–Heilbronn via Nullstellensatz -/

/-- Polynomial-list multiplication step for `mMul`. -/
def mMulStep (p : Nat) {n : Nat} (mulN : MPoly n → MPoly n → MPoly n) (ds : List (MPoly n)) :
    List (MPoly n) → MPoly (n + 1)
  | [] => mZero (n + 1)
  | c :: rest =>
      mAdd p (MPoly.poly (ds.map (fun d => mulN c d))) (mShiftTop 1 (mMulStep p mulN ds rest))

/-- General multiplication of `MPoly n` (structural recursion on `n`). -/
def mMul (p : Nat) : {n : Nat} → MPoly n → MPoly n → MPoly n
  | 0, MPoly.const a, MPoly.const b => MPoly.const ((a * b) % p)
  | _ + 1, MPoly.poly cs, MPoly.poly ds => mMulStep p (mMul p) ds cs

abbrev mMulList (p : Nat) {n : Nat} (g : MPoly (n + 1)) (cs : List (MPoly n)) : MPoly (n + 1) :=
  match g with
  | MPoly.poly ds => mMulStep p (mMul p) ds cs

theorem mEval_mul (p : Nat) {n : Nat} (f g : MPoly n) (v : Fin n → Nat) :
    mEval p (mMul p f g) v = (mEval p f v * mEval p g v) % p := by
  induction n with
  | zero =>
    cases f; cases g
    simp only [mMul, mEval, Nat.mod_mod]
    rw [Nat.mul_mod]
  | succ n ih =>
    cases f with | poly cs =>
    cases g with | poly ds =>
    simp only [mMul]
    have hmap : ∀ c : MPoly n,
        mEval p (MPoly.poly (ds.map (fun d => mMul p c d))) v =
        (mEval p c (fun i => v i.castSucc) * mEval p (MPoly.poly ds) v) % p := by
      intro c
      rw [mEval_poly_eq_uEval, mEval_poly_eq_uEval]
      induction ds with
      | nil => simp [uEval]
      | cons d rest ihr =>
        simp only [List.map_cons, uEval, ih c d _, ihr]
        rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod (v (Fin.last n)), Nat.mod_mod,
            ← Nat.mul_mod (v (Fin.last n)), ← Nat.add_mod]
        rw [Nat.mul_mod (mEval p c _), Nat.mod_mod, ← Nat.mul_mod (mEval p c _), Nat.mul_add]
        congr 1
        rw [← Nat.mul_assoc, Nat.mul_comm (v (Fin.last n)), Nat.mul_assoc]
    rw [mEval_poly_eq_uEval (cs := cs)]
    induction cs with
    | nil => simp [mMulStep, mEval_zero, uEval]
    | cons c rest ihr =>
      simp only [mMulStep, List.map_cons, uEval]
      rw [mEval_add, hmap c, mEval_shiftTop, Nat.pow_one, ihr]
      have hL : ((mEval p c (fun i => v i.castSucc) * mEval p (MPoly.poly ds) v % p +
          v (Fin.last n) * (uEval p (rest.map (fun c => mEval p c (fun i => v i.castSucc))) (v (Fin.last n)) *
            mEval p (MPoly.poly ds) v % p) % p) % p) =
          (mEval p c (fun i => v i.castSucc) * mEval p (MPoly.poly ds) v +
          v (Fin.last n) * (uEval p (rest.map (fun c => mEval p c (fun i => v i.castSucc))) (v (Fin.last n)) *
            mEval p (MPoly.poly ds) v)) % p := by
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      have hR : ((mEval p c (fun i => v i.castSucc) +
          v (Fin.last n) * uEval p (rest.map (fun c => mEval p c (fun i => v i.castSucc))) (v (Fin.last n))) % p *
          mEval p (MPoly.poly ds) v) % p =
          ((mEval p c (fun i => v i.castSucc) +
          v (Fin.last n) * uEval p (rest.map (fun c => mEval p c (fun i => v i.castSucc))) (v (Fin.last n))) *
          mEval p (MPoly.poly ds) v) % p := by
        simp only [Nat.mul_mod, Nat.mod_mod]
      rw [hL, hR, Nat.add_mul, Nat.mul_assoc]

theorem mCoeff_mul_le_deg (p : Nat) {n d₁ d₂ : Nat} {f g : MPoly n}
    (hf : mDegLe p f d₁) (hg : mDegLe p g d₂) : mDegLe p (mMul p f g) (d₁ + d₂) := by
  induction n generalizing d₁ d₂ with
  | zero =>
    cases f; cases g
    intro e he; simp [expSum] at he
  | succ n ih =>
    cases f with | poly cs =>
    cases g with | poly ds =>
    simp only [mMul]
    have hcs_deg : ∀ (k : Nat) (hk : k < cs.length),
        (k ≤ d₁ → mDegLe p (cs[k]'hk) (d₁ - k)) ∧ (d₁ < k → ∀ e0, mCoeff p (cs[k]'hk) e0 = 0) := by
      intro k hk
      have hcoeff_k : ∀ e0 : Fin n → Nat, d₁ < expSum e0 + k → mCoeff p (cs[k]'hk) e0 = 0 := by
        intro e0 he0
        let ef : Fin (n + 1) → Nat := fun i => if hi : i.val < n then e0 ⟨i.val, hi⟩ else k
        have hlast : ef (Fin.last n) = k := by simp [ef]
        have hcast : (fun i : Fin n => ef i.castSucc) = e0 := by funext i; simp [ef, i.isLt]
        have h0 := hf ef (by simp only [expSum, hlast, hcast]; exact he0)
        simp only [mCoeff, hlast, hcast] at h0
        have hget : cs.getD k (mZero n) = cs[k]'hk := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
        rw [hget] at h0; exact h0
      exact ⟨fun hle e0 he0 => hcoeff_k e0 (by omega), fun hgt e0 => hcoeff_k e0 (by omega)⟩
    have hds_deg : ∀ (j : Nat) (hj : j < ds.length),
        (j ≤ d₂ → mDegLe p (ds[j]'hj) (d₂ - j)) ∧ (d₂ < j → ∀ e0, mCoeff p (ds[j]'hj) e0 = 0) := by
      intro j hj
      have hcoeff_j : ∀ e0 : Fin n → Nat, d₂ < expSum e0 + j → mCoeff p (ds[j]'hj) e0 = 0 := by
        intro e0 he0
        let ef : Fin (n + 1) → Nat := fun i => if hi : i.val < n then e0 ⟨i.val, hi⟩ else j
        have hlast : ef (Fin.last n) = j := by simp [ef]
        have hcast : (fun i : Fin n => ef i.castSucc) = e0 := by funext i; simp [ef, i.isLt]
        have h0 := hg ef (by simp only [expSum, hlast, hcast]; exact he0)
        simp only [mCoeff, hlast, hcast] at h0
        have hget : ds.getD j (mZero n) = ds[j]'hj := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
        rw [hget] at h0; exact h0
      exact ⟨fun hle e0 he0 => hcoeff_j e0 (by omega), fun hgt e0 => hcoeff_j e0 (by omega)⟩
    -- Prove by induction on cs (generalizing d₁) using a shifted degree helper
    have hgen : ∀ (L : List (MPoly n)) (D1 : Nat),
        (∀ (k : Nat) (hk : k < L.length),
          (k ≤ D1 → mDegLe p (L[k]'hk) (D1 - k)) ∧ (D1 < k → ∀ e0, mCoeff p (L[k]'hk) e0 = 0)) →
        mDegLe p (mMulStep p (mMul p) ds L) (D1 + d₂) := by
      intro L
      induction L with
      | nil => intro D1 _; simpa [mMulStep] using mDegLe_zero p (n + 1) (D1 + d₂)
      | cons c rest ihr =>
        intro D1 hL
        simp only [mMulStep]
        apply mDegLe_add
        · -- head term: poly (ds.map (fun d => mMul p c d)) has degree ≤ D1 + d₂
          intro e he
          simp only [mCoeff]
          by_cases hlt : e (Fin.last n) < ds.length
          · have h1 : (ds.map (fun d => mMul p c d)).getD (e (Fin.last n)) (mZero n) =
                mMul p c (ds[e (Fin.last n)]'hlt) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hlt)]; simp
            rw [h1]
            have hc0 : mDegLe p c D1 := (hL 0 (Nat.zero_lt_succ _)).1 (Nat.zero_le D1)
            by_cases hjd : e (Fin.last n) ≤ d₂
            · have hdj := (hds_deg _ hlt).1 hjd
              have hprod := ih hc0 hdj
              apply hprod
              simp only [expSum] at he; omega
            · -- ds[j] is identically zero!
              have hdj0 := (hds_deg _ hlt).2 (by omega)
              have hprod := ih hc0 (d₂ := 0) (fun e0 _ => hdj0 e0)
              by_cases hgt0 : D1 + 0 < expSum (fun i : Fin n => e i.castSucc)
              · exact hprod _ hgt0
              · -- Wait: even if expSum e0 ≤ D1, ds[j] is zero so mMul p c ds[j] = 0!
                have hmul0 : ∀ (m : Nat) (x y : MPoly m), (∀ ex, mCoeff p y ex = 0) →
                    ∀ ex, mCoeff p (mMul p x y) ex = 0 := by
                  intro m
                  induction m with
                  | zero =>
                    intro x y hy ex; cases x; cases y
                    simp only [mMul, mCoeff, Nat.mod_mod]
                    have hy0 := hy (fun i => Fin.elim0 i)
                    simp only [mCoeff] at hy0
                    rw [Nat.mul_mod, hy0, Nat.mul_zero, Nat.zero_mod]
                  | succ m ihm =>
                    intro x y hy ex
                    cases x with | poly xs =>
                    cases y with | poly ys =>
                    simp only [mMul]
                    have hys0 : ∀ u ∈ ys, ∀ e0, mCoeff p u e0 = 0 := by
                      intro u hu e0
                      rcases List.getElem_of_mem hu with ⟨idx, hidx, rfl⟩
                      let ef : Fin (m + 1) → Nat := fun i => if hi : i.val < m then e0 ⟨i.val, hi⟩ else idx
                      have hlast : ef (Fin.last m) = idx := by simp [ef]
                      have hcast : (fun i : Fin m => ef i.castSucc) = e0 := by funext i; simp [ef, i.isLt]
                      have h0 := hy ef
                      simp only [mCoeff, hlast, hcast] at h0
                      have hget : ys.getD idx (mZero m) = ys[idx]'hidx := by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
                      rw [hget] at h0; exact h0
                    induction xs generalizing ex with
                    | nil => simp [mMulStep, mCoeff_zero]
                    | cons u us ihu =>
                      simp only [mMulStep]
                      rw [mCoeff_add]
                      have hhead : mCoeff p (MPoly.poly (ys.map (fun d => mMul p u d))) ex = 0 := by
                        simp only [mCoeff]
                        by_cases hidx : ex (Fin.last m) < ys.length
                        · have hget : (ys.map (fun d => mMul p u d)).getD (ex (Fin.last m)) (mZero m) =
                              mMul p u (ys[ex (Fin.last m)]'hidx) := by
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hidx)]; simp
                          rw [hget]
                          exact ihm u _ (hys0 _ (List.getElem_mem hidx)) _
                        · have hget : (ys.map (fun d => mMul p u d)).getD (ex (Fin.last m)) (mZero m) = mZero m := by
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
                          rw [hget, mCoeff_zero]
                      rw [hhead, Nat.zero_add, mCoeff_shiftTop]
                      by_cases hlt1 : ex (Fin.last m) < 1
                      · simp [hlt1]
                      · simp only [hlt1, ↓reduceIte, ihu _, Nat.zero_mod]
                exact hmul0 n c (ds[e (Fin.last n)]'hlt) hdj0 _
          · have h1 : (ds.map (fun d => mMul p c d)).getD (e (Fin.last n)) (mZero n) = mZero n := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
            rw [h1, mCoeff_zero]
        · -- tail term: mShiftTop 1 (mulList rest)
          cases D1 with
          | zero =>
            -- every element of rest is identically zero!
            intro e _
            rw [mCoeff_shiftTop]
            by_cases hlt1 : e (Fin.last n) < 1
            · simp [hlt1]
            · simp only [hlt1, ↓reduceIte]
              have hrest0 : ∀ u ∈ rest, ∀ e0, mCoeff p u e0 = 0 := by
                intro u hu e0
                rcases List.getElem_of_mem hu with ⟨idx, hidx, rfl⟩
                exact (hL (idx + 1) (Nat.succ_lt_succ hidx)).2 (by omega) e0
              have hmul_zero_L : ∀ (L0 : List (MPoly n)),
                  (∀ u ∈ L0, ∀ e0, mCoeff p u e0 = 0) →
                  ∀ ex, mCoeff p (mMulStep p (mMul p) ds L0) ex = 0 := by
                intro L0
                induction L0 with
                | nil => intro _ ex; simp [mMulStep, mCoeff_zero]
                | cons u us ihu =>
                  intro hL0 ex
                  simp only [mMulStep]
                  rw [mCoeff_add]
                  have hhead0 : mCoeff p (MPoly.poly (ds.map (fun d => mMul p u d))) ex = 0 := by
                    simp only [mCoeff]
                    by_cases hlt : ex (Fin.last n) < ds.length
                    · have hget : (ds.map (fun d => mMul p u d)).getD (ex (Fin.last n)) (mZero n) =
                          mMul p u (ds[ex (Fin.last n)]'hlt) := by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hlt)]; simp
                      rw [hget]
                      -- u has all coeffs 0 => mMul p u _ has all coeffs 0
                      have hmul0L : ∀ (m : Nat) (x y : MPoly m), (∀ e0, mCoeff p x e0 = 0) →
                          ∀ e0, mCoeff p (mMul p x y) e0 = 0 := by
                        intro m
                        induction m with
                        | zero =>
                          intro x y hx e0; cases x; cases y
                          simp only [mMul, mCoeff, Nat.mod_mod]
                          have hx0 := hx (fun i => Fin.elim0 i)
                          simp only [mCoeff] at hx0
                          rw [Nat.mul_mod, hx0, Nat.zero_mul, Nat.zero_mod]
                        | succ m ihm =>
                          intro x y hx e0
                          cases x with | poly xs =>
                          cases y with | poly ys =>
                          simp only [mMul]
                          have hxs0 : ∀ w ∈ xs, ∀ e1, mCoeff p w e1 = 0 := by
                            intro w hw e1
                            rcases List.getElem_of_mem hw with ⟨idx, hidx, rfl⟩
                            let ef : Fin (m + 1) → Nat := fun i => if hi : i.val < m then e1 ⟨i.val, hi⟩ else idx
                            have hlast : ef (Fin.last m) = idx := by simp [ef]
                            have hcast : (fun i : Fin m => ef i.castSucc) = e1 := by funext i; simp [ef, i.isLt]
                            have h0 := hx ef
                            simp only [mCoeff, hlast, hcast] at h0
                            have hget2 : xs.getD idx (mZero m) = xs[idx]'hidx := by
                              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
                            rw [hget2] at h0; exact h0
                          have hxs_rec : ∀ (Lxs : List (MPoly m)),
                              (∀ w ∈ Lxs, ∀ e1, mCoeff p w e1 = 0) →
                              ∀ e0, mCoeff p (mMulStep p (mMul p) ys Lxs) e0 = 0 := by
                            intro Lxs
                            induction Lxs with
                            | nil => intro _ e0; simp [mMulStep, mCoeff_zero]
                            | cons w ws ihw =>
                              intro hLxs e0
                              simp only [mMulStep]
                              rw [mCoeff_add]
                              have hh : mCoeff p (MPoly.poly (ys.map (fun d => mMul p w d))) e0 = 0 := by
                                simp only [mCoeff]
                                by_cases hlt2 : e0 (Fin.last m) < ys.length
                                · have hg2 : (ys.map (fun d => mMul p w d)).getD (e0 (Fin.last m)) (mZero m) =
                                      mMul p w (ys[e0 (Fin.last m)]'hlt2) := by
                                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hlt2)]; simp
                                  rw [hg2]
                                  exact ihm w _ (hLxs w (List.mem_cons_self ..)) _
                                · have hg2 : (ys.map (fun d => mMul p w d)).getD (e0 (Fin.last m)) (mZero m) = mZero m := by
                                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
                                  rw [hg2, mCoeff_zero]
                              rw [hh, Nat.zero_add, mCoeff_shiftTop]
                              by_cases hlt3 : e0 (Fin.last m) < 1
                              · simp [hlt3]
                              · simp only [hlt3, ↓reduceIte]
                                rw [ihw (fun w' hw' => hLxs w' (List.mem_cons_of_mem w hw')) _, Nat.zero_mod]
                          exact hxs_rec xs hxs0 e0
                      exact hmul0L n u _ (hL0 u (List.mem_cons_self ..)) _
                    · have hget : (ds.map (fun d => mMul p u d)).getD (ex (Fin.last n)) (mZero n) = mZero n := by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
                      rw [hget, mCoeff_zero]
                  rw [hhead0, Nat.zero_add, mCoeff_shiftTop]
                  by_cases hlt2 : ex (Fin.last n) < 1
                  · simp [hlt2]
                  · simp only [hlt2, ↓reduceIte,
                        ihu (fun w hw => hL0 w (List.mem_cons_of_mem u hw)) _, Nat.zero_mod]
              exact hmul_zero_L rest hrest0 _
          | succ D1 =>
            have hrec : mDegLe p (mMulStep p (mMul p) ds rest) (D1 + d₂) := by
              apply ihr D1
              intro k hk
              have h := hL (k + 1) (Nat.succ_lt_succ hk)
              refine ⟨fun hle => ?_, fun hgt => h.2 (by omega)⟩
              have hsub : D1 + 1 - (k + 1) = D1 - k := by omega
              rw [← hsub]; exact h.1 (by omega)
            intro e he
            rw [mCoeff_shiftTop]
            by_cases hlt1 : e (Fin.last n) < 1
            · simp [hlt1]
            · simp only [hlt1, ↓reduceIte]
              apply hrec
              simp only [expSum] at he ⊢
              have hlast : (Fin.last n).val = n := rfl
              simp only [hlast, ↓reduceDIte]
              have hcast : (fun i : Fin n => if _ : i.castSucc.val = n then e (Fin.last n) - 1 else e i.castSucc) =
                  (fun i : Fin n => e i.castSucc) := by
                funext i
                have hne : i.castSucc.val ≠ n := Nat.ne_of_lt i.isLt
                simp only [hne, ↓reduceDIte]
              rw [hcast]; omega
    exact hgen cs d₁ hcs_deg

theorem expSum_fin2 (e : Fin 2 → Nat) : expSum e = e 0 + e 1 := by
  simp only [expSum, Nat.zero_add]; rfl

/-- Multiply a bivariate polynomial `f : MPoly 2` by `x` (first coordinate `v 0`). -/
def mMulX : MPoly 2 → MPoly 2
  | MPoly.poly cs => MPoly.poly (cs.map (mShiftTop 1))

theorem mEval_mMulX (p : Nat) (f : MPoly 2) (v : Fin 2 → Nat) :
    mEval p (mMulX f) v = (v 0 * mEval p f v) % p := by
  cases f with | poly cs =>
  unfold mMulX
  rw [mEval_poly_eq_uEval, mEval_poly_eq_uEval]
  induction cs with
  | nil => simp [uEval]
  | cons c rest ih =>
    simp only [List.map_cons, uEval, ih]
    have hshift : mEval p (mShiftTop 1 c) (fun i => v i.castSucc) =
        (v 0 * mEval p c (fun i => v i.castSucc)) % p := by
      rw [mEval_shiftTop, Nat.pow_one]; rfl
    rw [hshift]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod (v (Fin.last 1)), Nat.mod_mod,
        ← Nat.mul_mod (v (Fin.last 1)), ← Nat.add_mod]
    rw [Nat.mul_mod (v 0), Nat.mod_mod, ← Nat.mul_mod (v 0), Nat.mul_add]
    congr 1
    rw [← Nat.mul_assoc, Nat.mul_comm (v (Fin.last 1)) (v 0), Nat.mul_assoc]

theorem mCoeff_poly (p : Nat) {n : Nat} (cs : List (MPoly n)) (e : Fin (n + 1) → Nat) :
    mCoeff p (MPoly.poly cs) e =
      mCoeff p (cs.getD (e (Fin.last n)) (mZero n)) (fun i => e i.castSucc) := rfl

theorem mCoeff_mMulX (p : Nat) (f : MPoly 2) (e : Fin 2 → Nat) :
    mCoeff p (mMulX f) e =
      if 1 ≤ e 0 then mCoeff p f (fun i => if i.val = 0 then e 0 - 1 else e 1) else 0 := by
  cases f with | poly cs =>
  change mCoeff p ((cs.map (mShiftTop 1)).getD (e 1) (mZero 1)) (fun i => e i.castSucc) = _
  have h01 : e (Fin.last 0).castSucc = e 0 := rfl
  by_cases hlt : e 1 < cs.length
  · have hget1 : (cs.map (mShiftTop 1)).getD (e 1) (mZero 1) = mShiftTop 1 (cs[e 1]'hlt) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hlt)]; simp
    have hget2 : cs.getD (e 1) (mZero 1) = cs[e 1]'hlt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    rw [hget1, mCoeff_shiftTop, h01]
    by_cases h0 : 1 ≤ e 0
    · have hnotlt : ¬ e 0 < 1 := by omega
      simp only [hnotlt, h0, ↓reduceIte]
      rw [mCoeff_poly p cs]
      have h1v : (if (Fin.last 1).val = 0 then e 0 - 1 else e 1) = e 1 := rfl
      rw [h1v, hget2]
      congr 1; funext i
      have h1 : i.val = 0 := by omega
      have h2 : i.castSucc.val = 0 := h1
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
    · have hlt1 : e 0 < 1 := by omega
      simp [hlt1, h0]
  · have hget1 : (cs.map (mShiftTop 1)).getD (e 1) (mZero 1) = mZero 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    have hget2 : cs.getD (e 1) (mZero 1) = mZero 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [hget1, mCoeff_zero]
    by_cases h0 : 1 ≤ e 0
    · simp only [h0, ↓reduceIte]
      rw [mCoeff_poly]
      have h1v : (if (Fin.last 1).val = 0 then e 0 - 1 else e 1) = e 1 := rfl
      rw [h1v, hget2, mCoeff_zero]
    · simp [h0]

theorem mDegLe_mMulX (p : Nat) {f : MPoly 2} {d : Nat} (hf : mDegLe p f d) :
    mDegLe p (mMulX f) (d + 1) := by
  intro e he
  rw [expSum_fin2] at he
  rw [mCoeff_mMulX]
  by_cases h0 : 1 ≤ e 0
  · simp only [h0, ↓reduceIte]
    apply hf; rw [expSum_fin2]; simp; omega
  · simp [h0]

theorem mDegLe_shiftTop_fin2 (p : Nat) {f : MPoly 2} {d : Nat} (hf : mDegLe p f d) :
    mDegLe p (mShiftTop 1 f) (d + 1) := by
  intro e he
  rw [expSum_fin2] at he
  rw [mCoeff_shiftTop]
  split
  · rfl
  · apply hf; rw [expSum_fin2]
    have h11 : e (Fin.last 1) = e 1 := rfl
    have h0v : (0 : Fin 2).val ≠ 1 := by decide
    have h1v : (1 : Fin 2).val = 1 := rfl
    simp only [h0v, h1v, ↓reduceDIte, h11]; omega

/-- Multiply `f : MPoly 2` by the linear factor `(x + y - c) mod p`. -/
def mulLinXYSub (p c : Nat) (f : MPoly 2) : MPoly 2 :=
  mAdd p (mAdd p (mMulX f) (mShiftTop 1 f)) (mScale p (modNeg p c) f)

theorem mEval_mulLinXYSub (p c : Nat) (f : MPoly 2) (v : Fin 2 → Nat) :
    mEval p (mulLinXYSub p c f) v = (mEval p f v * (v 0 + v 1 + modNeg p c)) % p := by
  unfold mulLinXYSub
  rw [mEval_add, mEval_add, mEval_mMulX, mEval_shiftTop, Nat.pow_one, mEval_scale]
  have hL : ((v 0 * mEval p f v % p + v 1 * mEval p f v % p) % p + modNeg p c * mEval p f v % p) % p =
      (v 0 * mEval p f v + v 1 * mEval p f v + modNeg p c * mEval p f v) % p := by
    simp only [Nat.add_mod, Nat.mod_mod]
  change ((v 0 * mEval p f v % p + v 1 * mEval p f v % p) % p + modNeg p c * mEval p f v % p) % p = _
  rw [hL]; congr 1
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (mEval p f v) (v 0),
      Nat.mul_comm (mEval p f v) (v 1), Nat.mul_comm (mEval p f v) (modNeg p c)]

theorem mDegLe_mulLinXYSub (p c : Nat) {f : MPoly 2} {d : Nat} (hf : mDegLe p f d) :
    mDegLe p (mulLinXYSub p c f) (d + 1) :=
  mDegLe_add (mDegLe_add (mDegLe_mMulX p hf) (mDegLe_shiftTop_fin2 p hf))
    (mDegLe_scale (mDegLe_mono hf (Nat.le_succ d)))

theorem mCoeff_mulLinXYSub_top (p c : Nat) (f : MPoly 2) (d : Nat) (hf : mDegLe p f d)
    (e : Fin 2 → Nat) (he : e 0 + e 1 = d + 1) :
    mCoeff p (mulLinXYSub p c f) e =
      ((if 1 ≤ e 0 then mCoeff p f (fun i => if i.val = 0 then e 0 - 1 else e 1) else 0) +
       (if 1 ≤ e 1 then mCoeff p f (fun i => if i.val = 0 then e 0 else e 1 - 1) else 0)) % p := by
  unfold mulLinXYSub
  rw [mCoeff_add, mCoeff_add, mCoeff_mMulX, mCoeff_shiftTop, mCoeff_scale]
  have hcur : mCoeff p f e = 0 := hf e (by rw [expSum_fin2]; omega)
  rw [hcur, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  congr 1; congr 1
  have h11 : e (Fin.last 1) = e 1 := rfl
  rw [h11]
  by_cases h1 : 1 ≤ e 1
  · have hnotlt : ¬ e 1 < 1 := by omega
    simp only [h1, hnotlt, ↓reduceIte]
    congr 1; funext i; match i with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp
  · have hlt1 : e 1 < 1 := by omega
    simp [h1, hlt1]

/-- Product of linear factors `∏_{c ∈ C} (x + y - c)` in `MPoly 2`. -/
def prodXYSub (p : Nat) : List Nat → MPoly 2
  | [] => mConst 2 1
  | c :: cs => mulLinXYSub p c (prodXYSub p cs)

theorem mEval_prodXYSub {p : Nat} (hp : IsPrime p) (C : List Nat) (v : Fin 2 → Nat) :
    (∀ c ∈ C, (v 0 + v 1) % p ≠ c % p) ↔ mEval p (prodXYSub p C) v ≠ 0 := by
  induction C with
  | nil =>
    simp only [prodXYSub, mEval_const, List.not_mem_nil, false_implies, implies_true, true_iff]
    rw [Nat.mod_eq_of_lt hp.1]; omega
  | cons c cs ih =>
    simp only [prodXYSub]
    rw [mEval_mulLinXYSub]
    constructor
    · intro h h0
      rcases mul_mod_eq_zero_of_prime hp h0 with h1 | h2
      · rw [mEval_mod] at h1
        exact ih.mp (fun x hx => h x (List.mem_cons_of_mem c hx)) h1
      · have hEq : (v 0 + v 1) % p = c % p := by
          have hneg := add_modNeg (isPrime_pos hp) (a := c)
          have hA : (v 0 + v 1 + modNeg p c + c) % p = c % p := by
            rw [Nat.add_mod (v 0 + v 1 + modNeg p c), h2, Nat.zero_add, Nat.mod_mod]
          have hB : (v 0 + v 1 + modNeg p c + c) % p = (v 0 + v 1) % p := by
            rw [Nat.add_assoc, Nat.add_comm (modNeg p c) c, Nat.add_mod, hneg, Nat.add_zero, Nat.mod_mod]
          rw [hB] at hA; exact hA
        exact h c (List.mem_cons_self ..) hEq
    · intro hne x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · intro hEq
        apply hne
        have hlin0 : (v 0 + v 1 + modNeg p x) % p = 0 := by
          rw [Nat.add_mod (v 0 + v 1), hEq, ← Nat.add_mod, add_modNeg (isPrime_pos hp)]
        rw [Nat.mul_mod, hlin0, Nat.mul_zero, Nat.zero_mod]
      · refine ih.mpr ?_ x hmem
        intro h0; apply hne; rw [h0, Nat.zero_mul, Nat.zero_mod]

theorem mDegLe_prodXYSub (p : Nat) (C : List Nat) : mDegLe p (prodXYSub p C) C.length := by
  induction C with
  | nil =>
    intro e he
    simp only [List.length_nil] at he
    have hsum : 0 < e 0 + e 1 := by rwa [expSum_fin2] at he
    have h01 : (fun i : Fin 1 => e i.castSucc) (Fin.last 0) = e 0 := rfl
    have h11 : e (Fin.last 1) = e 1 := rfl
    simp only [prodXYSub, mConst, mCoeff, h11]
    cases h1 : e 1 with
    | zero =>
      simp only [List.getD_cons_zero, h01]
      cases h0 : e 0 with | zero => omega | succ _ => simp [mZero]
    | succ _ => simp [mZero]
  | cons c cs ih =>
    simp only [prodXYSub, List.length_cons]
    exact mDegLe_mulLinXYSub p c ih

/-- Exact top-degree binomial coefficient of `∏_{c ∈ C} (x + y - c)`:
    for `e 0 + e 1 = C.length`, `mCoeff p (prodXYSub p C) e = choose C.length (e 0) % p`! -/
theorem mCoeff_prodXYSub_top (p : Nat) (C : List Nat) :
    ∀ (e : Fin 2 → Nat), e 0 + e 1 = C.length →
      mCoeff p (prodXYSub p C) e = choose C.length (e 0) % p := by
  induction C with
  | nil =>
    intro e he
    simp only [List.length_nil] at he
    have h0 : e 0 = 0 := by omega
    have h1 : e 1 = 0 := by omega
    have h01 : (fun i : Fin 1 => e i.castSucc) (Fin.last 0) = e 0 := rfl
    have h11 : e (Fin.last 1) = e 1 := rfl
    simp only [prodXYSub, mConst, mCoeff, h11, h1, List.getD_cons_zero, h01, h0, choose]
  | cons c cs ih =>
    intro e he
    simp only [prodXYSub, List.length_cons] at he ⊢
    rw [mCoeff_mulLinXYSub_top p c (prodXYSub p cs) cs.length (mDegLe_prodXYSub p cs) e he]
    cases h0 : e 0 with
    | zero =>
      have h1 : 1 ≤ e 1 := by omega
      simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, h1, Nat.zero_add, choose_zero_right]
      have hsub := ih (fun i => if i.val = 0 then 0 else e 1 - 1) (by simp; omega)
      simp only [show (0 : Fin 2).val = 0 from rfl, ↓reduceIte, choose_zero_right] at hsub
      rw [hsub, Nat.mod_mod]
    | succ a =>
      cases h1 : e 1 with
      | zero =>
        have ha1 : 1 ≤ a + 1 := by omega
        simp only [ha1, ↓reduceIte, Nat.add_sub_cancel, Nat.not_le.mpr Nat.zero_lt_one, Nat.add_zero]
        have ha : a = cs.length := by omega
        have hsub := ih (fun i => if i.val = 0 then a else 0) (by simp; omega)
        simp only [show (0 : Fin 2).val = 0 from rfl, ↓reduceIte] at hsub
        rw [hsub, ha, choose_self, choose_self, Nat.mod_mod]
      | succ b =>
        have ha1 : 1 ≤ a + 1 := by omega
        have hb1 : 1 ≤ b + 1 := by omega
        simp only [ha1, hb1, ↓reduceIte, Nat.add_sub_cancel]
        have hsub1 := ih (fun i => if i.val = 0 then a else b + 1) (by simp; omega)
        have hsub2 := ih (fun i => if i.val = 0 then a + 1 else b) (by simp; omega)
        simp only [show (0 : Fin 2).val = 0 from rfl, ↓reduceIte] at hsub1 hsub2
        rw [hsub1, hsub2]
        simp only [choose]
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

/-- **THEOREM 1.2 — CAUCHY–DAVENPORT VIA COMBINATORIAL NULLSTELLENSATZ**:
    For every prime `p` and nonempty `A, B ⊆ F_p` (nodup mod `p`),
    every cover `C` of `(A + B) mod p` satisfies `min p (|A| + |B| - 1) ≤ |C|`. -/
theorem cauchy_davenport_via_nullstellensatz {p : Nat} (hp : IsPrime p)
    (A B C : List Nat)
    (hAne : 1 ≤ A.length) (hBne : 1 ≤ B.length)
    (hAnd : (A.map (· % p)).Nodup) (hBnd : (B.map (· % p)).Nodup)
    (hcov : ∀ a ∈ A, ∀ b ∈ B, ∃ c ∈ C, (a + b) % p = c % p) :
    min p (A.length + B.length - 1) ≤ C.length := by
  by_cases hle : min p (A.length + B.length - 1) ≤ C.length
  · exact hle
  · exfalso
    have hClt1 : C.length < p := by omega
    have hClt2 : C.length ≤ (A.length - 1) + (B.length - 1) := by omega
    let t0 := min (A.length - 1) C.length
    let t1 := C.length - t0
    have ht0 : t0 < A.length := by omega
    have ht1 : t1 < B.length := by omega
    have htsum : t0 + t1 = C.length := by omega
    let t : Fin 2 → Nat := fun i => if i.val = 0 then t0 else t1
    let S : Fin 2 → List Nat := fun i => if i.val = 0 then A else B
    have hexp : expSum t = C.length := by rw [expSum_fin2]; simp [t, htsum]
    have hdeg : mDegLe p (prodXYSub p C) (expSum t) := by
      rw [hexp]; exact mDegLe_prodXYSub p C
    have hnz : mCoeff p (prodXYSub p C) t ≠ 0 := by
      rw [mCoeff_prodXYSub_top p C t (by simp [t, htsum])]
      simp only [t, show (0 : Fin 2).val = 0 from rfl, ↓reduceIte]
      intro h0
      exact prime_not_dvd_choose hp (by omega : t0 ≤ C.length) hClt1 (Nat.dvd_of_mod_eq_zero h0)
    have hSnd : ∀ i : Fin 2, ((S i).map (· % p)).Nodup := by
      intro i; match i with | ⟨0, _⟩ => simpa [S] using hAnd | ⟨1, _⟩ => simpa [S] using hBnd
    have hSlen : ∀ i : Fin 2, t i < (S i).length := by
      intro i; match i with | ⟨0, _⟩ => simpa [S, t] using ht0 | ⟨1, _⟩ => simpa [S, t] using ht1
    rcases multivariate_combinatorial_nullstellensatz hp (prodXYSub p C) t S hdeg hnz hSnd hSlen with
      ⟨v, hv, hne⟩
    have hv0 : v 0 ∈ A := hv 0
    have hv1 : v 1 ∈ B := hv 1
    rcases hcov (v 0) hv0 (v 1) hv1 with ⟨c, hc, hEq⟩
    exact (mEval_prodXYSub hp C v).mpr hne c hc hEq

/-- Multiply `f : MPoly 2` by `(x - y) mod p`. -/
def mulDiffXY (p : Nat) (f : MPoly 2) : MPoly 2 :=
  mAdd p (mMulX f) (mScale p (p - 1) (mShiftTop 1 f))

theorem mEval_mulDiffXY {p : Nat} (hp : IsPrime p) (f : MPoly 2) (v : Fin 2 → Nat) :
    mEval p (mulDiffXY p f) v = (mEval p f v * (v 0 + modNeg p (v 1))) % p := by
  unfold mulDiffXY
  rw [mEval_add, mEval_mMulX, mEval_scale, mEval_shiftTop, Nat.pow_one]
  have hneg : ((p - 1) * (v 1 * mEval p f v % p)) % p = (modNeg p (v 1) * mEval p f v) % p := by
    have h1 : (p - 1) * (v 1 % p) % p = modNeg p (v 1) := by
      unfold modNeg
      by_cases hv1 : v 1 % p = 0
      · simp [hv1]
      · have hlt : v 1 % p < p := Nat.mod_lt _ (isPrime_pos hp)
        have hlt2 : p - v 1 % p < p := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        have hdiv : (p - 1) * (v 1 % p) = (v 1 % p - 1) * p + (p - v 1 % p) := by
          have hp1 : (p - 1) * (v 1 % p) + v 1 % p = p * (v 1 % p) := by
            have := Nat.add_mul (p - 1) 1 (v 1 % p)
            rw [Nat.one_mul, show p - 1 + 1 = p by have := hp.1; omega] at this
            exact this.symm
          have hp2 : (v 1 % p - 1) * p + p = v 1 % p * p := by
            have := Nat.add_mul (v 1 % p - 1) 1 p
            rw [Nat.one_mul, show v 1 % p - 1 + 1 = v 1 % p by omega] at this
            exact this.symm
          have hcomm : p * (v 1 % p) = v 1 % p * p := Nat.mul_comm _ _
          omega
        rw [hdiv, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt2]
    have hL1 : ((p - 1) * (v 1 * mEval p f v % p)) % p = (((p - 1) * (v 1 % p) % p) * mEval p f v) % p := by
      calc
        ((p - 1) * (v 1 * mEval p f v % p)) % p
            = ((p - 1) * (v 1 * mEval p f v)) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((p - 1) * v 1 * mEval p f v) % p := by rw [Nat.mul_assoc]
        _ = (((p - 1) * (v 1 % p) % p) * mEval p f v) % p := by
            rw [Nat.mul_mod ((p - 1) * v 1), Nat.mul_mod (p - 1) (v 1),
                Nat.mul_mod ((p - 1) * (v 1 % p) % p), Nat.mod_mod,
                Nat.mul_mod (p - 1) (v 1 % p), Nat.mod_mod]
    rw [hL1, h1]
  change (v 0 * mEval p f v % p + (p - 1) * (v 1 * mEval p f v % p) % p) % p = _
  rw [hneg]
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_mul, Nat.mul_comm]

theorem mDegLe_mulDiffXY (p : Nat) {f : MPoly 2} {d : Nat} (hf : mDegLe p f d) :
    mDegLe p (mulDiffXY p f) (d + 1) :=
  mDegLe_add (mDegLe_mMulX p hf) (mDegLe_scale (mDegLe_shiftTop_fin2 p hf))

theorem mCoeff_mulDiffXY (p : Nat) (f : MPoly 2) (e : Fin 2 → Nat)
    (he0 : 1 ≤ e 0) (he1 : 1 ≤ e 1) :
    mCoeff p (mulDiffXY p f) e =
      (mCoeff p f (fun i => if i.val = 0 then e 0 - 1 else e 1) +
       (p - 1) * mCoeff p f (fun i => if i.val = 0 then e 0 else e 1 - 1)) % p := by
  unfold mulDiffXY
  rw [mCoeff_add, mCoeff_mMulX, mCoeff_scale, mCoeff_shiftTop]
  have h11 : e (Fin.last 1) = e 1 := rfl
  have hnotlt : ¬ e 1 < 1 := by omega
  simp only [he0, h11, hnotlt, ↓reduceIte]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hfun : (fun i : Fin 2 => if _ : i.val = 1 then e 1 - 1 else e i) =
      (fun i : Fin 2 => if i.val = 0 then e 0 else e 1 - 1) := by
    funext i; match i with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp
  rw [hfun]

/-- Helper: filtering by `P` and `¬ P` partitions list length. -/
theorem filter_partition_len {α : Type} (P : α → Bool) (l : List α) :
    (l.filter P).length + (l.filter (fun x => !P x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih => cases h : P a <;> simp [h] <;> omega

/-- Helper: at most 1 element in a mod-`p` nodup list matches `a % p`. -/
theorem filter_eq_mod_le_one {p : Nat} (a : Nat) {l : List Nat} (hnd : (l.map (· % p)).Nodup) :
    (l.filter (fun x => decide (x % p = a % p))).length ≤ 1 := by
  have hndF : ((l.filter (fun x => decide (x % p = a % p))).map (· % p)).Nodup :=
    ((List.filter_sublist).map _).nodup hnd
  cases hf : l.filter (fun x => decide (x % p = a % p)) with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      exfalso
      have hxm : x ∈ l.filter (fun x => decide (x % p = a % p)) := by rw [hf]; exact List.mem_cons_self ..
      have hym : y ∈ l.filter (fun x => decide (x % p = a % p)) := by
        rw [hf]; exact List.mem_cons_of_mem x (List.mem_cons_self ..)
      have hx : x % p = a % p := of_decide_eq_true (List.mem_filter.mp hxm).2
      have hy : y % p = a % p := of_decide_eq_true (List.mem_filter.mp hym).2
      rw [hf, List.map_cons, List.map_cons] at hndF
      exact (List.nodup_cons.mp hndF).1 (by rw [hx, ← hy]; exact List.mem_cons_self ..)

/-- Helper: adding a constant `a` preserves mod-`p` nodup. -/
theorem nodup_map_add_mod {p : Nat} (hp : IsPrime p) (a : Nat) {l : List Nat}
    (hnd : (l.map (· % p)).Nodup) : (l.map (fun x => (x + a) % p)).Nodup := by
  have hinj : ∀ x y : Nat, (x + a) % p = (y + a) % p → x % p = y % p := by
    intro x y hxy
    have hneg := add_modNeg (isPrime_pos hp) (a := a)
    have hx : ((x + a) % p + modNeg p a) % p = x % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
          Nat.add_mod x, hneg, Nat.add_zero, Nat.mod_mod]
    have hy : ((y + a) % p + modNeg p a) % p = y % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
          Nat.add_mod y, hneg, Nat.add_zero, Nat.mod_mod]
    rw [← hx, hxy, hy]
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hnd' : (x % p :: xs.map (· % p)).Nodup := by rw [List.map_cons] at hnd; exact hnd
    have hndc := List.nodup_cons.mp hnd'
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hndc.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hyx⟩
    exact hndc.1 ((hinj y x hyx) ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)

/-- Helper: fixing one element `b` gives at least `|A| - 1` distinct restricted sums in `C`. -/
theorem cover_ge_pred_of_fixed {p : Nat} (hp : IsPrime p) (A C : List Nat) (b : Nat)
    (hAnd : (A.map (· % p)).Nodup)
    (hcov : ∀ a ∈ A, a % p ≠ b % p → ∃ c ∈ C, (a + b) % p = c % p) :
    A.length - 1 ≤ C.length := by
  let A' := A.filter (fun a => !decide (a % p = b % p))
  have hle1 := filter_eq_mod_le_one b hAnd
  have hpart := filter_partition_len (fun a => decide (a % p = b % p)) A
  have hA'_len : A.length - 1 ≤ A'.length := by dsimp only [A']; omega
  have hmap_nd : (A'.map (fun a => (a + b) % p)).Nodup :=
    nodup_map_add_mod hp b ((List.filter_sublist.map _).nodup hAnd)
  have hsub : ∀ z ∈ A'.map (fun a => (a + b) % p), z ∈ C.map (· % p) := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
    have ha' := List.mem_filter.mp ha
    have hne : a % p ≠ b % p := by
      intro heq; simp [heq] at ha'
    rcases hcov a ha'.1 hne with ⟨c, hc, hEq⟩
    exact hEq ▸ List.mem_map.mpr ⟨c, hc, rfl⟩
  have hcard := length_le_of_nodup_subset hmap_nd hsub
  simp only [List.length_map] at hcard
  omega

/-- **THEOREM 1.3A — ERDŐS–HEILBRONN FOR DISTINCT SIZES (`|A| ≠ |B|`)**:
    For every prime `p` and nonempty `A, B ⊆ F_p` (nodup mod `p`) with `|A| ≠ |B|`,
    every cover `C` of the restricted sumset `A +^ B = {a + b : a ∈ A, b ∈ B, a ≢ b (mod p)}`
    satisfies `min p (|A| + |B| - 2) ≤ |C|`. (Alon–Nathanson–Ruzsa 1995) -/
theorem erdos_heilbronn_distinct_sets {p : Nat} (hp : IsPrime p)
    (A B C : List Nat)
    (hAne : 1 ≤ A.length) (hBne : 1 ≤ B.length) (hne : A.length ≠ B.length)
    (hAnd : (A.map (· % p)).Nodup) (hBnd : (B.map (· % p)).Nodup)
    (hcov : ∀ a ∈ A, ∀ b ∈ B, a % p ≠ b % p → ∃ c ∈ C, (a + b) % p = c % p) :
    min p (A.length + B.length - 2) ≤ C.length := by
  by_cases hle : min p (A.length + B.length - 2) ≤ C.length
  · exact hle
  · exfalso
    have hClt_p : C.length < p := by omega
    -- First handle |A| = 1, |B| = 1, |C| = 0, |C| = 1 cleanly via cover_ge_pred_of_fixed!
    have hge_A : A.length - 1 ≤ C.length := by
      rcases List.exists_mem_of_length_pos (by omega : 0 < B.length) with ⟨b, hb⟩
      exact cover_ge_pred_of_fixed hp A C b hAnd (fun a ha hab => hcov a ha b hb hab)
    have hge_B : B.length - 1 ≤ C.length := by
      rcases List.exists_mem_of_length_pos (by omega : 0 < A.length) with ⟨a, ha⟩
      exact cover_ge_pred_of_fixed hp B C a hBnd (fun b hb hba => by
        rcases hcov a ha b hb (Ne.symm hba) with ⟨c, hc, hEq⟩
        exact ⟨c, hc, by rw [Nat.add_comm]; exact hEq⟩)
    have hA2 : 2 ≤ A.length := by omega
    have hB2 : 2 ≤ B.length := by omega
    have hC2 : 2 ≤ C.length := by omega
    have hAleP : A.length ≤ p := by
      have hsub : ∀ z ∈ A.map (· % p), z ∈ List.range p := by
        intro z hz; rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
        exact List.mem_range.mpr (Nat.mod_lt _ (isPrime_pos hp))
      have := length_le_of_nodup_subset hAnd hsub
      simpa using this
    have hBleP : B.length ≤ p := by
      have hsub : ∀ z ∈ B.map (· % p), z ∈ List.range p := by
        intro z hz; rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
        exact List.mem_range.mpr (Nat.mod_lt _ (isPrime_pos hp))
      have := length_le_of_nodup_subset hBnd hsub
      simpa using this
    have hp3 : 3 ≤ p := by omega
    have hexT : ∃ t0 t1 : Nat, 1 ≤ t0 ∧ t0 < A.length ∧ 1 ≤ t1 ∧ t1 < B.length ∧
        t0 + t1 = C.length + 1 ∧ t0 ≠ t1 := by
      let a0 := min (A.length - 1) C.length
      let b0 := C.length + 1 - a0
      by_cases hEq : a0 = b0
      · by_cases hAgt : a0 + 1 < A.length
        · exact ⟨a0 + 1, b0 - 1, by omega, hAgt, by omega, by omega, by omega, by omega⟩
        · by_cases hBgt : b0 + 1 < B.length
          · exact ⟨a0 - 1, b0 + 1, by omega, by omega, by omega, hBgt, by omega, by omega⟩
          · omega
      · exact ⟨a0, b0, by omega, by omega, by omega, by omega, by omega, hEq⟩
    rcases hexT with ⟨t0, t1, ht0_1, ht0_lt, ht1_1, ht1_lt, htsum, htne⟩
    let f := mulDiffXY p (prodXYSub p C)
    let t : Fin 2 → Nat := fun i => if i.val = 0 then t0 else t1
    let S : Fin 2 → List Nat := fun i => if i.val = 0 then A else B
    have hexp : expSum t = C.length + 1 := by rw [expSum_fin2]; simp [t, htsum]
    have hdeg : mDegLe p f (expSum t) := by
      rw [hexp]; exact mDegLe_mulDiffXY p (mDegLe_prodXYSub p C)
    have hnz : mCoeff p f t ≠ 0 := by
      rw [mCoeff_mulDiffXY p (prodXYSub p C) t (by simp [t]; exact ht0_1) (by simp [t]; exact ht1_1)]
      have h1 := mCoeff_prodXYSub_top p C (fun i => if i.val = 0 then t 0 - 1 else t 1) (by simp [t]; omega)
      have h2 := mCoeff_prodXYSub_top p C (fun i => if i.val = 0 then t 0 else t 1 - 1) (by simp [t]; omega)
      rw [h1, h2]
      simp only [t, show (0 : Fin 2).val = 0 from rfl, ↓reduceIte]
      intro h0
      have hEqMod : choose C.length (t0 - 1) % p = choose C.length t0 % p := by
        have hcomb : (choose C.length (t0 - 1) + (p - 1) * choose C.length t0) % p = 0 := by
          have h0' := h0
          rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod (p - 1), Nat.mod_mod,
              ← Nat.mul_mod (p - 1), ← Nat.add_mod] at h0'
          exact h0'
        have hadd : (choose C.length (t0 - 1) + p * choose C.length t0) % p = choose C.length t0 % p := by
          have h1p : p * choose C.length t0 = (p - 1) * choose C.length t0 + choose C.length t0 := by
            have := Nat.add_mul (p - 1) 1 (choose C.length t0)
            rw [Nat.one_mul, show p - 1 + 1 = p by omega] at this
            exact this
          rw [h1p, ← Nat.add_assoc, Nat.add_mod (choose C.length (t0 - 1) + _), hcomb, Nat.zero_add, Nat.mod_mod]
        rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod] at hadd
        exact hadd
      by_cases hltp : C.length + 1 < p
      · have hM1 : t0 * choose (C.length + 1) t0 = (C.length + 1) * choose C.length (t0 - 1) := by
          have := mul_choose_eq_sum_mul_choose_pred (a := t0) (b := t1) ht0_1
          rw [htsum, Nat.add_sub_cancel] at this; exact this
        have hM2 : t1 * choose (C.length + 1) t0 = (C.length + 1) * choose C.length t0 := by
          have hPas : choose (C.length + 1) t0 = choose C.length (t0 - 1) + choose C.length t0 := by
            cases ht0eq : t0 with
            | zero => omega
            | succ k => simp [choose]
          have htot : (t0 + t1) * choose (C.length + 1) t0 =
              (C.length + 1) * choose C.length (t0 - 1) + (C.length + 1) * choose C.length t0 := by
            rw [htsum, hPas, Nat.mul_add]
          rw [Nat.add_mul] at htot; omega
        have hEqP : (t0 * choose (C.length + 1) t0) % p = (t1 * choose (C.length + 1) t0) % p := by
          rw [hM1, hM2, Nat.mul_mod, hEqMod, ← Nat.mul_mod]
        have hCh_nd : ¬ p ∣ choose (C.length + 1) t0 :=
          prime_not_dvd_choose hp (by omega) hltp
        have hcancel : t0 % p = t1 % p := by
          have hneg := add_modNeg (isPrime_pos hp) (a := t1)
          have h0z : ((t0 + modNeg p t1) * choose (C.length + 1) t0) % p = 0 := by
            rw [Nat.add_mul, Nat.add_mod, hEqP, ← Nat.add_mod, ← Nat.add_mul,
                Nat.mul_mod, hneg, Nat.zero_mul, Nat.zero_mod]
          rcases mul_mod_eq_zero_of_prime hp h0z with ht01 | hch0
          · have hA : (t0 + modNeg p t1 + t1) % p = t1 % p := by
              rw [Nat.add_mod (t0 + modNeg p t1), ht01, Nat.zero_add, Nat.mod_mod]
            have hB : (t0 + modNeg p t1 + t1) % p = t0 % p := by
              rw [Nat.add_assoc, Nat.add_comm (modNeg p t1) t1, Nat.add_mod, hneg, Nat.add_zero, Nat.mod_mod]
            rw [hB] at hA; exact hA
          · exact absurd (Nat.dvd_of_mod_eq_zero hch0) hCh_nd
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcancel
        exact htne hcancel
      · have hCp : C.length + 1 = p := by omega
        have hPas : choose p t0 = choose C.length (t0 - 1) + choose C.length t0 := by
          rw [← hCp]
          cases ht0eq : t0 with
          | zero => omega
          | succ k => simp [choose]
        have hp_dvd_ch : p ∣ choose p t0 := by
          have hmul := choose_mul_fact p t0 (by omega)
          have hp_dvd_fp : p ∣ fact p := by
            cases hpeq : p with
            | zero => have := hp.1; omega
            | succ k => simp only [fact]; exact Nat.dvd_mul_right (k + 1) (fact k)
          rw [← hmul] at hp_dvd_fp
          rcases prime_dvd_mul hp hp_dvd_fp with h12 | h3
          · rcases prime_dvd_mul hp h12 with h1 | h2
            · exact h1
            · exact absurd h2 (prime_not_dvd_fact hp (by omega))
          · exact absurd h3 (prime_not_dvd_fact hp (by omega))
        have hsum0 : (choose C.length (t0 - 1) + choose C.length t0) % p = 0 := by
          rw [← hPas]; exact Nat.mod_eq_zero_of_dvd hp_dvd_ch
        have h2ch : (2 * choose C.length t0) % p = 0 := by
          have hEq2 : (2 * choose C.length t0) % p = (choose C.length (t0 - 1) + choose C.length t0) % p := by
            rw [Nat.two_mul, Nat.add_mod, Nat.add_mod (choose C.length (t0 - 1)), hEqMod]
          rw [hEq2]; exact hsum0
        rcases mul_mod_eq_zero_of_prime hp h2ch with h20 | hch0
        · rw [Nat.mod_eq_of_lt (by omega : 2 < p)] at h20; omega
        · exact prime_not_dvd_choose hp (by omega) hClt_p (Nat.dvd_of_mod_eq_zero hch0)
    have hSnd : ∀ i : Fin 2, ((S i).map (· % p)).Nodup := by
      intro i; match i with | ⟨0, _⟩ => simpa [S] using hAnd | ⟨1, _⟩ => simpa [S] using hBnd
    have hSlen : ∀ i : Fin 2, t i < (S i).length := by
      intro i; match i with | ⟨0, _⟩ => simpa [S, t] using ht0_lt | ⟨1, _⟩ => simpa [S, t] using ht1_lt
    rcases multivariate_combinatorial_nullstellensatz hp f t S hdeg hnz hSnd hSlen with
      ⟨v, hv, hne⟩
    have hv0 : v 0 ∈ A := hv 0
    have hv1 : v 1 ∈ B := hv 1
    have hne_mul : (mEval p (prodXYSub p C) v * (v 0 + modNeg p (v 1))) % p ≠ 0 := by
      simpa [f, mEval_mulDiffXY hp] using hne
    have hdiff_ne : (v 0 + modNeg p (v 1)) % p ≠ 0 := by
      intro h0; apply hne_mul; rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
    have hprod_ne : mEval p (prodXYSub p C) v ≠ 0 := by
      intro h0; apply hne_mul; rw [h0, Nat.zero_mul, Nat.zero_mod]
    have hv01 : v 0 % p ≠ v 1 % p := by
      intro hEq; apply hdiff_ne
      rw [Nat.add_mod (v 0), hEq, ← Nat.add_mod, add_modNeg (isPrime_pos hp)]
    rcases hcov (v 0) hv0 (v 1) hv1 hv01 with ⟨c, hc, hEq⟩
    exact (mEval_prodXYSub hp C v).mpr hprod_ne c hc hEq

/-- **THEOREM 1.3B — ERDŐS–HEILBRONN RESTRICTED SUMSET THEOREM (`A +^ A`)**:
    For every prime `p` and every nonempty `A ⊆ F_p` (nodup mod `p`),
    every cover `C` of `A +^ A = {a + a' : a, a' ∈ A, a ≢ a' (mod p)}` satisfies
    `min p (2 * |A| - 3) ≤ |C|`. (Dias da Silva–Hamidoune 1994; Alon–Nathanson–Ruzsa 1995) -/
theorem erdos_heilbronn_restricted_sumset {p : Nat} (hp : IsPrime p)
    (A C : List Nat)
    (hAnd : (A.map (· % p)).Nodup)
    (hcov : ∀ a ∈ A, ∀ b ∈ A, a % p ≠ b % p → ∃ c ∈ C, (a + b) % p = c % p) :
    min p (2 * A.length - 3) ≤ C.length := by
  cases A with
  | nil => simp
  | cons a0 rest =>
    cases rest with
    | nil => simp
    | cons a1 rest' =>
      let B := a1 :: rest'
      have hAnd' : (a0 % p :: B.map (· % p)).Nodup := by rw [List.map_cons] at hAnd; exact hAnd
      have hBnd : (B.map (· % p)).Nodup := (List.nodup_cons.mp hAnd').2
      have hcov' : ∀ x ∈ a0 :: B, ∀ y ∈ B, x % p ≠ y % p → ∃ c ∈ C, (x + y) % p = c % p :=
        fun x hx y hy hxy => hcov x hx y (List.mem_cons_of_mem a0 hy) hxy
      have h := erdos_heilbronn_distinct_sets hp (a0 :: B) B C
        (by simp) (by simp [B]) (by simp [B]) hAnd hBnd hcov'
      simp only [B, List.length_cons] at h ⊢
      omega

/-! ## Section 4: All-Degree Chevalley–Warning Theorem & All-n Erdős–Ginzburg–Ziv -/

/-- Append a last coordinate `x` to a tuple `v0 : Fin n → Nat`. -/
def snoc {n : Nat} (v0 : Fin n → Nat) (x : Nat) : Fin (n + 1) → Nat :=
  fun i => if h : i.val < n then v0 ⟨i.val, h⟩ else x

theorem snoc_last {n : Nat} (v0 : Fin n → Nat) (x : Nat) :
    snoc v0 x (Fin.last n) = x := by
  simp [snoc]

theorem snoc_castSucc {n : Nat} (v0 : Fin n → Nat) (x : Nat) :
    (fun i : Fin n => snoc v0 x i.castSucc) = v0 := by
  funext i; simp [snoc, i.isLt]

theorem snoc_inj {n : Nat} {v0 w0 : Fin n → Nat} {x y : Nat}
    (h : snoc v0 x = snoc w0 y) : v0 = w0 ∧ x = y := by
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (fun f (i : Fin n) => f i.castSucc) h
    simpa [snoc_castSucc] using h1
  · have h2 := congrArg (fun f => f (Fin.last n)) h
    simpa [snoc_last] using h2

/-- Exhaustive deduplicated list of all tuples `v : Fin n → Nat` with `∀ i, v i < p`. -/
def allTuples (p : Nat) : (n : Nat) → List (Fin n → Nat)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (List.range p).flatMap (fun x => (allTuples p n).map (fun v0 => snoc v0 x))

theorem mem_allTuples (p : Nat) : ∀ {n : Nat} (v : Fin n → Nat),
    v ∈ allTuples p n ↔ ∀ i : Fin n, v i < p := by
  intro n
  induction n with
  | zero =>
    intro v
    simp only [allTuples, List.mem_singleton]
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro v
    simp only [allTuples, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨x, hx, v0, hv0, rfl⟩ i
      by_cases hi : i.val < n
      · simp only [snoc, hi, ↓reduceDIte]
        exact (ih v0).mp hv0 ⟨i.val, hi⟩
      · simp only [snoc, hi, ↓reduceDIte]; exact hx
    · intro hv
      refine ⟨v (Fin.last n), hv (Fin.last n), (fun i : Fin n => v i.castSucc),
        (ih _).mpr (fun i => hv i.castSucc), ?_⟩
      funext i
      by_cases hi : i.val < n
      · simp only [snoc, hi, ↓reduceDIte]
        have hEq : (⟨i.val, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
        rw [hEq]
      · simp only [snoc, hi, ↓reduceDIte]
        have hEq : Fin.last n = i := Fin.ext (show n = i.val by have := i.isLt; omega)
        rw [hEq]

theorem nodup_allTuples (p : Nat) : ∀ n : Nat, (allTuples p n).Nodup := by
  have hflat : ∀ {α β : Type} (l : List α) (g : α → List β),
      l.Nodup → (∀ x ∈ l, (g x).Nodup) →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ g x, z ∉ g y) →
      (l.flatMap g).Nodup := by
    intro α β l g hnd hgn hdisj
    induction l with
    | nil => exact List.nodup_nil
    | cons a t ih =>
      simp only [List.flatMap_cons]
      have ha_not : a ∉ t := (List.nodup_cons.mp hnd).1
      have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
      have hrec : (t.flatMap g).Nodup :=
        ih ht_nd (fun x hx => hgn x (List.mem_cons_of_mem a hx))
          (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)
      refine List.nodup_append.mpr ⟨hgn a (List.mem_cons_self ..), hrec, ?_⟩
      intro z hza w hwt heq
      subst heq
      rcases List.mem_flatMap.mp hwt with ⟨y, hy, hzy⟩
      have hne : a ≠ y := fun heq => ha_not (heq ▸ hy)
      exact hdisj a (List.mem_cons_self ..) y (List.mem_cons_of_mem a hy) hne z hza hzy
  intro n
  induction n with
  | zero => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | succ n ih =>
    apply hflat (List.range p) _ List.nodup_range
    · intro x _
      exact nodup_map_on (fun _ _ _ _ h => (snoc_inj h).1) ih
    · intro x _ y _ hxy z hzx hzy
      rcases List.mem_map.mp hzx with ⟨v0, _, rfl⟩
      rcases List.mem_map.mp hzy with ⟨w0, _, heq⟩
      exact hxy (snoc_inj heq).2.symm

theorem listSum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    listSum ((l.flatMap g).map f) = listSum (l.map (fun x => listSum ((g x).map f))) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_append, listSum_append, List.map_cons, listSum_cons, ih]

/-- Exact sum of `mEval p f v` over all `v ∈ F_p^n`. -/
def mSumAll (p : Nat) {n : Nat} (f : MPoly n) : Nat :=
  listSum ((allTuples p n).map (mEval p f))

theorem mSumAll_add (p : Nat) {n : Nat} (f g : MPoly n) :
    mSumAll p (mAdd p f g) % p = (mSumAll p f + mSumAll p g) % p := by
  unfold mSumAll
  have hmap : (allTuples p n).map (mEval p (mAdd p f g)) =
      (allTuples p n).map (fun v => (mEval p f v + mEval p g v) % p) := by
    apply List.map_congr_left
    intro v _; exact mEval_add p f g v
  rw [hmap, listSum_map_mod, listSum_map_add]

theorem mSumAll_scale (p s : Nat) {n : Nat} (f : MPoly n) :
    mSumAll p (mScale p s f) % p = (s * mSumAll p f) % p := by
  unfold mSumAll
  have hmap : (allTuples p n).map (mEval p (mScale p s f)) =
      (allTuples p n).map (fun v => (s * mEval p f v) % p) := by
    apply List.map_congr_left
    intro v _; exact mEval_scale p s f v
  rw [hmap, listSum_map_mod, listSum_map_mul_left]

/-- **Chevalley–Warning Vanishing Lemma**:
    For every prime `p`, every `n`, and every `f : MPoly n` of total degree `d < n * (p - 1)`,
    the sum `∑_{v ∈ F_p^n} f(v)` vanishes modulo `p`. -/
theorem mSumAll_vanish_of_degLt {p : Nat} (hp : IsPrime p) :
    ∀ {n d : Nat} (f : MPoly n), mDegLe p f d → d < n * (p - 1) →
      mSumAll p f % p = 0 := by
  intro n
  induction n with
  | zero =>
    intro d f _ hd; simp at hd
  | succ n ih =>
    intro d f hdeg hd
    cases f with | poly cs =>
    -- Prove by induction on L : List (MPoly n) generalizing shift k that
    -- ∑_{x < p} ∑_{v0 ∈ F_p^n} x^k * evalList L v0 x ≡ 0 (mod p)
    -- whenever every L[j] satisfies ∀ e0, d < expSum e0 + (k + j) → mCoeff p (L[j]) e0 = 0!
    have haux : ∀ (L : List (MPoly n)) (k : Nat),
        (∀ (j : Nat) (hj : j < L.length) (e0 : Fin n → Nat),
          d < expSum e0 + (k + j) → mCoeff p (L[j]'hj) e0 = 0) →
        listSum ((List.range p).map (fun x =>
          listSum ((allTuples p n).map (fun v0 =>
            (x ^ k * mEvalList p v0 x L) % p)))) % p = 0 := by
      intro L
      induction L with
      | nil =>
        intro k _
        have h0 : ∀ x : Nat,
            listSum ((allTuples p n).map (fun v0 => (x ^ k * mEvalList p v0 x []) % p)) = 0 := by
          intro x
          simp only [mEvalList, List.map_nil, uEval, Nat.mul_zero, Nat.zero_mod, listSum_map_const]
        have hm : (List.range p).map (fun x =>
            listSum ((allTuples p n).map (fun v0 => (x ^ k * mEvalList p v0 x []) % p))) =
            (List.range p).map (fun _ => 0) :=
          List.map_congr_left (fun x _ => h0 x)
        rw [hm, listSum_map_const, Nat.mul_zero, Nat.zero_mod]
      | cons c rest ihr =>
        intro k hL
        have hsplit : ∀ x : Nat,
            listSum ((allTuples p n).map (fun v0 =>
              (x ^ k * mEvalList p v0 x (c :: rest)) % p)) % p =
            (x ^ k * mSumAll p c +
             listSum ((allTuples p n).map (fun v0 =>
               (x ^ (k + 1) * mEvalList p v0 x rest) % p))) % p := by
          intro x
          have hpt : ∀ v0 : Fin n → Nat,
              (x ^ k * mEvalList p v0 x (c :: rest)) % p =
              (x ^ k * mEval p c v0 + (x ^ (k + 1) * mEvalList p v0 x rest) % p) % p := by
            intro v0
            simp only [mEvalList, List.map_cons, uEval]
            have hL : (x ^ k * ((mEval p c v0 + x * uEval p (rest.map (fun c => mEval p c v0)) x) % p)) % p =
                (x ^ k * (mEval p c v0 + x * uEval p (rest.map (fun c => mEval p c v0)) x)) % p := by
              simp only [Nat.mul_mod, Nat.mod_mod]
            rw [hL, Nat.mul_add]
            rw [Nat.add_mod, Nat.add_mod (x ^ k * mEval p c v0), Nat.mod_mod]
            congr 1; congr 1; congr 1
            rw [← Nat.mul_assoc, Nat.pow_succ]
          have hm1 : (allTuples p n).map (fun v0 => (x ^ k * mEvalList p v0 x (c :: rest)) % p) =
              (allTuples p n).map (fun v0 =>
                (x ^ k * mEval p c v0 + (x ^ (k + 1) * mEvalList p v0 x rest) % p) % p) :=
            List.map_congr_left (fun v0 _ => hpt v0)
          rw [hm1, listSum_map_mod, listSum_map_add, listSum_map_mul_left]
          rfl
        rw [← listSum_map_mod p (List.range p)]
        have hm2 : (List.range p).map (fun x =>
            listSum ((allTuples p n).map (fun v0 => (x ^ k * mEvalList p v0 x (c :: rest)) % p)) % p) =
            (List.range p).map (fun x =>
              (x ^ k * mSumAll p c +
               listSum ((allTuples p n).map (fun v0 =>
                 (x ^ (k + 1) * mEvalList p v0 x rest) % p))) % p) :=
          List.map_congr_left (fun x _ => hsplit x)
        rw [hm2, listSum_map_mod, listSum_map_add]
        -- Second part vanishes by ihr (k + 1)!
        have hpart2 : listSum ((List.range p).map (fun x =>
            listSum ((allTuples p n).map (fun v0 =>
              (x ^ (k + 1) * mEvalList p v0 x rest) % p)))) % p = 0 := by
          apply ihr (k + 1)
          intro j hj e0 he0
          have := hL (j + 1) (Nat.succ_lt_succ hj) e0 (by omega)
          exact this
        -- First part: ∑_{x < p} x^k * mSumAll p c = (∑_{x < p} x^k) * mSumAll p c
        have hpart1_eq : listSum ((List.range p).map (fun x => x ^ k * mSumAll p c)) =
            mSumAll p c * listSum ((List.range p).map (fun x => x ^ k)) := by
          rw [← listSum_map_mul_left]
          congr 1; apply List.map_congr_left; intro x _; exact Nat.mul_comm _ _
        have hpart1 : listSum ((List.range p).map (fun x => x ^ k * mSumAll p c)) % p = 0 := by
          rw [hpart1_eq]
          by_cases hk : k < p - 1
          · rw [Nat.mul_mod, sum_pow_mod_prime hp hk, Nat.mul_zero, Nat.zero_mod]
          · -- k ≥ p - 1: either d < k (c is identically 0) or d - k < n * (p - 1) (outer IH!)
            by_cases hdk : d < k
            · have hc0 : ∀ e0 : Fin n → Nat, mCoeff p c e0 = 0 :=
                fun e0 => hL 0 (Nat.zero_lt_succ _) e0 (by omega)
              have hsum0 : mSumAll p c = 0 := by
                unfold mSumAll
                have hm : (allTuples p n).map (mEval p c) = (allTuples p n).map (fun _ => 0) :=
                  List.map_congr_left (fun v0 _ => mEval_zero_of_all_coeff_zero p c hc0 v0)
                rw [hm, listSum_map_const, Nat.mul_zero]
              rw [hsum0, Nat.zero_mul, Nat.zero_mod]
            · have hdegc : mDegLe p c (d - k) :=
                fun e0 he0 => hL 0 (Nat.zero_lt_succ _) e0 (by omega)
              have hltc : d - k < n * (p - 1) := by
                have hmul : (n + 1) * (p - 1) = n * (p - 1) + (p - 1) := by
                  rw [Nat.add_mul, Nat.one_mul]
                omega
              rw [Nat.mul_mod, ih c hdegc hltc, Nat.zero_mul, Nat.zero_mod]
        rw [Nat.add_mod, hpart1, hpart2, Nat.add_zero, Nat.zero_mod]
    have hcs_cond : ∀ (j : Nat) (hj : j < cs.length) (e0 : Fin n → Nat),
        d < expSum e0 + (0 + j) → mCoeff p (cs[j]'hj) e0 = 0 := by
      intro j hj e0 he0
      let ef : Fin (n + 1) → Nat := snoc e0 j
      have hsum : expSum ef = expSum e0 + j := by
        simp only [expSum, ef, snoc_last, snoc_castSucc]
      have h0 := hdeg ef (by omega)
      simp only [mCoeff, ef, snoc_last, snoc_castSucc] at h0
      have hget : cs.getD j (mZero n) = cs[j]'hj := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      rw [hget] at h0; exact h0
    have hres := haux cs 0 hcs_cond
    -- Rewrite mSumAll p (poly cs) to match hres!
    unfold mSumAll
    simp only [allTuples]
    rw [listSum_flatMap]
    have hmap_eq : (List.range p).map (fun x =>
        listSum (((allTuples p n).map (fun v0 => snoc v0 x)).map (mEval p (MPoly.poly cs)))) =
        (List.range p).map (fun x =>
          listSum ((allTuples p n).map (fun v0 => (x ^ 0 * mEvalList p v0 x cs) % p))) := by
      apply List.map_congr_left
      intro x _
      rw [List.map_map]
      congr 1; apply List.map_congr_left
      intro v0 _
      simp only [Function.comp_apply, Nat.pow_zero, Nat.one_mul, mEval, mEvalList, snoc_last, snoc_castSucc]
      exact (uEval_mod p _ x).symm
    rw [hmap_eq]
    exact hres

/-- Power of a multivariate polynomial `f^k` modulo `p`. -/
def mPow (p : Nat) {n : Nat} (f : MPoly n) : Nat → MPoly n
  | 0 => mConst n 1
  | k + 1 => mMul p f (mPow p f k)

theorem mEval_mPow (p : Nat) {n : Nat} (f : MPoly n) (k : Nat) (v : Fin n → Nat) :
    mEval p (mPow p f k) v = mEval p f v ^ k % p := by
  induction k with
  | zero => simp [mPow, mEval_const]
  | succ k ih =>
    simp only [mPow]
    rw [mEval_mul, ih, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ, Nat.mul_comm]

theorem mDegLe_const (p : Nat) (n c d : Nat) : mDegLe p (mConst n c) d := by
  induction n generalizing d with
  | zero => intro e he; simp [expSum] at he
  | succ n ih =>
    intro e he
    simp only [mConst, mCoeff]
    cases h : e (Fin.last n) with
    | zero =>
      simp only [List.getD_cons_zero]
      apply ih d
      simp only [expSum, h, Nat.add_zero] at he; exact he
    | succ k =>
      simp only [List.getD_cons_succ, List.getD_nil, mCoeff_zero]

theorem mDegLe_mPow (p : Nat) {n d : Nat} {f : MPoly n} (hf : mDegLe p f d) :
    ∀ k : Nat, mDegLe p (mPow p f k) (k * d) := by
  intro k
  induction k with
  | zero => simpa [mPow] using mDegLe_const p n 1 0
  | succ k ih =>
    simp only [mPow]
    have h := mCoeff_mul_le_deg p hf ih
    have hEq : d + k * d = (k + 1) * d := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hEq] at h; exact h

/-- Chevalley–Warning indicator polynomial `∏_{f ∈ fs} (1 - f^(p - 1))`. -/
def cwIndicator (p : Nat) {n : Nat} : List (MPoly n) → MPoly n
  | [] => mConst n 1
  | f :: fs =>
      mMul p (mAdd p (mConst n 1) (mScale p (p - 1) (mPow p f (p - 1)))) (cwIndicator p fs)

theorem mEval_cwIndicator {p : Nat} (hp : IsPrime p) {n : Nat} (fs : List (MPoly n)) (v : Fin n → Nat) :
    mEval p (cwIndicator p fs) v = if (∀ f ∈ fs, mEval p f v = 0) then 1 else 0 := by
  induction fs with
  | nil =>
    simp only [cwIndicator, mEval_const, List.not_mem_nil, false_implies, implies_true, ↓reduceIte]
    exact Nat.mod_eq_of_lt hp.1
  | cons f rest ih =>
    simp only [cwIndicator]
    rw [mEval_mul, mEval_add, mEval_const, mEval_scale, mEval_mPow, ih]
    by_cases hf0 : mEval p f v = 0
    · have hpow0 : mEval p f v ^ (p - 1) = 0 := by
        rw [hf0]; exact Nat.zero_pow (by have := hp.1; omega)
      rw [hpow0, Nat.zero_mod, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod,
          Nat.mod_eq_of_lt hp.1, Nat.one_mul]
      by_cases hrest : ∀ g ∈ rest, mEval p g v = 0
      · have hall : ∀ g ∈ f :: rest, mEval p g v = 0 := by
          intro g hg; rcases List.mem_cons.mp hg with rfl | hmem
          · exact hf0
          · exact hrest g hmem
        split
        · exact Nat.mod_eq_of_lt hp.1
        · exact absurd hrest ‹_›
      · have hnot : ¬ ∀ g ∈ f :: rest, mEval p g v = 0 :=
          fun hall => hrest (fun g hg => hall g (List.mem_cons_of_mem f hg))
        split
        · exact absurd ‹_› hrest
        · exact Nat.zero_mod p
    · have hlt : mEval p f v < p := by
        rw [← mEval_mod]; exact Nat.mod_lt _ (isPrime_pos hp)
      have hnd : ¬ p ∣ mEval p f v := by
        intro hd; have := Nat.le_of_dvd (by omega) hd; omega
      rw [fermat_little hp hnd, Nat.mul_one]
      have hsum0 : (1 % p + (p - 1) % p) % p = 0 := by
        rw [← Nat.add_mod, show 1 + (p - 1) = p by have := hp.1; omega, Nat.mod_self]
      rw [hsum0, Nat.zero_mul, Nat.zero_mod]
      have hnot : ¬ ∀ g ∈ f :: rest, mEval p g v = 0 :=
        fun hall => hf0 (hall f (List.mem_cons_self ..))
      split
      · exact absurd ‹_› hnot
      · rfl

theorem mDegLe_cwIndicator (p : Nat) {n : Nat} (fs : List (MPoly n)) (ds : List Nat)
    (hlen : fs.length = ds.length)
    (hdeg : ∀ (j : Nat) (hj : j < fs.length), mDegLe p (fs[j]'hj) (ds[j]'(hlen ▸ hj))) :
    mDegLe p (cwIndicator p fs) ((p - 1) * listSum ds) := by
  induction fs generalizing ds with
  | nil =>
    cases ds with
    | nil => simp [cwIndicator, listSum_nil]; exact mDegLe_const p n 1 0
    | cons _ _ => simp at hlen
  | cons f rest ih =>
    cases ds with
    | nil => simp at hlen
    | cons d drest =>
      simp only [cwIndicator, listSum_cons, Nat.mul_add]
      have hf : mDegLe p f d := hdeg 0 (Nat.zero_lt_succ _)
      have h1 : mDegLe p (mAdd p (mConst n 1) (mScale p (p - 1) (mPow p f (p - 1)))) ((p - 1) * d) :=
        mDegLe_add (mDegLe_const p n 1 _) (mDegLe_scale (mDegLe_mPow p hf (p - 1)))
      have h2 := ih drest (by simp at hlen; exact hlen)
        (fun j hj => hdeg (j + 1) (Nat.succ_lt_succ hj))
      exact mCoeff_mul_le_deg p h1 h2

/-- **THEOREM 1.4A — ALL-DEGREE CHEVALLEY–WARNING DIVISIBILITY THEOREM (1935)**:
    For every prime `p`, every dimension `n`, and any system of polynomials `fs : List (MPoly n)`
    with degree bounds `ds` satisfying `∑ d_j < n`, the number of common zeros in `F_p^n`
    is divisible by `p`. -/
theorem chevalley_warning_count_dvd {p : Nat} (hp : IsPrime p) {n : Nat}
    (fs : List (MPoly n)) (ds : List Nat)
    (hlen : fs.length = ds.length)
    (hdeg : ∀ (j : Nat) (hj : j < fs.length), mDegLe p (fs[j]'hj) (ds[j]'(hlen ▸ hj)))
    (hsum : listSum ds < n) :
    p ∣ ((allTuples p n).filter (fun v => decide (∀ f ∈ fs, mEval p f v = 0))).length := by
  have hdeg_ind := mDegLe_cwIndicator p fs ds hlen hdeg
  have hlt : (p - 1) * listSum ds < n * (p - 1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_right hsum (by have := hp.1; omega)
  have hvanish := mSumAll_vanish_of_degLt hp (cwIndicator p fs) hdeg_ind hlt
  have hcount : mSumAll p (cwIndicator p fs) =
      ((allTuples p n).filter (fun v => decide (∀ f ∈ fs, mEval p f v = 0))).length := by
    unfold mSumAll
    have hgen : ∀ (L : List (Fin n → Nat)),
        listSum (L.map (mEval p (cwIndicator p fs))) =
        (L.filter (fun v => decide (∀ f ∈ fs, mEval p f v = 0))).length := by
      intro L
      induction L with
      | nil => rfl
      | cons v vs ihv =>
        simp only [List.map_cons, listSum_cons, mEval_cwIndicator hp, List.filter_cons, ihv]
        by_cases h : ∀ f ∈ fs, mEval p f v = 0
        · rw [decide_eq_true h]
          split
          · simp [Nat.add_comm]
          · exact absurd h ‹_›
        · rw [decide_eq_false h]
          split
          · exact absurd ‹_› h
          · simp
    exact hgen (allTuples p n)
  rw [hcount] at hvanish
  exact Nat.dvd_of_mod_eq_zero hvanish

/-- **THEOREM 1.4B — ALL-DEGREE CHEVALLEY–WARNING SECOND SOLUTION**:
    Under the Chevalley–Warning hypothesis `∑ d_j < n`, if there exists one common zero `v₀ ∈ F_p^n`,
    there exists a distinct second common zero `v₁ ≠ v₀` in `F_p^n`. -/
theorem chevalley_warning_all_degree_system {p : Nat} (hp : IsPrime p) {n : Nat}
    (fs : List (MPoly n)) (ds : List Nat)
    (hlen : fs.length = ds.length)
    (hdeg : ∀ (j : Nat) (hj : j < fs.length), mDegLe p (fs[j]'hj) (ds[j]'(hlen ▸ hj)))
    (hsum : listSum ds < n)
    (v₀ : Fin n → Nat) (hv₀_lt : ∀ i, v₀ i < p) (hv₀_zero : ∀ f ∈ fs, mEval p f v₀ = 0) :
    ∃ v₁ : Fin n → Nat, (∀ i, v₁ i < p) ∧ v₁ ≠ v₀ ∧ (∀ f ∈ fs, mEval p f v₁ = 0) := by
  let Z := (allTuples p n).filter (fun v => decide (∀ f ∈ fs, mEval p f v = 0))
  have hdvd : p ∣ Z.length := chevalley_warning_count_dvd hp fs ds hlen hdeg hsum
  have hv0_mem : v₀ ∈ Z :=
    List.mem_filter.mpr ⟨(mem_allTuples p v₀).mpr hv₀_lt, decide_eq_true hv₀_zero⟩
  have hpos : 0 < Z.length := List.length_pos_of_mem hv0_mem
  have hgep : p ≤ Z.length := Nat.le_of_dvd hpos hdvd
  have hge2 : 2 ≤ Z.length := Nat.le_trans hp.1 hgep
  have hnd : Z.Nodup := (List.filter_sublist).nodup (nodup_allTuples p n)
  cases hZ : Z with
  | nil => rw [hZ] at hge2; simp at hge2
  | cons a rest =>
    cases rest with
    | nil => rw [hZ] at hge2; simp at hge2
    | cons b bs =>
      have hab : a ≠ b := fun heq => (List.nodup_cons.mp (hZ ▸ hnd)).1 (heq ▸ List.mem_cons_self ..)
      have ha_in : a ∈ Z := hZ ▸ List.mem_cons_self ..
      have hb_in : b ∈ Z := hZ ▸ List.mem_cons_of_mem a (List.mem_cons_self ..)
      by_cases ha0 : a = v₀
      · have hb' := List.mem_filter.mp hb_in
        exact ⟨b, (mem_allTuples p b).mp hb'.1, fun h => hab (ha0.trans h.symm), of_decide_eq_true hb'.2⟩
      · have ha' := List.mem_filter.mp ha_in
        exact ⟨a, (mem_allTuples p a).mp ha'.1, ha0, of_decide_eq_true ha'.2⟩

/-- Coordinate variable `x_i` in `MPoly n`. -/
def mVar : (n : Nat) → Fin n → MPoly n
  | 0, i => Fin.elim0 i
  | n + 1, i =>
      if h : i.val < n then MPoly.poly [mVar n ⟨i.val, h⟩]
      else MPoly.poly [mZero n, mConst n 1]

theorem mEval_mVar (p : Nat) : ∀ {n : Nat} (i : Fin n) (v : Fin n → Nat),
    mEval p (mVar n i) v = v i % p := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i v
    simp only [mVar]
    by_cases h : i.val < n
    · simp only [h, ↓reduceDIte, mEval, List.map_cons, List.map_nil, uEval, Nat.mul_zero, Nat.add_zero]
      rw [ih ⟨i.val, h⟩ (fun j => v j.castSucc), Nat.mod_mod]
      have hEq : (⟨i.val, h⟩ : Fin n).castSucc = i := Fin.ext rfl
      rw [hEq]
    · simp only [h, ↓reduceDIte, mEval, List.map_cons, List.map_nil, uEval, mEval_zero, mEval_const,
          Nat.zero_add, Nat.mul_zero, Nat.add_zero]
      have hEq : Fin.last n = i := Fin.ext (show n = i.val by have := i.isLt; omega)
      rw [hEq, Nat.mod_mod, Nat.mul_mod (v i) (1 % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one]

theorem mDegLe_mVar (p : Nat) : ∀ {n : Nat} (i : Fin n), mDegLe p (mVar n i) 1 := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i e he
    simp only [mVar]
    by_cases h : i.val < n
    · simp only [h, ↓reduceDIte, mCoeff]
      cases hlast : e (Fin.last n) with
      | zero =>
        simp only [List.getD_cons_zero]
        apply ih ⟨i.val, h⟩
        simp only [expSum, hlast, Nat.add_zero] at he; exact he
      | succ k => simp only [List.getD_cons_succ, List.getD_nil, mCoeff_zero]
    · simp only [h, ↓reduceDIte, mCoeff]
      cases hlast : e (Fin.last n) with
      | zero => simp only [List.getD_cons_zero, mCoeff_zero]
      | succ k =>
        cases k with
        | zero =>
          simp only [List.getD_cons_succ, List.getD_cons_zero]
          apply mDegLe_const p n 1 0
          simp only [expSum, hlast] at he; omega
        | succ k => simp only [List.getD_cons_succ, List.getD_nil, mCoeff_zero]

/-- Weighted sum `∑_{i ∈ idxs} w i * (mVar n i)^(p - 1)` in `MPoly n`. -/
def mWeightedPowSum (p : Nat) {n : Nat} (w : Fin n → Nat) : List (Fin n) → MPoly n
  | [] => mZero n
  | i :: rest => mAdd p (mScale p (w i) (mPow p (mVar n i) (p - 1))) (mWeightedPowSum p w rest)

theorem mEval_mWeightedPowSum (p : Nat) {n : Nat} (w : Fin n → Nat) (idxs : List (Fin n)) (v : Fin n → Nat) :
    mEval p (mWeightedPowSum p w idxs) v =
    listSum (idxs.map (fun i => w i * (v i % p) ^ (p - 1))) % p := by
  induction idxs with
  | nil => simp [mWeightedPowSum, mEval_zero, listSum_nil]
  | cons i rest ih =>
    simp only [mWeightedPowSum, List.map_cons, listSum_cons]
    rw [mEval_add, mEval_scale, mEval_mPow, mEval_mVar, ih]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod (w i), Nat.mod_mod, ← Nat.mul_mod (w i),
        Nat.mod_mod, ← Nat.add_mod]

theorem mDegLe_mWeightedPowSum (p : Nat) {n : Nat} (w : Fin n → Nat) (idxs : List (Fin n)) :
    mDegLe p (mWeightedPowSum p w idxs) (p - 1) := by
  induction idxs with
  | nil => exact mDegLe_zero p n (p - 1)
  | cons i rest ih =>
    simp only [mWeightedPowSum]
    refine mDegLe_add ?_ ih
    have hpow := mDegLe_mPow p (mDegLe_mVar p i) (p - 1)
    rw [Nat.mul_one] at hpow
    exact mDegLe_scale hpow

/-- Conversion from a multiset split `(S ++ R).Perm L` to a genuine `List.Sublist L`. -/
theorem exists_sublist_perm_of_append_perm {α : Type} [DecidableEq α] :
    ∀ (L S R : List α), (S ++ R).Perm L → ∃ S' : List α, S'.Sublist L ∧ S'.Perm S := by
  intro L
  induction L with
  | nil =>
    intro S R hperm
    have hnil := (List.Perm.nil_eq hperm.symm).symm
    have hS : S = [] := (List.append_eq_nil_iff.mp hnil).1
    subst hS
    exact ⟨[], List.Sublist.slnil, List.Perm.nil⟩
  | cons a t ih =>
    intro S R hperm
    have ha_in : a ∈ S ++ R := hperm.symm.subset (List.mem_cons_self ..)
    rcases List.mem_append.mp ha_in with haS | haR
    · have hpS : S.Perm (a :: S.erase a) := List.perm_cons_erase haS
      have hperm' : (a :: (S.erase a ++ R)).Perm (a :: t) :=
        ((hpS.append_right R).symm).trans hperm
      have htail : (S.erase a ++ R).Perm t := (List.perm_cons a).mp hperm'
      rcases ih (S.erase a) R htail with ⟨S', hsub, hpS'⟩
      exact ⟨a :: S', List.Sublist.cons_cons a hsub, (List.Perm.cons a hpS').trans hpS.symm⟩
    · have hpR : R.Perm (a :: R.erase a) := List.perm_cons_erase haR
      have h1 : (S ++ R).Perm (S ++ (a :: R.erase a)) := hpR.append_left S
      have h2 : (S ++ (a :: R.erase a)).Perm (a :: (S ++ R.erase a)) := List.perm_middle
      have hperm' : (a :: (S ++ R.erase a)).Perm (a :: t) := (h1.trans h2).symm.trans hperm
      have htail : (S ++ R.erase a).Perm t := (List.perm_cons a).mp hperm'
      rcases ih S (R.erase a) htail with ⟨S', hsub, hpS'⟩
      exact ⟨S', List.Sublist.cons a hsub, hpS'⟩

/-- **THEOREM 1.5A — ERDŐS–GINZBURG–ZIV (1961) FOR PRIME `p` VIA CHEVALLEY–WARNING (TAGGED)**:
    For every prime `p` and every tagged list `L : List (α × Nat)` of length `2 * p - 1`,
    there exists a partition `(S ++ R).Perm L` with `S.length = p` and `p ∣ listSum (S.map Prod.snd)`. -/
theorem erdos_ginzburg_ziv_prime_tagged {p : Nat} (hp : IsPrime p) {α : Type}
    (L : List (α × Nat)) (hlen : L.length = 2 * p - 1) :
    ∃ S R : List (α × Nat), (S ++ R).Perm L ∧ S.length = p ∧ p ∣ listSum (S.map Prod.snd) := by
  let a : Fin L.length → Nat := fun i => (L[i.val]'i.isLt).2
  let idxs := List.finRange L.length
  let f1 := mWeightedPowSum p a idxs
  let f2 := mWeightedPowSum p (fun _ => 1) idxs
  have hdeg_sys : ∀ (j : Nat) (hj : j < [f1, f2].length),
      mDegLe p ([f1, f2][j]'hj) ([p - 1, p - 1][j]'hj) := by
    intro j hj
    cases j with
    | zero => exact mDegLe_mWeightedPowSum p a idxs
    | succ j =>
      cases j with
      | zero => exact mDegLe_mWeightedPowSum p (fun _ => 1) idxs
      | succ j => simp only [List.length_cons, List.length_nil] at hj; omega
  have hsum_deg : listSum [p - 1, p - 1] < L.length := by
    simp only [listSum_cons, listSum_nil]; have := hp.1; omega
  have hv0_zero : ∀ f ∈ [f1, f2], mEval p f (fun _ => 0) = 0 := by
    have hpow0 : (0 : Nat) ^ (p - 1) = 0 := Nat.zero_pow (by have := hp.1; omega)
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf2
    · rw [mEval_mWeightedPowSum]
      have hm : idxs.map (fun i => a i * (0 % p) ^ (p - 1)) = idxs.map (fun _ => 0) :=
        List.map_congr_left (fun i _ => by rw [Nat.zero_mod, hpow0, Nat.mul_zero])
      rw [hm, listSum_map_const, Nat.mul_zero, Nat.zero_mod]
    · rcases List.mem_singleton.mp hf2 with rfl
      rw [mEval_mWeightedPowSum]
      have hm : idxs.map (fun _ => 1 * (0 % p) ^ (p - 1)) = idxs.map (fun _ => 0) :=
        List.map_congr_left (fun _ _ => by rw [Nat.zero_mod, hpow0, Nat.mul_zero])
      rw [hm, listSum_map_const, Nat.mul_zero, Nat.zero_mod]
  rcases chevalley_warning_all_degree_system hp [f1, f2] [p - 1, p - 1] rfl hdeg_sys hsum_deg
      (fun _ => 0) (fun _ => isPrime_pos hp) hv0_zero with ⟨v, hv_lt, hv_ne, hv_zero⟩
  let P : Fin L.length → Bool := fun i => !decide (v i = 0)
  let I := idxs.filter P
  let J := idxs.filter (fun i => !P i)
  have hIJ : (I ++ J).Perm idxs := by
    have hgen : ∀ (l : List (Fin L.length)), (l.filter P ++ l.filter (fun i => !P i)).Perm l := by
      intro l
      induction l with
      | nil => exact List.Perm.nil
      | cons x xs ihx =>
        cases hP : P x
        · simp only [List.filter_cons, hP, Bool.not_false]
          exact List.perm_middle.trans (List.Perm.cons x ihx)
        · simp only [List.filter_cons, hP, Bool.not_true]
          exact List.Perm.cons x ihx
    exact hgen idxs
  have hpow_ind : ∀ i : Fin L.length, (v i % p) ^ (p - 1) % p = if P i then 1 else 0 := by
    intro i
    rw [Nat.mod_eq_of_lt (hv_lt i)]
    by_cases h0 : v i = 0
    · have hPf : P i = false := by simp [P, h0]
      simp only [h0, hPf, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.zero_pow (by have := hp.1; omega), Nat.zero_mod]
    · have hPt : P i = true := by simp [P, h0]
      simp only [hPt, ↓reduceIte]
      exact fermat_little hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; have := hv_lt i; omega)
  have hsf : ∀ w : Fin L.length → Nat,
      listSum (idxs.map (fun i => w i * (v i % p) ^ (p - 1))) % p = listSum (I.map w) % p := by
    intro w
    have hgen : ∀ (l : List (Fin L.length)),
        listSum (l.map (fun i => w i * (v i % p) ^ (p - 1))) % p =
        listSum ((l.filter P).map w) % p := by
      intro l
      induction l with
      | nil => rfl
      | cons i rest ihx =>
        simp only [List.map_cons, listSum_cons, List.filter_cons]
        rw [Nat.add_mod, ihx, Nat.mul_mod (w i), hpow_ind i]
        cases hPi : P i
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
        · simp only [↓reduceIte, List.map_cons, listSum_cons, Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]
    exact hgen idxs
  have hv1 := hv_zero f1 (List.mem_cons_self ..)
  have hv2 := hv_zero f2 (List.mem_cons_of_mem f1 (List.mem_cons_self ..))
  rw [mEval_mWeightedPowSum, hsf] at hv1 hv2
  rw [listSum_map_const, Nat.mul_one] at hv2
  have hI_pos : 1 ≤ I.length := by
    by_cases hex : ∃ i, v i ≠ 0
    · rcases hex with ⟨i, hi⟩
      have hPi : P i = true := by simp [P, hi]
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange i, hPi⟩)
    · exfalso; apply hv_ne; funext i
      by_cases h0 : v i = 0
      · exact h0
      · exact absurd ⟨i, h0⟩ hex
  have hI_le : I.length ≤ 2 * p - 1 := by
    have hle := List.length_filter_le P idxs
    have hlen_idxs : idxs.length = 2 * p - 1 := by simp [idxs, hlen]
    dsimp only [I]; omega
  have hI_len : I.length = p := by
    rcases Nat.dvd_of_mod_eq_zero hv2 with ⟨q, hq⟩
    cases q with
    | zero => rw [Nat.mul_zero] at hq; omega
    | succ k =>
      cases k with
      | zero => rw [hq, Nat.mul_one]
      | succ k =>
        have h2p : 2 * p ≤ p * (k + 1 + 1) := by
          rw [Nat.mul_comm p (k + 1 + 1)]
          exact Nat.mul_le_mul_right p (by omega)
        have := hp.1; omega
  let getL : Fin L.length → α × Nat := fun i => L[i.val]'i.isLt
  have hmap_L : idxs.map getL = L := by
    apply List.ext_getElem
    · simp [idxs]
    · intro idx h1 h2; simp [idxs, getL]
  have hpermL : (I.map getL ++ J.map getL).Perm L := by
    have h1 := hIJ.map getL
    rw [List.map_append, hmap_L] at h1
    exact h1
  refine ⟨I.map getL, J.map getL, hpermL, by simp [hI_len], ?_⟩
  rw [List.map_map]
  exact Nat.dvd_of_mod_eq_zero hv1

/-- **THEOREM 1.5B — ERDŐS–GINZBURG–ZIV (1961) FOR PRIME `p` (`List.Sublist`)**:
    Every list `L` of `2 * p - 1` natural numbers has a sublist `S` of length `p` with `p ∣ listSum S`. -/
theorem erdos_ginzburg_ziv_prime {p : Nat} (hp : IsPrime p) (L : List Nat)
    (hlen : L.length = 2 * p - 1) :
    ∃ S : List Nat, S.Sublist L ∧ S.length = p ∧ p ∣ listSum S := by
  let tagged := L.map (fun x => ((), x))
  have hlen' : tagged.length = 2 * p - 1 := by simp [tagged, hlen]
  rcases erdos_ginzburg_ziv_prime_tagged hp tagged hlen' with ⟨S, R, hperm, hSlen, hSdvd⟩
  have hperm_nat : (S.map Prod.snd ++ R.map Prod.snd).Perm L := by
    rw [← List.map_append]
    have hm := hperm.map Prod.snd
    have htag : tagged.map Prod.snd = L := by simp [tagged, Function.comp_def]
    rw [htag] at hm; exact hm
  rcases exists_sublist_perm_of_append_perm L (S.map Prod.snd) (R.map Prod.snd) hperm_nat with
    ⟨S', hsub, hS'perm⟩
  exact ⟨S', hsub, by rw [hS'perm.length_eq, List.length_map, hSlen],
    by rw [listSum_perm hS'perm]; exact hSdvd⟩

/-- **THEOREM 1.5C — UNCONDITIONAL ALL-`n` ERDŐS–GINZBURG–ZIV (1961) TAGGED SPLIT**:
    For EVERY `n ≥ 1` and EVERY tagged list `L` of `2 * n - 1` weighted items,
    there exists a split `(S ++ R).Perm L` with `S.length = n` and `n ∣ listSum (S.map Prod.snd)`. -/
theorem erdos_ginzburg_ziv_tagged :
    ∀ (n : Nat), 1 ≤ n → ∀ {α : Type} (L : List (α × Nat)), L.length = 2 * n - 1 →
      ∃ S R : List (α × Nat), (S ++ R).Perm L ∧ S.length = n ∧ n ∣ listSum (S.map Prod.snd) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn α L hlen
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨L, [], by simp, by omega, Nat.one_dvd _⟩
    · have hn2 : 2 ≤ n := by omega
      rcases exists_prime_dvd n hn2 with ⟨p, hp, hpn⟩
      rcases hpn with ⟨m, rfl⟩
      have hm1 : 1 ≤ m := by
        cases m with
        | zero => simp at hn2
        | succ _ => omega
      by_cases hm_eq : m = 1
      · subst hm_eq
        rw [Nat.mul_one] at hlen ⊢
        exact erdos_ginzburg_ziv_prime_tagged hp L hlen
      · have hm2 : 2 ≤ m := by omega
        have hp_lt : p < p * m := by
          have : p * 1 < p * m := Nat.mul_lt_mul_of_pos_left (by omega) (isPrime_pos hp)
          simpa using this
        have hm_lt : m < p * m := by
          have : 1 * m < p * m := Nat.mul_lt_mul_of_pos_right (by have := hp.1; omega) (by omega)
          simpa using this
        have hextract : ∀ (k : Nat) (M : List (α × Nat)), k * p + (p - 1) ≤ M.length →
            ∃ (Bs : List (List (α × Nat))) (rem : List (α × Nat)),
              Bs.length = k ∧
              (∀ B ∈ Bs, B.length = p ∧ p ∣ listSum (B.map Prod.snd)) ∧
              (Bs.flatten ++ rem).Perm M := by
          intro k
          induction k with
          | zero => intro M _; exact ⟨[], M, rfl, (fun _ h => nomatch h), List.Perm.refl M⟩
          | succ k ihk =>
            intro M hMlen
            have h2p : 2 * p - 1 ≤ M.length := by
              have : (k + 1) * p = k * p + p := by rw [Nat.add_mul, Nat.one_mul]
              have := hp.1; omega
            let pref := M.take (2 * p - 1)
            let suff := M.drop (2 * p - 1)
            have hplen : pref.length = 2 * p - 1 := by simp [pref]; omega
            rcases ih p hp_lt (by have := hp.1; omega) pref hplen with ⟨B, R, hBR, hBlen, hBdvd⟩
            have hRlen : R.length = p - 1 := by
              have hlp := hBR.length_eq
              rw [List.length_append, hBlen, hplen] at hlp; have := hp.1; omega
            have hM'len : k * p + (p - 1) ≤ (R ++ suff).length := by
              have hstep : (k + 1) * p = k * p + p := by rw [Nat.add_mul, Nat.one_mul]
              simp only [List.length_append, hRlen, suff, List.length_drop]
              have := hp.1; omega
            rcases ihk (R ++ suff) hM'len with ⟨Bs, rem, hBslen, hBsok, hBsperm⟩
            refine ⟨B :: Bs, rem, by simp [hBslen], ?_, ?_⟩
            · intro X hX; rcases List.mem_cons.mp hX with rfl | hmem
              · exact ⟨hBlen, hBdvd⟩
              · exact hBsok X hmem
            · simp only [List.flatten_cons, List.append_assoc]
              have h1 := hBsperm.append_left B
              have h2 : (B ++ (R ++ suff)).Perm ((B ++ R) ++ suff) := by
                rw [List.append_assoc]
              have h3 := hBR.append_right suff
              have h4 : pref ++ suff = M := List.take_append_drop (2 * p - 1) M
              rw [h4] at h3
              exact (h1.trans h2).trans h3
        have hL_ge : (2 * m - 1) * p + (p - 1) ≤ L.length := by
          have h1 : (2 * m - 1) * p + p = 2 * m * p := by
            have := Nat.add_mul (2 * m - 1) 1 p
            rw [Nat.one_mul, show 2 * m - 1 + 1 = 2 * m by omega] at this
            exact this.symm
          have h2 : 2 * (p * m) = 2 * m * p := by
            rw [Nat.mul_comm p m, Nat.mul_assoc]
          have := hp.1; omega
        rcases hextract (2 * m - 1) L hL_ge with ⟨Bs, rem, hBslen, hBsok, hBsperm⟩
        let Q : List (List (α × Nat) × Nat) := Bs.map (fun B => (B, listSum (B.map Prod.snd) / p))
        have hQlen : Q.length = 2 * m - 1 := by simp [Q, hBslen]
        rcases ih m hm_lt hm1 Q hQlen with ⟨SQ, RQ, hSQRQ, hSQlen, hSQdvd⟩
        let S := (SQ.map Prod.fst).flatten
        let R := (RQ.map Prod.fst).flatten ++ rem
        have hSR_perm : (S ++ R).Perm L := by
          have h1 : (SQ.map Prod.fst ++ RQ.map Prod.fst).Perm Bs := by
            have hm := hSQRQ.map Prod.fst
            rw [List.map_append] at hm
            have hQfst : Q.map Prod.fst = Bs := by simp [Q, Function.comp_def]
            rw [hQfst] at hm; exact hm
          have hflat_perm : ∀ {γ : Type} {xs ys : List (List γ)}, xs.Perm ys → xs.flatten.Perm ys.flatten := by
            intro γ xs ys hpL
            induction hpL with
            | nil => exact List.Perm.nil
            | cons x _ ihp => exact ihp.append_left x
            | swap x y l =>
              simp only [List.flatten_cons, ← List.append_assoc]
              exact List.perm_append_comm.append_right l.flatten
            | trans _ _ ih1 ih2 => exact ih1.trans ih2
          have h2 : ((SQ.map Prod.fst).flatten ++ (RQ.map Prod.fst).flatten).Perm Bs.flatten := by
            rw [← List.flatten_append]; exact hflat_perm h1
          have h3 : (S ++ R).Perm (Bs.flatten ++ rem) := by
            simp only [S, R, ← List.append_assoc]
            exact h2.append_right rem
          exact h3.trans hBsperm
        have hSQ_in_Q : ∀ pair ∈ SQ, pair ∈ Q :=
          fun pair hp' => hSQRQ.subset (List.mem_append_left RQ hp')
        have hS_len : S.length = p * m := by
          have hlen_flat : ∀ (xs : List (List (α × Nat) × Nat)),
              (∀ pair ∈ xs, pair.1.length = p) → (xs.map Prod.fst).flatten.length = xs.length * p := by
            intro xs hxs
            induction xs with
            | nil => simp
            | cons u us ihu =>
              simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
              rw [hxs u (List.mem_cons_self ..), ihu (fun x hx => hxs x (List.mem_cons_of_mem u hx))]
              rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          have hok : ∀ pair ∈ SQ, pair.1.length = p := by
            intro pair hp'
            rcases List.mem_map.mp (hSQ_in_Q pair hp') with ⟨B, hB, rfl⟩
            exact (hBsok B hB).1
          rw [hlen_flat SQ hok, hSQlen, Nat.mul_comm]
        have hS_sum : listSum (S.map Prod.snd) = p * listSum (SQ.map Prod.snd) := by
          have hsum_flat : ∀ (xs : List (List (α × Nat) × Nat)),
              (∀ pair ∈ xs, listSum (pair.1.map Prod.snd) = p * pair.2) →
              listSum (((xs.map Prod.fst).flatten).map Prod.snd) = p * listSum (xs.map Prod.snd) := by
            intro xs hxs
            induction xs with
            | nil => simp [listSum_nil]
            | cons u us ihu =>
              simp only [List.map_cons, List.flatten_cons, List.map_append, listSum_append, listSum_cons]
              rw [hxs u (List.mem_cons_self ..), ihu (fun x hx => hxs x (List.mem_cons_of_mem u hx)), Nat.mul_add]
          apply hsum_flat
          intro pair hp'
          rcases List.mem_map.mp (hSQ_in_Q pair hp') with ⟨B, hB, rfl⟩
          exact (Nat.mul_div_cancel' (hBsok B hB).2).symm
        refine ⟨S, R, hSR_perm, hS_len, ?_⟩
        rw [hS_sum]
        rcases hSQdvd with ⟨q, hq⟩
        exact ⟨q, by rw [hq, Nat.mul_assoc]⟩

/-- **THEOREM 1.5C — UNCONDITIONAL ALL-`n` ERDŐS–GINZBURG–ZIV (1961) THEOREM**:
    For EVERY `n ≥ 1` and EVERY list `L` of `2 * n - 1` natural numbers, there exists a
    sublist `S` of `L` (`S.Sublist L`) of exact length `n` whose sum is divisible by `n`. -/
theorem erdos_ginzburg_ziv_all_n (n : Nat) (hn : 1 ≤ n) (L : List Nat) (hlen : L.length = 2 * n - 1) :
    ∃ S : List Nat, S.Sublist L ∧ S.length = n ∧ n ∣ listSum S := by
  let tagged := L.map (fun x => ((), x))
  have hlen' : tagged.length = 2 * n - 1 := by simp [tagged, hlen]
  rcases erdos_ginzburg_ziv_tagged n hn tagged hlen' with ⟨S, R, hperm, hSlen, hSdvd⟩
  have hperm_nat : (S.map Prod.snd ++ R.map Prod.snd).Perm L := by
    rw [← List.map_append]
    have hm := hperm.map Prod.snd
    have htag : tagged.map Prod.snd = L := by simp [tagged, Function.comp_def]
    rw [htag] at hm; exact hm
  rcases exists_sublist_perm_of_append_perm L (S.map Prod.snd) (R.map Prod.snd) hperm_nat with
    ⟨S', hsub, hS'perm⟩
  exact ⟨S', hsub, by rw [hS'perm.length_eq, List.length_map, hSlen],
    by rw [listSum_perm hS'perm]; exact hSdvd⟩

end InverseFrontier.NullstellensatzCW
