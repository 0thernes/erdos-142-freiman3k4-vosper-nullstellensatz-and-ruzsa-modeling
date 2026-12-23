import InverseFrontier.Core

/-!
# InverseFrontier.FreimanVosperPollard — Pillar 2:
# Pollard's (1974) t-Fold Sumset Theorem, Vosper's (1956) Inverse Cauchy–Davenport,
# Kneser's (1953) Addition Theorem on `Z/mZ` (via DeVos 2013), and
# Freiman's (1959) `3k - 4` Theorem over `ℤ`

Zero-Mathlib Lean 4.36.0 formalization.
Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

namespace InverseFrontier.FreimanVosperPollard

open InverseFrontier

/-! ## Section 1: Finite Subsets, Shifts, Sumsets, Representations & Stabilizers in `Z/mZ` -/

/-- Canonical membership in `A ⊆ Z/mZ` via residue modulo `m`. -/
def inZ (m : Nat) (A : Nat → Bool) (x : Nat) : Bool := A (x % m)

/-- Cardinality `|A|` inside `Z/mZ = {0, ..., m - 1}`. -/
def cardZ (m : Nat) (A : Nat → Bool) : Nat :=
  ((List.range m).filter (inZ m A)).length

def unionZ (A B : Nat → Bool) : Nat → Bool := fun x => A x || B x
def interZ (A B : Nat → Bool) : Nat → Bool := fun x => A x && B x
def diffZ  (A B : Nat → Bool) : Nat → Bool := fun x => A x && !B x

/-- Translate `A + e` inside `Z/mZ`: `x ∈ A + e ↔ x - e ∈ A`. -/
def shiftZ (m : Nat) (A : Nat → Bool) (e : Nat) : Nat → Bool :=
  fun x => inZ m A (x + modNeg m e)

/-- Representation count `r_{A+B}(x) = #{a ∈ Z/mZ : a ∈ A ∧ x - a ∈ B}`. -/
def sumRepZ (m : Nat) (A B : Nat → Bool) (x : Nat) : Nat :=
  ((List.range m).filter (fun a => inZ m A a && inZ m B (x + modNeg m a))).length

/-- Sumset `A + B ⊆ Z/mZ`. -/
def sumsetZ (m : Nat) (A B : Nat → Bool) : Nat → Bool :=
  fun x => decide (0 < sumRepZ m A B (x % m))

/-- Additive stabilizer `Stab(S) = {g ∈ Z/mZ : S + g = S}`. -/
def stabZ (m : Nat) (S : Nat → Bool) : Nat → Bool :=
  fun g => decide (∀ x ∈ List.range m, inZ m S (x + g) = inZ m S x)

/-- Arithmetic progression predicate in `Z/mZ` with start `a₀` and nonzero step `d`. -/
def IsAPZ (m : Nat) (A : Nat → Bool) (a₀ d : Nat) : Prop :=
  ∀ x : Nat, x < m → (inZ m A x = true ↔ ∃ j : Nat, j < cardZ m A ∧ x = (a₀ + j * d) % m)

/-! ### Basic modular arithmetic helpers for `Z/mZ` -/

theorem add_modNeg_cancel_right {m a b : Nat} (hm : 0 < m) :
    (a + b + modNeg m b) % m = a % m := by
  rw [Nat.add_assoc, Nat.add_mod a, add_modNeg hm, Nat.add_zero, Nat.mod_mod]

theorem add_modNeg_cancel_left {m a b : Nat} (hm : 0 < m) :
    (a + modNeg m b + b) % m = a % m := by
  rw [Nat.add_assoc, Nat.add_comm (modNeg m b) b, Nat.add_mod a, add_modNeg hm, Nat.add_zero, Nat.mod_mod]

theorem modNeg_modNeg {m a : Nat} (hm : 0 < m) :
    modNeg m (modNeg m a) = a % m := by
  have h1 : (modNeg m a + modNeg m (modNeg m a)) % m = 0 := add_modNeg hm
  have h2 : (a + modNeg m a) % m = 0 := add_modNeg hm
  have hA : (a + modNeg m a + modNeg m (modNeg m a)) % m = modNeg m (modNeg m a) % m := by
    rw [Nat.add_mod (a + modNeg m a), h2, Nat.zero_add, Nat.mod_mod]
  have hB : (a + modNeg m a + modNeg m (modNeg m a)) % m = a % m := by
    rw [Nat.add_assoc, Nat.add_mod a, h1, Nat.add_zero, Nat.mod_mod]
  rw [hB, Nat.mod_eq_of_lt (modNeg_lt hm)] at hA
  exact hA.symm

theorem modNeg_add {m a b : Nat} (hm : 0 < m) :
    modNeg m (a + b) = (modNeg m a + modNeg m b) % m := by
  have h1 : ((a + b) + (modNeg m a + modNeg m b)) % m = 0 := by
    have hre : a + b + (modNeg m a + modNeg m b) = (a + modNeg m a) + (b + modNeg m b) := by omega
    rw [hre, Nat.add_mod, add_modNeg hm, add_modNeg hm]; simp
  have h2 := add_modNeg hm (a := a + b)
  have hA : ((a + b) + modNeg m (a + b) + (modNeg m a + modNeg m b)) % m =
      (modNeg m a + modNeg m b) % m := by
    rw [Nat.add_mod (a + b + _), h2, Nat.zero_add, Nat.mod_mod]
  have hB : ((a + b) + modNeg m (a + b) + (modNeg m a + modNeg m b)) % m = modNeg m (a + b) % m := by
    have hre : a + b + modNeg m (a + b) + (modNeg m a + modNeg m b) =
        (a + b + (modNeg m a + modNeg m b)) + modNeg m (a + b) := by omega
    rw [hre, Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod]
  rw [hB, Nat.mod_eq_of_lt (modNeg_lt hm)] at hA
  exact hA

theorem modNeg_zero (m : Nat) : modNeg m 0 = 0 := by
  unfold modNeg; simp

theorem modNeg_mod (m a : Nat) : modNeg m (a % m) = modNeg m a := by
  unfold modNeg; simp

theorem of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

theorem inZ_mod (m : Nat) (A : Nat → Bool) (x : Nat) :
    inZ m A (x % m) = inZ m A x := by
  simp [inZ]

theorem inZ_congr {m : Nat} (A : Nat → Bool) {x y : Nat} (h : x % m = y % m) :
    inZ m A x = inZ m A y := by
  simp [inZ, h]

theorem inZ_shiftZ {m : Nat} (_hm : 0 < m) (A : Nat → Bool) (e x : Nat) :
    inZ m (shiftZ m A e) x = inZ m A (x + modNeg m e) := by
  simp only [inZ, shiftZ]
  rw [Nat.add_mod (x % m), Nat.mod_mod, ← Nat.add_mod]

theorem inZ_unionZ (m : Nat) (A B : Nat → Bool) (x : Nat) :
    inZ m (unionZ A B) x = (inZ m A x || inZ m B x) := rfl

theorem inZ_interZ (m : Nat) (A B : Nat → Bool) (x : Nat) :
    inZ m (interZ A B) x = (inZ m A x && inZ m B x) := rfl

theorem inZ_diffZ (m : Nat) (A B : Nat → Bool) (x : Nat) :
    inZ m (diffZ A B) x = (inZ m A x && !inZ m B x) := rfl

/-! ### List-filter cardinality & bijection helpers -/

theorem filter_len_congr {α : Type} (l : List α) {P Q : α → Bool}
    (h : ∀ x ∈ l, P x = Q x) : (l.filter P).length = (l.filter Q).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, h a (List.mem_cons_self ..)]
    cases Q a <;> simp [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem filter_len_le_of_imp {α : Type} (l : List α) {P Q : α → Bool}
    (h : ∀ x ∈ l, P x = true → Q x = true) : (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => exact Nat.zero_le 0
  | cons a t ih =>
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.filter_cons]
    cases hP : P a
    · cases Q a <;> simp <;> omega
    · have hQ : Q a = true := h a (List.mem_cons_self ..) hP
      simp [hQ]; omega

theorem filter_len_lt_of_imp_exists {α : Type} (l : List α) {P Q : α → Bool}
    (h : ∀ x ∈ l, P x = true → Q x = true)
    (hex : ∃ x ∈ l, P x = false ∧ Q x = true) : (l.filter P).length < (l.filter Q).length := by
  induction l with
  | nil => rcases hex with ⟨_, hmem, _⟩; cases hmem
  | cons a t ih =>
    simp only [List.filter_cons]
    rcases hex with ⟨x, hx, hxP, hxQ⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · simp only [hxP, hxQ, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle := filter_len_le_of_imp t (fun y hy => h y (List.mem_cons_of_mem x hy))
      omega
    · have hlt := ih (fun y hy => h y (List.mem_cons_of_mem a hy)) ⟨x, hxt, hxP, hxQ⟩
      cases hP : P a
      · cases Q a <;> simp <;> omega
      · have hQ := h a (List.mem_cons_self ..) hP
        simp [hQ]; omega

theorem filter_len_union_inter {α : Type} (l : List α) (P Q : α → Bool) :
    (l.filter (fun x => P x || Q x)).length + (l.filter (fun x => P x && Q x)).length =
    (l.filter P).length + (l.filter Q).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons]
    cases P a <;> cases Q a <;> simp <;> omega

theorem filter_len_split_disjoint {α : Type} (l : List α) (P Q : α → Bool)
    (hdisj : ∀ x ∈ l, P x = true → Q x = false) :
    (l.filter (fun x => P x || Q x)).length = (l.filter P).length + (l.filter Q).length := by
  have hinter : (l.filter (fun x => P x && Q x)).length = 0 := by
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons]
      cases hP : P a
      · simp [ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx))]
      · have hQ := hdisj a (List.mem_cons_self ..) hP
        simp [hQ, ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx))]
  have h := filter_len_union_inter l P Q
  omega

theorem filter_len_diff {α : Type} (l : List α) (P Q : α → Bool) :
    (l.filter (fun x => P x && !Q x)).length + (l.filter (fun x => P x && Q x)).length =
    (l.filter P).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons]
    cases P a <;> cases Q a <;> simp <;> omega

theorem filter_len_perm {α : Type} {l₁ l₂ : List α} (hp : l₁.Perm l₂) (P : α → Bool) :
    (l₁.filter P).length = (l₂.filter P).length :=
  (hp.filter P).length_eq

/-- Bijection on `List.range m`: `x ↦ (x + e) % m` is a permutation of `List.range m`. -/
theorem range_map_add_perm {m : Nat} (hm : 0 < m) (e : Nat) :
    ((List.range m).map (fun x => (x + e) % m)).Perm (List.range m) := by
  refine perm_of_nodup_subset_eq_len ?_ List.nodup_range (by simp) ?_
  · refine nodup_map_on ?_ List.nodup_range
    intro x hx y hy hxy
    have hxm : x < m := List.mem_range.mp hx
    have hym : y < m := List.mem_range.mp hy
    have h1 : ((x + e) % m + modNeg m e) % m = x % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_modNeg_cancel_right hm]
    have h2 : ((y + e) % m + modNeg m e) % m = y % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_modNeg_cancel_right hm]
    have hEq : x % m = y % m := by rw [← h1, hxy, h2]
    rwa [Nat.mod_eq_of_lt hxm, Nat.mod_eq_of_lt hym] at hEq
  · intro z hz
    rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
    exact List.mem_range.mpr (Nat.mod_lt _ hm)

/-- Bijection on `List.range m`: `x ↦ (c + modNeg m x) % m` is a permutation of `List.range m`. -/
theorem range_map_sub_perm {m : Nat} (hm : 0 < m) (c : Nat) :
    ((List.range m).map (fun x => (c + modNeg m x) % m)).Perm (List.range m) := by
  refine perm_of_nodup_subset_eq_len ?_ List.nodup_range (by simp) ?_
  · refine nodup_map_on ?_ List.nodup_range
    intro x hx y hy hxy
    have hxm : x < m := List.mem_range.mp hx
    have hym : y < m := List.mem_range.mp hy
    have hinv : ∀ z : Nat, (c + modNeg m ((c + modNeg m z) % m)) % m = z % m := by
      intro z
      have hmn : modNeg m ((c + modNeg m z) % m) = modNeg m (c + modNeg m z) := by
        unfold modNeg; simp
      rw [hmn, modNeg_add hm, modNeg_modNeg hm]
      rw [Nat.add_mod c, Nat.mod_mod, ← Nat.add_mod]
      have hre : c + (modNeg m c + z % m) = (c + modNeg m c) + z % m := by omega
      rw [hre, Nat.add_mod, add_modNeg hm, Nat.zero_add, Nat.mod_mod, Nat.mod_mod]
    have hEq : x % m = y % m := by rw [← hinv x, hxy, hinv y]
    rwa [Nat.mod_eq_of_lt hxm, Nat.mod_eq_of_lt hym] at hEq
  · intro z hz
    rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
    exact List.mem_range.mpr (Nat.mod_lt _ hm)

theorem filter_len_map_perm {α : Type} (l : List α) (f : α → α) (P : α → Bool)
    (hp : (l.map f).Perm l) : (l.filter (fun x => P (f x))).length = (l.filter P).length := by
  have h1 : (l.filter (fun x => P (f x))).length = ((l.map f).filter P).length := by
    clear hp
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.filter_cons]
      cases P (f a) <;> simp [ih]
  rw [h1]
  exact filter_len_perm hp P

theorem cardZ_congr {m : Nat} {A B : Nat → Bool} (h : ∀ x < m, inZ m A x = inZ m B x) :
    cardZ m A = cardZ m B :=
  filter_len_congr (List.range m) (fun x hx => h x (List.mem_range.mp hx))

theorem cardZ_le_m (m : Nat) (A : Nat → Bool) : cardZ m A ≤ m := by
  have := List.length_filter_le (inZ m A) (List.range m)
  simpa [cardZ] using this

theorem cardZ_le_of_sub {m : Nat} {A B : Nat → Bool}
    (h : ∀ x < m, inZ m A x = true → inZ m B x = true) : cardZ m A ≤ cardZ m B :=
  filter_len_le_of_imp (List.range m) (fun x hx => h x (List.mem_range.mp hx))

theorem cardZ_lt_of_sub_ne {m : Nat} {A B : Nat → Bool}
    (h : ∀ x < m, inZ m A x = true → inZ m B x = true)
    (hex : ∃ x < m, inZ m A x = false ∧ inZ m B x = true) : cardZ m A < cardZ m B := by
  rcases hex with ⟨x, hxm, hA, hB⟩
  exact filter_len_lt_of_imp_exists (List.range m)
    (fun y hy => h y (List.mem_range.mp hy)) ⟨x, List.mem_range.mpr hxm, hA, hB⟩

theorem cardZ_pos_iff {m : Nat} (A : Nat → Bool) :
    0 < cardZ m A ↔ ∃ x < m, inZ m A x = true := by
  unfold cardZ
  constructor
  · intro hpos
    rcases List.exists_mem_of_length_pos hpos with ⟨x, hx⟩
    have hx' := List.mem_filter.mp hx
    exact ⟨x, List.mem_range.mp hx'.1, hx'.2⟩
  · rintro ⟨x, hxm, hAx⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hxm, hAx⟩)

theorem cardZ_eq_m_iff {m : Nat} (A : Nat → Bool) :
    cardZ m A = m ↔ ∀ x < m, inZ m A x = true := by
  constructor
  · intro heq x hxm
    by_cases h : inZ m A x = true
    · exact h
    · exfalso
      have hfalse : inZ m A x = false := Bool.eq_false_iff.mpr h
      have hlt : cardZ m A < cardZ m (fun _ => true) :=
        cardZ_lt_of_sub_ne (fun _ _ _ => rfl) ⟨x, hxm, hfalse, rfl⟩
      have hall : cardZ m (fun _ => true) = m := by
        unfold cardZ inZ
        have htr : (List.range m).filter (fun _ => true) = List.range m := by
          induction (List.range m) with | nil => rfl | cons a t ih => simp [ih]
        rw [htr, List.length_range]
      omega
  · intro hall
    unfold cardZ
    have htr : (List.range m).filter (inZ m A) = List.range m := by
      have hgen : ∀ l : List Nat, (∀ x ∈ l, inZ m A x = true) → l.filter (inZ m A) = l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a t ih =>
          simp only [List.filter_cons, hl a (List.mem_cons_self ..), ↓reduceIte]
          rw [ih (fun y hy => hl y (List.mem_cons_of_mem a hy))]
      exact hgen (List.range m) (fun x hx => hall x (List.mem_range.mp hx))
    rw [htr, List.length_range]

theorem cardZ_union_inter (m : Nat) (A B : Nat → Bool) :
    cardZ m (unionZ A B) + cardZ m (interZ A B) = cardZ m A + cardZ m B :=
  filter_len_union_inter (List.range m) (inZ m A) (inZ m B)

theorem cardZ_diff (m : Nat) (A B : Nat → Bool) :
    cardZ m (diffZ A B) + cardZ m (interZ A B) = cardZ m A :=
  filter_len_diff (List.range m) (inZ m A) (inZ m B)

theorem cardZ_shiftZ {m : Nat} (hm : 0 < m) (A : Nat → Bool) (e : Nat) :
    cardZ m (shiftZ m A e) = cardZ m A := by
  unfold cardZ
  have hcongr : ((List.range m).filter (inZ m (shiftZ m A e))).length =
      ((List.range m).filter (fun x => inZ m A ((x + modNeg m e) % m))).length := by
    apply filter_len_congr
    intro x _
    rw [inZ_shiftZ hm, inZ_mod]
  rw [hcongr]
  exact filter_len_map_perm (List.range m) (fun x => (x + modNeg m e) % m) (inZ m A)
    (range_map_add_perm hm (modNeg m e))

theorem inZ_sumsetZ_iff {m : Nat} (hm : 0 < m) (A B : Nat → Bool) (x : Nat) :
    inZ m (sumsetZ m A B) x = true ↔
    ∃ a < m, ∃ b < m, inZ m A a = true ∧ inZ m B b = true ∧ (a + b) % m = x % m := by
  unfold inZ sumsetZ sumRepZ
  rw [Nat.mod_mod, decide_eq_true_eq]
  constructor
  · intro hpos
    rcases List.exists_mem_of_length_pos hpos with ⟨a, ha⟩
    have ha' := List.mem_filter.mp ha
    have ham : a < m := List.mem_range.mp ha'.1
    have hAB := Bool.and_eq_true_iff.mp ha'.2
    let b := (x % m + modNeg m a) % m
    refine ⟨a, ham, b, Nat.mod_lt _ hm, hAB.1, ?_, ?_⟩
    · simp only [b, Nat.mod_mod]; exact hAB.2
    · rw [Nat.add_mod a b, show b % m = (x % m + modNeg m a) % m from Nat.mod_mod _ _,
          ← Nat.add_mod, Nat.add_comm a, Nat.add_assoc, Nat.add_comm (modNeg m a) a,
          Nat.add_mod (x % m), add_modNeg hm, Nat.add_zero, Nat.mod_mod, Nat.mod_mod]
  · rintro ⟨a, ham, b, _, hAa, hBb, hab⟩
    have hmem : a ∈ (List.range m).filter (fun a => inZ m A a && inZ m B (x % m + modNeg m a)) := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr ham, Bool.and_eq_true_iff.mpr ⟨hAa, ?_⟩⟩
      have hEq : (x % m + modNeg m a) % m = b % m := by
        rw [← hab, Nat.add_mod ((a + b) % m), Nat.mod_mod, ← Nat.add_mod, Nat.add_comm a b,
            add_modNeg_cancel_right hm]
      rw [inZ_congr B hEq]; exact hBb
    exact List.length_pos_of_mem hmem

theorem sumRepZ_comm {m : Nat} (hm : 0 < m) (A B : Nat → Bool) (x : Nat) :
    sumRepZ m A B x = sumRepZ m B A x := by
  unfold sumRepZ
  have h1 := filter_len_map_perm (List.range m) (fun a => (x + modNeg m a) % m)
    (fun b => inZ m B b && inZ m A (x + modNeg m b)) (range_map_sub_perm hm x)
  rw [← h1]
  apply filter_len_congr
  intro a _
  rw [Bool.and_comm, inZ_mod]
  have hinv : (x + modNeg m ((x + modNeg m a) % m)) % m = a % m := by
    have hmn : modNeg m ((x + modNeg m a) % m) = modNeg m (x + modNeg m a) := by unfold modNeg; simp
    rw [hmn, modNeg_add hm, modNeg_modNeg hm, Nat.add_mod x, Nat.mod_mod, ← Nat.add_mod]
    have hre : x + (modNeg m x + a % m) = (x + modNeg m x) + a % m := by omega
    rw [hre, Nat.add_mod, add_modNeg hm, Nat.zero_add, Nat.mod_mod, Nat.mod_mod]
  rw [inZ_congr A hinv]

theorem inZ_sumsetZ_comm {m : Nat} (hm : 0 < m) (A B : Nat → Bool) (x : Nat) :
    inZ m (sumsetZ m A B) x = inZ m (sumsetZ m B A) x := by
  unfold inZ sumsetZ
  rw [Nat.mod_mod, sumRepZ_comm hm]

theorem cardZ_sumsetZ_comm {m : Nat} (hm : 0 < m) (A B : Nat → Bool) :
    cardZ m (sumsetZ m A B) = cardZ m (sumsetZ m B A) :=
  cardZ_congr (fun x _ => inZ_sumsetZ_comm hm A B x)

theorem sumRepZ_shift_right {m : Nat} (hm : 0 < m) (A B : Nat → Bool) (e x : Nat) :
    sumRepZ m A (shiftZ m B e) x = sumRepZ m A B (x + modNeg m e) := by
  unfold sumRepZ
  apply filter_len_congr
  intro a _
  rw [inZ_shiftZ hm]
  have hEq : (x + modNeg m a + modNeg m e) % m = (x + modNeg m e + modNeg m a) % m := by
    congr 1; omega
  rw [inZ_congr B hEq]

theorem inZ_sumsetZ_shift_right {m : Nat} (hm : 0 < m) (A B : Nat → Bool) (e x : Nat) :
    inZ m (sumsetZ m A (shiftZ m B e)) x = inZ m (shiftZ m (sumsetZ m A B) e) x := by
  rw [inZ_shiftZ hm]
  unfold inZ sumsetZ
  rw [Nat.mod_mod, Nat.mod_mod, sumRepZ_shift_right hm]
  have hEq : (x % m + modNeg m e) % m = (x + modNeg m e) % m := by
    rw [Nat.add_mod (x % m), Nat.mod_mod, ← Nat.add_mod]
  have hRep : sumRepZ m A B (x % m + modNeg m e) = sumRepZ m A B ((x + modNeg m e) % m) := by
    unfold sumRepZ
    apply filter_len_congr; intro a _
    have h2 : (x % m + modNeg m e + modNeg m a) % m = ((x + modNeg m e) % m + modNeg m a) % m := by
      rw [Nat.add_mod (x % m + modNeg m e), hEq, Nat.add_mod ((x + modNeg m e) % m) (modNeg m a), Nat.mod_mod]
    rw [inZ_congr B h2]
  rw [hRep]

theorem cardZ_sumsetZ_shift_right {m : Nat} (hm : 0 < m) (A B : Nat → Bool) (e : Nat) :
    cardZ m (sumsetZ m A (shiftZ m B e)) = cardZ m (sumsetZ m A B) := by
  rw [cardZ_congr (fun x _ => inZ_sumsetZ_shift_right hm A B e x), cardZ_shiftZ hm]

theorem sum_sumRepZ {m : Nat} (hm : 0 < m) (A B : Nat → Bool) :
    listSum ((List.range m).map (sumRepZ m A B)) = cardZ m A * cardZ m B := by
  -- Swap sum over x ∈ range m and a ∈ range m!
  have hswap : ∀ (L : List Nat) (f : Nat → Nat → Nat),
      listSum (L.map (fun x => listSum ((List.range m).map (f x)))) =
      listSum ((List.range m).map (fun a => listSum (L.map (fun x => f x a)))) := by
    intro L f
    induction L with
    | nil =>
      simp only [List.map_nil, listSum_nil]
      rw [listSum_map_const, Nat.mul_zero]
    | cons x xs ih =>
      simp only [List.map_cons, listSum_cons, ih]
      rw [← listSum_map_add]
  have hrep_sum : ∀ x : Nat,
      sumRepZ m A B x =
      listSum ((List.range m).map (fun a => if inZ m A a && inZ m B (x + modNeg m a) then 1 else 0)) := by
    intro x
    unfold sumRepZ
    have hgen : ∀ (l : List Nat) (P : Nat → Bool),
        (l.filter P).length = listSum (l.map (fun a => if P a then 1 else 0)) := by
      intro l P
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.filter_cons, List.map_cons, listSum_cons]
        cases P a <;> simp [ih, Nat.add_comm]
    exact hgen (List.range m) _
  have hm1 : (List.range m).map (sumRepZ m A B) =
      (List.range m).map (fun x =>
        listSum ((List.range m).map (fun a => if inZ m A a && inZ m B (x + modNeg m a) then 1 else 0))) :=
    List.map_congr_left (fun x _ => hrep_sum x)
  rw [hm1, hswap]
  have hinner : ∀ a : Nat,
      listSum ((List.range m).map (fun x => if inZ m A a && inZ m B (x + modNeg m a) then 1 else 0)) =
      if inZ m A a then cardZ m B else 0 := by
    intro a
    cases hAa : inZ m A a
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, listSum_map_const, Nat.mul_zero]
    · simp only [Bool.true_and, ↓reduceIte]
      have hgen : ∀ (l : List Nat) (P : Nat → Bool),
          listSum (l.map (fun x => if P x then 1 else 0)) = (l.filter P).length := by
        intro l P; induction l with | nil => rfl | cons x xs ih =>
          simp only [List.map_cons, listSum_cons, List.filter_cons]
          cases P x <;> simp [ih, Nat.add_comm]
      rw [hgen]
      have hsh := cardZ_shiftZ hm B a
      unfold cardZ at hsh ⊢
      rw [← hsh]
      exact filter_len_congr (List.range m) (fun x _ => (inZ_shiftZ hm B a x).symm)
  have hm2 : (List.range m).map (fun a =>
      listSum ((List.range m).map (fun x => if inZ m A a && inZ m B (x + modNeg m a) then 1 else 0))) =
      (List.range m).map (fun a => if inZ m A a then cardZ m B else 0) :=
    List.map_congr_left (fun a _ => hinner a)
  rw [hm2]
  have hmul : ∀ (l : List Nat) (P : Nat → Bool) (c : Nat),
      listSum (l.map (fun a => if P a then c else 0)) = (l.filter P).length * c := by
    intro l P c
    induction l with
    | nil => simp [listSum_nil]
    | cons a t ih =>
      simp only [List.map_cons, listSum_cons, List.filter_cons]
      cases P a
      · simp [ih]
      · simp only [↓reduceIte, List.length_cons, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  exact hmul (List.range m) (inZ m A) (cardZ m B)

/-! ## Section 2: Exact Dyson e-Transform Identity & Pollard's (1974) Theorem -/

/-- **EXACT POINTWISE DYSON REPRESENTATION IDENTITY**:
    Let `A' = A ∪ (B + e)`, `B' = B ∩ (A - e)`, `A₂ = A \ (B + e)`, `B₂ = B \ (A - e)`.
    Then for EVERY `x ∈ Z/mZ`, `r_{A+B}(x) = r_{A'+B'}(x) + r_{A₂+B₂}(x)`! -/
theorem dyson_sumRepZ_exact {m : Nat} (hm : 0 < m) (A B : Nat → Bool) (e x : Nat) :
    let Be := shiftZ m B e
    let Ae := shiftZ m A (modNeg m e)
    sumRepZ m A B x =
    sumRepZ m (unionZ A Be) (interZ B Ae) x +
    sumRepZ m (diffZ A Be) (diffZ B Ae) x := by
  intro Be Ae
  -- Split r_{A+B}(x) by (x - a) ∈ Ae vs (x - a) ∉ Ae, and on the ∉ branch split by a ∈ Be vs a ∉ Be!
  have hsplit1 : sumRepZ m A B x =
      sumRepZ m A (interZ B Ae) x + sumRepZ m A (diffZ B Ae) x := by
    unfold sumRepZ
    rw [← filter_len_diff (List.range m)
      (fun a => inZ m A a && inZ m B (x + modNeg m a))
      (fun a => inZ m Ae (x + modNeg m a)), Nat.add_comm]
    congr 1
    · apply filter_len_congr; intro a _
      simp only [inZ_interZ]; cases inZ m A a <;> cases inZ m B (x + modNeg m a) <;> cases inZ m Ae (x + modNeg m a) <;> rfl
    · apply filter_len_congr; intro a _
      simp only [inZ_diffZ]; cases inZ m A a <;> cases inZ m B (x + modNeg m a) <;> cases inZ m Ae (x + modNeg m a) <;> rfl
  have hsplit2 : sumRepZ m A (diffZ B Ae) x =
      sumRepZ m (interZ A Be) (diffZ B Ae) x + sumRepZ m (diffZ A Be) (diffZ B Ae) x := by
    unfold sumRepZ
    rw [← filter_len_diff (List.range m)
      (fun a => inZ m A a && inZ m (diffZ B Ae) (x + modNeg m a))
      (fun a => inZ m Be a), Nat.add_comm]
    congr 1
    · apply filter_len_congr; intro a _
      simp only [inZ_interZ, inZ_diffZ]; cases inZ m A a <;> cases inZ m Be a <;> cases inZ m B (x + modNeg m a) <;> cases inZ m Ae (x + modNeg m a) <;> rfl
    · apply filter_len_congr; intro a _
      simp only [inZ_diffZ]; cases inZ m A a <;> cases inZ m Be a <;> cases inZ m B (x + modNeg m a) <;> cases inZ m Ae (x + modNeg m a) <;> rfl
  have hsplit3 : sumRepZ m (unionZ A Be) (interZ B Ae) x =
      sumRepZ m A (interZ B Ae) x + sumRepZ m (diffZ Be A) (interZ B Ae) x := by
    unfold sumRepZ
    rw [← filter_len_split_disjoint (List.range m)
      (fun a => inZ m A a && inZ m (interZ B Ae) (x + modNeg m a))
      (fun a => inZ m (diffZ Be A) a && inZ m (interZ B Ae) (x + modNeg m a))]
    · apply filter_len_congr; intro a _
      simp only [inZ_unionZ, inZ_diffZ]
      cases inZ m A a <;> cases inZ m Be a <;> cases inZ m (interZ B Ae) (x + modNeg m a) <;> rfl
    · intro a _ h1
      simp only [inZ_diffZ, Bool.and_eq_true] at h1 ⊢
      simp [h1.1]
  -- Bijection u = (x + e - a) % m maps (A ∩ Be) × (B \ Ae) onto (Be \ A) × (B ∩ Ae)!
  have hbij : sumRepZ m (interZ A Be) (diffZ B Ae) x =
      sumRepZ m (diffZ Be A) (interZ B Ae) x := by
    unfold sumRepZ
    have hperm := range_map_sub_perm hm (x + e)
    rw [← filter_len_map_perm (List.range m) (fun a => (x + e + modNeg m a) % m)
      (fun u => inZ m (diffZ Be A) u && inZ m (interZ B Ae) (x + modNeg m u)) hperm]
    apply filter_len_congr
    intro a _
    have hu_sub_e : ((x + e + modNeg m a) % m + modNeg m e) % m = (x + modNeg m a) % m := by
      rw [Nat.add_mod ((x + e + modNeg m a) % m), Nat.mod_mod, ← Nat.add_mod]
      have hre : x + e + modNeg m a + modNeg m e = (x + modNeg m a) + (e + modNeg m e) := by omega
      rw [hre, Nat.add_mod, add_modNeg hm, Nat.add_zero, Nat.mod_mod]
    have hu_mod : (x + e + modNeg m a) % m = (x + modNeg m a + modNeg m (modNeg m e)) % m := by
      rw [modNeg_modNeg hm]
      have hre : x + e + modNeg m a = (x + modNeg m a) + e := by omega
      rw [hre, Nat.add_mod (x + modNeg m a) e, Nat.add_mod (x + modNeg m a) (e % m), Nat.mod_mod]
    have hx_sub_u : (x + modNeg m ((x + e + modNeg m a) % m)) % m = (a + modNeg m e) % m := by
      have hmn : modNeg m ((x + e + modNeg m a) % m) = modNeg m (x + e + modNeg m a) := by
        unfold modNeg; simp
      rw [hmn, modNeg_add hm, modNeg_add hm, modNeg_modNeg hm]
      rw [Nat.add_mod x, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod x, Nat.add_mod ((modNeg m x + modNeg m e) % m), Nat.mod_mod,
          ← Nat.add_mod (modNeg m x + modNeg m e), ← Nat.add_mod x]
      have hA : (x + (modNeg m x + modNeg m e + a % m)) % m = (a + modNeg m e) % m := by
        have hre : x + (modNeg m x + modNeg m e + a % m) = (x + modNeg m x) + (a % m + modNeg m e) := by omega
        rw [hre, Nat.add_mod, add_modNeg hm, Nat.zero_add, Nat.mod_mod,
            Nat.add_mod (a % m), Nat.mod_mod, ← Nat.add_mod]
      simpa [Nat.mod_mod] using hA
    have hx_sub_u_e : (x + modNeg m ((x + e + modNeg m a) % m) + modNeg m (modNeg m e)) % m = a % m := by
      rw [Nat.add_mod _ (modNeg m (modNeg m e)), hx_sub_u, ← Nat.add_mod,
          Nat.add_assoc, Nat.add_mod a, add_modNeg hm, Nat.add_zero, Nat.mod_mod]
    simp only [inZ_interZ, inZ_diffZ, Be, Ae]
    rw [inZ_shiftZ hm, inZ_shiftZ hm, inZ_shiftZ hm, inZ_shiftZ hm]
    rw [inZ_congr B hu_sub_e, inZ_mod, inZ_congr A hu_mod, inZ_congr B hx_sub_u, inZ_congr A hx_sub_u_e]
    cases inZ m A a <;> cases inZ m B (a + modNeg m e) <;>
      cases inZ m B (x + modNeg m a) <;> cases inZ m A (x + modNeg m a + modNeg m (modNeg m e)) <;> rfl
  omega

/-- Auxiliary: if `A ⊆ Z/pZ` (`p` prime) satisfies `1 ≤ |A| < p` and `1 ≤ d < p`,
    then `A` is NOT invariant under `+ d` (some `a ∈ A` has `a + d ∉ A`). -/
theorem exists_not_mem_add_step_prime {p : Nat} (hp : IsPrime p) {A : Nat → Bool}
    (hpos : 1 ≤ cardZ p A) (hlt : cardZ p A < p) {d : Nat} (hd1 : 1 ≤ d) (hdp : d < p) :
    ∃ a < p, inZ p A a = true ∧ inZ p A (a + d) = false := by
  by_cases hex : ∃ a < p, inZ p A a = true ∧ inZ p A (a + d) = false
  · exact hex
  · exfalso
    have hstep : ∀ a < p, inZ p A a = true → inZ p A (a + d) = true := by
      intro a hap hAa
      cases h : inZ p A (a + d)
      · exact absurd ⟨a, hap, hAa, h⟩ hex
      · rfl
    rcases (cardZ_pos_iff A).mp hpos with ⟨a0, ha0p, ha0⟩
    have hmul : ∀ k : Nat, inZ p A (a0 + k * d) = true := by
      intro k
      induction k with
      | zero => simpa using ha0
      | succ k ih =>
        have h1 := hstep ((a0 + k * d) % p) (Nat.mod_lt _ (isPrime_pos hp)) (by rw [inZ_mod]; exact ih)
        have hEq : ((a0 + k * d) % p + d) % p = (a0 + (k + 1) * d) % p := by
          rw [Nat.add_mod _ d, Nat.mod_mod, ← Nat.add_mod, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rwa [inZ_congr A hEq] at h1
    have hd_nd : ¬ p ∣ d := by intro hdiv; have := Nat.le_of_dvd (by omega) hdiv; omega
    have hinv := mul_modInv_eq_one hp.1 (coprime_of_prime_not_dvd hp hd_nd)
    have hall : ∀ x < p, inZ p A x = true := by
      intro x _
      let k := ((x + modNeg p a0) * modInv p d) % p
      have hEq : (a0 + k * d) % p = x % p := by
        have hk : (k * d) % p = (x + modNeg p a0) % p := by
          rw [Nat.mul_mod k d, show k % p = ((x + modNeg p a0) * modInv p d) % p from Nat.mod_mod _ _,
              ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm (modInv p d) d,
              Nat.mul_mod (x + modNeg p a0), hinv, Nat.mul_one, Nat.mod_mod]
        rw [Nat.add_mod a0, hk, ← Nat.add_mod, Nat.add_comm a0, Nat.add_assoc,
            Nat.add_comm (modNeg p a0) a0, Nat.add_mod x, add_modNeg (isPrime_pos hp),
            Nat.add_zero, Nat.mod_mod]
      rw [← inZ_congr A hEq]
      exact hmul k
    have heq := (cardZ_eq_m_iff A).mpr hall
    omega

/-- Auxiliary: if `p` is prime, `1 ≤ |A| < p`, and `2 ≤ |B|`, there exists `e < p`
    such that `1 ≤ |B ∩ (A - e)| < |B|`. -/
theorem exists_dyson_shift_prime {p : Nat} (hp : IsPrime p) {A B : Nat → Bool}
    (hA1 : 1 ≤ cardZ p A) (hAp : cardZ p A < p) (hB2 : 2 ≤ cardZ p B) :
    ∃ e < p, 1 ≤ cardZ p (interZ B (shiftZ p A (modNeg p e))) ∧
             cardZ p (interZ B (shiftZ p A (modNeg p e))) < cardZ p B := by
  -- Pick two distinct elements b1, b2 ∈ B
  have hBpos : 0 < cardZ p B := by omega
  rcases (cardZ_pos_iff B).mp hBpos with ⟨b1, hb1p, hb1⟩
  have hex2 : ∃ b2 < p, inZ p B b2 = true ∧ b2 ≠ b1 := by
    by_cases h : ∃ b2 < p, inZ p B b2 = true ∧ b2 ≠ b1
    · exact h
    · exfalso
      have hle1 : cardZ p B ≤ cardZ p (fun x => decide (x % p = b1)) := by
        apply cardZ_le_of_sub
        intro x hxp hBx
        have hEq : x = b1 := by
          by_cases hne : x = b1
          · exact hne
          · exact absurd ⟨x, hxp, hBx, hne⟩ h
        simp [inZ, hEq, Nat.mod_eq_of_lt hb1p]
      have hc1 : cardZ p (fun x => decide (x % p = b1)) ≤ 1 := by
        unfold cardZ
        have hnd : ((List.range p).filter (inZ p (fun x => decide (x % p = b1)))).Nodup :=
          List.filter_sublist.nodup List.nodup_range
        cases hf : (List.range p).filter (inZ p (fun x => decide (x % p = b1))) with
        | nil => simp
        | cons u rest =>
          cases rest with
          | nil => simp
          | cons v _ =>
            exfalso
            have hu : u ∈ (List.range p).filter (inZ p (fun x => decide (x % p = b1))) := by
              rw [hf]; exact List.mem_cons_self ..
            have hv : v ∈ (List.range p).filter (inZ p (fun x => decide (x % p = b1))) := by
              rw [hf]; exact List.mem_cons_of_mem u (List.mem_cons_self ..)
            have hu' := List.mem_filter.mp hu
            have hv' := List.mem_filter.mp hv
            have hum : u < p := List.mem_range.mp hu'.1
            have hvm : v < p := List.mem_range.mp hv'.1
            have huEq : u = b1 := by
              have h1 := of_decide_eq_true hu'.2
              rw [Nat.mod_mod, Nat.mod_eq_of_lt hum] at h1; exact h1
            have hvEq : v = b1 := by
              have h1 := of_decide_eq_true hv'.2
              rw [Nat.mod_mod, Nat.mod_eq_of_lt hvm] at h1; exact h1
            rw [hf] at hnd
            exact (List.nodup_cons.mp hnd).1 (by rw [huEq, ← hvEq]; exact List.mem_cons_self ..)
      omega
  rcases hex2 with ⟨b2, hb2p, hb2, hbne⟩
  let d := (b2 + modNeg p b1) % p
  have hd_lt : d < p := Nat.mod_lt _ (isPrime_pos hp)
  have hd_pos : 1 ≤ d := by
    by_cases h0 : d = 0
    · exfalso
      have hEq : b2 % p = b1 % p := by
        have hA : (b2 + modNeg p b1 + b1) % p = b1 % p := by
          rw [Nat.add_mod (b2 + modNeg p b1), show (b2 + modNeg p b1) % p = 0 from h0,
              Nat.zero_add, Nat.mod_mod]
        rw [add_modNeg_cancel_left (isPrime_pos hp)] at hA; exact hA
      rw [Nat.mod_eq_of_lt hb2p, Nat.mod_eq_of_lt hb1p] at hEq
      exact hbne hEq
    · omega
  rcases exists_not_mem_add_step_prime hp hA1 hAp hd_pos hd_lt with ⟨a, hap, hAa, hAad⟩
  let e := (a + modNeg p b1) % p
  refine ⟨e, Nat.mod_lt _ (isPrime_pos hp), ?_, ?_⟩
  · -- b1 ∈ B ∩ (A - e)
    apply (cardZ_pos_iff _).mpr
    refine ⟨b1, hb1p, ?_⟩
    rw [inZ_interZ, inZ_shiftZ (isPrime_pos hp), modNeg_modNeg (isPrime_pos hp)]
    have hEq : (b1 + e % p) % p = a % p := by
      rw [Nat.add_mod b1, Nat.mod_mod, show e % p = (a + modNeg p b1) % p from Nat.mod_mod _ _,
          ← Nat.add_mod, Nat.add_comm b1, add_modNeg_cancel_left (isPrime_pos hp)]
    rw [inZ_congr A hEq, hb1, hAa]; rfl
  · -- b2 ∉ B ∩ (A - e)
    apply cardZ_lt_of_sub_ne (fun x _ hx => (Bool.and_eq_true_iff.mp (by simpa only [inZ_interZ] using hx)).1)
    refine ⟨b2, hb2p, ?_, hb2⟩
    rw [inZ_interZ, inZ_shiftZ (isPrime_pos hp), modNeg_modNeg (isPrime_pos hp)]
    have hEq : (b2 + e % p) % p = (a + d) % p := by
      have h1 : (b2 + e % p) % p = (a + (b2 + modNeg p b1)) % p := by
        rw [Nat.add_mod b2, Nat.mod_mod, show e % p = (a + modNeg p b1) % p from Nat.mod_mod _ _,
            ← Nat.add_mod]
        congr 1; omega
      rw [h1, Nat.add_mod a d, show d % p = (b2 + modNeg p b1) % p from Nat.mod_mod _ _, ← Nat.add_mod]
    rw [inZ_congr A hEq, hb2, hAad]; rfl

/-- Exact Pollard `t`-fold sumset count `N_t(A, B) = ∑_{x < m} min t (r_{A+B}(x))`. -/
def pollardCount (m : Nat) (A B : Nat → Bool) (t : Nat) : Nat :=
  listSum ((List.range m).map (fun x => min t (sumRepZ m A B x)))

/-- **THEOREM 2.1 — POLLARD'S (1974) `t`-FOLD SUMSET THEOREM**:
    For every prime `p`, subsets `A, B ⊆ Z/pZ`, and `1 ≤ t ≤ min(|A|, |B|)`:
    `t * min p (|A| + |B| - t) ≤ ∑_{x ∈ Z/pZ} min t (r_{A+B}(x))`. -/
theorem pollard_t_fold_sumset {p : Nat} (hp : IsPrime p) :
    ∀ (k : Nat) (A B : Nat → Bool) (t : Nat),
      cardZ p B = k →
      1 ≤ t → t ≤ cardZ p A → t ≤ cardZ p B →
      t * min p (cardZ p A + cardZ p B - t) ≤ pollardCount p A B t := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro A B t hkB ht1 htA htB
    have hpos := isPrime_pos hp
    by_cases hAfull : cardZ p A = p
    · -- Every x < p has sumRepZ p A B x = cardZ p B ≥ t!
      have hrep : ∀ x < p, sumRepZ p A B x = cardZ p B := by
        intro x _
        have hall := (cardZ_eq_m_iff A).mp hAfull
        unfold sumRepZ
        have h1 : ((List.range p).filter (fun a => inZ p A a && inZ p B (x + modNeg p a))).length =
            ((List.range p).filter (fun a => inZ p B ((x + modNeg p a) % p))).length := by
          apply filter_len_congr
          intro a ha
          rw [hall a (List.mem_range.mp ha), Bool.true_and, inZ_mod]
        rw [h1]
        exact filter_len_map_perm (List.range p) (fun a => (x + modNeg p a) % p) (inZ p B)
          (range_map_sub_perm hpos x)
      have hpc : pollardCount p A B t = p * t := by
        unfold pollardCount
        have hm : (List.range p).map (fun x => min t (sumRepZ p A B x)) =
            (List.range p).map (fun _ => t) := by
          apply List.map_congr_left
          intro x hx
          rw [hrep x (List.mem_range.mp hx)]
          exact Nat.min_eq_left htB
        rw [hm, listSum_map_const, List.length_range]
      rw [hpc, Nat.mul_comm p t]
      exact Nat.mul_le_mul_left t (Nat.min_le_left p _)
    · have hAlt : cardZ p A < p := by have := cardZ_le_m p A; omega
      by_cases hB1 : k = 1
      · -- |B| = 1 => t = 1, every x = a + b0 has r(x) = 1 so N_1 = |A|!
        have ht_eq : t = 1 := by omega
        subst ht_eq
        rcases (cardZ_pos_iff (m := p) B).mp (by omega) with ⟨b0, hb0p, hb0⟩
        have hBonly : ∀ b < p, inZ p B b = true → b = b0 := by
          intro b hbp hBb
          by_cases hEq : b = b0
          · exact hEq
          · exfalso
            have hlt := cardZ_lt_of_sub_ne (A := fun x => decide (x % p = b0)) (B := B)
              (fun x hxp hx => by
                have hxEq : x = b0 := by
                  have := of_decide_eq_true hx
                  rw [Nat.mod_mod, Nat.mod_eq_of_lt hxp] at this; exact this
                rw [hxEq]; exact hb0)
              ⟨b, hbp, by simp [inZ, Nat.mod_eq_of_lt hbp, hEq], hBb⟩
            have h1 : 1 ≤ cardZ p (fun x => decide (x % p = b0)) :=
              (cardZ_pos_iff _).mpr ⟨b0, hb0p, by simp [inZ, Nat.mod_eq_of_lt hb0p]⟩
            omega
        have hpc_ge : cardZ p A ≤ pollardCount p A B 1 := by
          unfold pollardCount
          have hsh := cardZ_shiftZ hpos A (modNeg p b0)
          -- Actually sumRepZ p A B x = 1 whenever (x - b0) ∈ A!
          have hge_ind : ∀ x ∈ List.range p,
              (if inZ p A (x + modNeg p b0) then 1 else 0) ≤ min 1 (sumRepZ p A B x) := by
            intro x hx
            cases hA : inZ p A (x + modNeg p b0)
            · simp
            · simp only [↓reduceIte]
              have hpos_r : 1 ≤ sumRepZ p A B x := by
                let a := (x + modNeg p b0) % p
                have ham : a < p := Nat.mod_lt _ hpos
                have hmem : a ∈ (List.range p).filter (fun a => inZ p A a && inZ p B (x + modNeg p a)) := by
                  refine List.mem_filter.mpr ⟨List.mem_range.mpr ham, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
                  · rw [inZ_mod]; exact hA
                  · have hEq : (x + modNeg p a) % p = b0 % p := by
                      have hmn : modNeg p a = modNeg p (x + modNeg p b0) := modNeg_mod p _
                      rw [hmn, modNeg_add hpos, modNeg_modNeg hpos, Nat.add_mod x, Nat.mod_mod, ← Nat.add_mod]
                      have hre : x + (modNeg p x + b0 % p) = (x + modNeg p x) + b0 % p := by omega
                      rw [hre, Nat.add_mod, add_modNeg hpos, Nat.zero_add, Nat.mod_mod, Nat.mod_mod]
                    rw [inZ_congr B hEq]; exact hb0
                exact List.length_pos_of_mem hmem
              omega
          have hsum_ge := listSum_map_le (List.range p)
            (fun x => if inZ p A (x + modNeg p b0) then 1 else 0)
            (fun x => min 1 (sumRepZ p A B x)) hge_ind
          have hsum_eq : listSum ((List.range p).map (fun x => if inZ p A (x + modNeg p b0) then 1 else 0)) =
              cardZ p A := by
            have hgen : ∀ (l : List Nat) (P : Nat → Bool),
                listSum (l.map (fun x => if P x then 1 else 0)) = (l.filter P).length := by
              intro l P; induction l with | nil => rfl | cons u us ihu =>
                simp only [List.map_cons, listSum_cons, List.filter_cons]
                cases P u <;> simp [ihu, Nat.add_comm]
            rw [hgen]
            have hsh' := cardZ_shiftZ hpos A b0
            unfold cardZ at hsh' ⊢
            rw [← hsh']
            exact filter_len_congr (List.range p) (fun x _ => (inZ_shiftZ hpos A b0 x).symm)
          omega
        have hmin : 1 * min p (cardZ p A + cardZ p B - 1) ≤ cardZ p A := by omega
        omega
      · -- Main inductive step: 2 ≤ |B|, 1 ≤ |A| < p!
        have hB2 : 2 ≤ cardZ p B := by omega
        rcases exists_dyson_shift_prime hp (by omega) hAlt hB2 with ⟨e, _, hB'1, hB'lt⟩
        let Be := shiftZ p B e
        let Ae := shiftZ p A (modNeg p e)
        let A' := unionZ A Be
        let B' := interZ B Ae
        let A₂ := diffZ A Be
        let B₂ := diffZ B Ae
        let r := cardZ p B'
        have hr_def : r = cardZ p B' := rfl
        have hB'1' : 1 ≤ r := hB'1
        have hB'lt' : r < cardZ p B := hB'lt
        -- Show |A ∩ Be| = |B ∩ Ae| = r!
        have hAB_inter : cardZ p (interZ A Be) = r := by
          have hsh := cardZ_shiftZ hpos (interZ A Be) (modNeg p e)
          rw [← hsh]
          apply cardZ_congr
          intro x _
          rw [inZ_shiftZ hpos, inZ_interZ, inZ_interZ, inZ_shiftZ hpos, inZ_shiftZ hpos]
          have hEq : (x + modNeg p (modNeg p e) + modNeg p e) % p = x % p := by
            rw [Nat.add_assoc, Nat.add_comm (modNeg p (modNeg p e)),
                Nat.add_mod x, add_modNeg hpos, Nat.add_zero, Nat.mod_mod]
          rw [inZ_congr B hEq, Bool.and_comm]
        have hA'card : cardZ p A' + r = cardZ p A + cardZ p B := by
          have h1 := cardZ_union_inter p A Be
          rw [cardZ_shiftZ hpos, hAB_inter] at h1
          exact h1
        have hA₂card : cardZ p A₂ + r = cardZ p A := by
          have h1 := cardZ_diff p A Be
          rw [hAB_inter] at h1; exact h1
        have hB₂card : cardZ p B₂ + r = cardZ p B := cardZ_diff p B Ae
        have hA'le : cardZ p A' ≤ p := cardZ_le_m p A'
        -- Split on t ≤ r vs r < t!
        by_cases htr : t ≤ r
        · -- Case 1: t ≤ |B'| < |B|!
          have hrec := ih r (by omega) A' B' t rfl ht1 (by omega) htr
          have hle : pollardCount p A' B' t ≤ pollardCount p A B t := by
            unfold pollardCount
            apply listSum_map_le
            intro x _
            have hd := dyson_sumRepZ_exact hpos A B e x
            change sumRepZ p A B x = sumRepZ p A' B' x + sumRepZ p A₂ B₂ x at hd
            omega
          have hsum_eq : cardZ p A' + cardZ p B' = cardZ p A + cardZ p B := hA'card
          rw [hsum_eq] at hrec
          omega
        · -- Case 2: r < t! Apply IH to BOTH (A', B', r) and (A₂, B₂, t - r)!
          have hrec1 := ih r (by omega) A' B' r rfl hB'1 (by omega) (Nat.le_refl r)
          have hrec2 := ih (cardZ p B₂) (by omega) A₂ B₂ (t - r) rfl (by omega) (by omega) (by omega)
          have hpc_ge : pollardCount p A' B' r + pollardCount p A₂ B₂ (t - r) ≤ pollardCount p A B t := by
            unfold pollardCount
            rw [← listSum_map_add]
            apply listSum_map_le
            intro x _
            have hd := dyson_sumRepZ_exact hpos A B e x
            change sumRepZ p A B x = sumRepZ p A' B' x + sumRepZ p A₂ B₂ x at hd
            omega
          -- Neither min clips at p because |A'| + r - r = |A'| ≤ p and |A₂| + |B₂| - (t - r) = |A'| - t < p!
          have hm1 : min p (cardZ p A' + cardZ p B' - r) = cardZ p A' := by
            change min p (cardZ p A' + r - r) = cardZ p A'
            omega
          have hm2 : min p (cardZ p A₂ + cardZ p B₂ - (t - r)) = cardZ p A' - t := by
            have hEq : cardZ p A₂ + cardZ p B₂ - (t - r) = cardZ p A' - t := by omega
            rw [hEq]; omega
          rw [hm1] at hrec1
          rw [hm2] at hrec2
          have hge_t : t ≤ cardZ p A' := by omega
          -- Exact algebra: r * |A'| + (t - r) * (|A'| - t) = t * (|A'| + r - t) = t * (|A| + |B| - t)!
          have halg : r * cardZ p A' + (t - r) * (cardZ p A' - t) = t * (cardZ p A + cardZ p B - t) := by
            have h1 : (t - r) * (cardZ p A' - t) + (t - r) * t = (t - r) * cardZ p A' := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hge_t]
            have h2 : r * cardZ p A' + (t - r) * cardZ p A' = t * cardZ p A' := by
              rw [← Nat.add_mul, Nat.add_sub_of_le (by omega : r ≤ t)]
            have h3 : t * (cardZ p A + cardZ p B - t) + t * (t - r) = t * cardZ p A' := by
              rw [← Nat.mul_add]
              congr 1; omega
            have h4 : (t - r) * t = t * (t - r) := Nat.mul_comm _ _
            omega
          have hmin_le : t * min p (cardZ p A + cardZ p B - t) ≤ t * (cardZ p A + cardZ p B - t) :=
            Nat.mul_le_mul_left t (Nat.min_le_right p _)
          omega

/-- **COROLLARY 2.1B — CAUCHY–DAVENPORT ON `Z/pZ`** (instant `t = 1` specialization of Pollard). -/
theorem cauchy_davenport_zmod {p : Nat} (hp : IsPrime p) (A B : Nat → Bool)
    (hA : 1 ≤ cardZ p A) (hB : 1 ≤ cardZ p B) :
    min p (cardZ p A + cardZ p B - 1) ≤ cardZ p (sumsetZ p A B) := by
  have h := pollard_t_fold_sumset hp (cardZ p B) A B 1 rfl (Nat.le_refl 1) hA hB
  rw [Nat.one_mul] at h
  have heq : pollardCount p A B 1 = cardZ p (sumsetZ p A B) := by
    unfold pollardCount cardZ
    have hgen : ∀ (l : List Nat), (∀ x ∈ l, x < p) →
        listSum (l.map (fun x => min 1 (sumRepZ p A B x))) =
        (l.filter (inZ p (sumsetZ p A B))).length := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have hxp : x < p := hl x (List.mem_cons_self ..)
        have hxs : ∀ y ∈ xs, y < p := fun y hy => hl y (List.mem_cons_of_mem x hy)
        have ih' := ih hxs
        simp only [List.map_cons, listSum_cons, List.filter_cons, inZ, sumsetZ, Nat.mod_eq_of_lt hxp]
        by_cases hr : 0 < sumRepZ p A B x
        · have hd : decide (0 < sumRepZ p A B x) = true := decide_eq_true hr
          rw [hd]; simp only [↓reduceIte, List.length_cons]
          have hm : min 1 (sumRepZ p A B x) = 1 := by omega
          rw [hm, ih']; omega
        · have hd : decide (0 < sumRepZ p A B x) = false := decide_eq_false hr
          rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hm : min 1 (sumRepZ p A B x) = 0 := by omega
          rw [hm, ih']; omega
    exact hgen (List.range p) (fun x hx => List.mem_range.mp hx)
  omega

/-! ## Section 3: Vosper's (1956) Inverse Cauchy–Davenport Theorem -/

/-- Two-element step set `{0, d}` in `Z/mZ`. -/
def stepSetZ (m d : Nat) : Nat → Bool :=
  fun x => decide (x % m = 0 || x % m = d % m)

theorem cardZ_stepSetZ {m d : Nat} (hd1 : 1 ≤ d) (hdm : d < m) :
    cardZ m (stepSetZ m d) = 2 := by
  have h0m : 0 < m := by omega
  have hEq : cardZ m (stepSetZ m d) =
      ((List.range m).filter (fun x => decide (x = 0))).length +
      ((List.range m).filter (fun x => decide (x = d))).length := by
    unfold cardZ
    rw [← filter_len_split_disjoint (List.range m) (fun x => decide (x = 0)) (fun x => decide (x = d))]
    · apply filter_len_congr; intro x hx
      have hxm : x < m := List.mem_range.mp hx
      simp [inZ, stepSetZ, Nat.mod_eq_of_lt hxm, Nat.mod_eq_of_lt hdm]
    · intro x _ hx0
      have h0 : x = 0 := of_decide_eq_true hx0
      subst h0; simp [show (0 : Nat) ≠ d by omega]
  have hsingle : ∀ a < m, ((List.range m).filter (fun x => decide (x = a))).length = 1 := by
    intro a ham
    have hmem : a ∈ (List.range m).filter (fun x => decide (x = a)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr ham, decide_eq_true rfl⟩
    have hnd : ((List.range m).filter (fun x => decide (x = a))).Nodup :=
      List.filter_sublist.nodup List.nodup_range
    cases hf : (List.range m).filter (fun x => decide (x = a)) with
    | nil => rw [hf] at hmem; cases hmem
    | cons u rest =>
      cases rest with
      | nil => rfl
      | cons v _ =>
        exfalso
        have hu_mem : u ∈ (List.range m).filter (fun x => decide (x = a)) := by rw [hf]; exact List.mem_cons_self ..
        have hv_mem : v ∈ (List.range m).filter (fun x => decide (x = a)) := by
          rw [hf]; exact List.mem_cons_of_mem u (List.mem_cons_self ..)
        have hu : u = a := of_decide_eq_true (List.mem_filter.mp hu_mem).2
        have hv : v = a := of_decide_eq_true (List.mem_filter.mp hv_mem).2
        rw [hf] at hnd
        exact (List.nodup_cons.mp hnd).1 (by rw [hu, ← hv]; exact List.mem_cons_self ..)
  rw [hEq, hsingle 0 h0m, hsingle d hdm]

/-- **AP Characterization Lemma**: for prime `p`, `1 ≤ |A| ≤ p - 1`, `1 ≤ d < p`,
    if `|A + {0, d}| = |A| + 1`, then `A` is a `d`-AP in `Z/pZ`. -/
theorem isAPZ_of_add_step_plus_one {p d : Nat} (hp : IsPrime p) (hd1 : 1 ≤ d) (hdp : d < p)
    (A : Nat → Bool) (_hA1 : 1 ≤ cardZ p A) (hAp : cardZ p A < p)
    (hstep : cardZ p (sumsetZ p A (stepSetZ p d)) = cardZ p A + 1) :
    ∃ a₀ < p, IsAPZ p A a₀ d := by
  have hpos := isPrime_pos hp
  -- First check A + {0, d} = A ∪ (A + d)
  have hunion : ∀ x < p, inZ p (sumsetZ p A (stepSetZ p d)) x = inZ p (unionZ A (shiftZ p A d)) x := by
    intro x _
    cases hR : inZ p (unionZ A (shiftZ p A d)) x
    · -- Neither x ∈ A nor x - d ∈ A
      rw [inZ_unionZ, inZ_shiftZ hpos, Bool.or_eq_false_iff] at hR
      cases hL : inZ p (sumsetZ p A (stepSetZ p d)) x
      · rfl
      · exfalso
        rcases (inZ_sumsetZ_iff hpos A (stepSetZ p d) x).mp hL with ⟨a, _, b, hbp, hAa, hBb, hab⟩
        simp only [inZ, stepSetZ, Nat.mod_eq_of_lt hbp, Nat.mod_eq_of_lt hdp,
            decide_eq_true_eq, Bool.or_eq_true] at hBb
        rcases hBb with hb0 | hbd
        · subst hb0; rw [Nat.add_zero] at hab
          rw [← inZ_congr A hab, hAa] at hR; exact Bool.noConfusion hR.1
        · rw [hbd] at hab
          have hEq : (x + modNeg p d) % p = a % p := by
            rw [Nat.add_mod x, ← hab, ← Nat.add_mod, add_modNeg_cancel_right hpos]
          rw [inZ_congr A hEq, hAa] at hR; exact Bool.noConfusion hR.2
    · rw [inZ_unionZ, inZ_shiftZ hpos, Bool.or_eq_true] at hR
      apply (inZ_sumsetZ_iff hpos A (stepSetZ p d) x).mpr
      rcases hR with hAx | hAxd
      · exact ⟨x % p, Nat.mod_lt _ hpos, 0, hpos, by rw [inZ_mod]; exact hAx,
          by simp [inZ, stepSetZ], by simp⟩
      · exact ⟨(x + modNeg p d) % p, Nat.mod_lt _ hpos, d, hdp, by rw [inZ_mod]; exact hAxd,
          by simp [inZ, stepSetZ, Nat.mod_eq_of_lt hdp], by
            rw [Nat.add_mod _ d, Nat.mod_mod, ← Nat.add_mod, add_modNeg_cancel_left hpos]⟩
  -- Let Starts = A \ (A + d) = {a ∈ A : a - d ∉ A}!
  let Starts := diffZ A (shiftZ p A d)
  have hStarts_card : cardZ p Starts = 1 := by
    have h1 := cardZ_union_inter p A (shiftZ p A d)
    have h2 := cardZ_diff p A (shiftZ p A d)
    have hU : cardZ p (unionZ A (shiftZ p A d)) = cardZ p A + 1 := by
      rw [← cardZ_congr hunion]; exact hstep
    rw [cardZ_shiftZ hpos] at h1
    change cardZ p Starts + cardZ p (interZ A (shiftZ p A d)) = cardZ p A at h2
    omega
  rcases (cardZ_pos_iff (m := p) Starts).mp (by omega) with ⟨a₀, ha₀p, ha₀S⟩
  have hStart_uniq : ∀ x < p, inZ p Starts x = true → x = a₀ := by
    intro x hxp hxS
    by_cases hEq : x = a₀
    · exact hEq
    · exfalso
      have hlt := cardZ_lt_of_sub_ne (A := fun y => decide (y % p = a₀)) (B := Starts)
        (fun y hyp hy => by
          have hyEq : y = a₀ := by
            have := of_decide_eq_true hy; rw [Nat.mod_mod, Nat.mod_eq_of_lt hyp] at this; exact this
          rw [hyEq]; exact ha₀S)
        ⟨x, hxp, by simp [inZ, Nat.mod_eq_of_lt hxp, hEq], hxS⟩
      have h1 : 1 ≤ cardZ p (fun y => decide (y % p = a₀)) :=
        (cardZ_pos_iff _).mpr ⟨a₀, ha₀p, by simp [inZ, Nat.mod_eq_of_lt ha₀p]⟩
      omega
  -- Prove every a ∈ A is (a₀ + j * d) % p for some j < cardZ p A!
  -- First prove: for EVERY x ∈ A, walking backwards x, x - d, x - 2d, ... hits a₀ in < cardZ p A steps?
  -- Even cleaner: prove by induction on j that for all j < cardZ p A, (a₀ + j * d) % p ∈ A!
  have ha₀A : inZ p A a₀ = true := (Bool.and_eq_true_iff.mp ha₀S).1
  have hstep_inj : ∀ j₁ j₂ : Nat, j₁ < p → j₂ < p → (a₀ + j₁ * d) % p = (a₀ + j₂ * d) % p → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ hEq
    have hmul : (j₁ * d) % p = (j₂ * d) % p := by
      have h1' : (modNeg p a₀ + (a₀ + j₁ * d) % p) % p = (j₁ * d) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc,
            Nat.add_comm (modNeg p a₀) a₀, Nat.add_mod _ (j₁ * d), add_modNeg hpos, Nat.zero_add, Nat.mod_mod]
      have h2' : (modNeg p a₀ + (a₀ + j₂ * d) % p) % p = (j₂ * d) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc,
            Nat.add_comm (modNeg p a₀) a₀, Nat.add_mod _ (j₂ * d), add_modNeg hpos, Nat.zero_add, Nat.mod_mod]
      rw [← h1', hEq, h2']
    have hd_nd : ¬ p ∣ d := by intro hdiv; have := Nat.le_of_dvd (by omega) hdiv; omega
    have hinv := mul_modInv_eq_one hp.1 (coprime_of_prime_not_dvd hp hd_nd)
    have hj : j₁ % p = j₂ % p := by
      have hm1 : (j₁ * d % p * modInv p d) % p = j₁ % p := by
        rw [Nat.mul_mod (j₁ * d % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
            Nat.mul_mod j₁, hinv, Nat.mul_one, Nat.mod_mod]
      have hm2 : (j₂ * d % p * modInv p d) % p = j₂ % p := by
        rw [Nat.mul_mod (j₂ * d % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
            Nat.mul_mod j₂, hinv, Nat.mul_one, Nat.mod_mod]
      rw [← hm1, hmul, hm2]
    rwa [Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hj
  -- Every x ∈ A can walk backwards to a₀ (in < p steps), and along the way stays in A!
  -- Wait: EVEN FASTER! Prove: ∀ x < p, inZ p A x = true → ∃ j < p, x = (a₀ + j * d) % p ∧ ∀ i ≤ j, inZ p A (a₀ + i * d) = true!
  -- Proof by strong induction on the minimal backward-walk length to a start!
  have hwalk : ∀ x < p, inZ p A x = true →
      ∃ j < p, x = (a₀ + j * d) % p ∧ ∀ i ≤ j, inZ p A (a₀ + i * d) = true := by
    -- By well-foundedness: since |A| < p, for any x ∈ A there exists k < p with (x - k*d) ∉ A!
    intro x hxp hAx
    have hex_out : ∃ k : Nat, k < p ∧ inZ p A (x + k * modNeg p d) = false := by
      by_cases hex : ∃ k < p, inZ p A (x + k * modNeg p d) = false
      · exact hex
      · exfalso
        have hall_k : ∀ k < p, inZ p A (x + k * modNeg p d) = true := by
          intro k hkp
          cases h : inZ p A (x + k * modNeg p d)
          · exact absurd ⟨k, hkp, h⟩ hex
          · rfl
        -- Since d ≠ 0 mod p, modNeg p d ≠ 0 mod p, so x + k * modNeg p d hits all of Z/pZ!
        have hmnd1 : 1 ≤ modNeg p d := by
          unfold modNeg; rw [Nat.mod_eq_of_lt hdp, Nat.mod_eq_of_lt (by omega : p - d < p)]; omega
        have hmndp : modNeg p d < p := modNeg_lt hpos
        have hnd : ¬ p ∣ modNeg p d := by intro hdiv; have := Nat.le_of_dvd (by omega) hdiv; omega
        have hinv := mul_modInv_eq_one hp.1 (coprime_of_prime_not_dvd hp hnd)
        have hallA : ∀ y < p, inZ p A y = true := by
          intro y _
          let k := ((y + modNeg p x) * modInv p (modNeg p d)) % p
          have hEq : (x + k * modNeg p d) % p = y % p := by
            have hk : (k * modNeg p d) % p = (y + modNeg p x) % p := by
              rw [Nat.mul_mod k, show k % p = ((y + modNeg p x) * modInv p (modNeg p d)) % p from Nat.mod_mod _ _,
                  ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm (modInv p (modNeg p d)),
                  Nat.mul_mod (y + modNeg p x), hinv, Nat.mul_one, Nat.mod_mod]
            rw [Nat.add_mod x, hk, ← Nat.add_mod, Nat.add_comm x, Nat.add_assoc,
                Nat.add_comm (modNeg p x) x, Nat.add_mod y, add_modNeg hpos, Nat.add_zero, Nat.mod_mod]
          rw [← inZ_congr A hEq]
          exact hall_k k (Nat.mod_lt _ hpos)
        have heq := (cardZ_eq_m_iff A).mpr hallA; omega
    -- Take minimal k ≥ 1 with x + k * modNeg p d ∉ A!
    have hmin : ∀ n : Nat, (∃ k ≤ n, k < p ∧ inZ p A (x + k * modNeg p d) = false) →
        ∃ k ≤ n, k < p ∧ inZ p A (x + k * modNeg p d) = false ∧
          ∀ j < k, inZ p A (x + j * modNeg p d) = true := by
      intro n
      induction n with
      | zero =>
        rintro ⟨k, hk0, hkp, hfk⟩
        have : k = 0 := by omega
        subst this; exact ⟨0, Nat.le_refl 0, hkp, hfk, fun _ hj => by omega⟩
      | succ n ihn =>
        rintro ⟨k, hkn, hkp, hfk⟩
        by_cases hprev : ∃ k' ≤ n, k' < p ∧ inZ p A (x + k' * modNeg p d) = false
        · rcases ihn hprev with ⟨k', hk'n, hk'p, hfk', hmin'⟩
          exact ⟨k', by omega, hk'p, hfk', hmin'⟩
        · have hkeq : k = n + 1 := by
            by_cases hle : k ≤ n
            · exact absurd ⟨k, hle, hkp, hfk⟩ hprev
            · omega
          refine ⟨k, hkn, hkp, hfk, fun j hj => ?_⟩
          cases h : inZ p A (x + j * modNeg p d)
          · exact absurd ⟨j, by omega, by omega, h⟩ hprev
          · rfl
    rcases hex_out with ⟨k0, hk0p, hfk0⟩
    rcases hmin k0 ⟨k0, Nat.le_refl k0, hk0p, hfk0⟩ with ⟨k, _, hkp, hfk, hprev_in⟩
    have hk1 : 1 ≤ k := by
      by_cases h0 : k = 0
      · subst h0; simp only [Nat.zero_mul, Nat.add_zero] at hfk
        rw [hAx] at hfk; exact Bool.noConfusion hfk
      · omega
    -- Then s = (x + (k - 1) * modNeg p d) % p ∈ Starts, so s = a₀!
    let j := k - 1
    let s := (x + j * modNeg p d) % p
    have hs_in_S : inZ p Starts s = true := by
      rw [inZ_diffZ, inZ_shiftZ hpos, inZ_mod]
      have hsA : inZ p A (x + j * modNeg p d) = true := hprev_in j (by omega)
      have hsd : (s + modNeg p d) % p = (x + k * modNeg p d) % p := by
        rw [Nat.add_mod s, show s % p = (x + j * modNeg p d) % p from Nat.mod_mod _ _, ← Nat.add_mod]
        have hEq : x + j * modNeg p d + modNeg p d = x + k * modNeg p d := by
          have hk' : k = j + 1 := by omega
          rw [hk', Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rw [hEq]
      rw [hsA, inZ_congr A hsd, hfk]; rfl
    have hs_eq : s = a₀ := hStart_uniq s (Nat.mod_lt _ hpos) hs_in_S
    -- Show ∀ i ≤ j, (a₀ + i * d) % p = (x + (j - i) * modNeg p d) % p!
    have hstep_eq : ∀ i ≤ j, (a₀ + i * d) % p = (x + (j - i) * modNeg p d) % p := by
      intro i hij
      rw [← hs_eq]
      have hcancel : ∀ t : Nat, (t * modNeg p d + t * d) % p = 0 := by
        intro t
        rw [← Nat.mul_add, Nat.add_comm (modNeg p d) d, Nat.mul_mod, add_modNeg hpos, Nat.mul_zero, Nat.zero_mod]
      rw [Nat.add_mod s, show s % p = (x + j * modNeg p d) % p from Nat.mod_mod _ _, ← Nat.add_mod]
      have hj_split : j = (j - i) + i := by omega
      have hre : x + j * modNeg p d + i * d = (x + (j - i) * modNeg p d) + (i * modNeg p d + i * d) := by
        conv => lhs; rw [hj_split]
        rw [Nat.add_mul]; omega
      rw [hre, Nat.add_mod, hcancel i, Nat.add_zero, Nat.mod_mod]
    refine ⟨j, by omega, ?_, fun i hij => ?_⟩
    · have h0 := hstep_eq j (Nat.le_refl j)
      simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hxp] at h0
      exact h0.symm
    · rw [inZ_congr A (hstep_eq i hij)]
      exact hprev_in (j - i) (by omega)
  -- Take the maximal j among all x ∈ A: wait, every j < cardZ p A because {a₀ + i*d : i ≤ j} ⊆ A has size j + 1!
  have hj_lt_card : ∀ x < p, inZ p A x = true →
      ∃ j < cardZ p A, x = (a₀ + j * d) % p := by
    intro x hxp hAx
    rcases hwalk x hxp hAx with ⟨j, hjp, hxeq, halli⟩
    -- List L = (List.range (j + 1)).map (fun i => (a₀ + i * d) % p) is Nodup and ⊆ filter A!
    let L := (List.range (j + 1)).map (fun i => (a₀ + i * d) % p)
    have hLnd : L.Nodup :=
      nodup_map_on (fun u hu v hv huv =>
        hstep_inj u v (by have := List.mem_range.mp hu; omega) (by have := List.mem_range.mp hv; omega) huv)
        List.nodup_range
    have hLsub : ∀ z ∈ L, z ∈ (List.range p).filter (inZ p A) := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨i, hi, rfl⟩
      have hij : i ≤ j := by have := List.mem_range.mp hi; omega
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hpos), by rw [inZ_mod]; exact halli i hij⟩
    have hle := length_le_of_nodup_subset hLnd hLsub
    simp only [L, List.length_map, List.length_range] at hle
    exact ⟨j, by unfold cardZ; omega, hxeq⟩
  -- Conversely, since |A| = cardZ p A and every a ∈ A lands in AP_list = {(a₀ + j*d) % p : j < cardZ p A}
  -- of exact same length cardZ p A, BOTH sets are equal!
  refine ⟨a₀, ha₀p, fun x hxp => ⟨hj_lt_card x hxp, ?_⟩⟩
  rintro ⟨j, hj, rfl⟩
  let APlist := (List.range (cardZ p A)).map (fun i => (a₀ + i * d) % p)
  have hAPnd : APlist.Nodup :=
    nodup_map_on (fun u hu v hv huv =>
      hstep_inj u v (by have := List.mem_range.mp hu; omega) (by have := List.mem_range.mp hv; omega) huv)
      List.nodup_range
  have hAfilt_nd : ((List.range p).filter (inZ p A)).Nodup :=
    List.filter_sublist.nodup List.nodup_range
  have hsub : ∀ z ∈ (List.range p).filter (inZ p A), z ∈ APlist := by
    intro z hz
    have hz' := List.mem_filter.mp hz
    rcases hj_lt_card z (List.mem_range.mp hz'.1) hz'.2 with ⟨i, hi, rfl⟩
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hperm : ((List.range p).filter (inZ p A)).Perm APlist :=
    perm_of_nodup_subset_eq_len hAfilt_nd hAPnd (by simp [APlist, cardZ]) hsub
  have hmem : (a₀ + j * d) % p ∈ (List.range p).filter (inZ p A) :=
    hperm.symm.subset (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  exact (List.mem_filter.mp hmem).2

/-- Helper: additive energy identity `∑_x r_{A+B}(x)^2 = ∑_e |B ∩ (A - e)|^2`. -/
theorem additive_energy_shift_eq {m : Nat} (hm : 0 < m) (A B : Nat → Bool) :
    listSum ((List.range m).map (fun x => sumRepZ m A B x * sumRepZ m A B x)) =
    listSum ((List.range m).map (fun e =>
      cardZ m (interZ B (shiftZ m A (modNeg m e))) *
      cardZ m (interZ B (shiftZ m A (modNeg m e))))) := by
  -- Both sides count quadruples (a1, b1, a2, b2) ∈ A×B×A×B with a1 + b1 ≡ a2 + b2 (mod m)!
  -- Specifically, r_{A+B}(x)^2 = ∑_{a1, a2} [a1 ∈ A ∧ a2 ∈ A ∧ x-a1 ∈ B ∧ x-a2 ∈ B].
  -- Substitute e = a1 - (x - a2)? Even simpler: for fixed a1, a2, sum over x counts b1 = x - a1 ∈ B ∧ b2 = x - a2 ∈ B,
  -- i.e. b1 ∈ B ∧ b1 + (a1 - a2) ∈ B! Wait: that's ∑_d r_{A-A}(d) * r_{B-B}(d)!
  -- And on the RHS: |B ∩ (A - e)|^2 = ∑_{b1, b2} [b1 ∈ B ∧ b2 ∈ B ∧ b1 + e ∈ A ∧ b2 + e ∈ A]!
  -- Sum over e: for fixed b1, b2, substituting a1 = b1 + e gives a1 ∈ A ∧ a1 + (b2 - b1) ∈ A,
  -- which is ALSO ∑_d r_{A-A}(d) * r_{B-B}(d)!!
  -- Let's prove BOTH equal ∑_{a1 < m} ∑_{b1 < m} ∑_{b2 < m} [a1 ∈ A ∧ b1 ∈ B ∧ b2 ∈ B ∧ (a1 + b1 - b2) ∈ A]!
  let Q (a1 b1 b2 : Nat) : Nat :=
    if inZ m A a1 && inZ m B b1 && inZ m B b2 && inZ m A (a1 + b1 + modNeg m b2) then 1 else 0
  have hsum_filter_sq : ∀ (P : Nat → Bool),
      ((List.range m).filter P).length * ((List.range m).filter P).length =
      listSum ((List.range m).map (fun u => listSum ((List.range m).map (fun v => if P u && P v then 1 else 0)))) := by
    intro P
    have h1 : ∀ (l : List Nat) (Q' : Nat → Bool),
        listSum (l.map (fun v => if Q' v then 1 else 0)) = (l.filter Q').length := by
      intro l Q'; induction l with | nil => rfl | cons u us ih =>
        simp only [List.map_cons, listSum_cons, List.filter_cons]
        cases Q' u <;> simp [ih, Nat.add_comm]
    have hm1 : (List.range m).map (fun u => listSum ((List.range m).map (fun v => if P u && P v then 1 else 0))) =
        (List.range m).map (fun u => if P u then ((List.range m).filter P).length else 0) := by
      apply List.map_congr_left; intro u _
      cases hP : P u
      · simp [listSum_map_const]
      · simp [h1]
    rw [hm1]
    have h2 : ∀ (l : List Nat) (c : Nat),
        listSum (l.map (fun u => if P u then c else 0)) = (l.filter P).length * c := by
      intro l c; induction l with | nil => simp [listSum_nil] | cons u us ih =>
        simp only [List.map_cons, listSum_cons, List.filter_cons]
        cases P u
        · simp [ih]
        · simp only [↓reduceIte, List.length_cons, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [h2]
  have hswap : ∀ (l1 l2 : List Nat) (f : Nat → Nat → Nat),
      listSum (l1.map (fun x => listSum (l2.map (f x)))) =
      listSum (l2.map (fun y => listSum (l1.map (fun x => f x y)))) := by
    intro l1 l2 f
    induction l1 with
    | nil => simp [listSum_nil, listSum_map_const]
    | cons x xs ih =>
      simp only [List.map_cons, listSum_cons, ih]
      rw [← listSum_map_add]
  have hperm_sum : ∀ (f : Nat → Nat) (g : Nat → Nat),
      ((List.range m).map f).Perm (List.range m) →
      listSum ((List.range m).map (fun x => g (f x))) = listSum ((List.range m).map g) := by
    intro f g hp
    have := listSum_perm (hp.map g)
    rwa [List.map_map] at this
  -- LHS = ∑_x ∑_{a1} ∑_{a2} [a1 ∈ A ∧ x-a1 ∈ B ∧ a2 ∈ A ∧ x-a2 ∈ B]
  -- Swap x inside (a1, a2), substitute b1 = x - a1, then substitute b2 = a1 + b1 - a2:
  have hLHS : listSum ((List.range m).map (fun x => sumRepZ m A B x * sumRepZ m A B x)) =
      listSum ((List.range m).map (fun a1 => listSum ((List.range m).map (fun b1 =>
        listSum ((List.range m).map (fun b2 => Q a1 b1 b2)))))) := by
    have hmL : (List.range m).map (fun x => sumRepZ m A B x * sumRepZ m A B x) =
        (List.range m).map (fun x => listSum ((List.range m).map (fun a1 =>
          listSum ((List.range m).map (fun a2 =>
            if (inZ m A a1 && inZ m B (x + modNeg m a1)) && (inZ m A a2 && inZ m B (x + modNeg m a2)) then 1 else 0))))) :=
      List.map_congr_left (fun x _ => hsum_filter_sq _)
    rw [hmL, hswap]
    congr 1; apply List.map_congr_left; intro a1 _
    -- Inside fixed a1: swap x and a2? Even better: substitute x = (a1 + b1) % m FIRST!
    rw [← hperm_sum (fun b1 => (b1 + a1) % m) _ (range_map_add_perm hm a1)]
    congr 1; apply List.map_congr_left; intro b1 _
    -- Inside fixed (a1, b1): substitute a2 = (a1 + b1 + modNeg m b2) % m!
    rw [← hperm_sum (fun b2 => (a1 + b1 + modNeg m b2) % m) _ (range_map_sub_perm hm (a1 + b1))]
    congr 1; apply List.map_congr_left; intro b2 _
    have hx1 : ((b1 + a1) % m + modNeg m a1) % m = b1 % m := by
      rw [Nat.add_mod ((b1 + a1) % m), Nat.mod_mod, ← Nat.add_mod, add_modNeg_cancel_right hm]
    have hx2 : ((b1 + a1) % m + modNeg m ((a1 + b1 + modNeg m b2) % m)) % m = b2 % m := by
      have hmn : modNeg m ((a1 + b1 + modNeg m b2) % m) = modNeg m (a1 + b1 + modNeg m b2) := by
        unfold modNeg; simp
      rw [hmn, modNeg_add hm, modNeg_modNeg hm]
      rw [Nat.add_mod ((b1 + a1) % m), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      have hre : b1 + a1 + (modNeg m (a1 + b1) + b2 % m) = (a1 + b1 + modNeg m (a1 + b1)) + b2 % m := by omega
      rw [hre, Nat.add_mod, add_modNeg hm, Nat.zero_add, Nat.mod_mod, Nat.mod_mod]
    simp only [Q]
    rw [inZ_congr B hx1, inZ_congr B hx2, inZ_mod]
    cases inZ m A a1 <;> cases inZ m B b1 <;> cases inZ m B b2 <;> cases inZ m A (a1 + b1 + modNeg m b2) <;> rfl
  -- RHS = ∑_e ∑_{b1} ∑_{b2} [b1 ∈ B ∧ b1+e ∈ A ∧ b2 ∈ B ∧ b2+e ∈ A]
  -- Swap e inside b1, substitute e = (a1 + modNeg m b1) % m!
  have hRHS : listSum ((List.range m).map (fun e =>
      cardZ m (interZ B (shiftZ m A (modNeg m e))) *
      cardZ m (interZ B (shiftZ m A (modNeg m e))))) =
      listSum ((List.range m).map (fun a1 => listSum ((List.range m).map (fun b1 =>
        listSum ((List.range m).map (fun b2 => Q a1 b1 b2)))))) := by
    have hmR : (List.range m).map (fun e =>
        cardZ m (interZ B (shiftZ m A (modNeg m e))) *
        cardZ m (interZ B (shiftZ m A (modNeg m e)))) =
        (List.range m).map (fun e => listSum ((List.range m).map (fun b1 =>
          listSum ((List.range m).map (fun b2 =>
            if (inZ m B b1 && inZ m A (b1 + e)) && (inZ m B b2 && inZ m A (b2 + e)) then 1 else 0))))) := by
      apply List.map_congr_left; intro e _
      rw [cardZ, hsum_filter_sq]
      congr 1; apply List.map_congr_left; intro b1 _
      congr 1; apply List.map_congr_left; intro b2 _
      simp only [inZ_interZ, inZ_shiftZ hm, modNeg_modNeg hm]
      have he1 : (b1 + e % m) % m = (b1 + e) % m := by rw [Nat.add_mod b1, Nat.mod_mod, ← Nat.add_mod]
      have he2 : (b2 + e % m) % m = (b2 + e) % m := by rw [Nat.add_mod b2, Nat.mod_mod, ← Nat.add_mod]
      rw [inZ_congr A he1, inZ_congr A he2]
    rw [hmR, hswap]
    -- Now ∑_{b1} ∑_e ∑_{b2} ... Substitute e = (a1 + modNeg m b1) % m, then swap b1 and a1!
    have hstep : listSum ((List.range m).map (fun b1 => listSum ((List.range m).map (fun e =>
        listSum ((List.range m).map (fun b2 =>
          if (inZ m B b1 && inZ m A (b1 + e)) && (inZ m B b2 && inZ m A (b2 + e)) then 1 else 0)))))) =
        listSum ((List.range m).map (fun b1 => listSum ((List.range m).map (fun a1 =>
          listSum ((List.range m).map (fun b2 => Q a1 b2 b1)))))) := by
      -- Even simpler: substitute e = (a1 + modNeg m b2)? No, keep b1 fixed and substitute e = (a1 + modNeg m b1) % m!
      -- Wait: if e = a1 - b1, then b1 + e = a1 and b2 + e = a1 + b2 - b1 (that's Q a1 b2 b1!).
      congr 1; apply List.map_congr_left; intro b1 _
      rw [← hperm_sum (fun a1 => (a1 + modNeg m b1) % m) _ (range_map_add_perm hm (modNeg m b1))]
      congr 1; apply List.map_congr_left; intro a1 _
      congr 1; apply List.map_congr_left; intro b2 _
      have he1 : (b1 + (a1 + modNeg m b1) % m) % m = a1 % m := by
        rw [Nat.add_mod b1, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm b1, add_modNeg_cancel_left hm]
      have he2 : (b2 + (a1 + modNeg m b1) % m) % m = (a1 + b2 + modNeg m b1) % m := by
        rw [Nat.add_mod b2, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      simp only [Q]
      rw [inZ_congr A he1, inZ_congr A he2]
      cases inZ m A a1 <;> cases inZ m B b1 <;> cases inZ m B b2 <;> cases inZ m A (a1 + b2 + modNeg m b1) <;> rfl
    rw [hstep, hswap]
    congr 1; apply List.map_congr_left; intro a1 _
    rw [hswap]
  rw [hLHS, hRHS]

/-- **Sidon + Cauchy–Schwarz Vosper Descent Lemma**:
    For prime `p`, `3 ≤ |A|`, `3 ≤ |B|`, and `|A + B| = |A| + |B| - 1 ≤ p - 2`,
    there exists `e < p` such that `2 ≤ |B ∩ (A - e)| < |B|`. -/
theorem vosper_exists_interior_shift {p : Nat} (hp : IsPrime p) (A B : Nat → Bool)
    (hA3 : 3 ≤ cardZ p A) (hB3 : 3 ≤ cardZ p B)
    (hsum : cardZ p (sumsetZ p A B) = cardZ p A + cardZ p B - 1)
    (hpm2 : cardZ p (sumsetZ p A B) ≤ p - 2) :
    ∃ e < p, 2 ≤ cardZ p (interZ B (shiftZ p A (modNeg p e))) ∧
             cardZ p (interZ B (shiftZ p A (modNeg p e))) < cardZ p B := by
  have hpos := isPrime_pos hp
  have hp7 : 7 ≤ p := by omega
  by_cases hex : ∃ e < p, 2 ≤ cardZ p (interZ B (shiftZ p A (modNeg p e))) ∧
                          cardZ p (interZ B (shiftZ p A (modNeg p e))) < cardZ p B
  · exact hex
  · exfalso
    let r (e : Nat) : Nat := cardZ p (interZ B (shiftZ p A (modNeg p e)))
    let k := cardZ p B
    let a := cardZ p A
    have hr_vals : ∀ e < p, r e = 0 ∨ r e = 1 ∨ r e = k := by
      intro e hep
      have hle : r e ≤ k := cardZ_le_of_sub (fun x _ hx => (Bool.and_eq_true_iff.mp hx).1)
      by_cases h2 : 2 ≤ r e
      · by_cases hlt : r e < k
        · exact absurd ⟨e, hep, h2, hlt⟩ hex
        · exact Or.inr (Or.inr (by omega))
      · omega
    -- S = {e < p : r e = k} (translates where B + e ⊆ A)
    let S : Nat → Bool := fun e => decide (r (e % p) = k)
    let m := cardZ p S
    -- Compute ∑_{e < p} r(e) = a * k
    have hsum_r : listSum ((List.range p).map r) = a * k := by
      have hgen : ∀ (l : List Nat) (P : Nat → Bool),
          (l.filter P).length = listSum (l.map (fun x => if P x then 1 else 0)) := by
        intro l P; induction l with | nil => rfl | cons u us ih =>
          simp only [List.filter_cons, List.map_cons, listSum_cons]
          cases P u <;> simp [ih, Nat.add_comm]
      have hswap : ∀ (l1 l2 : List Nat) (f : Nat → Nat → Nat),
          listSum (l1.map (fun x => listSum (l2.map (f x)))) =
          listSum (l2.map (fun y => listSum (l1.map (fun x => f x y)))) := by
        intro l1 l2 f; induction l1 with
        | nil => simp [listSum_nil, listSum_map_const]
        | cons x xs ih => simp only [List.map_cons, listSum_cons, ih]; rw [← listSum_map_add]
      have hm1 : (List.range p).map r = (List.range p).map (fun e =>
          listSum ((List.range p).map (fun b => if inZ p B b && inZ p A (b + e) then 1 else 0))) := by
        apply List.map_congr_left; intro e _
        change cardZ p (interZ B (shiftZ p A (modNeg p e))) = _
        rw [cardZ, hgen]
        congr 1; apply List.map_congr_left; intro b _
        rw [inZ_interZ, inZ_shiftZ hpos, modNeg_modNeg hpos]
        have he : (b + e % p) % p = (b + e) % p := by rw [Nat.add_mod b, Nat.mod_mod, ← Nat.add_mod]
        rw [inZ_congr A he]
      rw [hm1, hswap]
      have hinner : ∀ b : Nat,
          listSum ((List.range p).map (fun e => if inZ p B b && inZ p A (b + e) then 1 else 0)) =
          if inZ p B b then a else 0 := by
        intro b
        cases hBb : inZ p B b
        · simp [listSum_map_const]
        · simp only [Bool.true_and, ↓reduceIte]
          rw [← hgen]
          have hsh := cardZ_shiftZ hpos A (modNeg p b)
          change cardZ p (shiftZ p A (modNeg p b)) = a at hsh
          rw [← hsh]; unfold cardZ
          apply filter_len_congr; intro e _
          rw [inZ_shiftZ hpos, modNeg_modNeg hpos]
          have he : (e + b % p) % p = (b + e) % p := by
            rw [Nat.add_mod e, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
          rw [inZ_congr A he]
      have hm2 : (List.range p).map (fun b =>
          listSum ((List.range p).map (fun e => if inZ p B b && inZ p A (b + e) then 1 else 0))) =
          (List.range p).map (fun b => if inZ p B b then a else 0) :=
        List.map_congr_left (fun b _ => hinner b)
      rw [hm2]
      have hmul : ∀ (l : List Nat) (P : Nat → Bool) (c : Nat),
          listSum (l.map (fun u => if P u then c else 0)) = (l.filter P).length * c := by
        intro l P c; induction l with | nil => simp [listSum_nil] | cons u us ih =>
          simp only [List.map_cons, listSum_cons, List.filter_cons]
          cases P u
          · simp [ih]
          · simp only [↓reduceIte, List.length_cons, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hmul, Nat.mul_comm]
      rfl
    -- Compute E(A, B) = ∑_{e < p} r(e)^2 = a * k + m * k * (k - 1)!
    have hE_eq : listSum ((List.range p).map (fun e => r e * r e)) = a * k + m * (k * (k - 1)) := by
      have hpt : ∀ e ∈ List.range p, r e * r e = r e + (if inZ p S e then k * (k - 1) else 0) := by
        intro e he
        have hep : e < p := List.mem_range.mp he
        have hSe : inZ p S e = decide (r e = k) := by simp [inZ, S, Nat.mod_eq_of_lt hep]
        rw [hSe]
        rcases hr_vals e hep with h0 | h1 | hk
        · have hne : r e ≠ k := by omega
          rw [decide_eq_false hne, h0]; rfl
        · have hne : r e ≠ k := by omega
          rw [decide_eq_false hne, h1]; rfl
        · rw [decide_eq_true hk, hk]; simp only [↓reduceIte]
          have : k * (k - 1) + k = k * k := by
            have := Nat.mul_add k (k - 1) 1
            rw [Nat.mul_one, show k - 1 + 1 = k by omega] at this; exact this.symm
          omega
      have hm1 : (List.range p).map (fun e => r e * r e) =
          (List.range p).map (fun e => r e + if inZ p S e then k * (k - 1) else 0) :=
        List.map_congr_left hpt
      rw [hm1, listSum_map_add, hsum_r]
      congr 1
      have hmul : ∀ (l : List Nat) (P : Nat → Bool) (c : Nat),
          listSum (l.map (fun u => if P u then c else 0)) = (l.filter P).length * c := by
        intro l P c; induction l with | nil => simp [listSum_nil] | cons u us ih =>
          simp only [List.map_cons, listSum_cons, List.filter_cons]
          cases P u
          · simp [ih]
          · simp only [↓reduceIte, List.length_cons, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact hmul (List.range p) (inZ p S) (k * (k - 1))
    -- Cauchy–Schwarz on supp(A + B) gives (a * k)^2 ≤ (a + k - 1) * (a * k + m * k * (k - 1))!
    have hCS : (a * k) * (a * k) ≤ (a + k - 1) * (a * k + m * (k * (k - 1))) := by
      let supp := (List.range p).filter (inZ p (sumsetZ p A B))
      have hsupp_len : supp.length = a + k - 1 := hsum
      have hcs := list_cauchy_schwarz supp (sumRepZ p A B)
      have hsum_supp : listSum (supp.map (sumRepZ p A B)) = a * k := by
        have hgen : ∀ (l : List Nat),
            (∀ x ∈ l, inZ p (sumsetZ p A B) x = false → sumRepZ p A B x = 0) →
            listSum ((l.filter (inZ p (sumsetZ p A B))).map (sumRepZ p A B)) =
            listSum (l.map (sumRepZ p A B)) := by
          intro l hl
          induction l with
          | nil => rfl
          | cons u us ih =>
            simp only [List.filter_cons, List.map_cons, listSum_cons]
            cases h : inZ p (sumsetZ p A B) u
            · rw [hl u (List.mem_cons_self ..) h, Nat.zero_add]
              exact ih (fun v hv => hl v (List.mem_cons_of_mem u hv))
            · simp only [↓reduceIte, List.map_cons, listSum_cons]
              rw [ih (fun v hv => hl v (List.mem_cons_of_mem u hv))]
        rw [hgen (List.range p) (fun x hx hfalse => by
          have hxp : x < p := List.mem_range.mp hx
          simp only [inZ, sumsetZ, Nat.mod_eq_of_lt hxp, decide_eq_false_iff_not] at hfalse
          omega)]
        exact sum_sumRepZ hpos A B
      have hsq_supp : listSum (supp.map (fun x => sumRepZ p A B x * sumRepZ p A B x)) =
          a * k + m * (k * (k - 1)) := by
        have hgen : ∀ (l : List Nat),
            (∀ x ∈ l, inZ p (sumsetZ p A B) x = false → sumRepZ p A B x = 0) →
            listSum ((l.filter (inZ p (sumsetZ p A B))).map (fun x => sumRepZ p A B x * sumRepZ p A B x)) =
            listSum (l.map (fun x => sumRepZ p A B x * sumRepZ p A B x)) := by
          intro l hl
          induction l with
          | nil => rfl
          | cons u us ih =>
            simp only [List.filter_cons, List.map_cons, listSum_cons]
            cases h : inZ p (sumsetZ p A B) u
            · rw [hl u (List.mem_cons_self ..) h, Nat.mul_zero, Nat.zero_add]
              exact ih (fun v hv => hl v (List.mem_cons_of_mem u hv))
            · simp only [↓reduceIte, List.map_cons, listSum_cons]
              rw [ih (fun v hv => hl v (List.mem_cons_of_mem u hv))]
        rw [hgen (List.range p) (fun x hx hfalse => by
          have hxp : x < p := List.mem_range.mp hx
          simp only [inZ, sumsetZ, Nat.mod_eq_of_lt hxp, decide_eq_false_iff_not] at hfalse
          omega)]
        rw [additive_energy_shift_eq hpos A B, hE_eq]
      rw [hsum_supp, hsupp_len, hsq_supp] at hcs
      exact hcs
    -- Divide hCS by k > 0: a^2 * k ≤ (a + k - 1) * (a + m * (k - 1))!
    have hCS_div : a * a * k ≤ (a + k - 1) * (a + m * (k - 1)) := by
      have hL : (a * k) * (a * k) = (a * a * k) * k := by
        calc
          a * k * (a * k) = a * (k * (a * k)) := Nat.mul_assoc _ _ _
          _ = a * (a * (k * k)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm k a, Nat.mul_assoc]
          _ = a * a * (k * k) := (Nat.mul_assoc _ _ _).symm
          _ = a * a * k * k := (Nat.mul_assoc _ _ _).symm
      have hR : (a + k - 1) * (a * k + m * (k * (k - 1))) =
          ((a + k - 1) * (a + m * (k - 1))) * k := by
        have h1 : a * k + m * (k * (k - 1)) = (a + m * (k - 1)) * k := by
          rw [Nat.add_mul]; congr 1
          rw [Nat.mul_comm k (k - 1), ← Nat.mul_assoc]
        rw [h1, ← Nat.mul_assoc]
      rw [hL, hR] at hCS
      exact Nat.le_of_mul_le_mul_right hCS (by omega)
    -- Step 1: m ≥ 1!
    have hm1 : 1 ≤ m := by
      by_cases h0 : m = 0
      · rw [h0, Nat.zero_mul, Nat.add_zero] at hCS_div
        have h1 : a * k ≤ a + k - 1 := by
          have : a * (a * k) ≤ a * (a + k - 1) := by
            rw [← Nat.mul_assoc, Nat.mul_comm a (a + k - 1)]; exact hCS_div
          exact Nat.le_of_mul_le_mul_left this (by omega)
        have : a * k ≥ 3 * k := Nat.mul_le_mul_right k hA3
        have : a * k ≥ a * 3 := Nat.mul_le_mul_left a hB3
        omega
      · omega
    -- Step 2: For every s ∈ S, B + s ⊆ A!
    have hS_sub : ∀ s < p, inZ p S s = true → ∀ b < p, inZ p B b = true → inZ p A (b + s) = true := by
      intro s hsp hSs b hbp hBb
      have hrs : r s = k := by
        simp only [inZ, S, Nat.mod_eq_of_lt hsp, decide_eq_true_eq] at hSs
        exact hSs
      -- Since interZ B (shiftZ p A (modNeg p s)) ⊆ B and both have card k, they are equal!
      cases hA : inZ p A (b + s)
      · exfalso
        have hlt := cardZ_lt_of_sub_ne (A := interZ B (shiftZ p A (modNeg p s))) (B := B)
          (fun x _ hx => (Bool.and_eq_true_iff.mp hx).1)
          ⟨b, hbp, by
            rw [inZ_interZ, inZ_shiftZ hpos, modNeg_modNeg hpos]
            have he : (b + s % p) % p = (b + s) % p := by rw [Nat.add_mod b, Nat.mod_mod, ← Nat.add_mod]
            rw [inZ_congr A he, hA, Bool.and_false], hBb⟩
        change r s < k at hlt; omega
      · rfl
    -- Step 3: B is a Sidon set in Z/pZ (for every 1 ≤ d < p, |B ∩ (B - d)| ≤ 1)!
    have hSidon : ∀ d : Nat, 1 ≤ d → d < p → cardZ p (interZ B (shiftZ p B (modNeg p d))) ≤ 1 := by
      intro d hd1 hdp
      by_cases hle1 : cardZ p (interZ B (shiftZ p B (modNeg p d))) ≤ 1
      · exact hle1
      · exfalso
        -- Then for EVERY s ∈ S, (s + d) % p ∈ S!
        have hS_inv : ∀ s < p, inZ p S s = true → inZ p S (s + d) = true := by
          intro s hsp hSs
          have hsub_Bd : ∀ b < p, inZ p (interZ B (shiftZ p B (modNeg p d))) b = true →
              inZ p (interZ B (shiftZ p A (modNeg p ((s + d) % p)))) b = true := by
            intro b hbp hb
            rw [inZ_interZ, inZ_shiftZ hpos, modNeg_modNeg hpos, Bool.and_eq_true] at hb
            rw [inZ_interZ, inZ_shiftZ hpos, modNeg_modNeg hpos, Bool.and_eq_true]
            refine ⟨hb.1, ?_⟩
            have hbd_in_B : inZ p B ((b + d) % p) = true := by
              rw [inZ_mod]
              have hdEq : (b + d % p) % p = (b + d) % p := by rw [Nat.add_mod b, Nat.mod_mod, ← Nat.add_mod]
              have hb2 := hb.2
              rwa [inZ_congr B hdEq] at hb2
            have hA_in := hS_sub s hsp hSs ((b + d) % p) (Nat.mod_lt _ hpos) hbd_in_B
            have hEq : (b + (s + d) % p % p) % p = ((b + d) % p + s) % p := by
              rw [Nat.mod_mod, Nat.add_mod b, Nat.mod_mod, ← Nat.add_mod,
                  Nat.add_mod ((b + d) % p), Nat.mod_mod, ← Nat.add_mod]
              congr 1; omega
            rw [inZ_congr A hEq]; exact hA_in
          have hr_ge2 : 2 ≤ r ((s + d) % p) := by
            have := cardZ_le_of_sub hsub_Bd
            change cardZ p (interZ B (shiftZ p B (modNeg p d))) ≤ r ((s + d) % p) at this
            omega
          have hr_eqk : r ((s + d) % p) = k := by
            rcases hr_vals ((s + d) % p) (Nat.mod_lt _ hpos) with h0 | h1 | hk
            · omega
            · omega
            · exact hk
          simp [inZ, S, hr_eqk]
        -- Since 1 ≤ |S| and S is invariant under +d (1 ≤ d < p), |S| = p!
        have hS_lt : cardZ p S < p := by
          -- If |S| = p, then 0 ∈ S and every e ∈ S => A = Z/pZ => a = p, contradicting a + k - 1 ≤ p - 2!
          by_cases hSp : cardZ p S = p
          · exfalso
            have hallS := (cardZ_eq_m_iff S).mp hSp
            rcases (cardZ_pos_iff (m := p) B).mp (by omega) with ⟨b0, hb0p, hb0⟩
            have hallA : ∀ x < p, inZ p A x = true := by
              intro x _
              let s := (x + modNeg p b0) % p
              have h1 := hS_sub s (Nat.mod_lt _ hpos) (hallS s (Nat.mod_lt _ hpos)) b0 hb0p hb0
              have hEq : (b0 + s) % p = x % p := by
                rw [Nat.add_mod b0, show s % p = (x + modNeg p b0) % p from Nat.mod_mod _ _,
                    ← Nat.add_mod, Nat.add_comm b0, add_modNeg_cancel_left hpos]
              rwa [inZ_congr A hEq] at h1
            have ha_p := (cardZ_eq_m_iff A).mpr hallA; omega
          · have := cardZ_le_m p S; omega
        have hm1' : 1 ≤ cardZ p S := hm1
        rcases exists_not_mem_add_step_prime hp hm1' hS_lt hd1 hdp with ⟨s, hsp, hSs, hSsd⟩
        have := hS_inv s hsp hSs
        rw [this] at hSsd; exact Bool.noConfusion hSsd
    -- Step 4: Since B is Sidon and p ≥ 7 is odd, 2 * |B + B| ≥ k * (k + 1)!
    have hBB_size : k * (k + 1) ≤ 2 * cardZ p (sumsetZ p B B) := by
      -- For every x < p, sumRepZ p B B x ≤ 2, AND if x = (2 * b) % p for b ∈ B, sumRepZ p B B x = 1!
      -- Proof that r_{B+B}(x) ≤ 2 for all x < p:
      -- If b1, b2, b3 ∈ B all satisfy x - bi ∈ B with b1, b2, b3 pairwise distinct:
      -- Let d = (b2 - b1) % p (1 ≤ d < p). Wait: x - b1 = b1', x - b2 = b2' => b1' - b2' = b2 - b1 = d,
      -- so BOTH b1 and b2' lie in B ∩ (B - d)!!
      -- If b1 ≠ b2', contradiction with |B ∩ (B - d)| ≤ 1!!
      -- If b1 = b2', then x = b1 + b2, so b3 ∉ {b1, b2} gives b3' = x - b3 ≠ b1, b2;
      -- then let d' = (b3 - b1) % p: b1 ∈ B ∩ (B - d') AND b3' ∈ B ∩ (B - d')!
      -- Since b3' ≠ b1 (otherwise b3 + b1 = x = b1 + b2 => b3 = b2!), contradiction!!
      have hrBB_le2 : ∀ x < p, sumRepZ p B B x ≤ 2 := by
        intro x _
        -- Let L = filter of a ∈ range p with a ∈ B ∧ (x - a) ∈ B!
        let L := (List.range p).filter (fun a => inZ p B a && inZ p B (x + modNeg p a))
        change L.length ≤ 2
        have hLnd : L.Nodup := List.filter_sublist.nodup List.nodup_range
        -- Helper: for any distinct u, v ∈ L, (x - v) % p = u!
        have hpair : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → (x + modNeg p v) % p = u := by
          intro u hu v hv huv
          have hu' := List.mem_filter.mp hu
          have hv' := List.mem_filter.mp hv
          have hup : u < p := List.mem_range.mp hu'.1
          have hvp : v < p := List.mem_range.mp hv'.1
          have hBu := (Bool.and_eq_true_iff.mp hu'.2).1
          have hBxu := (Bool.and_eq_true_iff.mp hu'.2).2
          have hBv := (Bool.and_eq_true_iff.mp hv'.2).1
          have hBxv := (Bool.and_eq_true_iff.mp hv'.2).2
          let w := (x + modNeg p v) % p
          have hwp : w < p := Nat.mod_lt _ hpos
          by_cases hEq : w = u
          · exact hEq
          · exfalso
            let d := (v + modNeg p u) % p
            have hdp : d < p := Nat.mod_lt _ hpos
            have hd1 : 1 ≤ d := by
              by_cases h0 : d = 0
              · exfalso
                have hvu : v % p = u % p := by
                  have hA : (v + modNeg p u + u) % p = u % p := by
                    rw [Nat.add_mod (v + modNeg p u), show (v + modNeg p u) % p = 0 from h0,
                        Nat.zero_add, Nat.mod_mod]
                  rwa [add_modNeg_cancel_left hpos] at hA
                rw [Nat.mod_eq_of_lt hvp, Nat.mod_eq_of_lt hup] at hvu
                exact huv hvu.symm
              · omega
            -- Both u and w lie in B ∩ (B - d), contradicting hSidon d hd1 hdp!
            have hu_in : inZ p (interZ B (shiftZ p B (modNeg p d))) u = true := by
              rw [inZ_interZ, inZ_shiftZ hpos, modNeg_modNeg hpos, hBu, Bool.true_and]
              have he : (u + d % p) % p = v % p := by
                rw [Nat.add_mod u, Nat.mod_mod, show d % p = (v + modNeg p u) % p from Nat.mod_mod _ _,
                    ← Nat.add_mod, Nat.add_comm u, add_modNeg_cancel_left hpos]
              rw [inZ_congr B he]; exact hBv
            have hw_in : inZ p (interZ B (shiftZ p B (modNeg p d))) w = true := by
              rw [inZ_interZ, inZ_shiftZ hpos, modNeg_modNeg hpos]
              have hBw : inZ p B w = true := by rw [inZ_mod]; exact hBxv
              rw [hBw, Bool.true_and]
              have he : (w + d % p) % p = (x + modNeg p u) % p := by
                have h1 : (w + d % p) % p = ((x + modNeg p v) + (v + modNeg p u)) % p := by
                  simp only [w, d, Nat.add_mod, Nat.mod_mod]
                rw [h1]
                have hre : x + modNeg p v + (v + modNeg p u) = (x + modNeg p u) + (v + modNeg p v) := by omega
                rw [hre, Nat.add_mod, add_modNeg hpos, Nat.add_zero, Nat.mod_mod]
              rw [inZ_congr B he]; exact hBxu
            have hge2 : 2 ≤ cardZ p (interZ B (shiftZ p B (modNeg p d))) := by
              let T := [u, w]
              have hTnd : T.Nodup := List.nodup_cons.mpr ⟨by simp [Ne.symm hEq], List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
              have hTsub : ∀ z ∈ T, z ∈ (List.range p).filter (inZ p (interZ B (shiftZ p B (modNeg p d)))) := by
                intro z hz; rcases List.mem_cons.mp hz with rfl | hzw
                · exact List.mem_filter.mpr ⟨List.mem_range.mpr hup, hu_in⟩
                · rcases List.mem_singleton.mp hzw with rfl
                  exact List.mem_filter.mpr ⟨List.mem_range.mpr hwp, hw_in⟩
              exact length_le_of_nodup_subset hTnd hTsub
            have := hSidon d hd1 hdp; omega
        cases hL : L with
        | nil => simp
        | cons u rest =>
          cases rest with
          | nil => simp
          | cons v rest' =>
            cases rest' with
            | nil => simp
            | cons w _ =>
              exfalso
              have huL : u ∈ L := by rw [hL]; exact List.mem_cons_self ..
              have hvL : v ∈ L := by rw [hL]; exact List.mem_cons_of_mem u (List.mem_cons_self ..)
              have hwL : w ∈ L := by rw [hL]; exact List.mem_cons_of_mem u (List.mem_cons_of_mem v (List.mem_cons_self ..))
              rw [hL] at hLnd
              have huv : u ≠ v := fun heq => (List.nodup_cons.mp hLnd).1 (heq ▸ List.mem_cons_self ..)
              have huw : u ≠ w := fun heq => (List.nodup_cons.mp hLnd).1 (heq ▸ List.mem_cons_of_mem v (List.mem_cons_self ..))
              have hvw : v ≠ w := fun heq => (List.nodup_cons.mp (List.nodup_cons.mp hLnd).2).1 (heq ▸ List.mem_cons_self ..)
              have h1 := hpair u huL w hwL huw
              have h2 := hpair v hvL w hwL hvw
              exact huv (h1.symm.trans h2)
      -- Moreover, for every b ∈ B, r_{B+B}((2 * b) % p) = 1!
      have hdiag : ∀ b < p, inZ p B b = true → sumRepZ p B B ((2 * b) % p) = 1 := by
        intro b hbp hBb
        let x := (2 * b) % p
        let L := (List.range p).filter (fun a => inZ p B a && inZ p B (x + modNeg p a))
        change L.length = 1
        have hbL : b ∈ L := by
          refine List.mem_filter.mpr ⟨List.mem_range.mpr hbp, Bool.and_eq_true_iff.mpr ⟨hBb, ?_⟩⟩
          have he : (x + modNeg p b) % p = b % p := by
            rw [Nat.add_mod x, show x % p = (b + b) % p from by dsimp only [x]; rw [Nat.mod_mod, Nat.two_mul],
                ← Nat.add_mod, add_modNeg_cancel_right hpos]
          rw [inZ_congr B he]; exact hBb
        have huniq : ∀ u ∈ L, u = b := by
          intro u hu
          by_cases heq : u = b
          · exact heq
          · exfalso
            have hu' := List.mem_filter.mp hu
            have hup : u < p := List.mem_range.mp hu'.1
            have hBu := (Bool.and_eq_true_iff.mp hu'.2).1
            have hBxu := (Bool.and_eq_true_iff.mp hu'.2).2
            let d := (b + modNeg p u) % p
            have hdp : d < p := Nat.mod_lt _ hpos
            have hd1 : 1 ≤ d := by
              by_cases h0 : d = 0
              · exfalso
                have hub : b % p = u % p := by
                  have hA : (b + modNeg p u + u) % p = u % p := by
                    rw [Nat.add_mod (b + modNeg p u), show (b + modNeg p u) % p = 0 from h0,
                        Nat.zero_add, Nat.mod_mod]
                  rwa [add_modNeg_cancel_left hpos] at hA
                rw [Nat.mod_eq_of_lt hbp, Nat.mod_eq_of_lt hup] at hub; exact heq hub.symm
              · omega
            -- Both u and b lie in B ∩ (B - d), contradicting hSidon d hd1 hdp!
            have hu_in : inZ p (interZ B (shiftZ p B (modNeg p d))) u = true := by
              rw [inZ_interZ, inZ_shiftZ hpos, modNeg_modNeg hpos, hBu, Bool.true_and]
              have he : (u + d % p) % p = b % p := by
                rw [Nat.add_mod u, Nat.mod_mod, show d % p = (b + modNeg p u) % p from Nat.mod_mod _ _,
                    ← Nat.add_mod, Nat.add_comm u, add_modNeg_cancel_left hpos]
              rw [inZ_congr B he]; exact hBb
            have hb_in : inZ p (interZ B (shiftZ p B (modNeg p d))) b = true := by
              rw [inZ_interZ, inZ_shiftZ hpos, modNeg_modNeg hpos, hBb, Bool.true_and]
              have he : (b + d % p) % p = (x + modNeg p u) % p := by
                have h1 : (b + d % p) % p = (b + b + modNeg p u) % p := by
                  rw [Nat.add_mod b, Nat.mod_mod, show d % p = (b + modNeg p u) % p from Nat.mod_mod _ _,
                      ← Nat.add_mod, Nat.add_assoc]
                rw [h1, Nat.add_mod x, show x % p = (b + b) % p from by dsimp only [x]; rw [Nat.mod_mod, Nat.two_mul], ← Nat.add_mod]
              rw [inZ_congr B he]; exact hBxu
            have hge2 : 2 ≤ cardZ p (interZ B (shiftZ p B (modNeg p d))) := by
              let T := [u, b]
              have hTnd : T.Nodup := List.nodup_cons.mpr ⟨by simp [heq], List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
              have hTsub : ∀ z ∈ T, z ∈ (List.range p).filter (inZ p (interZ B (shiftZ p B (modNeg p d)))) := by
                intro z hz; rcases List.mem_cons.mp hz with rfl | hzb
                · exact List.mem_filter.mpr ⟨List.mem_range.mpr hup, hu_in⟩
                · rcases List.mem_singleton.mp hzb with rfl
                  exact List.mem_filter.mpr ⟨List.mem_range.mpr hbp, hb_in⟩
              exact length_le_of_nodup_subset hTnd hTsub
            have := hSidon d hd1 hdp; omega
        have hLnd : L.Nodup := List.filter_sublist.nodup List.nodup_range
        cases hL : L with
        | nil => rw [hL] at hbL; cases hbL
        | cons u rest =>
          cases rest with
          | nil => rfl
          | cons v _ =>
            exfalso
            have hu : u = b := huniq u (by rw [hL]; exact List.mem_cons_self ..)
            have hv : v = b := huniq v (by rw [hL]; exact List.mem_cons_of_mem u (List.mem_cons_self ..))
            rw [hL] at hLnd
            exact (List.nodup_cons.mp hLnd).1 (by rw [hu, ← hv]; exact List.mem_cons_self ..)
      -- Count: D = { (2*b) % p : b ∈ B } has card k (since p ≥ 7 is odd, 2 is invertible mod p!)
      -- and for every x ∈ B + B, r_{B+B}(x) ≤ (if x ∈ D then 1 else 2)!
      let D : Nat → Bool := fun x => decide (∃ b ∈ List.range p, inZ p B b = true ∧ (2 * b) % p = x % p)
      have hD_card : cardZ p D = k := by
        -- 2 is coprime to prime p ≥ 7!
        have h2nd : ¬ p ∣ 2 := by intro hd; have := Nat.le_of_dvd (by omega) hd; omega
        have hinv2 := mul_modInv_eq_one hp.1 (coprime_of_prime_not_dvd hp h2nd)
        let Dlist := ((List.range p).filter (inZ p B)).map (fun b => (2 * b) % p)
        have hDnd : Dlist.Nodup := by
          refine nodup_map_on ?_ (List.filter_sublist.nodup List.nodup_range)
          intro u hu v hv huv
          have hup : u < p := List.mem_range.mp (List.mem_filter.mp hu).1
          have hvp : v < p := List.mem_range.mp (List.mem_filter.mp hv).1
          have h1 : (modInv p 2 * ((2 * u) % p)) % p = u % p := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
                Nat.mul_comm (modInv p 2) 2, Nat.mul_mod, hinv2, Nat.one_mul, Nat.mod_mod]
          have h2 : (modInv p 2 * ((2 * v) % p)) % p = v % p := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
                Nat.mul_comm (modInv p 2) 2, Nat.mul_mod, hinv2, Nat.one_mul, Nat.mod_mod]
          have hEq : u % p = v % p := by rw [← h1, huv, h2]
          rwa [Nat.mod_eq_of_lt hup, Nat.mod_eq_of_lt hvp] at hEq
        have hperm : Dlist.Perm ((List.range p).filter (inZ p D)) := by
          refine perm_of_nodup_subset_eq_len hDnd (List.filter_sublist.nodup List.nodup_range) ?_ ?_
          · -- Prove both inclusions first? Use mutual subset with length_le_of_nodup_subset!
            have hsub1 : ∀ z ∈ Dlist, z ∈ (List.range p).filter (inZ p D) := by
              intro z hz
              rcases List.mem_map.mp hz with ⟨b, hb, rfl⟩
              have hb' := List.mem_filter.mp hb
              refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hpos), ?_⟩
              simp only [inZ, D, Nat.mod_mod, decide_eq_true_eq]
              exact ⟨b, hb'.1, hb'.2, rfl⟩
            have hsub2 : ∀ z ∈ (List.range p).filter (inZ p D), z ∈ Dlist := by
              intro z hz
              have hz' := List.mem_filter.mp hz
              have hzp : z < p := List.mem_range.mp hz'.1
              simp only [inZ, D, Nat.mod_eq_of_lt hzp, decide_eq_true_eq] at hz'
              rcases hz'.2 with ⟨b, hbp, hBb, h2b⟩
              exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hbp, hBb⟩, h2b⟩
            have hle1 := length_le_of_nodup_subset hDnd hsub1
            have hle2 := length_le_of_nodup_subset (List.filter_sublist.nodup List.nodup_range) hsub2
            omega
          · intro z hz
            rcases List.mem_map.mp hz with ⟨b, hb, rfl⟩
            have hb' := List.mem_filter.mp hb
            refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hpos), ?_⟩
            simp only [inZ, D, Nat.mod_mod, decide_eq_true_eq]
            exact ⟨b, hb'.1, hb'.2, rfl⟩
        have := hperm.length_eq
        simpa [Dlist, cardZ, k] using this.symm
      have hD_sub : ∀ x < p, inZ p D x = true → inZ p (sumsetZ p B B) x = true := by
        intro x hxp hDx
        simp only [inZ, D, Nat.mod_eq_of_lt hxp, decide_eq_true_eq] at hDx
        rcases hDx with ⟨b, hbp, hBb, h2b⟩
        apply (inZ_sumsetZ_iff hpos B B x).mpr
        exact ⟨b, List.mem_range.mp hbp, b, List.mem_range.mp hbp, hBb, hBb,
          by rw [← Nat.two_mul, h2b, Nat.mod_eq_of_lt hxp]⟩
      -- Sum r_{B+B}(x) over x < p: k^2 = ∑ r_{B+B}(x) ≤ 2 * |B + B| - |D| = 2 * |B + B| - k!
      have hpt_bound : ∀ x ∈ List.range p,
          sumRepZ p B B x + (if inZ p D x then 1 else 0) ≤
          if inZ p (sumsetZ p B B) x then 2 else 0 := by
        intro x hx
        have hxp : x < p := List.mem_range.mp hx
        cases hDx : inZ p D x
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          cases hBB : inZ p (sumsetZ p B B) x
          · simp only [inZ, sumsetZ, Nat.mod_eq_of_lt hxp, decide_eq_false_iff_not] at hBB
            simp; omega
          · simp only [↓reduceIte]; exact hrBB_le2 x hxp
        · have hBB := hD_sub x hxp hDx
          simp only [↓reduceIte, hBB]
          simp only [inZ, D, Nat.mod_eq_of_lt hxp, decide_eq_true_eq] at hDx
          rcases hDx with ⟨b, hbp, hBb, h2b⟩
          rw [← h2b, hdiag b (List.mem_range.mp hbp) hBb]; omega
      have hsum_le := listSum_map_le (List.range p)
        (fun x => sumRepZ p B B x + if inZ p D x then 1 else 0)
        (fun x => if inZ p (sumsetZ p B B) x then 2 else 0) hpt_bound
      rw [listSum_map_add, sum_sumRepZ hpos B B] at hsum_le
      have hmul : ∀ (P : Nat → Bool) (c : Nat),
          listSum ((List.range p).map (fun x => if inZ p P x then c else 0)) = cardZ p P * c := by
        intro P c
        have hgen : ∀ (l : List Nat),
            listSum (l.map (fun x => if inZ p P x then c else 0)) = (l.filter (inZ p P)).length * c := by
          intro l; induction l with | nil => simp [listSum_nil] | cons u us ih =>
            simp only [List.map_cons, listSum_cons, List.filter_cons]
            cases inZ p P u
            · simp [ih]
            · simp only [↓reduceIte, List.length_cons, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
        exact hgen (List.range p)
      rw [hmul D 1, Nat.mul_one, hD_card, hmul (sumsetZ p B B) 2, Nat.mul_comm _ 2] at hsum_le
      have : k * (k + 1) = k * k + k := by rw [Nat.mul_add, Nat.mul_one]
      omega
    -- Step 5: S + (B + B) ⊆ A + B => min p (m + |B + B| - 1) ≤ |A + B| = a + k - 1 ≤ p - 2 < p!
    have hSBB_sub : ∀ x < p, inZ p (sumsetZ p S (sumsetZ p B B)) x = true →
        inZ p (sumsetZ p A B) x = true := by
      intro x hxp hx
      rcases (inZ_sumsetZ_iff hpos S (sumsetZ p B B) x).mp hx with ⟨s, hsp, y, hyp, hSs, hBBy, hsy⟩
      rcases (inZ_sumsetZ_iff hpos B B y).mp hBBy with ⟨b1, hb1p, b2, hb2p, hBb1, hBb2, hb12⟩
      have hA_in := hS_sub s hsp hSs b1 hb1p hBb1
      apply (inZ_sumsetZ_iff hpos A B x).mpr
      refine ⟨(b1 + s) % p, Nat.mod_lt _ hpos, b2, hb2p, by rw [inZ_mod]; exact hA_in, hBb2, ?_⟩
      have hEq : ((b1 + s) % p + b2) % p = (s + (b1 + b2) % p) % p := by
        rw [Nat.add_mod ((b1 + s) % p), Nat.mod_mod, ← Nat.add_mod,
            Nat.add_mod s, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rw [hEq, hb12, Nat.add_mod s, Nat.mod_mod, ← Nat.add_mod, hsy]
    have hBB_pos : 1 ≤ cardZ p (sumsetZ p B B) := by
      have : 1 ≤ k * (k + 1) := by have : 3 * 4 ≤ k * (k + 1) := Nat.mul_le_mul hB3 (by omega); omega
      omega
    have hCD := cauchy_davenport_zmod hp S (sumsetZ p B B) hm1 hBB_pos
    have hle_AB : cardZ p (sumsetZ p S (sumsetZ p B B)) ≤ a + k - 1 := by
      rw [← hsum]; exact cardZ_le_of_sub hSBB_sub
    have hm_bound : 2 * m + k * (k - 1) ≤ 2 * a := by
      have h1 : m + cardZ p (sumsetZ p B B) - 1 ≤ a + k - 1 := by omega
      have h2 : k * (k + 1) = k * (k - 1) + 2 * k := by
        have hk2 : k + 1 = (k - 1) + 2 := by omega
        rw [hk2, Nat.mul_add, Nat.mul_comm k 2]
      omega
    -- Step 6: Plug 2 * m ≤ 2 * a - k * (k - 1) into 2 * hCS_div => contradiction!
    have hCS2 : 2 * (a * a * k) ≤ (a + k - 1) * (2 * a + (2 * m) * (k - 1)) := by
      have h1 := Nat.mul_le_mul_left 2 hCS_div
      have hR : 2 * ((a + k - 1) * (a + m * (k - 1))) =
          (a + k - 1) * (2 * a + (2 * m) * (k - 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 (a + k - 1), Nat.mul_assoc, Nat.mul_add, ← Nat.mul_assoc]
      rw [hR] at h1; exact h1
    have hsub_ge : k * (k - 1) ≤ 2 * a := by omega
    have hupper : (a + k - 1) * (2 * a + (2 * m) * (k - 1)) ≤
        (a + k - 1) * (2 * a + (2 * a - k * (k - 1)) * (k - 1)) := by
      apply Nat.mul_le_mul_left
      apply Nat.add_le_add_left
      exact Nat.mul_le_mul_right (k - 1) (by omega)
    have hcomb := Nat.le_trans hCS2 hupper
    -- Multiply out: 2*a + (2*a - k*(k-1))*(k-1) + k*(k-1)^2 = 2*a*k!
    have hcancel : (2 * a + (2 * a - k * (k - 1)) * (k - 1)) + k * ((k - 1) * (k - 1)) = 2 * a * k := by
      have h1 : (2 * a - k * (k - 1)) * (k - 1) + k * (k - 1) * (k - 1) = (2 * a) * (k - 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hsub_ge]
      have h2 : 2 * a + 2 * a * (k - 1) = 2 * a * k := by
        have := Nat.mul_add (2 * a) 1 (k - 1)
        rw [Nat.mul_one, show 1 + (k - 1) = k by omega] at this; exact this.symm
      rw [← Nat.mul_assoc k (k - 1) (k - 1)]
      omega
    -- Therefore: 2 * a^2 * k + (a + k - 1) * k * (k - 1)^2 ≤ (a + k - 1) * (2 * a * k)!
    -- i.e. (a + k - 1) * k * (k - 1)^2 ≤ (k - 1) * (2 * a * k)
    -- Divide by k * (k - 1) > 0: (a + k - 1) * (k - 1) ≤ 2 * a!
    -- Since k ≥ 3, (a + k - 1) * (k - 1) ≥ (a + 2) * 2 = 2 * a + 4 > 2 * a! CONTRADICTION!!
    have hstep1 : 2 * (a * a * k) + (a + k - 1) * (k * ((k - 1) * (k - 1))) ≤
        (a + k - 1) * (2 * a * k) := by
      rw [← hcancel, Nat.mul_add]
      exact Nat.add_le_add_right hcomb _
    have hRHS_split : (a + k - 1) * (2 * a * k) = 2 * (a * a * k) + (k - 1) * (2 * a * k) := by
      have hsplit : a + k - 1 = a + (k - 1) := by omega
      rw [hsplit, Nat.add_mul]
      congr 1
      calc
        a * (2 * a * k) = a * (2 * (a * k)) := by rw [Nat.mul_assoc]
        _ = 2 * (a * (a * k)) := by rw [← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
        _ = 2 * (a * a * k) := by rw [Nat.mul_assoc]
    rw [hRHS_split] at hstep1
    have hstep2 : (a + k - 1) * (k * ((k - 1) * (k - 1))) ≤ (k - 1) * (2 * a * k) := by omega
    have hfactor : ((a + k - 1) * (k - 1)) * (k * (k - 1)) ≤ (2 * a) * (k * (k - 1)) := by
      have hL : ((a + k - 1) * (k - 1)) * (k * (k - 1)) = (a + k - 1) * (k * ((k - 1) * (k - 1))) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc (k - 1) k (k - 1), Nat.mul_comm (k - 1) k, Nat.mul_assoc]
      have hR : (2 * a) * (k * (k - 1)) = (k - 1) * (2 * a * k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 * a * k) (k - 1)]
      rw [hL, hR]; exact hstep2
    have hfinal : (a + k - 1) * (k - 1) ≤ 2 * a :=
      Nat.le_of_mul_le_mul_right hfactor (Nat.mul_pos (by omega) (by omega))
    have hge : (a + 2) * 2 ≤ (a + k - 1) * (k - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega

/-- **THEOREM 2.2 — VOSPER'S (1956) INVERSE CAUCHY–DAVENPORT THEOREM**:
    For every prime `p` and subsets `A, B ⊆ Z/pZ` with `|A| ≥ 2`, `|B| ≥ 2`, and
    `|A + B| = |A| + |B| - 1 ≤ p - 2`, there exists a common nonzero step `d` (`1 ≤ d < p`)
    such that BOTH `A` and `B` are `d`-APs in `Z/pZ`. -/
theorem vosper_inverse_cauchy_davenport {p : Nat} (hp : IsPrime p) :
    ∀ (k : Nat) (A B : Nat → Bool),
      cardZ p B = k →
      2 ≤ cardZ p A → 2 ≤ cardZ p B →
      cardZ p (sumsetZ p A B) = cardZ p A + cardZ p B - 1 →
      cardZ p (sumsetZ p A B) ≤ p - 2 →
      ∃ a₀ b₀ d : Nat, a₀ < p ∧ b₀ < p ∧ 1 ≤ d ∧ d < p ∧ IsAPZ p A a₀ d ∧ IsAPZ p B b₀ d := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro A B hkB hA2 hB2 hsum hpm2
    have hpos := isPrime_pos hp
    -- Helper: if |X| = 2, then X = {x₀, x₀ + d} for some 1 ≤ d < p, so X is a d-AP and X = stepSetZ p d + x₀!
    have htwo_ap : ∀ X : Nat → Bool, cardZ p X = 2 →
        ∃ x₀ d : Nat, x₀ < p ∧ 1 ≤ d ∧ d < p ∧
          (∀ x < p, inZ p X x = inZ p (shiftZ p (stepSetZ p d) x₀) x) ∧ IsAPZ p X x₀ d := by
      intro X hX2
      have hnd : ((List.range p).filter (inZ p X)).Nodup :=
        List.filter_sublist.nodup List.nodup_range
      cases hf : (List.range p).filter (inZ p X) with
      | nil => unfold cardZ at hX2; rw [hf] at hX2; simp at hX2
      | cons x0 rest =>
        cases rest with
        | nil => unfold cardZ at hX2; rw [hf] at hX2; simp at hX2
        | cons x1 rest' =>
          cases rest' with
          | cons _ _ => unfold cardZ at hX2; rw [hf] at hX2; simp at hX2
          | nil =>
            have hx0m : x0 ∈ (List.range p).filter (inZ p X) := by rw [hf]; exact List.mem_cons_self ..
            have hx1m : x1 ∈ (List.range p).filter (inZ p X) := by
              rw [hf]; exact List.mem_cons_of_mem x0 (List.mem_cons_self ..)
            have hx0p : x0 < p := List.mem_range.mp (List.mem_filter.mp hx0m).1
            have hx1p : x1 < p := List.mem_range.mp (List.mem_filter.mp hx1m).1
            rw [hf] at hnd
            have hne : x0 ≠ x1 := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self ..)
            let d := (x1 + modNeg p x0) % p
            have hdp : d < p := Nat.mod_lt _ hpos
            have hd1 : 1 ≤ d := by
              by_cases h0 : d = 0
              · exfalso
                have hEq : x1 % p = x0 % p := by
                  have hA : (x1 + modNeg p x0 + x0) % p = x0 % p := by
                    rw [Nat.add_mod (x1 + modNeg p x0), show (x1 + modNeg p x0) % p = 0 from h0,
                        Nat.zero_add, Nat.mod_mod]
                  rwa [add_modNeg_cancel_left hpos] at hA
                rw [Nat.mod_eq_of_lt hx1p, Nat.mod_eq_of_lt hx0p] at hEq; exact hne hEq.symm
              · omega
            have hmem_iff : ∀ x < p, inZ p X x = true ↔ x = x0 ∨ x = x1 := by
              intro x hxp
              have h1 : x ∈ (List.range p).filter (inZ p X) ↔ x = x0 ∨ x = x1 := by
                rw [hf]; simp
              constructor
              · intro hXx; exact h1.mp (List.mem_filter.mpr ⟨List.mem_range.mpr hxp, hXx⟩)
              · intro hor; exact (List.mem_filter.mp (h1.mpr hor)).2
            have hx1_eq : (x0 + d) % p = x1 := by
              rw [Nat.add_mod x0, show d % p = (x1 + modNeg p x0) % p from Nat.mod_mod _ _,
                  ← Nat.add_mod, Nat.add_comm x0, add_modNeg_cancel_left hpos, Nat.mod_eq_of_lt hx1p]
            refine ⟨x0, d, hx0p, hd1, hdp, ?_, ?_⟩
            · intro x hxp
              rw [inZ_shiftZ hpos]
              have hsh_iff : inZ p (stepSetZ p d) (x + modNeg p x0) = true ↔ x = x0 ∨ x = x1 := by
                simp only [inZ, stepSetZ, Nat.mod_mod, Nat.mod_eq_of_lt hdp, decide_eq_true_eq, Bool.or_eq_true]
                constructor
                · rintro (h0 | hd)
                  · left
                    have hA : (x + modNeg p x0 + x0) % p = x0 % p := by
                      rw [Nat.add_mod (x + modNeg p x0), h0, Nat.zero_add, Nat.mod_mod]
                    rw [add_modNeg_cancel_left hpos, Nat.mod_eq_of_lt hxp, Nat.mod_eq_of_lt hx0p] at hA; exact hA
                  · right
                    have hA : (x + modNeg p x0 + x0) % p = (d + x0) % p := by
                      rw [Nat.add_mod (x + modNeg p x0), hd, Nat.add_mod d, Nat.mod_eq_of_lt hdp, Nat.mod_eq_of_lt hx0p, Nat.mod_eq_of_lt hx0p]
                    rw [add_modNeg_cancel_left hpos, Nat.add_comm d x0, hx1_eq, Nat.mod_eq_of_lt hxp] at hA; exact hA
                · rintro (rfl | rfl)
                  · left; exact add_modNeg hpos
                  · right; rfl
              cases hL : inZ p X x
              · cases hR : inZ p (stepSetZ p d) (x + modNeg p x0)
                · rfl
                · exfalso; have := (hmem_iff x hxp).mpr (hsh_iff.mp hR); rw [this] at hL; exact Bool.noConfusion hL
              · exact (hsh_iff.mpr ((hmem_iff x hxp).mp hL)).symm
            · intro x hxp
              rw [hmem_iff x hxp, hX2]
              constructor
              · rintro (rfl | rfl)
                · exact ⟨0, by omega, by simp [Nat.mod_eq_of_lt hx0p]⟩
                · exact ⟨1, by omega, by simpa [Nat.one_mul] using hx1_eq.symm⟩
              · rintro ⟨j, hj, rfl⟩
                have : j = 0 ∨ j = 1 := by omega
                rcases this with rfl | rfl
                · left; simp [Nat.mod_eq_of_lt hx0p]
                · right; simpa [Nat.one_mul] using hx1_eq
    by_cases hB_eq2 : k = 2
    · rcases htwo_ap B (by omega) with ⟨b₀, d, hb₀p, hd1, hdp, hBeq, hBap⟩
      have hstepA : cardZ p (sumsetZ p A (stepSetZ p d)) = cardZ p A + 1 := by
        have h1 : cardZ p (sumsetZ p A B) = cardZ p (sumsetZ p A (shiftZ p (stepSetZ p d) b₀)) := by
          apply cardZ_congr; intro x _
          unfold inZ sumsetZ; rw [Nat.mod_mod]
          congr 1; congr 1
          unfold sumRepZ; apply filter_len_congr; intro a _
          rw [← inZ_mod p B (x % p + modNeg p a), hBeq ((x % p + modNeg p a) % p) (Nat.mod_lt _ hpos), inZ_mod]
        rw [h1, cardZ_sumsetZ_shift_right hpos] at hsum; omega
      rcases isAPZ_of_add_step_plus_one hp hd1 hdp A (by omega) (by omega) hstepA with ⟨a₀, ha₀p, hAap⟩
      exact ⟨a₀, b₀, d, ha₀p, hb₀p, hd1, hdp, hAap, hBap⟩
    · by_cases hA_eq2 : cardZ p A = 2
      · rcases htwo_ap A hA_eq2 with ⟨a₀, d, ha₀p, hd1, hdp, hAeq, hAap⟩
        have hstepB : cardZ p (sumsetZ p B (stepSetZ p d)) = cardZ p B + 1 := by
          have h1 : cardZ p (sumsetZ p B A) = cardZ p (sumsetZ p B (shiftZ p (stepSetZ p d) a₀)) := by
            apply cardZ_congr; intro x _
            unfold inZ sumsetZ; rw [Nat.mod_mod]
            congr 1; congr 1
            unfold sumRepZ; apply filter_len_congr; intro a _
            rw [← inZ_mod p A (x % p + modNeg p a), hAeq ((x % p + modNeg p a) % p) (Nat.mod_lt _ hpos), inZ_mod]
          rw [cardZ_sumsetZ_comm hpos, h1, cardZ_sumsetZ_shift_right hpos] at hsum; omega
        rcases isAPZ_of_add_step_plus_one hp hd1 hdp B (by omega) (by omega) hstepB with ⟨b₀, hb₀p, hBap⟩
        exact ⟨a₀, b₀, d, ha₀p, hb₀p, hd1, hdp, hAap, hBap⟩
      · -- Both |A| ≥ 3 and |B| ≥ 3! Use vosper_exists_interior_shift!
        rcases vosper_exists_interior_shift hp A B (by omega) (by omega) hsum hpm2 with ⟨e, _, hB'2, hB'lt⟩
        let Be := shiftZ p B e
        let Ae := shiftZ p A (modNeg p e)
        let A' := unionZ A Be
        let B' := interZ B Ae
        have hB'2' : 2 ≤ cardZ p B' := hB'2
        have hB'lt' : cardZ p B' < cardZ p B := hB'lt
        have hAB_inter : cardZ p (interZ A Be) = cardZ p B' := by
          rw [← cardZ_shiftZ hpos (interZ A Be) (modNeg p e)]
          apply cardZ_congr; intro x _
          rw [inZ_shiftZ hpos, inZ_interZ, inZ_interZ, inZ_shiftZ hpos, inZ_shiftZ hpos]
          have hEq : (x + modNeg p (modNeg p e) + modNeg p e) % p = x % p := by
            rw [Nat.add_assoc, Nat.add_comm (modNeg p (modNeg p e)),
                Nat.add_mod x, add_modNeg hpos, Nat.add_zero, Nat.mod_mod]
          rw [inZ_congr B hEq, Bool.and_comm]
        have hA'B'sum : cardZ p A' + cardZ p B' = cardZ p A + cardZ p B := by
          have h1 := cardZ_union_inter p A Be
          rw [cardZ_shiftZ hpos, hAB_inter] at h1; exact h1
        have hsub : ∀ x < p, inZ p (sumsetZ p A' B') x = true → inZ p (sumsetZ p A B) x = true := by
          intro x hxp hx
          have hd := dyson_sumRepZ_exact hpos A B e x
          simp only [inZ, sumsetZ, Nat.mod_eq_of_lt hxp, decide_eq_true_eq] at hx ⊢
          change sumRepZ p A B x = sumRepZ p A' B' x + sumRepZ p (diffZ A Be) (diffZ B Ae) x at hd
          omega
        have hCD := cauchy_davenport_zmod hp A' B' (by omega) (by omega)
        have hle := cardZ_le_of_sub hsub
        have hA'B'eq : cardZ p (sumsetZ p A' B') = cardZ p A' + cardZ p B' - 1 := by omega
        -- Apply IH to (A', B')!
        rcases ih (cardZ p B') (by omega) A' B' rfl (by omega) hB'2' hA'B'eq (by omega) with
          ⟨a₀', b₀', d, ha₀'p, hb₀'p, hd1, hdp, hA'ap, hB'ap⟩
        -- Since A' + B' ⊆ A + B and both have the same cardinality, A' + B' = A + B!
        have hAB_eq_A'B' : ∀ x < p, inZ p (sumsetZ p A B) x = inZ p (sumsetZ p A' B') x := by
          intro x hxp
          cases h1 : inZ p (sumsetZ p A' B') x
          · cases h2 : inZ p (sumsetZ p A B) x
            · rfl
            · exfalso
              have hlt := cardZ_lt_of_sub_ne hsub ⟨x, hxp, h1, h2⟩; omega
          · exact hsub x hxp h1
        -- Since A' and B' are d-APs of lengths |A'| and |B'|, A + B = A' + B' is a d-AP of length L = |A| + |B| - 1!
        let L := cardZ p A + cardZ p B - 1
        have hAB_ap : ∀ x < p, inZ p (sumsetZ p A B) x = true ↔
            ∃ j < L, x = (a₀' + b₀' + j * d) % p := by
          intro x hxp
          rw [hAB_eq_A'B' x hxp, inZ_sumsetZ_iff hpos A' B' x]
          constructor
          · rintro ⟨u, hup, v, hvp, hAu, hBv, huv⟩
            rcases (hA'ap u hup).mp hAu with ⟨i, hi, rfl⟩
            rcases (hB'ap v hvp).mp hBv with ⟨j, hj, rfl⟩
            refine ⟨i + j, by omega, ?_⟩
            have hEq : ((a₀' + i * d) % p + (b₀' + j * d) % p) % p = (a₀' + b₀' + (i + j) * d) % p := by
              rw [Nat.add_mod ((a₀' + i * d) % p), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mul]
              congr 1; omega
            rw [hEq, Nat.mod_eq_of_lt hxp] at huv; exact huv.symm
          · rintro ⟨j, hj, rfl⟩
            let i1 := min j (cardZ p A' - 1)
            let i2 := j - i1
            have hi1 : i1 < cardZ p A' := by dsimp only [i1]; omega
            have hi2 : i2 < cardZ p B' := by dsimp only [i2, i1, L]; omega
            refine ⟨(a₀' + i1 * d) % p, Nat.mod_lt _ hpos, (b₀' + i2 * d) % p, Nat.mod_lt _ hpos,
              (hA'ap _ (Nat.mod_lt _ hpos)).mpr ⟨i1, hi1, rfl⟩,
              (hB'ap _ (Nat.mod_lt _ hpos)).mpr ⟨i2, hi2, rfl⟩, ?_⟩
            have hEq : a₀' + i1 * d + (b₀' + i2 * d) = a₀' + b₀' + j * d := by
              have : i1 * d + i2 * d = j * d := by rw [← Nat.add_mul, show i1 + i2 = j by dsimp only [i2, i1]; omega]
              omega
            rw [Nat.add_mod ((a₀' + i1 * d) % p), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, hEq, Nat.mod_mod]
        -- Therefore |(A + B) + {0, d}| ≤ L + 1 = |A| + |B|!
        have hAB_step_le : cardZ p (sumsetZ p (sumsetZ p A B) (stepSetZ p d)) ≤ L + 1 := by
          let E := (List.range (L + 1)).map (fun j => (a₀' + b₀' + j * d) % p)
          have hsubE : ∀ z ∈ (List.range p).filter (inZ p (sumsetZ p (sumsetZ p A B) (stepSetZ p d))), z ∈ E := by
            intro z hz
            have hz' := List.mem_filter.mp hz
            have hzp : z < p := List.mem_range.mp hz'.1
            rcases (inZ_sumsetZ_iff hpos _ _ z).mp hz'.2 with ⟨u, hup, v, hvp, hABu, hvS, huv⟩
            rcases (hAB_ap u hup).mp hABu with ⟨j, hj, rfl⟩
            simp only [inZ, stepSetZ, Nat.mod_eq_of_lt hvp, Nat.mod_eq_of_lt hdp,
                decide_eq_true_eq, Bool.or_eq_true] at hvS
            rcases hvS with hv0 | hvd
            · subst hv0
              rw [Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hzp] at huv
              exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), huv⟩
            · rw [hvd] at huv
              have hEq : ((a₀' + b₀' + j * d) % p + d) % p = (a₀' + b₀' + (j + 1) * d) % p := by
                rw [Nat.add_mod _ d, Nat.mod_mod, ← Nat.add_mod, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
              rw [hEq, Nat.mod_eq_of_lt hzp] at huv
              exact List.mem_map.mpr ⟨j + 1, List.mem_range.mpr (by omega), huv⟩
          have hleE := length_le_of_nodup_subset (List.filter_sublist.nodup List.nodup_range) hsubE
          simpa [E, cardZ] using hleE
        -- Associativity: (A + {0, d}) + B ⊆ (A + B) + {0, d} and A + (B + {0, d}) ⊆ (A + B) + {0, d}!
        have hA_step_sub : ∀ x < p, inZ p (sumsetZ p (sumsetZ p A (stepSetZ p d)) B) x = true →
            inZ p (sumsetZ p (sumsetZ p A B) (stepSetZ p d)) x = true := by
          intro x _ hx
          rcases (inZ_sumsetZ_iff hpos _ _ x).mp hx with ⟨u, _, b, hbp, hAu, hBb, hub⟩
          rcases (inZ_sumsetZ_iff hpos _ _ u).mp hAu with ⟨a, hap, s, hsp, hAa, hSs, has⟩
          apply (inZ_sumsetZ_iff hpos _ _ x).mpr
          refine ⟨(a + b) % p, Nat.mod_lt _ hpos, s, hsp,
            (inZ_sumsetZ_iff hpos A B _).mpr ⟨a, hap, b, hbp, hAa, hBb, by rw [Nat.mod_mod]⟩, hSs, ?_⟩
          have h1 : ((a + b) % p + s) % p = ((a + s) % p + b) % p := by
            rw [Nat.add_mod ((a + b) % p), Nat.mod_mod, ← Nat.add_mod,
                Nat.add_mod ((a + s) % p), Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          rw [h1, has, Nat.add_mod _ b, Nat.mod_mod, ← Nat.add_mod, hub]
        have hB_step_sub : ∀ x < p, inZ p (sumsetZ p A (sumsetZ p B (stepSetZ p d))) x = true →
            inZ p (sumsetZ p (sumsetZ p A B) (stepSetZ p d)) x = true := by
          intro x _ hx
          rcases (inZ_sumsetZ_iff hpos _ _ x).mp hx with ⟨a, hap, u, _, hAa, hBu, hau⟩
          rcases (inZ_sumsetZ_iff hpos _ _ u).mp hBu with ⟨b, hbp, s, hsp, hBb, hSs, hbs⟩
          apply (inZ_sumsetZ_iff hpos _ _ x).mpr
          refine ⟨(a + b) % p, Nat.mod_lt _ hpos, s, hsp,
            (inZ_sumsetZ_iff hpos A B _).mpr ⟨a, hap, b, hbp, hAa, hBb, by rw [Nat.mod_mod]⟩, hSs, ?_⟩
          have h1 : ((a + b) % p + s) % p = (a + (b + s) % p) % p := by
            rw [Nat.add_mod ((a + b) % p), Nat.mod_mod, ← Nat.add_mod,
                Nat.add_mod a, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          rw [h1, hbs, Nat.add_mod a, Nat.mod_mod, ← Nat.add_mod, hau]
        have hCD_A0 := cauchy_davenport_zmod hp A (stepSetZ p d) (by omega) (by rw [cardZ_stepSetZ hd1 hdp]; omega)
        rw [cardZ_stepSetZ hd1 hdp] at hCD_A0
        have hCD_AB := cauchy_davenport_zmod hp (sumsetZ p A (stepSetZ p d)) B (by omega) (by omega)
        have hle_A := Nat.le_trans (cardZ_le_of_sub hA_step_sub) hAB_step_le
        have hA_step_eq : cardZ p (sumsetZ p A (stepSetZ p d)) = cardZ p A + 1 := by omega
        have hCD_B0 := cauchy_davenport_zmod hp B (stepSetZ p d) (by omega) (by rw [cardZ_stepSetZ hd1 hdp]; omega)
        rw [cardZ_stepSetZ hd1 hdp] at hCD_B0
        have hCD_BA := cauchy_davenport_zmod hp A (sumsetZ p B (stepSetZ p d)) (by omega) (by omega)
        have hle_B := Nat.le_trans (cardZ_le_of_sub hB_step_sub) hAB_step_le
        have hB_step_eq : cardZ p (sumsetZ p B (stepSetZ p d)) = cardZ p B + 1 := by omega
        rcases isAPZ_of_add_step_plus_one hp hd1 hdp A (by omega) (by omega) hA_step_eq with ⟨a₀, ha₀p, hAap⟩
        rcases isAPZ_of_add_step_plus_one hp hd1 hdp B (by omega) (by omega) hB_step_eq with ⟨b₀, hb₀p, hBap⟩
        exact ⟨a₀, b₀, d, ha₀p, hb₀p, hd1, hdp, hAap, hBap⟩

/-! ## Section 4: Kneser's (1953) Addition Theorem on `Z/mZ` (via DeVos 2013) -/

/-- Stabilizer membership equivalence. -/
theorem inZ_stabZ_iff {m : Nat} (_hm : 0 < m) (S : Nat → Bool) (g : Nat) :
    inZ m (stabZ m S) g = true ↔ ∀ x < m, inZ m S (x + g) = inZ m S x := by
  unfold inZ stabZ
  rw [decide_eq_true_eq]
  constructor
  · intro h x hxm
    have h1 := h x (List.mem_range.mpr hxm)
    have hEq : (x + g % m) % m = (x + g) % m := by rw [Nat.add_mod x, Nat.mod_mod, ← Nat.add_mod]
    rwa [inZ_congr S hEq] at h1
  · intro h x hx
    have hEq : (x + g % m) % m = (x + g) % m := by rw [Nat.add_mod x, Nat.mod_mod, ← Nat.add_mod]
    rw [inZ_congr S hEq]; exact h x (List.mem_range.mp hx)

theorem stabZ_zero {m : Nat} (hm : 0 < m) (S : Nat → Bool) :
    inZ m (stabZ m S) 0 = true :=
  (inZ_stabZ_iff hm S 0).mpr (fun _ _ => by simp)

theorem stabZ_add {m : Nat} (hm : 0 < m) (S : Nat → Bool) {g1 g2 : Nat}
    (h1 : inZ m (stabZ m S) g1 = true) (h2 : inZ m (stabZ m S) g2 = true) :
    inZ m (stabZ m S) (g1 + g2) = true := by
  apply (inZ_stabZ_iff hm S _).mpr
  intro x hxm
  have hx1 := (inZ_stabZ_iff hm S g1).mp h1 x hxm
  have hx2 := (inZ_stabZ_iff hm S g2).mp h2 ((x + g1) % m) (Nat.mod_lt _ hm)
  have hEq : ((x + g1) % m + g2) % m = (x + (g1 + g2)) % m := by
    rw [Nat.add_mod ((x + g1) % m), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  rw [inZ_congr S hEq, inZ_mod] at hx2
  exact hx2.trans hx1

theorem stabZ_neg {m : Nat} (hm : 0 < m) (S : Nat → Bool) {g : Nat}
    (hg : inZ m (stabZ m S) g = true) : inZ m (stabZ m S) (modNeg m g) = true := by
  apply (inZ_stabZ_iff hm S _).mpr
  intro x hxm
  have h1 := (inZ_stabZ_iff hm S g).mp hg ((x + modNeg m g) % m) (Nat.mod_lt _ hm)
  have hEq : ((x + modNeg m g) % m + g) % m = x % m := by
    rw [Nat.add_mod _ g, Nat.mod_mod, ← Nat.add_mod, add_modNeg_cancel_left hm]
  rw [inZ_congr S hEq, inZ_mod] at h1
  exact h1.symm

/-- Every subgroup `H ≤ Z/mZ` (closed under `0`, `+`, `modNeg`) has the exact form `dZ/mZ`
    where `d ∣ m` and `cardZ m H = m / d`! -/
theorem subgroup_zmod_structure {m : Nat} (hm : 0 < m) (H : Nat → Bool)
    (h0 : inZ m H 0 = true)
    (hadd : ∀ a b : Nat, inZ m H a = true → inZ m H b = true → inZ m H (a + b) = true)
    (hneg : ∀ a : Nat, inZ m H a = true → inZ m H (modNeg m a) = true) :
    ∃ d q : Nat, 1 ≤ d ∧ 1 ≤ q ∧ d * q = m ∧ cardZ m H = q ∧
      ∀ x < m, inZ m H x = true ↔ d ∣ x := by
  by_cases htriv : ∀ x < m, 1 ≤ x → inZ m H x = false
  · refine ⟨m, 1, hm, Nat.le_refl 1, Nat.mul_one m, ?_, ?_⟩
    · have heq : cardZ m H = cardZ m (fun x => decide (x % m = 0)) := by
        apply cardZ_congr; intro x hxm
        by_cases hx0 : x = 0
        · subst hx0; simpa [inZ] using h0
        · rw [htriv x hxm (by omega)]; simp [inZ, Nat.mod_eq_of_lt hxm, hx0]
      rw [heq]
      have h1 : ((List.range m).filter (inZ m (fun x => decide (x % m = 0)))).length = 1 := by
        have hmem : 0 ∈ (List.range m).filter (inZ m (fun x => decide (x % m = 0))) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hm, by simp [inZ]⟩
        have hnd : ((List.range m).filter (inZ m (fun x => decide (x % m = 0)))).Nodup :=
          List.filter_sublist.nodup List.nodup_range
        cases hf : (List.range m).filter (inZ m (fun x => decide (x % m = 0))) with
        | nil => rw [hf] at hmem; cases hmem
        | cons u rest =>
          cases rest with
          | nil => rfl
          | cons v _ =>
            exfalso
            have hu := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self ..)
            have hv := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_of_mem u (List.mem_cons_self ..))
            have hum := List.mem_range.mp hu.1
            have hvm := List.mem_range.mp hv.1
            have hu0 : u = 0 := by have := of_decide_eq_true hu.2; rwa [Nat.mod_mod, Nat.mod_eq_of_lt hum] at this
            have hv0 : v = 0 := by have := of_decide_eq_true hv.2; rwa [Nat.mod_mod, Nat.mod_eq_of_lt hvm] at this
            rw [hf] at hnd; exact (List.nodup_cons.mp hnd).1 (by rw [hu0, ← hv0]; exact List.mem_cons_self ..)
      exact h1
    · intro x hxm
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · subst hx0; exact Nat.dvd_zero m
        · rw [htriv x hxm (by omega)] at hx; exact Bool.noConfusion hx
      · intro hdvd
        by_cases hx0 : x = 0
        · subst hx0; exact h0
        · exfalso; have := Nat.le_of_dvd (by omega) hdvd; omega
  · -- Find minimal positive d < m in H!
    have hex_pos : ∃ d < m, 1 ≤ d ∧ inZ m H d = true := by
      by_cases h : ∃ d < m, 1 ≤ d ∧ inZ m H d = true
      · exact h
      · exfalso; apply htriv; intro x hxm hx1
        cases hx : inZ m H x
        · rfl
        · exact absurd ⟨x, hxm, hx1, hx⟩ h
    have hmin : ∀ n : Nat, (∃ d ≤ n, d < m ∧ 1 ≤ d ∧ inZ m H d = true) →
        ∃ d ≤ n, d < m ∧ 1 ≤ d ∧ inZ m H d = true ∧ ∀ y < d, 1 ≤ y → inZ m H y = false := by
      intro n
      induction n with
      | zero => rintro ⟨d, hd0, _, hd1, _⟩; omega
      | succ n ihn =>
        rintro ⟨d, hdn, hdm, hd1, hHd⟩
        by_cases hprev : ∃ d' ≤ n, d' < m ∧ 1 ≤ d' ∧ inZ m H d' = true
        · rcases ihn hprev with ⟨d', hd'n, hd'm, hd'1, hHd', hmin'⟩
          exact ⟨d', by omega, hd'm, hd'1, hHd', hmin'⟩
        · refine ⟨d, hdn, hdm, hd1, hHd, fun y hyd hy1 => ?_⟩
          cases hy : inZ m H y
          · rfl
          · exact absurd ⟨y, by omega, by omega, hy1, hy⟩ hprev
    rcases hex_pos with ⟨d0, hd0m, hd01, hHd0⟩
    rcases hmin d0 ⟨d0, Nat.le_refl d0, hd0m, hd01, hHd0⟩ with ⟨d, _, hdm, hd1, hHd, hdmin⟩
    -- Multiples of d are in H:
    have hmul_in : ∀ k : Nat, inZ m H (k * d) = true := by
      intro k; induction k with
      | zero => simpa using h0
      | succ k ih => rw [Nat.add_mul, Nat.one_mul]; exact hadd _ _ ih hHd
    -- Every x < m in H satisfies d ∣ x (otherwise x % d ∈ H with 1 ≤ x % d < d)!
    have hiff : ∀ x < m, inZ m H x = true ↔ d ∣ x := by
      intro x hxm
      constructor
      · intro hHx
        have hrem : inZ m H (x % d) = true := by
          have hdiv := Nat.div_add_mod x d
          have h1 := hadd x (modNeg m ((x / d) * d)) hHx (hneg _ (hmul_in (x / d)))
          have hEq : (x + modNeg m ((x / d) * d)) % m = (x % d) % m := by
            have hx_eq : x = (x % d) + (x / d) * d := by rw [Nat.mul_comm]; omega
            have hcan := add_modNeg_cancel_right hm (a := x % d) (b := (x / d) * d)
            rwa [← hx_eq] at hcan
          rwa [inZ_congr H hEq] at h1
        have hlt : x % d < d := Nat.mod_lt x (by omega)
        by_cases h0r : x % d = 0
        · exact Nat.dvd_of_mod_eq_zero h0r
        · exfalso; rw [hdmin (x % d) hlt (by omega)] at hrem; exact Bool.noConfusion hrem
      · rintro ⟨k, rfl⟩; rw [Nat.mul_comm]; exact hmul_in k
    -- Also d ∣ m (otherwise m % d ∈ H with 1 ≤ m % d < d)!
    have hdm_dvd : d ∣ m := by
      have hrem : inZ m H (m % d) = true := by
        have h1 := hneg _ (hmul_in (m / d))
        -- m = (m / d) * d + m % d => m % d ≡ -((m / d) * d) (mod m)!
        have hEq : modNeg m ((m / d) * d) % m = (m % d) % m := by
          have hm_eq : m = m % d + (m / d) * d := by
            have := Nat.div_add_mod m d; rw [Nat.mul_comm] at this; omega
          have hA : ((m / d) * d + m % d) % m = 0 := by rw [Nat.add_comm, ← hm_eq, Nat.mod_self]
          have hB : ((m / d) * d + modNeg m ((m / d) * d)) % m = 0 := add_modNeg hm
          have hC : ((m / d) * d + modNeg m ((m / d) * d) + m % d) % m = (m % d) % m := by
            rw [Nat.add_mod _ (m % d), hB, Nat.zero_add, Nat.mod_mod]
          have hD : ((m / d) * d + modNeg m ((m / d) * d) + m % d) % m = modNeg m ((m / d) * d) % m := by
            have hre : (m / d) * d + modNeg m ((m / d) * d) + m % d =
                ((m / d) * d + m % d) + modNeg m ((m / d) * d) := by omega
            rw [hre, Nat.add_mod, hA, Nat.zero_add, Nat.mod_mod]
          rw [hD] at hC; exact hC
        rwa [inZ_congr H hEq] at h1
      by_cases h0r : m % d = 0
      · exact Nat.dvd_of_mod_eq_zero h0r
      · exfalso; rw [hdmin (m % d) (Nat.mod_lt m (by omega)) (by omega)] at hrem; exact Bool.noConfusion hrem
    rcases hdm_dvd with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by cases q with | zero => simp at hq; omega | succ _ => omega
    -- Count H: bijection j ↦ j * d from List.range q to filter H!
    have hcard : cardZ m H = q := by
      let M := (List.range q).map (fun j => j * d)
      have hMnd : M.Nodup :=
        nodup_map_on (fun u _ v _ huv => Nat.eq_of_mul_eq_mul_right (by omega) huv) List.nodup_range
      have hsub1 : ∀ z ∈ M, z ∈ (List.range m).filter (inZ m H) := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩
        have hjq : j < q := List.mem_range.mp hj
        have hlt : j * d < m := by rw [hq, Nat.mul_comm d q]; exact Nat.mul_lt_mul_of_pos_right hjq (by omega)
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, (hiff _ hlt).mpr (Nat.dvd_mul_left d j)⟩
      have hsub2 : ∀ z ∈ (List.range m).filter (inZ m H), z ∈ M := by
        intro z hz
        have hz' := List.mem_filter.mp hz
        have hzm : z < m := List.mem_range.mp hz'.1
        rcases (hiff z hzm).mp hz'.2 with ⟨j, rfl⟩
        have hjq : j < q := by
          rw [hq] at hzm; exact Nat.lt_of_mul_lt_mul_left hzm
        exact List.mem_map.mpr ⟨j, List.mem_range.mpr hjq, (Nat.mul_comm d j).symm⟩
      have hle1 := length_le_of_nodup_subset hMnd hsub1
      have hle2 := length_le_of_nodup_subset (List.filter_sublist.nodup List.nodup_range) hsub2
      simp only [M, List.length_map, List.length_range] at hle1 hle2
      unfold cardZ; omega
    exact ⟨d, q, hd1, hq1, hq.symm, hcard, hiff⟩

/-- Quotient projection `A ⊆ Z/mZ` modulo `d` (where `d * q = m`). -/
def projZ (m d : Nat) (A : Nat → Bool) : Nat → Bool :=
  fun r => decide (∃ x ∈ List.range m, inZ m A x = true ∧ x % d = r % d)

/-- Exact fiber counting for a `dZ/mZ`-invariant set `S ⊆ Z/mZ`:
    `|S| = q * |projZ m d S|` and `|A + dZ/mZ| = q * |projZ m d A|`! -/
theorem cardZ_add_subgroup_eq_mul_proj {m d q : Nat} (hd1 : 1 ≤ d) (hq1 : 1 ≤ q) (hm : d * q = m)
    (H : Nat → Bool) (hH : ∀ x < m, inZ m H x = true ↔ d ∣ x) (A : Nat → Bool) :
    cardZ m (sumsetZ m A H) = q * cardZ d (projZ m d A) ∧
    ∀ x < m, inZ m (sumsetZ m A H) x = inZ d (projZ m d A) x := by
  have hm_pos : 0 < m := by rw [← hm]; exact Nat.mul_pos (by omega) (by omega)
  have hiff : ∀ x < m, inZ m (sumsetZ m A H) x = inZ d (projZ m d A) x := by
    intro x hxm
    have hL : inZ m (sumsetZ m A H) x = true ↔ inZ d (projZ m d A) x = true := by
      rw [inZ_sumsetZ_iff hm_pos A H x]
      simp only [inZ, projZ, Nat.mod_mod, decide_eq_true_eq]
      constructor
      · rintro ⟨a, ham, h, hhm, hAa, hHh, hah⟩
        rcases (hH h hhm).mp hHh with ⟨k, rfl⟩
        refine ⟨a, List.mem_range.mpr ham, hAa, ?_⟩
        have hEq : (a + d * k) % d = x % d := by
          have hdvd_m : d ∣ m := ⟨q, hm.symm⟩
          have h1 : (a + d * k) % m % d = x % m % d := congrArg (· % d) hah
          rwa [Nat.mod_mod_of_dvd _ hdvd_m, Nat.mod_mod_of_dvd _ hdvd_m] at h1
        rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod] at hEq
        exact hEq
      · rintro ⟨a, ham, hAa, had⟩
        have ham' : a < m := List.mem_range.mp ham
        let h := (x + modNeg m a) % m
        have hhm : h < m := Nat.mod_lt _ hm_pos
        have hd_dvd_h : d ∣ h := by
          have hdvd_m : d ∣ m := ⟨q, hm.symm⟩
          have h1 : (a + h) % m = x % m := by
            rw [Nat.add_mod a, show h % m = (x + modNeg m a) % m from Nat.mod_mod _ _,
                ← Nat.add_mod, Nat.add_comm a, add_modNeg_cancel_left hm_pos]
          have h2 : (a + h) % d = x % d := by
            have := congrArg (· % d) h1
            rwa [Nat.mod_mod_of_dvd _ hdvd_m, Nat.mod_mod_of_dvd _ hdvd_m] at this
          rw [Nat.add_mod, had] at h2
          -- (x % d + h % d) % d = x % d => h % d = 0!
          have hlt1 : x % d < d := Nat.mod_lt _ (by omega)
          have hlt2 : h % d < d := Nat.mod_lt _ (by omega)
          have h0 : h % d = 0 := by
            by_cases hsum : x % d + h % d < d
            · rw [Nat.mod_eq_of_lt hsum] at h2; omega
            · have hsub : (x % d + h % d) % d = x % d + h % d - d := by
                have h1 := Nat.mod_eq_sub_mod (by omega : d ≤ x % d + h % d)
                rwa [Nat.mod_eq_of_lt (by omega : x % d + h % d - d < d)] at h1
              rw [hsub] at h2; omega
          exact Nat.dvd_of_mod_eq_zero h0
        refine ⟨a, ham', h, hhm, hAa, (hH h hhm).mpr hd_dvd_h, ?_⟩
        rw [Nat.add_mod a, show h % m = (x + modNeg m a) % m from Nat.mod_mod _ _,
            ← Nat.add_mod, Nat.add_comm a, add_modNeg_cancel_left hm_pos]
    cases h1 : inZ m (sumsetZ m A H) x <;> cases h2 : inZ d (projZ m d A) x
    · rfl
    · exfalso; have := hL.mpr h2; rw [h1] at this; exact Bool.noConfusion this
    · exfalso; have := hL.mp h1; rw [h2] at this; exact Bool.noConfusion this
    · rfl
  refine ⟨?_, hiff⟩
  -- Bijection (j, r) ↦ j * d + r from List.range q × filter_d (projZ m d A) to filter_m (A + H)!
  let R := (List.range d).filter (inZ d (projZ m d A))
  let L := (List.range q).flatMap (fun j => R.map (fun r => j * d + r))
  have hLlen : L.length = q * R.length := by
    have hgen : ∀ (xs : List Nat), (xs.flatMap (fun j => R.map (fun r => j * d + r))).length = xs.length * R.length := by
      intro xs; induction xs with
      | nil => simp
      | cons j js ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
            Nat.add_mul, Nat.one_mul]
        rw [Nat.add_comm]
    simpa [L] using hgen (List.range q)
  have hLnd : L.Nodup := by
    have hflat : ∀ (xs : List Nat), xs.Nodup →
        (xs.flatMap (fun j => R.map (fun r => j * d + r))).Nodup := by
      intro xs hxs
      induction xs with
      | nil => exact List.nodup_nil
      | cons j js ih =>
        simp only [List.flatMap_cons]
        have hndc := List.nodup_cons.mp hxs
        refine List.nodup_append.mpr ⟨?_, ih hndc.2, ?_⟩
        · exact nodup_map_on (fun u _ v _ huv => by omega) (List.filter_sublist.nodup List.nodup_range)
        · intro z hz w hw heq; subst heq
          rcases List.mem_map.mp hz with ⟨r1, hr1, rfl⟩
          rcases List.mem_flatMap.mp hw with ⟨j2, hj2, hzw⟩
          rcases List.mem_map.mp hzw with ⟨r2, hr2, heq2⟩
          have hr1d : r1 < d := List.mem_range.mp (List.mem_filter.mp hr1).1
          have hr2d : r2 < d := List.mem_range.mp (List.mem_filter.mp hr2).1
          have hdiv1 : (j * d + r1) / d = j := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr1d, Nat.zero_add]
          have hdiv2 : (j2 * d + r2) / d = j2 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr2d, Nat.zero_add]
          have hjEq : j = j2 := by rw [← hdiv1, ← heq2, hdiv2]
          exact hndc.1 (hjEq ▸ hj2)
    exact hflat (List.range q) List.nodup_range
  have hsub1 : ∀ z ∈ L, z ∈ (List.range m).filter (inZ m (sumsetZ m A H)) := by
    intro z hz
    rcases List.mem_flatMap.mp hz with ⟨j, hj, hzr⟩
    rcases List.mem_map.mp hzr with ⟨r, hr, rfl⟩
    have hjq : j < q := List.mem_range.mp hj
    have hr' := List.mem_filter.mp hr
    have hrd : r < d := List.mem_range.mp hr'.1
    have hzm : j * d + r < m := by
      have : (j + 1) * d ≤ q * d := Nat.mul_le_mul_right d hjq
      rw [Nat.add_mul, Nat.one_mul] at this
      rw [← hm, Nat.mul_comm d q]; omega
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hzm, ?_⟩
    rw [hiff _ hzm]
    have hmod : (j * d + r) % d = r % d := by
      rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
    rw [inZ_congr _ hmod]; exact hr'.2
  have hsub2 : ∀ z ∈ (List.range m).filter (inZ m (sumsetZ m A H)), z ∈ L := by
    intro z hz
    have hz' := List.mem_filter.mp hz
    have hzm : z < m := List.mem_range.mp hz'.1
    let j := z / d
    let r := z % d
    have hrd : r < d := Nat.mod_lt z (by omega)
    have hjq : j < q := by
      have h1 : j * d ≤ z := by
        dsimp only [j]
        have := Nat.div_add_mod z d; rw [Nat.mul_comm] at this; omega
      have h2 : j * d < q * d := by rw [Nat.mul_comm q d, hm]; omega
      exact Nat.lt_of_mul_lt_mul_right h2
    have hzr : j * d + r = z := by
      have := Nat.div_add_mod z d; rw [Nat.mul_comm] at this; exact this
    have hr_in : r ∈ R := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hrd, ?_⟩
      have h1 := hz'.2
      rw [hiff z hzm] at h1
      rwa [inZ_mod]
    exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hjq, List.mem_map.mpr ⟨r, hr_in, hzr⟩⟩
  have hle1 := length_le_of_nodup_subset hLnd hsub1
  have hle2 := length_le_of_nodup_subset (List.filter_sublist.nodup List.nodup_range) hsub2
  have hR_def : R.length = cardZ d (projZ m d A) := rfl
  rw [hLlen, hR_def] at hle1 hle2
  unfold cardZ at hle1 hle2 ⊢; omega

/-- Helper: if `C ⊆ Z/mZ` is `H`-invariant, `C + H = C`. -/
theorem sumsetZ_self_stab {m : Nat} (hm : 0 < m) (C : Nat → Bool) :
    ∀ x < m, inZ m (sumsetZ m C (stabZ m C)) x = inZ m C x := by
  intro x hxm
  cases hC : inZ m C x
  · cases hS : inZ m (sumsetZ m C (stabZ m C)) x
    · rfl
    · exfalso
      rcases (inZ_sumsetZ_iff hm C (stabZ m C) x).mp hS with ⟨c, hcm, g, _, hCc, hSg, hcg⟩
      have h1 := (inZ_stabZ_iff hm C g).mp hSg c hcm
      rw [inZ_congr C hcg, hCc] at h1
      rw [hC] at h1; exact Bool.noConfusion h1
  · exact (inZ_sumsetZ_iff hm C (stabZ m C) x).mpr
      ⟨x, hxm, 0, hm, hC, stabZ_zero hm C, by simp⟩

/-- **THEOREM 2.3 — KNESER'S (1953) ADDITION THEOREM ON `Z/mZ` (DEVOS 2013 PROOF)**:
    For EVERY `m ≥ 1` and EVERY pair of nonempty subsets `A, B ⊆ Z/mZ`,
    letting `K = stabZ m (sumsetZ m A B)`:
    `cardZ m (sumsetZ m A B) + cardZ m K ≥ cardZ m (sumsetZ m A K) + cardZ m (sumsetZ m B K)`. -/
theorem kneser_zmod :
    ∀ (N : Nat) (m : Nat), 1 ≤ m → ∀ (A B : Nat → Bool),
      cardZ m (sumsetZ m A B) + cardZ m A ≤ N →
      1 ≤ cardZ m A → 1 ≤ cardZ m B →
      cardZ m (sumsetZ m A (stabZ m (sumsetZ m A B))) +
      cardZ m (sumsetZ m B (stabZ m (sumsetZ m A B))) ≤
      cardZ m (sumsetZ m A B) + cardZ m (stabZ m (sumsetZ m A B)) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro m hm A B hN hA1 hB1
    let AB := sumsetZ m A B
    let K := stabZ m AB
    have hK_struct := subgroup_zmod_structure hm K
      (stabZ_zero hm AB) (fun _ _ => stabZ_add hm AB) (fun _ => stabZ_neg hm AB)
    rcases hK_struct with ⟨d, q, hd1, hq1, hdqm, hKq, hKiff⟩
    -- Case 1: |K| = q > 1 -> pass to quotient Z/dZ!
    by_cases hqgt : 1 < q
    · let Ab := projZ m d A
      let Bb := projZ m d B
      have hAb_sum := cardZ_add_subgroup_eq_mul_proj hd1 hq1 hdqm K hKiff A
      have hBb_sum := cardZ_add_subgroup_eq_mul_proj hd1 hq1 hdqm K hKiff B
      have hAB_sum := cardZ_add_subgroup_eq_mul_proj hd1 hq1 hdqm K hKiff AB
      have hAB_eq : cardZ m AB = q * cardZ d (projZ m d AB) := by
        have h1 : cardZ m (sumsetZ m AB K) = cardZ m AB :=
          cardZ_congr (fun x hxm => sumsetZ_self_stab hm AB x hxm)
        rw [← h1]; exact hAB_sum.1
      -- Show projZ m d AB = sumsetZ d Ab Bb!
      have hproj_sum : ∀ r < d, inZ d (projZ m d AB) r = inZ d (sumsetZ d Ab Bb) r := by
        intro r hrd
        have hiff : inZ d (projZ m d AB) r = true ↔ inZ d (sumsetZ d Ab Bb) r = true := by
          rw [inZ_sumsetZ_iff (by omega : 0 < d) Ab Bb r]
          simp only [inZ, Ab, Bb, projZ, Nat.mod_mod, decide_eq_true_eq]
          constructor
          · rintro ⟨x, hxm, hABx, hxr⟩
            rcases (inZ_sumsetZ_iff hm A B x).mp hABx with ⟨a, ham, b, hbm, hAa, hBb, hab⟩
            refine ⟨a % d, Nat.mod_lt _ (by omega), b % d, Nat.mod_lt _ (by omega),
              ⟨a, List.mem_range.mpr ham, hAa, by rw [Nat.mod_mod]⟩,
              ⟨b, List.mem_range.mpr hbm, hBb, by rw [Nat.mod_mod]⟩, ?_⟩
            have hdvd : d ∣ m := ⟨q, hdqm.symm⟩
            have h1 := congrArg (· % d) hab
            rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at h1
            rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, h1, hxr]
          · rintro ⟨ra, _, rb, _, ⟨a, ham, hAa, har⟩, ⟨b, hbm, hBb, hbr⟩, hrab⟩
            refine ⟨(a + b) % m, List.mem_range.mpr (Nat.mod_lt _ hm),
              (inZ_sumsetZ_iff hm A B _).mpr ⟨a, List.mem_range.mp ham, b, List.mem_range.mp hbm, hAa, hBb, by rw [Nat.mod_mod]⟩, ?_⟩
            have hdvd : d ∣ m := ⟨q, hdqm.symm⟩
            rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, har, hbr, ← Nat.add_mod, hrab]
        cases h1 : inZ d (projZ m d AB) r <;> cases h2 : inZ d (sumsetZ d Ab Bb) r
        · rfl
        · exfalso; have := hiff.mpr h2; rw [h1] at this; exact Bool.noConfusion this
        · exfalso; have := hiff.mp h1; rw [h2] at this; exact Bool.noConfusion this
        · rfl
      -- Show Stab(Ab + Bb) = {0} (size 1)!
      have hStab_triv : ∀ g < d, inZ d (stabZ d (sumsetZ d Ab Bb)) g = true → g = 0 := by
        intro g hgd hg
        -- Lift g < d < m to Z/mZ: g ∈ K = Stab(AB), so d ∣ g => g = 0!
        have hgK : inZ m K g = true := by
          apply (inZ_stabZ_iff hm AB g).mpr
          intro x hxm
          rw [← inZ_mod m AB (x + g), ← sumsetZ_self_stab hm AB x hxm,
              ← sumsetZ_self_stab hm AB ((x + g) % m) (Nat.mod_lt _ hm)]
          rw [hAB_sum.2 x hxm, hAB_sum.2 ((x + g) % m) (Nat.mod_lt _ hm)]
          have hdvd : d ∣ m := ⟨q, hdqm.symm⟩
          have hmod : (x + g) % m % d = (x % d + g) % d := by
            rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod x g, Nat.add_mod (x % d) g, Nat.mod_mod]
          rw [inZ_congr (projZ m d AB) hmod, ← inZ_mod d (projZ m d AB) (x % d + g), ← inZ_mod d (projZ m d AB) x]
          rw [hproj_sum _ (Nat.mod_lt _ (by omega)), hproj_sum _ (Nat.mod_lt _ (by omega))]
          have h1 := (inZ_stabZ_iff (by omega : 0 < d) (sumsetZ d Ab Bb) g).mp hg (x % d) (Nat.mod_lt _ (by omega))
          rwa [inZ_mod]
        have hdvd := (hKiff g (by have : d * 1 ≤ d * q := Nat.mul_le_mul_left d hq1; omega)).mp hgK
        by_cases h0 : g = 0
        · exact h0
        · exfalso; have := Nat.le_of_dvd (by omega) hdvd; omega
      have hStab_card : cardZ d (stabZ d (sumsetZ d Ab Bb)) = 1 := by
        have hle : cardZ d (stabZ d (sumsetZ d Ab Bb)) ≤ cardZ d (fun r => decide (r % d = 0)) :=
          cardZ_le_of_sub (fun g hgd hg => by simp [inZ, hStab_triv g hgd hg])
        have hposS : 1 ≤ cardZ d (stabZ d (sumsetZ d Ab Bb)) :=
          (cardZ_pos_iff _).mpr ⟨0, by omega, stabZ_zero (by omega) _⟩
        have hc1 : cardZ d (fun r => decide (r % d = 0)) ≤ 1 := by
          unfold cardZ
          have hnd : ((List.range d).filter (inZ d (fun r => decide (r % d = 0)))).Nodup :=
            List.filter_sublist.nodup List.nodup_range
          cases hf : (List.range d).filter (inZ d (fun r => decide (r % d = 0))) with
          | nil => simp
          | cons u rest =>
            cases rest with
            | nil => simp
            | cons v _ =>
              exfalso
              have hu := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self ..)
              have hv := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_of_mem u (List.mem_cons_self ..))
              have hu0 : u = 0 := by have := of_decide_eq_true hu.2; rwa [Nat.mod_mod, Nat.mod_eq_of_lt (List.mem_range.mp hu.1)] at this
              have hv0 : v = 0 := by have := of_decide_eq_true hv.2; rwa [Nat.mod_mod, Nat.mod_eq_of_lt (List.mem_range.mp hv.1)] at this
              rw [hf] at hnd; exact (List.nodup_cons.mp hnd).1 (by rw [hu0, ← hv0]; exact List.mem_cons_self ..)
        omega
      have hAb1 : 1 ≤ cardZ d Ab := by
        rcases (cardZ_pos_iff A).mp hA1 with ⟨a, ham, hAa⟩
        exact (cardZ_pos_iff Ab).mpr ⟨a % d, Nat.mod_lt _ (by omega),
          by simp only [inZ, Ab, projZ, Nat.mod_mod, decide_eq_true_eq]; exact ⟨a, List.mem_range.mpr ham, hAa, rfl⟩⟩
      have hBb1 : 1 ≤ cardZ d Bb := by
        rcases (cardZ_pos_iff B).mp hB1 with ⟨b, hbm, hBb⟩
        exact (cardZ_pos_iff Bb).mpr ⟨b % d, Nat.mod_lt _ (by omega),
          by simp only [inZ, Bb, projZ, Nat.mod_mod, decide_eq_true_eq]; exact ⟨b, List.mem_range.mpr hbm, hBb, rfl⟩⟩
      have hAb_le : cardZ d Ab ≤ cardZ m A := by
        -- For each r ∈ Ab, pick witness a ∈ A with a % d = r! Wait: even simpler, |A + K| = q * |Ab| AND |Ab| ≤ |A|!
        -- Prove directly: filter_d Ab ⊆ (filter_m A).map (· % d)!
        have hsub : ∀ r ∈ (List.range d).filter (inZ d Ab), r ∈ ((List.range m).filter (inZ m A)).map (· % d) := by
          intro r hr
          have hr' := List.mem_filter.mp hr
          have hrd : r < d := List.mem_range.mp hr'.1
          simp only [inZ, Ab, projZ, Nat.mod_eq_of_lt hrd, decide_eq_true_eq] at hr'
          rcases hr'.2 with ⟨a, ham, hAa, har⟩
          exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ham, hAa⟩, har⟩
        have hle := length_le_of_nodup_subset (List.filter_sublist.nodup List.nodup_range) hsub
        simpa [cardZ] using hle
      have hABb_eq : cardZ d (sumsetZ d Ab Bb) = cardZ d (projZ m d AB) :=
        (cardZ_congr hproj_sum).symm
      have hABb_lt : cardZ d (sumsetZ d Ab Bb) < cardZ m AB := by
        have hpos_b : 1 ≤ cardZ d (projZ m d AB) := by
          have : 1 ≤ cardZ m AB := by
            rcases (cardZ_pos_iff A).mp hA1 with ⟨a, ham, hAa⟩
            rcases (cardZ_pos_iff B).mp hB1 with ⟨b, hbm, hBb⟩
            exact (cardZ_pos_iff AB).mpr ⟨(a + b) % m, Nat.mod_lt _ hm,
              (inZ_sumsetZ_iff hm A B _).mpr ⟨a, ham, b, hbm, hAa, hBb, by rw [Nat.mod_mod]⟩⟩
          rw [hAB_eq] at this
          cases h0 : cardZ d (projZ m d AB) with | zero => simp [h0] at this | succ _ => omega
        rw [hABb_eq, hAB_eq]
        have : 1 * cardZ d (projZ m d AB) < q * cardZ d (projZ m d AB) :=
          Nat.mul_lt_mul_of_pos_right hqgt hpos_b
        simpa using this
      have hAB_def : cardZ m AB = cardZ m (sumsetZ m A B) := rfl
      have hrec := ih (cardZ d (sumsetZ d Ab Bb) + cardZ d Ab) (by omega) d hd1 Ab Bb (Nat.le_refl _) hAb1 hBb1
      -- Since Stab(Ab + Bb) = {0}, Ab + Stab = Ab and Bb + Stab = Bb!
      have hAbS : cardZ d (sumsetZ d Ab (stabZ d (sumsetZ d Ab Bb))) = cardZ d Ab := by
        apply cardZ_congr; intro r hrd
        have hiff : inZ d (sumsetZ d Ab (stabZ d (sumsetZ d Ab Bb))) r = true ↔ inZ d Ab r = true := by
          rw [inZ_sumsetZ_iff (by omega) Ab _ r]
          constructor
          · rintro ⟨a, _, g, hgd, hAa, hg, hag⟩
            have hg0 := hStab_triv g hgd hg; subst hg0
            rw [Nat.add_zero] at hag; rwa [inZ_congr Ab hag] at hAa
          · intro hAr; exact ⟨r, hrd, 0, by omega, hAr, stabZ_zero (by omega) _, by simp⟩
        cases h1 : inZ d (sumsetZ d Ab (stabZ d (sumsetZ d Ab Bb))) r <;> cases h2 : inZ d Ab r
        · rfl
        · exfalso; have := hiff.mpr h2; rw [h1] at this; exact Bool.noConfusion this
        · exfalso; have := hiff.mp h1; rw [h2] at this; exact Bool.noConfusion this
        · rfl
      have hBbS : cardZ d (sumsetZ d Bb (stabZ d (sumsetZ d Ab Bb))) = cardZ d Bb := by
        apply cardZ_congr; intro r hrd
        have hiff : inZ d (sumsetZ d Bb (stabZ d (sumsetZ d Ab Bb))) r = true ↔ inZ d Bb r = true := by
          rw [inZ_sumsetZ_iff (by omega) Bb _ r]
          constructor
          · rintro ⟨b, _, g, hgd, hBb, hg, hbg⟩
            have hg0 := hStab_triv g hgd hg; subst hg0
            rw [Nat.add_zero] at hbg; rwa [inZ_congr Bb hbg] at hBb
          · intro hBr; exact ⟨r, hrd, 0, by omega, hBr, stabZ_zero (by omega) _, by simp⟩
        cases h1 : inZ d (sumsetZ d Bb (stabZ d (sumsetZ d Ab Bb))) r <;> cases h2 : inZ d Bb r
        · rfl
        · exfalso; have := hiff.mpr h2; rw [h1] at this; exact Bool.noConfusion this
        · exfalso; have := hiff.mp h1; rw [h2] at this; exact Bool.noConfusion this
        · rfl
      rw [hAbS, hBbS, hStab_card] at hrec
      -- Multiply hrec by q!
      have hmul := Nat.mul_le_mul_left q hrec
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, hABb_eq] at hmul
      rw [hAb_sum.1, hBb_sum.1, hAB_eq, hKq]
      exact hmul
    · -- Case 2: q = 1 (so K = {0}, d = m)! Want |A| + |B| ≤ |A + B| + 1!
      have hq_eq : q = 1 := by omega
      have hd_eq : d = m := by rw [hq_eq, Nat.mul_one] at hdqm; exact hdqm
      have hK_triv : ∀ g < m, inZ m K g = true → g = 0 := by
        intro g hgm hg
        have hdvd := (hKiff g hgm).mp hg
        rw [hd_eq] at hdvd
        by_cases h0 : g = 0
        · exact h0
        · exfalso; have := Nat.le_of_dvd (by omega) hdvd; omega
      have hAK : cardZ m (sumsetZ m A K) = cardZ m A := by
        have := (cardZ_add_subgroup_eq_mul_proj hd1 hq1 hdqm K hKiff A).1
        rw [hq_eq, Nat.one_mul, hd_eq] at this
        rw [this]; apply cardZ_congr; intro x hxm
        simp only [inZ, projZ, Nat.mod_eq_of_lt hxm]
        cases hAx : A x
        · rw [decide_eq_false_iff_not]; rintro ⟨y, hym, hAy, hyx⟩
          have hym' := List.mem_range.mp hym
          rw [Nat.mod_eq_of_lt hym'] at hyx; subst hyx
          simp only [Nat.mod_eq_of_lt hym'] at hAy
          rw [hAx] at hAy; exact Bool.noConfusion hAy
        · rw [decide_eq_true_eq]
          exact ⟨x, List.mem_range.mpr hxm, by simp only [Nat.mod_eq_of_lt hxm]; exact hAx, Nat.mod_eq_of_lt hxm⟩
      have hBK : cardZ m (sumsetZ m B K) = cardZ m B := by
        have := (cardZ_add_subgroup_eq_mul_proj hd1 hq1 hdqm K hKiff B).1
        rw [hq_eq, Nat.one_mul, hd_eq] at this
        rw [this]; apply cardZ_congr; intro x hxm
        simp only [inZ, projZ, Nat.mod_eq_of_lt hxm]
        cases hBx : B x
        · rw [decide_eq_false_iff_not]; rintro ⟨y, hym, hBy, hyx⟩
          have hym' := List.mem_range.mp hym
          rw [Nat.mod_eq_of_lt hym'] at hyx; subst hyx
          simp only [Nat.mod_eq_of_lt hym'] at hBy
          rw [hBx] at hBy; exact Bool.noConfusion hBy
        · rw [decide_eq_true_eq]
          exact ⟨x, List.mem_range.mpr hxm, by simp only [Nat.mod_eq_of_lt hxm]; exact hBx, Nat.mod_eq_of_lt hxm⟩
      rw [hAK, hBK, hKq, hq_eq]
      have hAB_def : cardZ m AB = cardZ m (sumsetZ m A B) := rfl
      -- Now goal is: cardZ m A + cardZ m B ≤ cardZ m AB + 1!
      by_cases hA_eq1 : cardZ m A = 1
      · -- |A| = 1 => |AB| = |B|!
        rcases (cardZ_pos_iff A).mp hA1 with ⟨a0, ha0m, ha0⟩
        have hsub : ∀ x < m, inZ m (shiftZ m B a0) x = true → inZ m AB x = true := by
          intro x hxm hx
          rw [inZ_shiftZ hm] at hx
          apply (inZ_sumsetZ_iff hm A B x).mpr
          refine ⟨a0, ha0m, (x + modNeg m a0) % m, Nat.mod_lt _ hm, ha0, by rw [inZ_mod]; exact hx, ?_⟩
          rw [Nat.add_mod a0, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm a0, add_modNeg_cancel_left hm]
        have hle := cardZ_le_of_sub hsub
        rw [cardZ_shiftZ hm] at hle; omega
      · -- |A| ≥ 2: pick distinct a, a' ∈ A; since a' - a ∉ Stab(B) ⊆ K = {0}, ∃ b ∈ B with b + a' - a ∉ B!
        have hA2 : 2 ≤ cardZ m A := by omega
        rcases (cardZ_pos_iff A).mp hA1 with ⟨a, ham, hAa⟩
        have hex_a' : ∃ a' < m, inZ m A a' = true ∧ a' ≠ a := by
          by_cases h : ∃ a' < m, inZ m A a' = true ∧ a' ≠ a
          · exact h
          · exfalso
            have hle1 : cardZ m A ≤ cardZ m (fun x => decide (x % m = a)) :=
              cardZ_le_of_sub (fun x hxm hAx => by
                have hxEq : x = a := by
                  by_cases hne : x = a
                  · exact hne
                  · exact absurd ⟨x, hxm, hAx, hne⟩ h
                simp [inZ, hxEq, Nat.mod_eq_of_lt ham])
            have hc1 : cardZ m (fun x => decide (x % m = a)) ≤ 1 := by
              unfold cardZ
              have hnd : ((List.range m).filter (inZ m (fun x => decide (x % m = a)))).Nodup :=
                List.filter_sublist.nodup List.nodup_range
              cases hf : (List.range m).filter (inZ m (fun x => decide (x % m = a))) with
              | nil => simp
              | cons u rest =>
                cases rest with
                | nil => simp
                | cons v _ =>
                  exfalso
                  have hu := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self ..)
                  have hv := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_of_mem u (List.mem_cons_self ..))
                  have hua : u = a := by have := of_decide_eq_true hu.2; rwa [Nat.mod_mod, Nat.mod_eq_of_lt (List.mem_range.mp hu.1)] at this
                  have hva : v = a := by have := of_decide_eq_true hv.2; rwa [Nat.mod_mod, Nat.mod_eq_of_lt (List.mem_range.mp hv.1)] at this
                  rw [hf] at hnd; exact (List.nodup_cons.mp hnd).1 (by rw [hua, ← hva]; exact List.mem_cons_self ..)
            omega
        rcases hex_a' with ⟨a', ha'm, hAa', ha'ne⟩
        let diff_a := (a' + modNeg m a) % m
        have hdiff_ne0 : diff_a ≠ 0 := by
          intro h0
          have hEq : a' % m = a % m := by
            have h1 : (a' + modNeg m a + a) % m = a % m := by
              rw [Nat.add_mod (a' + modNeg m a), show (a' + modNeg m a) % m = 0 from h0, Nat.zero_add, Nat.mod_mod]
            rwa [add_modNeg_cancel_left hm] at h1
          rw [Nat.mod_eq_of_lt ha'm, Nat.mod_eq_of_lt ham] at hEq
          exact ha'ne hEq
        -- Since diff_a ≠ 0, diff_a ∉ K = Stab(AB), so diff_a ∉ Stab(B): ∃ b < m, b ∈ B ∧ b + diff_a ∉ B!
        have hex_b : ∃ b < m, inZ m B b = true ∧ inZ m B (b + diff_a) = false := by
          by_cases h : ∃ b < m, inZ m B b = true ∧ inZ m B (b + diff_a) = false
          · exact h
          · exfalso
            -- If ∀ b ∈ B, b + diff_a ∈ B, then shiftZ B diff_a = B (same card!), so diff_a ∈ Stab(AB) = K!
            have hBsub : ∀ x < m, inZ m B x = true → inZ m B (x + diff_a) = true := by
              intro x hxm hBx
              cases hx : inZ m B (x + diff_a)
              · exact absurd ⟨x, hxm, hBx, hx⟩ h
              · rfl
            have hBinv : ∀ x < m, inZ m B (x + diff_a) = inZ m B x := by
              -- shiftZ B (modNeg m diff_a) has same card as B and B ⊆ it!
              have hsubS : ∀ x < m, inZ m B x = true → inZ m (shiftZ m B (modNeg m diff_a)) x = true := by
                intro x hxm hBx
                rw [inZ_shiftZ hm, modNeg_modNeg hm]
                have he : (x + diff_a % m) % m = (x + diff_a) % m := by rw [Nat.add_mod x, Nat.mod_mod, ← Nat.add_mod]
                rw [inZ_congr B he]; exact hBsub x hxm hBx
              intro x hxm
              have hSh : inZ m (shiftZ m B (modNeg m diff_a)) x = inZ m B (x + diff_a) := by
                rw [inZ_shiftZ hm, modNeg_modNeg hm]
                have he : (x + diff_a % m) % m = (x + diff_a) % m := by rw [Nat.add_mod x, Nat.mod_mod, ← Nat.add_mod]
                exact inZ_congr B he
              rw [← hSh]
              cases h1 : inZ m B x
              · cases h2 : inZ m (shiftZ m B (modNeg m diff_a)) x
                · rfl
                · exfalso
                  have hlt := cardZ_lt_of_sub_ne hsubS ⟨x, hxm, h1, h2⟩
                  rw [cardZ_shiftZ hm] at hlt; omega
              · exact hsubS x hxm h1
            have hdiffK : inZ m K diff_a = true := by
              apply (inZ_stabZ_iff hm AB diff_a).mpr
              intro x hxm
              have hiff : inZ m AB (x + diff_a) = true ↔ inZ m AB x = true := by
                rw [inZ_sumsetZ_iff hm A B, inZ_sumsetZ_iff hm A B]
                constructor
                · rintro ⟨u, hum, v, hvm, hAu, hBv, huv⟩
                  let v' := (v + modNeg m diff_a) % m
                  have hv'B : inZ m B v' = true := by
                    have h1 := hBinv v' (Nat.mod_lt _ hm)
                    have hEq : (v' + diff_a) % m = v % m := by
                      rw [Nat.add_mod v', show v' % m = (v + modNeg m diff_a) % m from Nat.mod_mod _ _,
                          ← Nat.add_mod, add_modNeg_cancel_left hm]
                    rw [inZ_congr B hEq, hBv] at h1; exact h1.symm
                  refine ⟨u, hum, v', Nat.mod_lt _ hm, hAu, hv'B, ?_⟩
                  have h1 : (u + v') % m = ((u + v) + modNeg m diff_a) % m := by
                    rw [Nat.add_mod u, show v' % m = (v + modNeg m diff_a) % m from Nat.mod_mod _ _,
                        ← Nat.add_mod, Nat.add_assoc]
                  rw [h1, Nat.add_mod (u + v), huv, ← Nat.add_mod, add_modNeg_cancel_right hm]
                · rintro ⟨u, hum, v, hvm, hAu, hBv, huv⟩
                  refine ⟨u, hum, (v + diff_a) % m, Nat.mod_lt _ hm, hAu, by rw [inZ_mod, hBinv v hvm]; exact hBv, ?_⟩
                  have h1 : (u + (v + diff_a) % m) % m = ((u + v) % m + diff_a) % m := by
                    rw [Nat.add_mod u, Nat.mod_mod, ← Nat.add_mod,
                        Nat.add_mod ((u + v) % m), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
                  rw [h1, huv, Nat.add_mod (x % m), Nat.mod_mod, ← Nat.add_mod]
              cases h1 : inZ m AB (x + diff_a) <;> cases h2 : inZ m AB x
              · rfl
              · exfalso; have := hiff.mpr h2; rw [h1] at this; exact Bool.noConfusion this
              · exfalso; have := hiff.mp h1; rw [h2] at this; exact Bool.noConfusion this
              · rfl
            exact hdiff_ne0 (hK_triv diff_a (Nat.mod_lt _ hm) hdiffK)
        rcases hex_b with ⟨b0, hb0m, hBb0, hBb0_not⟩
        -- Shift B to B' = B + (a - b0) so a ∈ A ∩ B' and a' ∉ A ∩ B' (i.e. 1 ≤ |A ∩ B'| < |A|)!
        let e := (a + modNeg m b0) % m
        let B' := shiftZ m B e
        let AB' := sumsetZ m A B'
        have hB'card : cardZ m B' = cardZ m B := cardZ_shiftZ hm B e
        have hAB'card : cardZ m AB' = cardZ m AB := cardZ_sumsetZ_shift_right hm A B e
        -- Also Stab(AB') = {0}!
        have hAB'_stab_triv : ∀ g < m, inZ m (stabZ m AB') g = true → g = 0 := by
          intro g hgm hg
          apply hK_triv g hgm
          apply (inZ_stabZ_iff hm AB g).mpr
          intro x hxm
          have h1 := (inZ_stabZ_iff hm AB' g).mp hg ((x + e) % m) (Nat.mod_lt _ hm)
          rw [inZ_sumsetZ_shift_right hm, inZ_sumsetZ_shift_right hm, inZ_shiftZ hm, inZ_shiftZ hm] at h1
          have hL : ((x + e) % m + g + modNeg m e) % m = (x + g) % m := by
            rw [Nat.add_mod ((x + e) % m + g), Nat.add_mod ((x + e) % m), Nat.mod_mod,
                ← Nat.add_mod (x + e), ← Nat.add_mod]
            have hre : x + e + g + modNeg m e = (x + g) + (e + modNeg m e) := by omega
            rw [hre, Nat.add_mod, add_modNeg hm, Nat.add_zero, Nat.mod_mod]
          have hR : ((x + e) % m + modNeg m e) % m = x % m := by
            rw [Nat.add_mod ((x + e) % m), Nat.mod_mod, ← Nat.add_mod, add_modNeg_cancel_right hm]
          rwa [inZ_congr AB hL, inZ_congr AB hR] at h1
        have hInter_pos : 1 ≤ cardZ m (interZ A B') := by
          apply (cardZ_pos_iff _).mpr
          refine ⟨a, ham, ?_⟩
          rw [inZ_interZ, hAa, Bool.true_and, inZ_shiftZ hm]
          have hEq : (a + modNeg m e) % m = b0 % m := by
            have hmn : modNeg m e = modNeg m (a + modNeg m b0) := modNeg_mod m _
            rw [hmn, modNeg_add hm, modNeg_modNeg hm]
            rw [Nat.add_mod a, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc,
                Nat.add_mod (a + modNeg m a), add_modNeg hm, Nat.zero_add, Nat.mod_mod, Nat.mod_mod]
          rw [inZ_congr B hEq]; exact hBb0
        have hInter_lt : cardZ m (interZ A B') < cardZ m A := by
          apply cardZ_lt_of_sub_ne (fun x _ hx => (Bool.and_eq_true_iff.mp (by simpa only [inZ_interZ] using hx)).1)
          refine ⟨a', ha'm, ?_, hAa'⟩
          rw [inZ_interZ, hAa', Bool.true_and, inZ_shiftZ hm]
          have hEq : (a' + modNeg m e) % m = (b0 + diff_a) % m := by
            have hmn : modNeg m e = modNeg m (a + modNeg m b0) := modNeg_mod m _
            rw [hmn, modNeg_add hm, modNeg_modNeg hm]
            rw [Nat.add_mod a', Nat.mod_mod, ← Nat.add_mod]
            rw [Nat.add_mod b0, show diff_a % m = (a' + modNeg m a) % m from Nat.mod_mod _ _, ← Nat.add_mod]
            rw [Nat.add_mod a', Nat.add_mod (modNeg m a), Nat.mod_mod, ← Nat.add_mod (modNeg m a), ← Nat.add_mod a']
            congr 1; omega
          rw [inZ_congr B hEq]; exact hBb0_not
        -- Goal now: cardZ m A + cardZ m B' ≤ cardZ m AB' + 1!
        rw [← hB'card, ← hAB'card]
        -- DeVos (2013) Convergent Descent!
        -- Define IsConv C := (∀ x < m, C x = true → AB' x = true) ∧
        --   |A ∩ B'| + |(A ∪ B') + Stab(C)| ≤ |C| + |Stab(C)|!
        let I := interZ A B'
        let U := unionZ A B'
        have hI_def : cardZ m I = cardZ m (interZ A B') := rfl
        have hU_def : cardZ m U = cardZ m (unionZ A B') := rfl
        let IsConv (C : Nat → Bool) : Prop :=
          (∀ x < m, inZ m C x = true → inZ m AB' x = true) ∧
          cardZ m I + cardZ m (sumsetZ m U (stabZ m C)) ≤ cardZ m C + cardZ m (stabZ m C)
        -- Step A: C0 = I + U is a convergent (by IH since |I| < |A| and |C0| ≤ |AB'|)!
        have hC0_conv : IsConv (sumsetZ m I U) := by
          have hsub0 : ∀ x < m, inZ m (sumsetZ m I U) x = true → inZ m AB' x = true := by
            intro x _ hx
            rcases (inZ_sumsetZ_iff hm I U x).mp hx with ⟨u, hum, v, hvm, hIu, hUv, huv⟩
            have hIu' := Bool.and_eq_true_iff.mp (by simpa only [I, inZ_interZ] using hIu)
            rcases Bool.or_eq_true_iff.mp (by simpa only [U, inZ_unionZ] using hUv) with hAv | hB'v
            · exact (inZ_sumsetZ_iff hm A B' x).mpr ⟨v, hvm, u, hum, hAv, hIu'.2, by rw [Nat.add_comm]; exact huv⟩
            · exact (inZ_sumsetZ_iff hm A B' x).mpr ⟨u, hum, v, hvm, hIu'.1, hB'v, huv⟩
          have hC0_le : cardZ m (sumsetZ m I U) ≤ cardZ m AB' := cardZ_le_of_sub hsub0
          have hU1 : 1 ≤ cardZ m U := by
            have := cardZ_le_of_sub (m := m) (A := A) (B := U) (fun x _ hx => by dsimp only [U]; rw [inZ_unionZ, hx]; rfl)
            omega
          have hrec0 := ih (cardZ m (sumsetZ m I U) + cardZ m I) (by omega) m hm I U (Nat.le_refl _) hInter_pos hU1
          have hI_le : cardZ m I ≤ cardZ m (sumsetZ m I (stabZ m (sumsetZ m I U))) :=
            cardZ_le_of_sub (fun x hxm hx => (inZ_sumsetZ_iff hm I _ x).mpr ⟨x, hxm, 0, hm, hx, stabZ_zero hm _, by simp⟩)
          exact ⟨hsub0, by omega⟩
        -- Step B: By strong induction on h_size = cardZ m (stabZ m C), show every convergent implies |A| + |B'| ≤ |AB'| + 1!
        have hdescent : ∀ (s : Nat) (C : Nat → Bool),
            cardZ m (stabZ m C) ≤ s → IsConv C → cardZ m A + cardZ m B' ≤ cardZ m AB' + 1 := by
          intro s
          induction s using Nat.strongRecOn with
          | ind s ihs =>
            intro C hCs hCconv
            let H := stabZ m C
            have hH_def : cardZ m H = cardZ m (stabZ m C) := rfl
            by_cases hH1 : cardZ m H = 1
            · -- |H| = 1 => U + H = U, so |A| + |B'| = |I| + |U| ≤ |C| + 1 ≤ |AB'| + 1!
              have hU_le : cardZ m U ≤ cardZ m (sumsetZ m U H) :=
                cardZ_le_of_sub (fun x hxm hx => (inZ_sumsetZ_iff hm U H x).mpr ⟨x, hxm, 0, hm, hx, stabZ_zero hm C, by simp⟩)
              have hC_le : cardZ m C ≤ cardZ m AB' := cardZ_le_of_sub hCconv.1
              have hIU := cardZ_union_inter m A B'
              have hconv : cardZ m I + cardZ m (sumsetZ m U H) ≤ cardZ m C + cardZ m H := hCconv.2
              omega
            · -- |H| ≥ 2! Either AB' is already a convergent (giving |A| + |B'| ≤ |AB'| + 1 immediately!),
              -- OR AB' is NOT a convergent (so |AB'| + 1 < |I| + |U|)!
              by_cases hdone : cardZ m A + cardZ m B' ≤ cardZ m AB' + 1
              · exact hdone
              · exfalso
                have hnot_conv_AB : cardZ m AB' + 1 < cardZ m I + cardZ m U := by
                  have := cardZ_union_inter m A B'; omega
                have hH_struct := subgroup_zmod_structure hm H
                  (stabZ_zero hm C) (fun _ _ => stabZ_add hm C) (fun _ => stabZ_neg hm C)
                rcases hH_struct with ⟨dH, qH, hdH1, hqH1, hdHqHm, hHq, hHiff⟩
                have hqH2 : 2 ≤ qH := by omega
                -- Since Stab(AB') = {0} and |H| ≥ 2, ∃ a1 ∈ A, b1 ∈ B' with (a1 + b1 + H) ⊄ AB'!
                have hex_ab : ∃ a1 < m, ∃ b1 < m, inZ m A a1 = true ∧ inZ m B' b1 = true ∧
                    ∃ h < m, inZ m H h = true ∧ inZ m AB' (a1 + b1 + h) = false := by
                  by_cases h : ∃ a1 < m, ∃ b1 < m, inZ m A a1 = true ∧ inZ m B' b1 = true ∧
                      ∃ h < m, inZ m H h = true ∧ inZ m AB' (a1 + b1 + h) = false
                  · exact h
                  · exfalso
                    -- Then EVERY g ∈ H stabilizes AB' (contradicting hAB'_stab_triv since dH < m is in H)!
                    have hdH_lt : dH < m := by
                      have : dH * 1 < dH * qH := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
                      omega
                    have hdH_inH : inZ m H dH = true := (hHiff dH hdH_lt).mpr (Nat.dvd_refl dH)
                    have hsubH : ∀ x < m, inZ m AB' x = true → inZ m AB' (x + dH) = true := by
                      intro x _ hABx
                      rcases (inZ_sumsetZ_iff hm A B' x).mp hABx with ⟨u, hum, v, hvm, hAu, hBv, huv⟩
                      have hEq : (x + dH) % m = (u + v + dH) % m := by
                        rw [Nat.add_mod x, ← huv, ← Nat.add_mod]
                      rw [inZ_congr AB' hEq]
                      cases hres : inZ m AB' (u + v + dH)
                      · exact absurd ⟨u, hum, v, hvm, hAu, hBv, dH, hdH_lt, hdH_inH, hres⟩ h
                      · rfl
                    have hinv_dH : inZ m (stabZ m AB') dH = true := by
                      apply (inZ_stabZ_iff hm AB' dH).mpr
                      intro x hxm
                      have hsubS : ∀ y < m, inZ m AB' y = true → inZ m (shiftZ m AB' (modNeg m dH)) y = true := by
                        intro y hym hy
                        rw [inZ_shiftZ hm, modNeg_modNeg hm]
                        have he : (y + dH % m) % m = (y + dH) % m := by rw [Nat.add_mod y, Nat.mod_mod, ← Nat.add_mod]
                        rw [inZ_congr AB' he]; exact hsubH y hym hy
                      have hSh : inZ m (shiftZ m AB' (modNeg m dH)) x = inZ m AB' (x + dH) := by
                        rw [inZ_shiftZ hm, modNeg_modNeg hm]
                        have he : (x + dH % m) % m = (x + dH) % m := by rw [Nat.add_mod x, Nat.mod_mod, ← Nat.add_mod]
                        exact inZ_congr AB' he
                      rw [← hSh]
                      cases h1 : inZ m AB' x
                      · cases h2 : inZ m (shiftZ m AB' (modNeg m dH)) x
                        · rfl
                        · exfalso; have hlt := cardZ_lt_of_sub_ne hsubS ⟨x, hxm, h1, h2⟩
                          rw [cardZ_shiftZ hm] at hlt; omega
                      · exact hsubS x hxm h1
                    have := hAB'_stab_triv dH hdH_lt hinv_dH; omega
                rcases hex_ab with ⟨a1, ha1m, b1, hb1m, hAa1, hBb1, hmiss, hmissm, hmissH, hmiss_not⟩
                -- Helper: coset predicate for x + H (which is literally `y % dH = x % dH`!)
                let coset (c : Nat) : Nat → Bool := fun y => decide (y % dH = c % dH)
                have hcoset_iff : ∀ c y : Nat, y < m →
                    (inZ m (coset c) y = true ↔ ∃ h < m, inZ m H h = true ∧ (c + h) % m = y % m) := by
                  intro c y hym
                  have hdvd : dH ∣ m := ⟨qH, hdHqHm.symm⟩
                  simp only [inZ, coset, Nat.mod_eq_of_lt hym, decide_eq_true_eq]
                  constructor
                  · intro hmod
                    let h := (y + modNeg m c) % m
                    have hhm : h < m := Nat.mod_lt _ hm
                    have hd_dvd_h : dH ∣ h := by
                      have h1 : (c + h) % m = y % m := by
                        rw [Nat.add_mod c, show h % m = (y + modNeg m c) % m from Nat.mod_mod _ _,
                            ← Nat.add_mod, Nat.add_comm c, add_modNeg_cancel_left hm]
                      have h2 := congrArg (· % dH) h1
                      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, ← hmod] at h2
                      have hlt1 : y % dH < dH := Nat.mod_lt _ (by omega)
                      have hlt2 : h % dH < dH := Nat.mod_lt _ (by omega)
                      have h0 : h % dH = 0 := by
                        by_cases hs : y % dH + h % dH < dH
                        · rw [Nat.mod_eq_of_lt hs] at h2; omega
                        · have hsub : (y % dH + h % dH) % dH = y % dH + h % dH - dH := by
                            have h1 := Nat.mod_eq_sub_mod (by omega : dH ≤ y % dH + h % dH)
                            rwa [Nat.mod_eq_of_lt (by omega : y % dH + h % dH - dH < dH)] at h1
                          rw [hsub] at h2; omega
                      exact Nat.dvd_of_mod_eq_zero h0
                    refine ⟨h, hhm, (hHiff h hhm).mpr hd_dvd_h, ?_⟩
                    rw [Nat.add_mod c, show h % m = (y + modNeg m c) % m from Nat.mod_mod _ _,
                        ← Nat.add_mod, Nat.add_comm c, add_modNeg_cancel_left hm, Nat.mod_eq_of_lt hym]
                  · rintro ⟨h, hhm, hHh, hch⟩
                    rcases (hHiff h hhm).mp hHh with ⟨k, rfl⟩
                    have h1 := congrArg (· % dH) hch
                    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod,
                        Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod] at h1
                    exact h1.symm
                have hcoset_card : ∀ c : Nat, cardZ m (coset c) = qH := by
                  intro c
                  have h1 := (cardZ_add_subgroup_eq_mul_proj hdH1 hqH1 hdHqHm H hHiff (fun x => decide (x % m = c % m))).1
                  have heq : cardZ m (coset c) = cardZ m (sumsetZ m (fun x => decide (x % m = c % m)) H) := by
                    apply cardZ_congr; intro y hym
                    have hiff : inZ m (coset c) y = true ↔ inZ m (sumsetZ m (fun x => decide (x % m = c % m)) H) y = true := by
                      rw [hcoset_iff c y hym, inZ_sumsetZ_iff hm]
                      constructor
                      · rintro ⟨h, hhm, hHh, hch⟩
                        exact ⟨c % m, Nat.mod_lt _ hm, h, hhm, by simp [inZ], hHh,
                          by rw [Nat.add_mod (c % m), Nat.mod_mod, ← Nat.add_mod, hch]⟩
                      · rintro ⟨u, _, h, hhm, hu, hHh, huh⟩
                        simp only [inZ, Nat.mod_mod, decide_eq_true_eq] at hu
                        exact ⟨h, hhm, hHh, by rw [Nat.add_mod c, ← hu, ← Nat.add_mod, huh]⟩
                    cases hL : inZ m (coset c) y <;> cases hR : inZ m (sumsetZ m (fun x => decide (x % m = c % m)) H) y
                    · rfl
                    · exfalso; have := hiff.mpr hR; rw [hL] at this; exact Bool.noConfusion this
                    · exfalso; have := hiff.mp hL; rw [hR] at this; exact Bool.noConfusion this
                    · rfl
                  have hp1 : cardZ dH (projZ m dH (fun x => decide (x % m = c % m))) = 1 := by
                    have hcon : cardZ dH (projZ m dH (fun x => decide (x % m = c % m))) =
                        cardZ dH (fun r => decide (r % dH = c % dH)) := by
                      apply cardZ_congr; intro r hrd
                      have hdvd : dH ∣ m := ⟨qH, hdHqHm.symm⟩
                      simp only [inZ, projZ, Nat.mod_mod, Nat.mod_eq_of_lt hrd]
                      by_cases heq_r : r = c % dH
                      · subst heq_r
                        have hL : decide (∃ x ∈ List.range m, decide (x % m = c % m) = true ∧ x % dH = c % dH) = true := by
                          rw [decide_eq_true_eq]
                          refine ⟨c % m, List.mem_range.mpr (Nat.mod_lt _ hm), by simp, Nat.mod_mod_of_dvd c hdvd⟩
                        rw [hL]; simp
                      · have hL : decide (∃ x ∈ List.range m, decide (x % m = c % m) = true ∧ x % dH = r) = false := by
                          rw [decide_eq_false_iff_not]; rintro ⟨x, hxm, hx, hxr⟩
                          have hx' : x = c % m := by
                            have := of_decide_eq_true hx
                            rwa [Nat.mod_eq_of_lt (List.mem_range.mp hxm)] at this
                          rw [hx', Nat.mod_mod_of_dvd c hdvd] at hxr; exact heq_r hxr.symm
                        rw [hL]; simp [heq_r]
                    rw [hcon]
                    unfold cardZ
                    have hmem : c % dH ∈ (List.range dH).filter (inZ dH (fun r => decide (r % dH = c % dH))) :=
                      List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by omega)), by simp [inZ]⟩
                    have hnd : ((List.range dH).filter (inZ dH (fun r => decide (r % dH = c % dH)))).Nodup :=
                      List.filter_sublist.nodup List.nodup_range
                    cases hf : (List.range dH).filter (inZ dH (fun r => decide (r % dH = c % dH))) with
                    | nil => rw [hf] at hmem; cases hmem
                    | cons u rest =>
                      cases rest with
                      | nil => rfl
                      | cons v _ =>
                        exfalso
                        have hu := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self ..)
                        have hv := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_of_mem u (List.mem_cons_self ..))
                        have hu' : u = c % dH := by have := of_decide_eq_true hu.2; rwa [Nat.mod_mod, Nat.mod_eq_of_lt (List.mem_range.mp hu.1)] at this
                        have hv' : v = c % dH := by have := of_decide_eq_true hv.2; rwa [Nat.mod_mod, Nat.mod_eq_of_lt (List.mem_range.mp hv.1)] at this
                        rw [hf] at hnd; exact (List.nodup_cons.mp hnd).1 (by rw [hu', ← hv']; exact List.mem_cons_self ..)
                  rw [heq, h1, hp1, Nat.mul_one]
                -- C is disjoint from coset (a1 + b1)!
                have hC_disj : ∀ y < m, inZ m C y = true → inZ m (coset (a1 + b1)) y = false := by
                  intro y hym hCy
                  cases hcos : inZ m (coset (a1 + b1)) y
                  · rfl
                  · exfalso
                    rcases (hcoset_iff (a1 + b1) y hym).mp hcos with ⟨h, hhm, hHh, hEq⟩
                    -- Since y ∈ C and H = Stab(C), (a1 + b1 + hmiss) = y + (hmiss - h) ∈ C ⊆ AB'!
                    have hgH : inZ m H (hmiss + modNeg m h) = true :=
                      stabZ_add hm C hmissH (stabZ_neg hm C hHh)
                    have hCin := (inZ_stabZ_iff hm C _).mp hgH y hym
                    rw [hCy] at hCin
                    have hsumEq : (y + (hmiss + modNeg m h)) % m = (a1 + b1 + hmiss) % m := by
                      rw [Nat.add_mod y, ← hEq, ← Nat.add_mod]
                      have hre : a1 + b1 + h + (hmiss + modNeg m h) = (a1 + b1 + hmiss) + (h + modNeg m h) := by omega
                      rw [hre, Nat.add_mod, add_modNeg hm, Nat.add_zero, Nat.mod_mod]
                    rw [inZ_congr C hsumEq] at hCin
                    have hABin := hCconv.1 ((a1 + b1 + hmiss) % m) (Nat.mod_lt _ hm) (by rw [inZ_mod]; exact hCin)
                    rw [inZ_mod, hmiss_not] at hABin; exact Bool.noConfusion hABin
                -- Define A1, A2, B1, B2 as in DeVos (2013)!
                let A1 := interZ A (coset a1)
                let B1 := interZ B' (coset b1)
                let A2 := interZ A (coset b1)
                let B2 := interZ B' (coset a1)
                -- Key reusable DeVos Eq (1), (2), (3) lemma for any nonempty (X, Y) with X ⊆ A, Y ⊆ B', X + Y ⊆ coset (a1 + b1)!
                have hDeVos_block : ∀ (X Y : Nat → Bool),
                    (∀ x < m, inZ m X x = true → inZ m A x = true) →
                    (∀ y < m, inZ m Y y = true → inZ m B' y = true) →
                    (∀ z < m, inZ m (sumsetZ m X Y) z = true → inZ m (coset (a1 + b1)) z = true) →
                    1 ≤ cardZ m X → 1 ≤ cardZ m Y →
                    let Hi := stabZ m (sumsetZ m X Y)
                    (∀ g < m, inZ m Hi g = true → inZ m H g = true) ∧
                    cardZ m (sumsetZ m U H) + cardZ m (sumsetZ m X Hi) + cardZ m (sumsetZ m Y Hi) <
                      cardZ m (sumsetZ m U Hi) + qH ∧
                    cardZ m X + cardZ m Y + cardZ m Hi ≤ qH ∧
                    cardZ m C + cardZ m (sumsetZ m X Y) ≤ cardZ m AB' ∧
                    cardZ m X + cardZ m Y ≤ cardZ m (sumsetZ m X Y) + cardZ m Hi := by
                  intro X Y hXA hYB hXYcos hX1 hY1
                  let XY := sumsetZ m X Y
                  let Hi := stabZ m XY
                  let Ci := unionZ C XY
                  -- XY ⊆ AB' and XY ⊆ coset (a1 + b1), hence XY is disjoint from C!
                  have hXY_sub_AB : ∀ z < m, inZ m XY z = true → inZ m AB' z = true := by
                    intro z _ hz
                    rcases (inZ_sumsetZ_iff hm X Y z).mp hz with ⟨x, hxm, y, hym, hXx, hYy, hxy⟩
                    exact (inZ_sumsetZ_iff hm A B' z).mpr ⟨x, hxm, y, hym, hXA x hxm hXx, hYB y hym hYy, hxy⟩
                  have hXY_pos : 1 ≤ cardZ m XY := by
                    rcases (cardZ_pos_iff X).mp hX1 with ⟨x, hxm, hXx⟩
                    rcases (cardZ_pos_iff Y).mp hY1 with ⟨y, hym, hYy⟩
                    exact (cardZ_pos_iff XY).mpr ⟨(x + y) % m, Nat.mod_lt _ hm,
                      (inZ_sumsetZ_iff hm X Y _).mpr ⟨x, hxm, y, hym, hXx, hYy, by rw [Nat.mod_mod]⟩⟩
                  -- XY is a PROPER subset of coset (a1 + b1) (misses a1 + b1 + hmiss)!
                  have hXY_lt_qH : cardZ m XY < qH := by
                    rw [← hcoset_card (a1 + b1)]
                    apply cardZ_lt_of_sub_ne hXYcos
                    refine ⟨(a1 + b1 + hmiss) % m, Nat.mod_lt _ hm, ?_, ?_⟩
                    · cases h : inZ m XY ((a1 + b1 + hmiss) % m)
                      · rfl
                      · exfalso
                        have := hXY_sub_AB _ (Nat.mod_lt _ hm) h
                        rw [inZ_mod, hmiss_not] at this; exact Bool.noConfusion this
                    · rw [hcoset_iff (a1 + b1) _ (Nat.mod_lt _ hm)]
                      exact ⟨hmiss, hmissm, hmissH, by rw [Nat.mod_mod]⟩
                  -- Every g ∈ Hi lies in H!
                  have hHi_sub_H : ∀ g < m, inZ m Hi g = true → inZ m H g = true := by
                    intro g hgm hg
                    rcases (cardZ_pos_iff XY).mp hXY_pos with ⟨z, hzm, hXYz⟩
                    have hz_cos := hXYcos z hzm hXYz
                    have hzg_in : inZ m XY ((z + g) % m) = true := by
                      rw [inZ_mod, (inZ_stabZ_iff hm XY g).mp hg z hzm]; exact hXYz
                    have hzg_cos := hXYcos _ (Nat.mod_lt _ hm) hzg_in
                    have hdvd : dH ∣ m := ⟨qH, hdHqHm.symm⟩
                    simp only [inZ, coset, Nat.mod_eq_of_lt hzm, Nat.mod_mod, decide_eq_true_eq] at hz_cos hzg_cos
                    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hz_cos] at hzg_cos
                    -- (a1+b1)%dH + g%dH ≡ (a1+b1)%dH (mod dH) => dH ∣ g!
                    have hlt1 : (a1 + b1) % dH < dH := Nat.mod_lt _ (by omega)
                    have hlt2 : g % dH < dH := Nat.mod_lt _ (by omega)
                    have hg0 : g % dH = 0 := by
                      by_cases hs : (a1 + b1) % dH + g % dH < dH
                      · rw [Nat.mod_eq_of_lt hs] at hzg_cos; omega
                      · have hsub : ((a1 + b1) % dH + g % dH) % dH = (a1 + b1) % dH + g % dH - dH := by
                          have h1 := Nat.mod_eq_sub_mod (by omega : dH ≤ (a1 + b1) % dH + g % dH)
                          rwa [Nat.mod_eq_of_lt (by omega : (a1 + b1) % dH + g % dH - dH < dH)] at h1
                        rw [hsub] at hzg_cos; omega
                    exact (hHiff g hgm).mpr (Nat.dvd_of_mod_eq_zero hg0)
                  -- Hi has strictly smaller card than H (since XY is Hi-invariant and |XY| < qH)!
                  have hHi_struct := subgroup_zmod_structure hm Hi
                    (stabZ_zero hm XY) (fun _ _ => stabZ_add hm XY) (fun _ => stabZ_neg hm XY)
                  rcases hHi_struct with ⟨dHi, qHi, hdHi1, hqHi1, hdHiqHim, hHiq, hHiiff⟩
                  have hXY_div : qHi ∣ cardZ m XY := by
                    have h1 := (cardZ_add_subgroup_eq_mul_proj hdHi1 hqHi1 hdHiqHim Hi hHiiff XY).1
                    have h2 : cardZ m (sumsetZ m XY Hi) = cardZ m XY :=
                      cardZ_congr (fun x hxm => sumsetZ_self_stab hm XY x hxm)
                    rw [h2] at h1; exact ⟨_, h1⟩
                  have hqHi_lt : qHi < qH := by
                    have := Nat.le_of_dvd hXY_pos hXY_div; omega
                  -- Stab(Ci) = Hi!
                  have hStabCi : ∀ g < m, inZ m (stabZ m Ci) g = inZ m Hi g := by
                    intro g hgm
                    have hiff : inZ m (stabZ m Ci) g = true ↔ inZ m Hi g = true := by
                      constructor
                      · intro hgCi
                        -- First show g ∈ H! If g ∉ H, then g maps the UNIQUE partial H-coset (a1+b1)+H to some other H-coset,
                        -- where Ci is either empty (size 0) or full (size qH), contradicting |Ci ∩ (a1+b1+H)| = |XY| ∈ (0, qH)!
                        have hgH : inZ m H g = true := by
                          by_cases hIn : inZ m H g = true
                          · exact hIn
                          · exfalso
                            -- Look at S_g = Ci ∩ coset(a1 + b1 + g)! Since +g preserves Ci, |S_g| = |Ci ∩ coset(a1 + b1)| = |XY|!
                            -- Wait: coset(a1 + b1 + g) is disjoint from coset(a1 + b1) (since g ∉ H)!
                            -- So on coset(a1 + b1 + g), Ci agrees with C, which is H-invariant (either 0 or qH)!
                            have hdisj_cos : ∀ y < m, inZ m (coset (a1 + b1 + g)) y = true →
                                inZ m (coset (a1 + b1)) y = false := by
                              intro y hym hy
                              cases h2 : inZ m (coset (a1 + b1)) y
                              · rfl
                              · exfalso
                                rcases (hcoset_iff (a1 + b1 + g) y hym).mp hy with ⟨h1, hh1m, hHh1, he1⟩
                                rcases (hcoset_iff (a1 + b1) y hym).mp h2 with ⟨h2, hh2m, hHh2, he2⟩
                                have hgh : inZ m H (h2 + modNeg m h1) = true :=
                                  stabZ_add hm C hHh2 (stabZ_neg hm C hHh1)
                                have hgEq : g % m = (h2 + modNeg m h1) % m := by
                                  have hA : (a1 + b1 + g + h1) % m = (a1 + b1 + h2) % m := he1.trans he2.symm
                                  have hB : ((a1 + b1 + g + h1) + (modNeg m (a1 + b1) + modNeg m h1)) % m =
                                      ((a1 + b1 + h2) + (modNeg m (a1 + b1) + modNeg m h1)) % m := by
                                    rw [Nat.add_mod (a1 + b1 + g + h1), hA, ← Nat.add_mod]
                                  have hL1 : ((a1 + b1 + g + h1) + (modNeg m (a1 + b1) + modNeg m h1)) % m = g % m := by
                                    have hre : a1 + b1 + g + h1 + (modNeg m (a1 + b1) + modNeg m h1) =
                                        g + ((a1 + b1 + modNeg m (a1 + b1)) + (h1 + modNeg m h1)) := by omega
                                    rw [hre, Nat.add_mod g, Nat.add_mod (a1 + b1 + _), add_modNeg hm, add_modNeg hm]
                                    simp
                                  have hR1 : ((a1 + b1 + h2) + (modNeg m (a1 + b1) + modNeg m h1)) % m =
                                      (h2 + modNeg m h1) % m := by
                                    have hre : a1 + b1 + h2 + (modNeg m (a1 + b1) + modNeg m h1) =
                                        (h2 + modNeg m h1) + (a1 + b1 + modNeg m (a1 + b1)) := by omega
                                    rw [hre, Nat.add_mod _ (a1 + b1 + _), add_modNeg hm, Nat.add_zero, Nat.mod_mod]
                                  rw [hL1, hR1] at hB; exact hB
                                rw [← inZ_congr H hgEq] at hgh
                                exact hIn hgh
                            have hcard_eq : cardZ m (interZ Ci (coset (a1 + b1 + g))) = cardZ m XY := by
                              -- Bijection y ↦ (y + g) % m maps Ci ∩ coset(a1+b1) (= XY!) to Ci ∩ coset(a1+b1+g)!
                              have h1 : cardZ m (interZ Ci (coset (a1 + b1))) = cardZ m XY := by
                                apply cardZ_congr; intro y hym
                                rw [inZ_interZ, inZ_unionZ]
                                cases hXYy : inZ m XY y
                                · cases hCy : inZ m C y
                                  · simp
                                  · simp [hC_disj y hym hCy]
                                · simp [hXYcos y hym hXYy]
                              rw [← h1, ← cardZ_shiftZ hm (interZ Ci (coset (a1 + b1))) g]
                              apply cardZ_congr; intro y hym
                              rw [inZ_shiftZ hm, inZ_interZ, inZ_interZ]
                              have hCi_g : inZ m Ci (y + modNeg m g) = inZ m Ci y := by
                                have h1' := (inZ_stabZ_iff hm Ci g).mp hgCi ((y + modNeg m g) % m) (Nat.mod_lt _ hm)
                                have hEq : ((y + modNeg m g) % m + g) % m = y % m := by
                                  rw [Nat.add_mod _ g, Nat.mod_mod, ← Nat.add_mod, add_modNeg_cancel_left hm]
                                rw [inZ_congr Ci hEq, inZ_mod] at h1'; exact h1'.symm
                              have hCos_g : inZ m (coset (a1 + b1)) (y + modNeg m g) = inZ m (coset (a1 + b1 + g)) y := by
                                have hdvd : dH ∣ m := ⟨qH, hdHqHm.symm⟩
                                have hEq_iff : inZ m (coset (a1 + b1)) (y + modNeg m g) = true ↔
                                    inZ m (coset (a1 + b1 + g)) y = true := by
                                  rw [← inZ_mod, hcoset_iff (a1 + b1) _ (Nat.mod_lt _ hm), hcoset_iff (a1 + b1 + g) y hym]
                                  constructor
                                  · rintro ⟨h, hhm, hHh, heq⟩
                                    refine ⟨h, hhm, hHh, ?_⟩
                                    have h1' : (a1 + b1 + h + g) % m = ((y + modNeg m g) % m + g) % m := by
                                      rw [Nat.add_mod (a1 + b1 + h), heq, ← Nat.add_mod]
                                    rw [Nat.add_mod ((y + modNeg m g) % m), Nat.mod_mod, ← Nat.add_mod,
                                        add_modNeg_cancel_left hm] at h1'
                                    have hre : a1 + b1 + g + h = a1 + b1 + h + g := by omega
                                    rw [hre]; exact h1'
                                  · rintro ⟨h, hhm, hHh, heq⟩
                                    refine ⟨h, hhm, hHh, ?_⟩
                                    have h1' : (a1 + b1 + g + h + modNeg m g) % m = (y + modNeg m g) % m := by
                                      rw [Nat.add_mod (a1 + b1 + g + h), heq, ← Nat.add_mod]
                                    have hre : a1 + b1 + g + h + modNeg m g = (a1 + b1 + h) + (g + modNeg m g) := by omega
                                    rw [hre, Nat.add_mod, add_modNeg hm, Nat.add_zero, Nat.mod_mod] at h1'
                                    rw [Nat.mod_mod]; exact h1'
                                cases hL : inZ m (coset (a1 + b1)) (y + modNeg m g) <;> cases hR : inZ m (coset (a1 + b1 + g)) y
                                · rfl
                                · exfalso; have := hEq_iff.mpr hR; rw [hL] at this; exact Bool.noConfusion this
                                · exfalso; have := hEq_iff.mp hL; rw [hR] at this; exact Bool.noConfusion this
                                · rfl
                              rw [hCi_g, hCos_g]
                            -- Since |Ci ∩ coset(a1+b1+g)| = |XY| ≥ 1, some y ∈ Ci ∩ coset(a1+b1+g) lies in C!
                            rcases (cardZ_pos_iff _).mp (by omega : 0 < cardZ m (interZ Ci (coset (a1 + b1 + g)))) with ⟨y0, hy0m, hy0⟩
                            have hy0' := Bool.and_eq_true_iff.mp hy0
                            have hy0C : inZ m C y0 = true := by
                              rcases Bool.or_eq_true_iff.mp hy0'.1 with hC0 | hXY0
                              · exact hC0
                              · exfalso
                                have h1 := hXYcos y0 hy0m hXY0
                                have h2 := hdisj_cos y0 hy0m hy0'.2
                                rw [h1] at h2; exact Bool.noConfusion h2
                            -- Since y0 ∈ C and C is H-invariant, ALL of coset(a1 + b1 + g) ⊆ C ⊆ Ci!
                            have hfull : ∀ y < m, inZ m (coset (a1 + b1 + g)) y = true →
                                inZ m (interZ Ci (coset (a1 + b1 + g))) y = true := by
                              intro y hym hy
                              rw [inZ_interZ, hy, Bool.and_true, inZ_unionZ]
                              rcases (hcoset_iff (a1 + b1 + g) y hym).mp hy with ⟨h1, hh1m, hHh1, he1⟩
                              rcases (hcoset_iff (a1 + b1 + g) y0 hy0m).mp hy0'.2 with ⟨h2, hh2m, hHh2, he2⟩
                              have hg2 : inZ m H (h1 + modNeg m h2) = true :=
                                stabZ_add hm C hHh1 (stabZ_neg hm C hHh2)
                              have hCy : inZ m C y = true := by
                                have hstep := (inZ_stabZ_iff hm C _).mp hg2 y0 hy0m
                                rw [hy0C] at hstep
                                have hyEq : (y0 + (h1 + modNeg m h2)) % m = y % m := by
                                  rw [Nat.add_mod y0, ← he2, ← Nat.add_mod]
                                  have hre : a1 + b1 + g + h2 + (h1 + modNeg m h2) =
                                      (a1 + b1 + g + h1) + (h2 + modNeg m h2) := by omega
                                  rw [hre, Nat.add_mod, add_modNeg hm, Nat.add_zero, Nat.mod_mod, he1]
                                rwa [inZ_congr C hyEq] at hstep
                              simp [hCy]
                            have hge_qH : qH ≤ cardZ m (interZ Ci (coset (a1 + b1 + g))) := by
                              rw [← hcoset_card (a1 + b1 + g)]; exact cardZ_le_of_sub hfull
                            omega
                        -- Now g ∈ H, so g fixes C AND fixes coset(a1+b1), hence g fixes XY = Ci ∩ coset(a1+b1)!
                        apply (inZ_stabZ_iff hm XY g).mpr
                        intro x hxm
                        have hCi_g := (inZ_stabZ_iff hm Ci g).mp hgCi x hxm
                        have hC_g := (inZ_stabZ_iff hm C g).mp hgH x hxm
                        -- If x ∈ C, then x + g ∈ C, so BOTH x and x + g are ∉ XY!
                        cases hCx : inZ m C x
                        · rw [inZ_unionZ, inZ_unionZ, hCx, Bool.false_or] at hCi_g
                          rw [hCx] at hC_g
                          rw [hC_g, Bool.false_or] at hCi_g
                          exact hCi_g
                        · have hCxg : inZ m C (x + g) = true := by rw [hC_g, hCx]
                          have hx_not : inZ m XY x = false := by
                            cases h : inZ m XY x
                            · rfl
                            · exfalso; have := hC_disj x hxm hCx; rw [hXYcos x hxm h] at this; exact Bool.noConfusion this
                          have hxg_not : inZ m XY (x + g) = false := by
                            cases h : inZ m XY (x + g)
                            · rfl
                            · exfalso
                              have := hC_disj ((x + g) % m) (Nat.mod_lt _ hm) (by rw [inZ_mod]; exact hCxg)
                              rw [hXYcos _ (Nat.mod_lt _ hm) (by rw [inZ_mod]; exact h)] at this; exact Bool.noConfusion this
                          rw [hx_not, hxg_not]
                      · intro hgHi
                        have hgH := hHi_sub_H g hgm hgHi
                        apply (inZ_stabZ_iff hm Ci g).mpr
                        intro x hxm
                        rw [inZ_unionZ, inZ_unionZ, (inZ_stabZ_iff hm C g).mp hgH x hxm,
                            (inZ_stabZ_iff hm XY g).mp hgHi x hxm]
                    cases h1 : inZ m (stabZ m Ci) g <;> cases h2 : inZ m Hi g
                    · rfl
                    · exfalso; have := hiff.mpr h2; rw [h1] at this; exact Bool.noConfusion this
                    · exfalso; have := hiff.mp h1; rw [h2] at this; exact Bool.noConfusion this
                    · rfl
                  -- Since |Stab(Ci)| = qHi < qH ≤ s, Ci CANNOT be a convergent (else ihs closes the theorem!!)!
                  have hnot_conv_Ci : cardZ m Ci + cardZ m (stabZ m Ci) <
                      cardZ m I + cardZ m (sumsetZ m U (stabZ m Ci)) := by
                    by_cases hle_c : cardZ m I + cardZ m (sumsetZ m U (stabZ m Ci)) ≤
                        cardZ m Ci + cardZ m (stabZ m Ci)
                    · exfalso
                      have hCi_sub : ∀ x < m, inZ m Ci x = true → inZ m AB' x = true := by
                        intro x hxm hx
                        rcases Bool.or_eq_true_iff.mp hx with hCx | hXYx
                        · exact hCconv.1 x hxm hCx
                        · exact hXY_sub_AB x hxm hXYx
                      have hst_card : cardZ m (stabZ m Ci) = qHi := by
                        rw [cardZ_congr hStabCi, hHiq]
                      exact hdone (ihs qHi (by omega) Ci (by omega) ⟨hCi_sub, hle_c⟩)
                    · omega
                  -- Replace stabZ m Ci with Hi in hnot_conv_Ci!
                  have hUCi_eq : cardZ m (sumsetZ m U (stabZ m Ci)) = cardZ m (sumsetZ m U Hi) := by
                    apply cardZ_congr; intro x _
                    unfold inZ sumsetZ; rw [Nat.mod_mod]
                    congr 1; congr 1; unfold sumRepZ; apply filter_len_congr; intro u _
                    rw [← inZ_mod m (stabZ m Ci) (x % m + modNeg m u),
                        hStabCi ((x % m + modNeg m u) % m) (Nat.mod_lt _ hm), inZ_mod]
                  rw [hUCi_eq, cardZ_congr hStabCi] at hnot_conv_Ci
                  -- Disjoint union |Ci| = |C| + |XY| and |Ci| ≤ |AB'|!
                  have hCi_card : cardZ m Ci = cardZ m C + cardZ m XY := by
                    unfold cardZ Ci
                    exact filter_len_split_disjoint (List.range m) (inZ m C) (inZ m XY) (fun x hx hCx => by
                      have hxm := List.mem_range.mp hx
                      cases h : inZ m XY x
                      · rfl
                      · exfalso; have := hC_disj x hxm hCx; rw [hXYcos x hxm h] at this; exact Bool.noConfusion this)
                  have hCi_le_AB : cardZ m C + cardZ m XY ≤ cardZ m AB' := by
                    rw [← hCi_card]
                    exact cardZ_le_of_sub (fun x hxm hx => by
                      rcases Bool.or_eq_true_iff.mp (by simpa only [Ci, inZ_unionZ] using hx) with hCx | hXYx
                      · exact hCconv.1 x hxm hCx
                      · exact hXY_sub_AB x hxm hXYx)
                  -- Apply outer IH to (X, Y): |XY| < |AB'| (since C ≠ ∅!) and |X| ≤ |A|!
                  have hC_pos : 1 ≤ cardZ m C := by
                    have hU_ge : qH ≤ cardZ m (sumsetZ m U H) := by
                      have := (cardZ_add_subgroup_eq_mul_proj hdH1 hqH1 hdHqHm H hHiff U).1
                      rw [this]
                      have hUp : 1 ≤ cardZ dH (projZ m dH U) := by
                        rcases (cardZ_pos_iff I).mp hInter_pos with ⟨u, hum, hIu⟩
                        have hAu := (Bool.and_eq_true_iff.mp (by simpa only [I, inZ_interZ] using hIu)).1
                        exact (cardZ_pos_iff _).mpr ⟨u % dH, Nat.mod_lt _ (by omega), by
                          simp only [inZ, projZ, Nat.mod_mod, decide_eq_true_eq]
                          exact ⟨u, List.mem_range.mpr hum, by change (inZ m A u || inZ m B' u) = true; rw [hAu]; rfl, rfl⟩⟩
                      have : qH * 1 ≤ qH * cardZ dH (projZ m dH U) := Nat.mul_le_mul_left qH hUp
                      omega
                    have h1 : cardZ m I + cardZ m (sumsetZ m U H) ≤ cardZ m C + cardZ m H := hCconv.2
                    omega
                  have hXY_lt_AB : cardZ m XY < cardZ m AB' := by omega
                  have hX_le_A : cardZ m X ≤ cardZ m A := cardZ_le_of_sub hXA
                  have hIH_XY : cardZ m (sumsetZ m X Hi) + cardZ m (sumsetZ m Y Hi) ≤ cardZ m XY + cardZ m Hi :=
                    ih (cardZ m XY + cardZ m X) (by omega) m hm X Y (Nat.le_refl _) hX1 hY1
                  have hX_le_XHi : cardZ m X ≤ cardZ m (sumsetZ m X Hi) :=
                    cardZ_le_of_sub (fun x hxm hx => (inZ_sumsetZ_iff hm X Hi x).mpr ⟨x, hxm, 0, hm, hx, stabZ_zero hm XY, by simp⟩)
                  have hY_le_YHi : cardZ m Y ≤ cardZ m (sumsetZ m Y Hi) :=
                    cardZ_le_of_sub (fun y hym hy => (inZ_sumsetZ_iff hm Y Hi y).mpr ⟨y, hym, 0, hm, hy, stabZ_zero hm XY, by simp⟩)
                  -- Eq (1): |U + H| + |X + Hi| + |Y + Hi| < |U + Hi| + qH!
                  have hEq1 : cardZ m (sumsetZ m U H) + cardZ m (sumsetZ m X Hi) + cardZ m (sumsetZ m Y Hi) <
                      cardZ m (sumsetZ m U Hi) + qH := by
                    have h1 : cardZ m I + cardZ m (sumsetZ m U H) ≤ cardZ m C + cardZ m H := hCconv.2
                    omega
                  -- Eq (2): |U + Hi| ≤ |U + H| (since Hi ≤ H), so |X + Hi| + |Y + Hi| < qH;
                  -- since qHi divides |X + Hi|, |Y + Hi|, and qH, |X + Hi| + |Y + Hi| + qHi ≤ qH!
                  have hUHi_le_UH : cardZ m (sumsetZ m U Hi) ≤ cardZ m (sumsetZ m U H) := by
                    apply cardZ_le_of_sub; intro z _ hz
                    rcases (inZ_sumsetZ_iff hm U Hi z).mp hz with ⟨u, hum, g, hgm, hUu, hgHi, hug⟩
                    exact (inZ_sumsetZ_iff hm U H z).mpr ⟨u, hum, g, hgm, hUu, hHi_sub_H g hgm hgHi, hug⟩
                  have hqHi_dvd_qH : qHi ∣ qH := by
                    have hdiv_d : dH ∣ dHi := by
                      by_cases hEq : dHi = m
                      · rw [hEq]; exact ⟨qH, hdHqHm.symm⟩
                      · have hdHi_lt : dHi < m := by
                          have : dHi * 1 ≤ dHi * qHi := Nat.mul_le_mul_left dHi hqHi1; omega
                        exact (hHiff dHi hdHi_lt).mp
                          (hHi_sub_H dHi hdHi_lt ((hHiiff dHi hdHi_lt).mpr (Nat.dvd_refl dHi)))
                    rcases hdiv_d with ⟨r, hr⟩
                    refine ⟨r, ?_⟩
                    have hmul : dH * qH = dH * (r * qHi) := by
                      rw [hdHqHm, ← hdHiqHim, hr, Nat.mul_assoc]
                    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < dH) hmul
                    rw [this, Nat.mul_comm]
                  have hEq2 : cardZ m X + cardZ m Y + cardZ m Hi ≤ qH := by
                    have hXdiv : qHi ∣ cardZ m (sumsetZ m X Hi) :=
                      ⟨_, (cardZ_add_subgroup_eq_mul_proj hdHi1 hqHi1 hdHiqHim Hi hHiiff X).1⟩
                    have hYdiv : qHi ∣ cardZ m (sumsetZ m Y Hi) :=
                      ⟨_, (cardZ_add_subgroup_eq_mul_proj hdHi1 hqHi1 hdHiqHim Hi hHiiff Y).1⟩
                    rcases hXdiv with ⟨kx, hkx⟩
                    rcases hYdiv with ⟨ky, hky⟩
                    rcases hqHi_dvd_qH with ⟨kh, hkh⟩
                    have hlt_k : kx + ky < kh := by
                      have h1 : qHi * (kx + ky) < qHi * kh := by rw [Nat.mul_add, ← hkx, ← hky, ← hkh]; omega
                      exact Nat.lt_of_mul_lt_mul_left h1
                    have hle_mul : qHi * (kx + ky + 1) ≤ qHi * kh := Nat.mul_le_mul_left qHi hlt_k
                    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, ← hkx, ← hky, ← hkh] at hle_mul
                    omega
                  have hXY_def : cardZ m XY = cardZ m (sumsetZ m X Y) := rfl
                  have hHi_def : cardZ m Hi = cardZ m (stabZ m (sumsetZ m X Y)) := rfl
                  exact ⟨hHi_sub_H, hEq1, hEq2, hCi_le_AB, by omega⟩
                -- Apply hDeVos_block to (A1, B1)!
                have hA1_pos : 1 ≤ cardZ m A1 :=
                  (cardZ_pos_iff A1).mpr ⟨a1, ha1m, by
                    rw [inZ_interZ, hAa1, Bool.true_and]; simp [inZ, coset, Nat.mod_eq_of_lt ha1m]⟩
                have hB1_pos : 1 ≤ cardZ m B1 :=
                  (cardZ_pos_iff B1).mpr ⟨b1, hb1m, by
                    rw [inZ_interZ, hBb1, Bool.true_and]; simp [inZ, coset, Nat.mod_eq_of_lt hb1m]⟩
                have hA1B1_cos : ∀ z < m, inZ m (sumsetZ m A1 B1) z = true → inZ m (coset (a1 + b1)) z = true := by
                  intro z hzm hz
                  rcases (inZ_sumsetZ_iff hm A1 B1 z).mp hz with ⟨x, hxm, y, hym, hAx, hBy, hxy⟩
                  have hx' := (Bool.and_eq_true_iff.mp hAx).2
                  have hy' := (Bool.and_eq_true_iff.mp hBy).2
                  have hdvd : dH ∣ m := ⟨qH, hdHqHm.symm⟩
                  simp only [inZ, coset, Nat.mod_eq_of_lt hxm, Nat.mod_eq_of_lt hym, Nat.mod_eq_of_lt hzm,
                      decide_eq_true_eq] at hx' hy' ⊢
                  have h1 := congrArg (· % dH) hxy
                  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hx', hy', ← Nat.add_mod] at h1
                  exact h1.symm
                have hB1_res := hDeVos_block A1 B1
                  (fun _ _ hx => (Bool.and_eq_true_iff.mp hx).1)
                  (fun _ _ hy => (Bool.and_eq_true_iff.mp hy).1)
                  hA1B1_cos hA1_pos hB1_pos
                let H1 := stabZ m (sumsetZ m A1 B1)
                have hEq1_B1 : cardZ m (sumsetZ m U H) + cardZ m (sumsetZ m A1 H1) + cardZ m (sumsetZ m B1 H1) <
                    cardZ m (sumsetZ m U H1) + qH := hB1_res.2.1
                -- Step C: Show B2 ≠ ∅ (else |(U+H)\(U+H1)| ≥ |(a1+H)\(A1+H1)| = qH - |A1+H1|, contradicting Eq 1)!
                have hB2_pos : 1 ≤ cardZ m B2 := by
                  by_cases hpos2 : 1 ≤ cardZ m B2
                  · exact hpos2
                  · exfalso
                    have hB2_0 : ∀ x < m, inZ m B2 x = false := by
                      intro x hxm; cases h : inZ m B2 x
                      · rfl
                      · exfalso; have := (cardZ_pos_iff B2).mpr ⟨x, hxm, h⟩; omega
                    -- On coset a1, U ∩ coset(a1) = A1, so (U + H1) ∩ coset(a1) = A1 + H1!
                    have hcos_sub : ∀ x < m, inZ m (diffZ (coset a1) (sumsetZ m A1 H1)) x = true →
                        inZ m (diffZ (sumsetZ m U H) (sumsetZ m U H1)) x = true := by
                      intro x hxm hx
                      have hx' := Bool.and_eq_true_iff.mp hx
                      have hUH : inZ m (sumsetZ m U H) x = true := by
                        rcases (hcoset_iff a1 x hxm).mp hx'.1 with ⟨h, hhm, hHh, heq⟩
                        exact (inZ_sumsetZ_iff hm U H x).mpr ⟨a1, ha1m, h, hhm, by dsimp only [U]; rw [inZ_unionZ, hAa1]; rfl, hHh, heq⟩
                      have hnotUH1 : inZ m (sumsetZ m U H1) x = false := by
                        cases h : inZ m (sumsetZ m U H1) x
                        · rfl
                        · exfalso
                          rcases (inZ_sumsetZ_iff hm U H1 x).mp h with ⟨u, hum, g, hgm, hUu, hgH1, hug⟩
                          have hgH := hB1_res.1 g hgm hgH1
                          -- Since u + g = x ∈ coset a1 and g ∈ H, u ∈ coset a1!
                          have hu_cos : inZ m (coset a1) u = true := by
                            rcases (hcoset_iff a1 x hxm).mp hx'.1 with ⟨hxH, hhxm, hHhx, heq⟩
                            rw [hcoset_iff a1 u hum]
                            refine ⟨(hxH + modNeg m g) % m, Nat.mod_lt _ hm,
                              by rw [inZ_mod]; exact stabZ_add hm C hHhx (stabZ_neg hm C hgH), ?_⟩
                            have h1 : (a1 + (hxH + modNeg m g) % m) % m = ((a1 + hxH) + modNeg m g) % m := by
                              rw [Nat.add_mod a1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
                            rw [h1, Nat.add_mod (a1 + hxH), heq, ← hug, ← Nat.add_mod, add_modNeg_cancel_right hm]
                          have huA1 : inZ m A1 u = true := by
                            rw [inZ_interZ, hu_cos, Bool.and_true]
                            rcases Bool.or_eq_true_iff.mp hUu with hAu | hBu
                            · exact hAu
                            · exfalso
                              have hBu' : inZ m B' u = true := hBu
                              have hB2u : inZ m B2 u = true := by dsimp only [B2]; rw [inZ_interZ, hBu', hu_cos]; rfl
                              rw [hB2_0 u hum] at hB2u; exact Bool.noConfusion hB2u
                          have hxA1H1 : inZ m (sumsetZ m A1 H1) x = true :=
                            (inZ_sumsetZ_iff hm A1 H1 x).mpr ⟨u, hum, g, hgm, huA1, hgH1, hug⟩
                          have hfalse : inZ m (sumsetZ m A1 H1) x = false :=
                            of_not_eq_true (by simpa [inZ] using hx'.2)
                          rw [hxA1H1] at hfalse; exact Bool.noConfusion hfalse
                      simp [inZ_diffZ, hUH, hnotUH1]
                    have hA1H1_sub : ∀ x < m, inZ m (sumsetZ m A1 H1) x = true → inZ m (coset a1) x = true := by
                      intro x hxm hx
                      rcases (inZ_sumsetZ_iff hm A1 H1 x).mp hx with ⟨u, hum, g, hgm, hA1u, hgH1, hug⟩
                      have hu_cos := (Bool.and_eq_true_iff.mp hA1u).2
                      rcases (hcoset_iff a1 u hum).mp hu_cos with ⟨h, hhm, hHh, heq⟩
                      rw [hcoset_iff a1 x hxm]
                      refine ⟨(h + g) % m, Nat.mod_lt _ hm,
                        by rw [inZ_mod]; exact stabZ_add hm C hHh (hB1_res.1 g hgm hgH1), ?_⟩
                      have h1 : (a1 + (h + g) % m) % m = ((a1 + h) % m + g) % m := by
                        rw [Nat.add_mod a1, Nat.mod_mod, ← Nat.add_mod,
                            Nat.add_mod ((a1 + h) % m), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
                      rw [h1, heq, Nat.add_mod (u % m), Nat.mod_mod, ← Nat.add_mod, hug]
                    have hUH1_sub : ∀ x < m, inZ m (sumsetZ m U H1) x = true → inZ m (sumsetZ m U H) x = true := by
                      intro x _ hx
                      rcases (inZ_sumsetZ_iff hm U H1 x).mp hx with ⟨u, hum, g, hgm, hUu, hgH1, hug⟩
                      exact (inZ_sumsetZ_iff hm U H x).mpr ⟨u, hum, g, hgm, hUu, hB1_res.1 g hgm hgH1, hug⟩
                    have hdiff1 := cardZ_diff m (coset a1) (sumsetZ m A1 H1)
                    have hint1 : cardZ m (interZ (coset a1) (sumsetZ m A1 H1)) = cardZ m (sumsetZ m A1 H1) :=
                      cardZ_congr (fun x hxm => by
                        rw [inZ_interZ]; cases h : inZ m (sumsetZ m A1 H1) x <;> simp [h, hA1H1_sub x hxm])
                    have hdiff2 := cardZ_diff m (sumsetZ m U H) (sumsetZ m U H1)
                    have hint2 : cardZ m (interZ (sumsetZ m U H) (sumsetZ m U H1)) = cardZ m (sumsetZ m U H1) :=
                      cardZ_congr (fun x hxm => by
                        rw [inZ_interZ]; cases h : inZ m (sumsetZ m U H1) x <;> simp [h, hUH1_sub x hxm])
                    have hle := cardZ_le_of_sub hcos_sub
                    rw [hcoset_card a1, hint1] at hdiff1
                    rw [hint2] at hdiff2
                    omega
                -- Step D: Symmetrically show A2 ≠ ∅!
                have hA2_pos : 1 ≤ cardZ m A2 := by
                  by_cases hpos2 : 1 ≤ cardZ m A2
                  · exact hpos2
                  · exfalso
                    have hA2_0 : ∀ x < m, inZ m A2 x = false := by
                      intro x hxm; cases h : inZ m A2 x
                      · rfl
                      · exfalso; have := (cardZ_pos_iff A2).mpr ⟨x, hxm, h⟩; omega
                    have hcos_sub : ∀ x < m, inZ m (diffZ (coset b1) (sumsetZ m B1 H1)) x = true →
                        inZ m (diffZ (sumsetZ m U H) (sumsetZ m U H1)) x = true := by
                      intro x hxm hx
                      have hx' := Bool.and_eq_true_iff.mp hx
                      have hUH : inZ m (sumsetZ m U H) x = true := by
                        rcases (hcoset_iff b1 x hxm).mp hx'.1 with ⟨h, hhm, hHh, heq⟩
                        exact (inZ_sumsetZ_iff hm U H x).mpr ⟨b1, hb1m, h, hhm, by dsimp only [U]; rw [inZ_unionZ, hBb1, Bool.or_true], hHh, heq⟩
                      have hnotUH1 : inZ m (sumsetZ m U H1) x = false := by
                        cases h : inZ m (sumsetZ m U H1) x
                        · rfl
                        · exfalso
                          rcases (inZ_sumsetZ_iff hm U H1 x).mp h with ⟨u, hum, g, hgm, hUu, hgH1, hug⟩
                          have hgH := hB1_res.1 g hgm hgH1
                          have hu_cos : inZ m (coset b1) u = true := by
                            rcases (hcoset_iff b1 x hxm).mp hx'.1 with ⟨hxH, hhxm, hHhx, heq⟩
                            rw [hcoset_iff b1 u hum]
                            refine ⟨(hxH + modNeg m g) % m, Nat.mod_lt _ hm,
                              by rw [inZ_mod]; exact stabZ_add hm C hHhx (stabZ_neg hm C hgH), ?_⟩
                            have h1 : (b1 + (hxH + modNeg m g) % m) % m = ((b1 + hxH) + modNeg m g) % m := by
                              rw [Nat.add_mod b1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
                            rw [h1, Nat.add_mod (b1 + hxH), heq, ← hug, ← Nat.add_mod, add_modNeg_cancel_right hm]
                          have huB1 : inZ m B1 u = true := by
                            rw [inZ_interZ, hu_cos, Bool.and_true]
                            rcases Bool.or_eq_true_iff.mp hUu with hAu | hBu
                            · exfalso
                              have hAu' : inZ m A u = true := hAu
                              have hA2u : inZ m A2 u = true := by dsimp only [A2]; rw [inZ_interZ, hAu', hu_cos]; rfl
                              rw [hA2_0 u hum] at hA2u; exact Bool.noConfusion hA2u
                            · exact hBu
                          have hxB1H1 : inZ m (sumsetZ m B1 H1) x = true :=
                            (inZ_sumsetZ_iff hm B1 H1 x).mpr ⟨u, hum, g, hgm, huB1, hgH1, hug⟩
                          have hfalse : inZ m (sumsetZ m B1 H1) x = false :=
                            of_not_eq_true (by simpa [inZ] using hx'.2)
                          rw [hxB1H1] at hfalse; exact Bool.noConfusion hfalse
                      simp [inZ_diffZ, hUH, hnotUH1]
                    have hB1H1_sub : ∀ x < m, inZ m (sumsetZ m B1 H1) x = true → inZ m (coset b1) x = true := by
                      intro x hxm hx
                      rcases (inZ_sumsetZ_iff hm B1 H1 x).mp hx with ⟨u, hum, g, hgm, hB1u, hgH1, hug⟩
                      have hu_cos := (Bool.and_eq_true_iff.mp hB1u).2
                      rcases (hcoset_iff b1 u hum).mp hu_cos with ⟨h, hhm, hHh, heq⟩
                      rw [hcoset_iff b1 x hxm]
                      refine ⟨(h + g) % m, Nat.mod_lt _ hm,
                        by rw [inZ_mod]; exact stabZ_add hm C hHh (hB1_res.1 g hgm hgH1), ?_⟩
                      have h1 : (b1 + (h + g) % m) % m = ((b1 + h) % m + g) % m := by
                        rw [Nat.add_mod b1, Nat.mod_mod, ← Nat.add_mod,
                            Nat.add_mod ((b1 + h) % m), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
                      rw [h1, heq, Nat.add_mod (u % m), Nat.mod_mod, ← Nat.add_mod, hug]
                    have hUH1_sub : ∀ x < m, inZ m (sumsetZ m U H1) x = true → inZ m (sumsetZ m U H) x = true := by
                      intro x _ hx
                      rcases (inZ_sumsetZ_iff hm U H1 x).mp hx with ⟨u, hum, g, hgm, hUu, hgH1, hug⟩
                      exact (inZ_sumsetZ_iff hm U H x).mpr ⟨u, hum, g, hgm, hUu, hB1_res.1 g hgm hgH1, hug⟩
                    have hdiff1 := cardZ_diff m (coset b1) (sumsetZ m B1 H1)
                    have hint1 : cardZ m (interZ (coset b1) (sumsetZ m B1 H1)) = cardZ m (sumsetZ m B1 H1) :=
                      cardZ_congr (fun x hxm => by
                        rw [inZ_interZ]; cases h : inZ m (sumsetZ m B1 H1) x <;> simp [h, hB1H1_sub x hxm])
                    have hdiff2 := cardZ_diff m (sumsetZ m U H) (sumsetZ m U H1)
                    have hint2 : cardZ m (interZ (sumsetZ m U H) (sumsetZ m U H1)) = cardZ m (sumsetZ m U H1) :=
                      cardZ_congr (fun x hxm => by
                        rw [inZ_interZ]; cases h : inZ m (sumsetZ m U H1) x <;> simp [h, hUH1_sub x hxm])
                    have hle := cardZ_le_of_sub hcos_sub
                    rw [hcoset_card b1, hint1] at hdiff1
                    rw [hint2] at hdiff2
                    omega
                -- Step E: Show a1 % dH ≠ b1 % dH (i.e. coset a1 ≠ coset b1)!
                have hcos_ne : a1 % dH ≠ b1 % dH := by
                  intro hEq_ab
                  -- Then on coset a1 = coset b1, U ∩ coset(a1) = A1 ∪ B1,
                  -- so |(U+H)\(U+H1)| ≥ |(a1+H)\((A1+H1) ∪ (B1+H1))| ≥ qH - |A1+H1| - |B1+H1|, contradicting Eq 1!
                  have hcos_sub : ∀ x < m,
                      inZ m (diffZ (coset a1) (unionZ (sumsetZ m A1 H1) (sumsetZ m B1 H1))) x = true →
                      inZ m (diffZ (sumsetZ m U H) (sumsetZ m U H1)) x = true := by
                    intro x hxm hx
                    have hx' := Bool.and_eq_true_iff.mp hx
                    have hUH : inZ m (sumsetZ m U H) x = true := by
                      rcases (hcoset_iff a1 x hxm).mp hx'.1 with ⟨h, hhm, hHh, heq⟩
                      exact (inZ_sumsetZ_iff hm U H x).mpr ⟨a1, ha1m, h, hhm, by dsimp only [U]; rw [inZ_unionZ, hAa1]; rfl, hHh, heq⟩
                    have hnotUH1 : inZ m (sumsetZ m U H1) x = false := by
                      cases h : inZ m (sumsetZ m U H1) x
                      · rfl
                      · exfalso
                        rcases (inZ_sumsetZ_iff hm U H1 x).mp h with ⟨u, hum, g, hgm, hUu, hgH1, hug⟩
                        have hgH := hB1_res.1 g hgm hgH1
                        have hu_cos : inZ m (coset a1) u = true := by
                          rcases (hcoset_iff a1 x hxm).mp hx'.1 with ⟨hxH, hhxm, hHhx, heq⟩
                          rw [hcoset_iff a1 u hum]
                          refine ⟨(hxH + modNeg m g) % m, Nat.mod_lt _ hm,
                            by rw [inZ_mod]; exact stabZ_add hm C hHhx (stabZ_neg hm C hgH), ?_⟩
                          have h1 : (a1 + (hxH + modNeg m g) % m) % m = ((a1 + hxH) + modNeg m g) % m := by
                            rw [Nat.add_mod a1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
                          rw [h1, Nat.add_mod (a1 + hxH), heq, ← hug, ← Nat.add_mod, add_modNeg_cancel_right hm]
                        have hu_cos_b : inZ m (coset b1) u = true := by
                          simpa [inZ, coset, hEq_ab] using hu_cos
                        have hnot_uni : inZ m (unionZ (sumsetZ m A1 H1) (sumsetZ m B1 H1)) x = false :=
                          of_not_eq_true (by simpa [inZ] using hx'.2)
                        rcases Bool.or_eq_true_iff.mp hUu with hAu | hBu
                        · have hAu' : inZ m A u = true := hAu
                          have hx1 : inZ m (sumsetZ m A1 H1) x = true :=
                            (inZ_sumsetZ_iff hm A1 H1 x).mpr ⟨u, hum, g, hgm, by dsimp only [A1]; rw [inZ_interZ, hAu', hu_cos]; rfl, hgH1, hug⟩
                          rw [inZ_unionZ, hx1] at hnot_uni; exact Bool.noConfusion hnot_uni
                        · have hBu' : inZ m B' u = true := hBu
                          have hx2 : inZ m (sumsetZ m B1 H1) x = true :=
                            (inZ_sumsetZ_iff hm B1 H1 x).mpr ⟨u, hum, g, hgm, by dsimp only [B1]; rw [inZ_interZ, hBu', hu_cos_b]; rfl, hgH1, hug⟩
                          rw [inZ_unionZ, hx2, Bool.or_true] at hnot_uni; exact Bool.noConfusion hnot_uni
                    simp [inZ_diffZ, hUH, hnotUH1]
                  have hUH1_sub : ∀ x < m, inZ m (sumsetZ m U H1) x = true → inZ m (sumsetZ m U H) x = true := by
                    intro x _ hx
                    rcases (inZ_sumsetZ_iff hm U H1 x).mp hx with ⟨u, hum, g, hgm, hUu, hgH1, hug⟩
                    exact (inZ_sumsetZ_iff hm U H x).mpr ⟨u, hum, g, hgm, hUu, hB1_res.1 g hgm hgH1, hug⟩
                  have hdiff1 := cardZ_diff m (coset a1) (unionZ (sumsetZ m A1 H1) (sumsetZ m B1 H1))
                  have hinter_le : cardZ m (interZ (coset a1) (unionZ (sumsetZ m A1 H1) (sumsetZ m B1 H1))) ≤
                      cardZ m (sumsetZ m A1 H1) + cardZ m (sumsetZ m B1 H1) := by
                    have h1 := cardZ_le_of_sub (m := m)
                      (A := interZ (coset a1) (unionZ (sumsetZ m A1 H1) (sumsetZ m B1 H1)))
                      (B := unionZ (sumsetZ m A1 H1) (sumsetZ m B1 H1)) (fun _ _ hx => (Bool.and_eq_true_iff.mp hx).2)
                    have h2 := cardZ_union_inter m (sumsetZ m A1 H1) (sumsetZ m B1 H1)
                    omega
                  have hdiff2 := cardZ_diff m (sumsetZ m U H) (sumsetZ m U H1)
                  have hint2 : cardZ m (interZ (sumsetZ m U H) (sumsetZ m U H1)) = cardZ m (sumsetZ m U H1) :=
                    cardZ_congr (fun x hxm => by
                      rw [inZ_interZ]; cases h : inZ m (sumsetZ m U H1) x <;> simp [h, hUH1_sub x hxm])
                  have hle := cardZ_le_of_sub hcos_sub
                  rw [hcoset_card a1] at hdiff1
                  rw [hint2] at hdiff2
                  omega
                -- Step F: Apply hDeVos_block to (A2, B2) too!
                have hA2B2_cos : ∀ z < m, inZ m (sumsetZ m A2 B2) z = true → inZ m (coset (a1 + b1)) z = true := by
                  intro z hzm hz
                  rcases (inZ_sumsetZ_iff hm A2 B2 z).mp hz with ⟨x, hxm, y, hym, hAx, hBy, hxy⟩
                  have hx' := (Bool.and_eq_true_iff.mp hAx).2
                  have hy' := (Bool.and_eq_true_iff.mp hBy).2
                  have hdvd : dH ∣ m := ⟨qH, hdHqHm.symm⟩
                  simp only [inZ, coset, Nat.mod_eq_of_lt hxm, Nat.mod_eq_of_lt hym, Nat.mod_eq_of_lt hzm,
                      decide_eq_true_eq] at hx' hy' ⊢
                  have h1 := congrArg (· % dH) hxy
                  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hx', hy',
                      Nat.add_comm (b1 % dH), ← Nat.add_mod] at h1
                  exact h1.symm
                have hB2_res := hDeVos_block A2 B2
                  (fun _ _ hx => (Bool.and_eq_true_iff.mp hx).1)
                  (fun _ _ hy => (Bool.and_eq_true_iff.mp hy).1)
                  hA2B2_cos hA2_pos hB2_pos
                -- Step G: S = (a1 + H) \ (A1 ∪ B2), T = (b1 + H) \ (A2 ∪ B1) are disjoint subsets of (U + H) \ U!
                let S := diffZ (coset a1) (unionZ A1 B2)
                let T := diffZ (coset b1) (unionZ A2 B1)
                have hST_disj : ∀ x < m, inZ m S x = true → inZ m T x = false := by
                  intro x hxm hx
                  have h1 := (Bool.and_eq_true_iff.mp hx).1
                  simp only [coset, Nat.mod_eq_of_lt hxm, decide_eq_true_eq] at h1
                  dsimp only [T]; rw [inZ_diffZ]
                  have hne : x % dH ≠ b1 % dH := by rw [h1]; exact hcos_ne
                  have hcf : inZ m (coset b1) x = false := by
                    simp only [inZ, coset, Nat.mod_eq_of_lt hxm, decide_eq_false_iff_not]; exact hne
                  rw [hcf]; rfl
                have hST_sub : ∀ x < m, inZ m (unionZ S T) x = true → inZ m (diffZ (sumsetZ m U H) U) x = true := by
                  intro x hxm hx
                  rw [inZ_diffZ]
                  rcases Bool.or_eq_true_iff.mp hx with hSx | hTx
                  · have hS' := Bool.and_eq_true_iff.mp hSx
                    have hUH : inZ m (sumsetZ m U H) x = true := by
                      rcases (hcoset_iff a1 x hxm).mp hS'.1 with ⟨h, hhm, hHh, heq⟩
                      exact (inZ_sumsetZ_iff hm U H x).mpr ⟨a1, ha1m, h, hhm, by dsimp only [U]; rw [inZ_unionZ, hAa1]; rfl, hHh, heq⟩
                    have hnotU : inZ m U x = false := by
                      cases h : inZ m U x
                      · rfl
                      · exfalso
                        have hnot_u : inZ m (unionZ A1 B2) x = false :=
                          of_not_eq_true (by simpa [inZ] using hS'.2)
                        rcases Bool.or_eq_true_iff.mp h with hAx | hBx
                        · have h1 : inZ m A1 x = true := by dsimp only [A1]; rw [inZ_interZ]; exact Bool.and_eq_true_iff.mpr ⟨hAx, hS'.1⟩
                          rw [inZ_unionZ, h1] at hnot_u; exact Bool.noConfusion hnot_u
                        · have h1 : inZ m B2 x = true := by dsimp only [B2]; rw [inZ_interZ]; exact Bool.and_eq_true_iff.mpr ⟨hBx, hS'.1⟩
                          rw [inZ_unionZ, h1, Bool.or_true] at hnot_u; exact Bool.noConfusion hnot_u
                    simp [hUH, hnotU]
                  · have hT' := Bool.and_eq_true_iff.mp hTx
                    have hUH : inZ m (sumsetZ m U H) x = true := by
                      rcases (hcoset_iff b1 x hxm).mp hT'.1 with ⟨h, hhm, hHh, heq⟩
                      exact (inZ_sumsetZ_iff hm U H x).mpr ⟨b1, hb1m, h, hhm, by dsimp only [U]; rw [inZ_unionZ, hBb1, Bool.or_true], hHh, heq⟩
                    have hnotU : inZ m U x = false := by
                      cases h : inZ m U x
                      · rfl
                      · exfalso
                        have hnot_u : inZ m (unionZ A2 B1) x = false :=
                          of_not_eq_true (by simpa [inZ] using hT'.2)
                        rcases Bool.or_eq_true_iff.mp h with hAx | hBx
                        · have h1 : inZ m A2 x = true := by dsimp only [A2]; rw [inZ_interZ]; exact Bool.and_eq_true_iff.mpr ⟨hAx, hT'.1⟩
                          rw [inZ_unionZ, h1] at hnot_u; exact Bool.noConfusion hnot_u
                        · have h1 : inZ m B1 x = true := by dsimp only [B1]; rw [inZ_interZ]; exact Bool.and_eq_true_iff.mpr ⟨hBx, hT'.1⟩
                          rw [inZ_unionZ, h1, Bool.or_true] at hnot_u; exact Bool.noConfusion hnot_u
                    simp [hUH, hnotU]
                have hUH_ge : cardZ m S + cardZ m T + cardZ m U ≤ cardZ m (sumsetZ m U H) := by
                  have hST_card : cardZ m (unionZ S T) = cardZ m S + cardZ m T := by
                    unfold cardZ
                    exact filter_len_split_disjoint (List.range m) (inZ m S) (inZ m T)
                      (fun x hx => hST_disj x (List.mem_range.mp hx))
                  have hle := cardZ_le_of_sub hST_sub
                  have hdiff := cardZ_diff m (sumsetZ m U H) U
                  have hU_sub : ∀ x < m, inZ m U x = true → inZ m (sumsetZ m U H) x = true :=
                    fun x hxm hx => (inZ_sumsetZ_iff hm U H x).mpr ⟨x, hxm, 0, hm, hx, stabZ_zero hm C, by simp⟩
                  have hint : cardZ m (interZ (sumsetZ m U H) U) = cardZ m U :=
                    cardZ_congr (fun x hxm => by
                      rw [inZ_interZ]; cases h : inZ m U x <;> simp [h, hU_sub x hxm])
                  omega
                -- Covering bounds: qH ≤ |S| + |A1| + |B2| and qH ≤ |T| + |A2| + |B1|!
                have hcovS : qH ≤ cardZ m S + cardZ m A1 + cardZ m B2 := by
                  have hd : cardZ m S + cardZ m (interZ (coset a1) (unionZ A1 B2)) = cardZ m (coset a1) :=
                    cardZ_diff m (coset a1) (unionZ A1 B2)
                  have hi : cardZ m (interZ (coset a1) (unionZ A1 B2)) ≤ cardZ m A1 + cardZ m B2 := by
                    have h1 := cardZ_le_of_sub (m := m) (A := interZ (coset a1) (unionZ A1 B2)) (B := unionZ A1 B2)
                      (fun _ _ hx => (Bool.and_eq_true_iff.mp hx).2)
                    have h2 := cardZ_union_inter m A1 B2
                    omega
                  rw [hcoset_card a1] at hd; omega
                have hcovT : qH ≤ cardZ m T + cardZ m A2 + cardZ m B1 := by
                  have hd : cardZ m T + cardZ m (interZ (coset b1) (unionZ A2 B1)) = cardZ m (coset b1) :=
                    cardZ_diff m (coset b1) (unionZ A2 B1)
                  have hi : cardZ m (interZ (coset b1) (unionZ A2 B1)) ≤ cardZ m A2 + cardZ m B1 := by
                    have h1 := cardZ_le_of_sub (m := m) (A := interZ (coset b1) (unionZ A2 B1)) (B := unionZ A2 B1)
                      (fun _ _ hx => (Bool.and_eq_true_iff.mp hx).2)
                    have h2 := cardZ_union_inter m A2 B1
                    omega
                  rw [hcoset_card b1] at hd; omega
                -- FINAL 1-LINE CONTRADICTION FROM DEVOS EQ (2) + EQ (3) FOR i = 1, 2!!
                have hEq2_1 := hB1_res.2.2.1
                have hCi1   := hB1_res.2.2.2.1
                have hIH1   := hB1_res.2.2.2.2
                have hEq2_2 := hB2_res.2.2.1
                have hCi2   := hB2_res.2.2.2.1
                have hIH2   := hB2_res.2.2.2.2
                have hconvC : cardZ m I + cardZ m (sumsetZ m U H) ≤ cardZ m C + qH := by
                  rw [← hHq]; exact hCconv.2
                omega
        exact hdescent (cardZ m (stabZ m (sumsetZ m I U))) (sumsetZ m I U) (Nat.le_refl _) hC0_conv

/-! ## Section 5: Freiman's (1959) `3k - 4` Theorem over `ℤ` -/

/-- Sumset cardinality lower bound in `Nat`: if `U, V ⊆ Nat` are nonempty `Nodup` lists
    and every `u + v` (`u ∈ U, v ∈ V`) lies in `W`, then `|U| + |V| - 1 ≤ |W|`. -/
theorem nat_sumset_card_ge (U V W : List Nat) (hUnd : U.Nodup) (hVnd : V.Nodup)
    (hUne : 1 ≤ U.length) (hVne : 1 ≤ V.length)
    (hcov : ∀ u ∈ U, ∀ v ∈ V, u + v ∈ W) :
    U.length + V.length - 1 ≤ W.length := by
  -- Find min(U) and max(V)! Wait: min(U) + V (|V| elements) and (U \ {min U}) + max(V) (|U| - 1 elements)
  -- are strictly disjoint because every u > min U satisfies u + max V > min U + max V ≥ min U + v!
  have hex_min : ∀ (l : List Nat), 1 ≤ l.length → ∃ u₀ ∈ l, ∀ u ∈ l, u₀ ≤ u := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons a t ih =>
      intro _
      cases t with
      | nil => exact ⟨a, List.mem_cons_self .., fun u hu => by rcases List.mem_singleton.mp hu with rfl; exact Nat.le_refl _⟩
      | cons b bs =>
        rcases ih (by simp) with ⟨m0, hm0, hle⟩
        by_cases ham : a ≤ m0
        · refine ⟨a, List.mem_cons_self .., fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hut
          · exact Nat.le_refl _
          · exact Nat.le_trans ham (hle u hut)
        · refine ⟨m0, List.mem_cons_of_mem a hm0, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hut
          · omega
          · exact hle u hut
  have hex_max : ∀ (l : List Nat), 1 ≤ l.length → ∃ v₁ ∈ l, ∀ v ∈ l, v ≤ v₁ := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons a t ih =>
      intro _
      cases t with
      | nil => exact ⟨a, List.mem_cons_self .., fun v hv => by rcases List.mem_singleton.mp hv with rfl; exact Nat.le_refl _⟩
      | cons b bs =>
        rcases ih (by simp) with ⟨m1, hm1, hge⟩
        by_cases hma : m1 ≤ a
        · refine ⟨a, List.mem_cons_self .., fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hvt
          · exact Nat.le_refl _
          · exact Nat.le_trans (hge v hvt) hma
        · refine ⟨m1, List.mem_cons_of_mem a hm1, fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hvt
          · omega
          · exact hge v hvt
  rcases hex_min U hUne with ⟨u0, hu0, hu0_min⟩
  rcases hex_max V hVne with ⟨v1, hv1, hv1_max⟩
  let L1 := V.map (fun v => u0 + v)
  let U' := U.erase u0
  let L2 := U'.map (fun u => u + v1)
  have hL1nd : L1.Nodup := nodup_map_on (fun _ _ _ _ h => by omega) hVnd
  have hU'nd : U'.Nodup := (List.nodup_cons.mp ((List.perm_cons_erase hu0).nodup_iff.mp hUnd)).2
  have hL2nd : L2.Nodup := nodup_map_on (fun _ _ _ _ h => by omega) hU'nd
  have hU'len : U'.length = U.length - 1 := by
    have := (List.perm_cons_erase hu0).length_eq
    simp only [List.length_cons] at this; dsimp only [U']; omega
  have hdisj : ∀ x ∈ L1, ∀ y ∈ L2, x ≠ y := by
    intro x hx y hy heq; subst heq
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    rcases List.mem_map.mp hy with ⟨u, hu, heq2⟩
    have hu_in_U : u ∈ U := (List.perm_cons_erase hu0).symm.subset (List.mem_cons_of_mem u0 hu)
    have hu_ne : u ≠ u0 := fun h => by
      have h1 := (List.nodup_cons.mp ((List.perm_cons_erase hu0).nodup_iff.mp hUnd)).1
      rw [h] at hu; exact h1 hu
    have h1 := hu0_min u hu_in_U
    have h2 := hv1_max v hv
    omega
  have hnd : (L1 ++ L2).Nodup := List.nodup_append.mpr ⟨hL1nd, hL2nd, hdisj⟩
  have hsub : ∀ z ∈ L1 ++ L2, z ∈ W := by
    intro z hz
    rcases List.mem_append.mp hz with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨v, hv, rfl⟩; exact hcov u0 hu0 v hv
    · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩
      exact hcov u ((List.perm_cons_erase hu0).symm.subset (List.mem_cons_of_mem u0 hu)) v1 hv1
  have hle := length_le_of_nodup_subset hnd hsub
  simp only [List.length_append, L1, L2, List.length_map, hU'len] at hle
  omega

/-- Greatest common divisor of a list of natural numbers. -/
def listGcd : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.gcd x (listGcd xs)

theorem listGcd_dvd_mem {l : List Nat} {x : Nat} (hx : x ∈ l) : listGcd l ∣ x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [listGcd]
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact Nat.gcd_dvd_left _ (listGcd t)
    · exact Nat.dvd_trans (Nat.gcd_dvd_right a (listGcd t)) (ih hxt)

theorem dvd_listGcd_of_all {d : Nat} {l : List Nat} (h : ∀ x ∈ l, d ∣ x) : d ∣ listGcd l := by
  induction l with
  | nil => exact Nat.dvd_zero d
  | cons a t ih =>
    simp only [listGcd]
    exact Nat.dvd_gcd (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- **Normalized `Nat` core of Freiman's (1959) `3k - 4` Theorem**:
    If `A ⊆ Nat` is a `Nodup` list of length `k ≥ 2` with `0 ∈ A`, `m ∈ A` (`∀ a ∈ A, a ≤ m`),
    `listGcd A = 1`, and `S` covers `A + A` with `|S| ≤ 3 * k - 4`, then `m ≤ |S| - k`! -/
theorem freiman_3k_minus_4_normalized (A S : List Nat) (m : Nat)
    (hAnd : A.Nodup) (hk2 : 2 ≤ A.length)
    (h0 : 0 ∈ A) (hm : m ∈ A) (hmax : ∀ a ∈ A, a ≤ m)
    (hgcd : listGcd A = 1)
    (hcov : ∀ a ∈ A, ∀ b ∈ A, a + b ∈ S)
    (hS_bound : S.length ≤ 3 * A.length - 4) :
    m ≤ S.length - A.length := by
  let k := A.length
  have hm_pos : 1 ≤ m := by
    by_cases h0m : m = 0
    · exfalso
      -- Every a ∈ A is 0, contradicting Nodup + |A| ≥ 2!
      cases hA : A with
      | nil => simp [hA] at hk2
      | cons x rest =>
        cases rest with
        | nil => simp [hA] at hk2
        | cons y _ =>
          have hx0 : x = 0 := by have := hmax x (by rw [hA]; exact List.mem_cons_self ..); omega
          have hy0 : y = 0 := by have := hmax y (by rw [hA]; exact List.mem_cons_of_mem x (List.mem_cons_self ..)); omega
          rw [hA] at hAnd
          exact (List.nodup_cons.mp hAnd).1 (by rw [hx0, ← hy0]; exact List.mem_cons_self ..)
    · omega
  by_cases hgoal : m ≤ S.length - k
  · exact hgoal
  · exfalso
    -- Assume S.length < m + k!
    -- Project A to B ⊆ Z/mZ:
    let B : Nat → Bool := fun r => decide (∃ a ∈ A, a % m = r % m)
    have hB0 : inZ m B 0 = true := by
      unfold inZ B; rw [decide_eq_true_eq]
      exact ⟨0, h0, by simp⟩
    -- Compute |B| = k - 1 (0 and m map to 0, all other k - 2 elements lie strictly in (0, m))!
    have hBcard : cardZ m B = k - 1 := by
      let A' := A.erase m
      have hA'nd : A'.Nodup := (List.nodup_cons.mp ((List.perm_cons_erase hm).nodup_iff.mp hAnd)).2
      have hA'len : A'.length = k - 1 := by
        have := (List.perm_cons_erase hm).length_eq; simp only [List.length_cons] at this; dsimp only [A']; omega
      have hA'lt : ∀ a ∈ A', a < m := by
        intro a ha
        have haA : a ∈ A := (List.perm_cons_erase hm).symm.subset (List.mem_cons_of_mem m ha)
        have hane : a ≠ m := fun h => by
          have h1 := (List.nodup_cons.mp ((List.perm_cons_erase hm).nodup_iff.mp hAnd)).1
          rw [h] at ha; exact h1 ha
        have := hmax a haA; omega
      have hsub1 : ∀ a ∈ A', a ∈ (List.range m).filter (inZ m B) := by
        intro a ha
        have haA : a ∈ A := (List.perm_cons_erase hm).symm.subset (List.mem_cons_of_mem m ha)
        refine List.mem_filter.mpr ⟨List.mem_range.mpr (hA'lt a ha), ?_⟩
        simp only [inZ, B, Nat.mod_mod, decide_eq_true_eq]
        exact ⟨a, haA, rfl⟩
      have hsub2 : ∀ r ∈ (List.range m).filter (inZ m B), r ∈ A' := by
        intro r hr
        have hr' := List.mem_filter.mp hr
        have hrm : r < m := List.mem_range.mp hr'.1
        simp only [inZ, B, Nat.mod_eq_of_lt hrm, decide_eq_true_eq] at hr'
        rcases hr'.2 with ⟨a, haA, har⟩
        by_cases ham : a = m
        · rw [ham, Nat.mod_self] at har; subst har
          have h0ne : (0 : Nat) ≠ m := by omega
          rcases List.mem_cons.mp ((List.perm_cons_erase hm).subset h0) with h | h
          · exact absurd h h0ne
          · exact h
        · have halt : a < m := by have := hmax a haA; omega
          rw [Nat.mod_eq_of_lt halt] at har; subst har
          rcases List.mem_cons.mp ((List.perm_cons_erase hm).subset haA) with h | h
          · exact absurd h ham
          · exact h
      have hle1 := length_le_of_nodup_subset hA'nd hsub1
      have hle2 := length_le_of_nodup_subset (List.filter_sublist.nodup List.nodup_range) hsub2
      unfold cardZ; omega
    -- Helper: mod-m counting restricted to ANY predicate P : Nat → Bool on residues mod m!
    -- Specifically, if B ⊆ T ⊆ B + B (mod m) and P is a predicate on Z/mZ:
    -- For every r < m with P r = true and r ∈ B + B:
    --   - r = 0 gives ≥ 3 elements of S (0, m, 2*m) with z % m = 0
    --   - r ∈ B \ {0} gives ≥ 2 elements of S (r, r + m) with z % m = r
    --   - r ∈ (B + B) \ B gives ≥ 1 element of S with z % m = r!
    have hmod_count : ∀ (R : Nat → Bool),
        (∀ r < m, inZ m R r = true → inZ m (sumsetZ m B B) r = true) →
        inZ m R 0 = true →
        (∀ a ∈ A, inZ m R (a % m) = true) →
        cardZ m R + k ≤ (S.filter (fun z => inZ m R (z % m))).length := by
      intro R hRsub hR0 hRA
      -- Deduplicate S' = S.filter (fun z => inZ m R (z % m))? Even simpler:
      -- Construct an explicit Nodup list W of length cardZ m R + k whose every element lies in S'!
      -- Wait: for each r ∈ R \ B, pick ONE witness z_r ∈ S with z_r % m = r!
      -- For r = 0, take [0, m, 2 * m] (3 distinct elements!).
      -- For each a ∈ A' \ {0} (k - 2 elements, 0 < a < m), take [a, a + m] (2 distinct elements each!).
      -- Wait: are ALL of these pairwise distinct?!
      -- CHECK! Every element of W_0 = [0, m, 2*m] has z % m = 0!
      -- Every element of W_B = {a, a + m : a ∈ A, 0 < a < m} has z % m = a ∈ B \ {0}!
      -- Every element of W_ext = {z_r : r ∈ R \ B} has z % m = r ∉ B!
      -- DIFFERENT RESIDUES MOD m ARE AUTOMATICALLY DISJOINT, AND WITHIN EACH RESIDUE
      -- 0 < m < 2*m and a < a + m ARE STRICTLY INCREASING!!
      -- SO TOTAL LENGTH = 3 + 2*(k - 2) + (|R| - (k - 1)) = |R| + k!!
      let Rdiff := (List.range m).filter (inZ m (diffZ R B))
      have hRdiff_card : Rdiff.length + (k - 1) = cardZ m R := by
        have hd := cardZ_diff m R B
        have hBR : cardZ m (interZ R B) = cardZ m B := by
          apply cardZ_congr; intro r hrm
          rw [inZ_interZ]
          cases hBr : inZ m B r
          · simp
          · simp only [inZ, B, Nat.mod_eq_of_lt hrm, decide_eq_true_eq] at hBr
            rcases hBr with ⟨a, haA, har⟩
            have hRa := hRA a haA
            rw [har] at hRa; rw [hRa]; rfl
        rw [hBR, hBcard] at hd; exact hd
      -- For each r ∈ Rdiff, pick a witness in S with z % m = r (via List.find?)!
      have hex_wit : ∀ r < m, inZ m (sumsetZ m B B) r = true → ∃ z ∈ S, z % m = r := by
        intro r hrm hr
        rcases (inZ_sumsetZ_iff hm_pos B B r).mp hr with ⟨u, hum, v, hvm, hBu, hBv, huv⟩
        simp only [inZ, B, Nat.mod_eq_of_lt hum, Nat.mod_eq_of_lt hvm, decide_eq_true_eq] at hBu hBv
        rcases hBu with ⟨a, haA, hau⟩
        rcases hBv with ⟨b, hbA, hbv⟩
        refine ⟨a + b, hcov a haA b hbA, ?_⟩
        rw [Nat.add_mod, hau, hbv, huv, Nat.mod_eq_of_lt hrm]
      let pickWit (r : Nat) : Nat := (S.find? (fun z => decide (z % m = r))).getD 0
      have hpick_spec : ∀ r ∈ Rdiff, pickWit r ∈ S ∧ pickWit r % m = r := by
        intro r hr
        have hr' := List.mem_filter.mp hr
        have hrm := List.mem_range.mp hr'.1
        have hrR := (Bool.and_eq_true_iff.mp hr'.2).1
        rcases hex_wit r hrm (hRsub r hrm hrR) with ⟨z0, hz0S, hz0m⟩
        cases hf : S.find? (fun z => decide (z % m = r)) with
        | none =>
          exfalso
          have hfalse := List.find?_eq_none.mp hf z0 hz0S
          simp [hz0m] at hfalse
        | some z =>
          have hzS : z ∈ S := List.mem_of_find?_eq_some hf
          have hzm : z % m = r := of_decide_eq_true (List.find?_some (p := fun z => decide (z % m = r)) hf)
          simp [pickWit, hf, hzS, hzm]
      let Amid := (A.erase m).erase 0
      have hAmid_nd : Amid.Nodup := by
        have h1 : (A.erase m).Nodup := (List.nodup_cons.mp ((List.perm_cons_erase hm).nodup_iff.mp hAnd)).2
        have h0in : 0 ∈ A.erase m := by
          rcases List.mem_cons.mp ((List.perm_cons_erase hm).subset h0) with h | h
          · omega
          · exact h
        exact (List.nodup_cons.mp ((List.perm_cons_erase h0in).nodup_iff.mp h1)).2
      have hAmid_len : Amid.length = k - 2 := by
        have h1 := (List.perm_cons_erase hm).length_eq
        have h0in : 0 ∈ A.erase m := by
          rcases List.mem_cons.mp ((List.perm_cons_erase hm).subset h0) with h | h
          · omega
          · exact h
        have h2 := (List.perm_cons_erase h0in).length_eq
        simp only [List.length_cons] at h1 h2; dsimp only [Amid]; omega
      have hAmid_bounds : ∀ a ∈ Amid, a ∈ A ∧ 1 ≤ a ∧ a < m := by
        intro a ha
        have h0in : 0 ∈ A.erase m := by
          rcases List.mem_cons.mp ((List.perm_cons_erase hm).subset h0) with h | h
          · omega
          · exact h
        have ha1 : a ∈ A.erase m := (List.perm_cons_erase h0in).symm.subset (List.mem_cons_of_mem 0 ha)
        have haA : a ∈ A := (List.perm_cons_erase hm).symm.subset (List.mem_cons_of_mem m ha1)
        have hne0 : a ≠ 0 := fun h => by
          have h1 := (List.nodup_cons.mp ((List.perm_cons_erase h0in).nodup_iff.mp
            (List.nodup_cons.mp ((List.perm_cons_erase hm).nodup_iff.mp hAnd)).2)).1
          rw [h] at ha; exact h1 ha
        have hnem : a ≠ m := fun h => by
          have h1 := (List.nodup_cons.mp ((List.perm_cons_erase hm).nodup_iff.mp hAnd)).1
          rw [h] at ha1; exact h1 ha1
        have hle := hmax a haA
        exact ⟨haA, by omega, by omega⟩
      let W0 : List Nat := [0, m, 2 * m]
      let W1 : List Nat := Amid
      let W2 : List Nat := Amid.map (· + m)
      let W3 : List Nat := Rdiff.map pickWit
      let W : List Nat := W0 ++ W1 ++ W2 ++ W3
      have hW_len : W.length = cardZ m R + k := by
        simp only [W, W0, W1, W2, W3, List.length_append, List.length_cons, List.length_nil,
            List.length_map, hAmid_len]
        omega
      have hW_nd : W.Nodup := by
        have h0nd : W0.Nodup :=
          List.nodup_cons.mpr ⟨by simp; omega,
            List.nodup_cons.mpr ⟨by simp; omega, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩
        have h2nd : W2.Nodup := nodup_map_on (fun _ _ _ _ h => by omega) hAmid_nd
        have h3nd : W3.Nodup := by
          refine nodup_map_on ?_ (List.filter_sublist.nodup List.nodup_range)
          intro r1 hr1 r2 hr2 hEq
          have h1 := (hpick_spec r1 hr1).2
          have h2 := (hpick_spec r2 hr2).2
          rw [← h1, hEq, h2]
        have h01 : (W0 ++ W1).Nodup := List.nodup_append.mpr ⟨h0nd, hAmid_nd, fun x hx y hy => by
          have hy' := hAmid_bounds y hy
          simp only [W0, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> omega⟩
        have h012 : (W0 ++ W1 ++ W2).Nodup := List.nodup_append.mpr ⟨h01, h2nd, fun x hx y hy => by
          rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
          have hb' := hAmid_bounds b hb
          rcases List.mem_append.mp hx with hx0 | hx1
          · simp only [W0, List.mem_cons, List.not_mem_nil, or_false] at hx0
            rcases hx0 with rfl | rfl | rfl <;> omega
          · have hx' := hAmid_bounds x hx1; omega⟩
        refine List.nodup_append.mpr ⟨h012, h3nd, fun x hx y hy => ?_⟩
        rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
        have hr' := List.mem_filter.mp hr
        have hrm := List.mem_range.mp hr'.1
        have hnotB : inZ m B r = false :=
          of_not_eq_true (by simpa [inZ, diffZ] using (Bool.and_eq_true_iff.mp hr'.2).2)
        have hpick_m := (hpick_spec r hr).2
        intro hEq; subst hEq
        -- Every x ∈ W0 ++ W1 ++ W2 has x % m ∈ B, contradicting hnotB!
        have hxB : inZ m B (pickWit r % m) = true := by
          rw [inZ_mod]
          rcases List.mem_append.mp hx with hx01 | hx2
          · rcases List.mem_append.mp hx01 with hx0 | hx1
            · simp only [W0, List.mem_cons, List.not_mem_nil, or_false] at hx0
              rcases hx0 with h | h | h
              · rw [h]; exact hB0
              · rw [h]; rw [inZ_congr B (show m % m = 0 % m by simp)]; exact hB0
              · rw [h]; rw [inZ_congr B (show (2 * m) % m = 0 % m by simp)]; exact hB0
            · have ha' := hAmid_bounds (pickWit r) hx1
              simp only [inZ, B, Nat.mod_mod, decide_eq_true_eq]
              exact ⟨pickWit r, ha'.1, rfl⟩
          · rcases List.mem_map.mp hx2 with ⟨b, hb, hEqb⟩
            have hb' := hAmid_bounds b hb
            rw [← hEqb]
            simp only [inZ, B, Nat.mod_mod, decide_eq_true_eq]
            exact ⟨b, hb'.1, by rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]⟩
        rw [hpick_m, hnotB] at hxB; exact Bool.noConfusion hxB
      have hW_sub : ∀ z ∈ W, z ∈ S.filter (fun z => inZ m R (z % m)) := by
        intro z hz
        rcases List.mem_append.mp hz with hz012 | hz3
        · rcases List.mem_append.mp hz012 with hz01 | hz2
          · rcases List.mem_append.mp hz01 with hz0 | hz1
            · simp only [W0, List.mem_cons, List.not_mem_nil, or_false] at hz0
              rcases hz0 with h | h | h
              · rw [h]; exact List.mem_filter.mpr ⟨by simpa using hcov 0 h0 0 h0, by rw [Nat.zero_mod]; exact hR0⟩
              · rw [h]; exact List.mem_filter.mpr ⟨by simpa using hcov 0 h0 m hm, by rw [Nat.mod_self]; exact hR0⟩
              · rw [h]; exact List.mem_filter.mpr ⟨by rw [Nat.two_mul]; exact hcov m hm m hm,
                  by rw [Nat.mul_mod_left]; exact hR0⟩
            · have ha' := hAmid_bounds z hz1
              exact List.mem_filter.mpr ⟨by simpa using hcov 0 h0 z ha'.1, hRA z ha'.1⟩
          · rcases List.mem_map.mp hz2 with ⟨b, hb, rfl⟩
            have hb' := hAmid_bounds b hb
            refine List.mem_filter.mpr ⟨hcov b hb'.1 m hm, ?_⟩
            have hmod : (b + m) % m = b % m := by rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
            rw [hmod]; exact hRA b hb'.1
        · rcases List.mem_map.mp hz3 with ⟨r, hr, rfl⟩
          have hs := hpick_spec r hr
          have hrR := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hr).2).1
          exact List.mem_filter.mpr ⟨hs.1, by rw [hs.2]; exact hrR⟩
      have hle := length_le_of_nodup_subset hW_nd hW_sub
      rw [hW_len] at hle; exact hle
    -- Apply hmod_count to R = B + B!
    have hBB_bound : cardZ m (sumsetZ m B B) + k ≤ S.length := by
      have h1 := hmod_count (sumsetZ m B B) (fun _ _ h => h)
        ((inZ_sumsetZ_iff hm_pos B B 0).mpr ⟨0, hm_pos, 0, hm_pos, hB0, hB0, by simp⟩)
        (fun a haA => (inZ_sumsetZ_iff hm_pos B B (a % m)).mpr
          ⟨0, hm_pos, a % m, Nat.mod_lt _ hm_pos, hB0,
            by simp only [inZ, B, Nat.mod_mod, decide_eq_true_eq]; exact ⟨a, haA, rfl⟩,
            by simp⟩)
      exact Nat.le_trans h1 (List.length_filter_le _ S)
    -- Apply Kneser to (B, B) in Z/mZ!
    let H := stabZ m (sumsetZ m B B)
    have hKneser := kneser_zmod (cardZ m (sumsetZ m B B) + cardZ m B) m hm_pos B B (Nat.le_refl _)
      (by omega) (by omega)
    have hH_struct := subgroup_zmod_structure hm_pos H
      (stabZ_zero hm_pos _) (fun _ _ => stabZ_add hm_pos _) (fun _ => stabZ_neg hm_pos _)
    rcases hH_struct with ⟨d, q, hd1, hq1, hdqm, hHq, hHiff⟩
    -- Case 1: d = 1 (q = m, B + B = Z/mZ) => |B + B| = m => m + k ≤ S.length, contradiction!
    by_cases hd_eq1 : d = 1
    · have hq_m : q = m := by rw [hd_eq1, Nat.one_mul] at hdqm; exact hdqm
      have hBB_m : cardZ m (sumsetZ m B B) = m := by
        have h1 := (cardZ_add_subgroup_eq_mul_proj hd1 hq1 hdqm H hHiff (sumsetZ m B B)).1
        have h2 : cardZ m (sumsetZ m (sumsetZ m B B) H) = cardZ m (sumsetZ m B B) :=
          cardZ_congr (fun x hxm => sumsetZ_self_stab hm_pos _ x hxm)
        have hpos_p : 1 ≤ cardZ d (projZ m d (sumsetZ m B B)) :=
          (cardZ_pos_iff _).mpr ⟨0, by omega, by
            unfold inZ projZ; rw [decide_eq_true_eq]
            exact ⟨0, List.mem_range.mpr hm_pos,
              (inZ_sumsetZ_iff hm_pos B B 0).mpr ⟨0, hm_pos, 0, hm_pos, hB0, hB0, by simp⟩, by simp⟩⟩
        rw [h2, hq_m] at h1
        have hge : m * 1 ≤ cardZ m (sumsetZ m B B) := by rw [h1]; exact Nat.mul_le_mul_left m hpos_p
        have hle := cardZ_le_m m (sumsetZ m B B); omega
      omega
    · -- Case 2: q = 1 (d = m, H = {0}) => |B + B| ≥ 2 * (k - 1) - 1 = 2k - 3 => |S| ≥ 3k - 3, contradiction!
      by_cases hq_eq1 : q = 1
      · have hB_le : cardZ m B ≤ cardZ m (sumsetZ m B H) :=
          cardZ_le_of_sub (fun x hxm hx => (inZ_sumsetZ_iff hm_pos B H x).mpr ⟨x, hxm, 0, hm_pos, hx, stabZ_zero hm_pos _, by simp⟩)
        change cardZ m (sumsetZ m B H) + cardZ m (sumsetZ m B H) ≤ cardZ m (sumsetZ m B B) + cardZ m H at hKneser
        omega
      · -- Case 3: 2 ≤ d and 2 ≤ q!
        have hd2 : 2 ≤ d := by omega
        have hq2 : 2 ≤ q := by omega
        let X := projZ m d B
        let Sd := projZ m d (sumsetZ m B B)
        let t := cardZ d X
        let s := cardZ d Sd
        have hBH := cardZ_add_subgroup_eq_mul_proj hd1 hq1 hdqm H hHiff B
        have hBBH := cardZ_add_subgroup_eq_mul_proj hd1 hq1 hdqm H hHiff (sumsetZ m B B)
        have hBB_sq : cardZ m (sumsetZ m B B) = q * s := by
          have h1 : cardZ m (sumsetZ m (sumsetZ m B B) H) = cardZ m (sumsetZ m B B) :=
            cardZ_congr (fun x hxm => sumsetZ_self_stab hm_pos _ x hxm)
          rw [← h1]; exact hBBH.1
        -- From Kneser: 2 * (q * t) ≤ q * s + q => 2 * t - 1 ≤ s!
        have hs_ge : 2 * t - 1 ≤ s := by
          have h1 : q * (2 * t) ≤ q * (s + 1) := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc, Nat.two_mul]
            rw [hBH.1, hBB_sq, hHq] at hKneser; exact hKneser
          have := Nat.le_of_mul_le_mul_left h1 (by omega : 0 < q)
          omega
        -- Check X = A mod d!
        have hX_iff : ∀ r < d, inZ d X r = true ↔ ∃ a ∈ A, a % d = r := by
          intro r hrd
          have hdvd : d ∣ m := ⟨q, hdqm.symm⟩
          simp only [inZ, X, projZ, Nat.mod_eq_of_lt hrd, decide_eq_true_eq]
          constructor
          · rintro ⟨x, hxm, hBx, hxr⟩
            simp only [B, Nat.mod_eq_of_lt (List.mem_range.mp hxm), decide_eq_true_eq] at hBx
            rcases hBx with ⟨a, haA, hax⟩
            refine ⟨a, haA, ?_⟩
            have h1 := congrArg (· % d) hax
            rw [Nat.mod_mod_of_dvd _ hdvd] at h1
            rw [h1, hxr]
          · rintro ⟨a, haA, har⟩
            refine ⟨a % m, List.mem_range.mpr (Nat.mod_lt _ hm_pos),
              by simp only [B, Nat.mod_mod, decide_eq_true_eq]; exact ⟨a, haA, rfl⟩,
              by rw [Nat.mod_mod_of_dvd _ hdvd, har]⟩
        have hX0 : inZ d X 0 = true := (hX_iff 0 (by omega)).mpr ⟨0, h0, Nat.zero_mod d⟩
        -- t ≥ 2 because listGcd A = 1 and d ≥ 2!
        have ht2 : 2 ≤ t := by
          by_cases hlt2 : t < 2
          · exfalso
            have hall_dvd : ∀ a ∈ A, d ∣ a := by
              intro a haA
              by_cases h0r : a % d = 0
              · exact Nat.dvd_of_mod_eq_zero h0r
              · exfalso
                have hgt1 : 2 ≤ t := by
                  have hlt := cardZ_lt_of_sub_ne (A := fun r => decide (r % d = 0)) (B := X)
                    (fun r hrd hr => by
                      have hr0 : r = 0 := by have := of_decide_eq_true hr; rwa [Nat.mod_mod, Nat.mod_eq_of_lt hrd] at this
                      rw [hr0]; exact hX0)
                    ⟨a % d, Nat.mod_lt _ (by omega),
                      by simp [inZ, Nat.mod_eq_of_lt (Nat.mod_lt a (by omega : 0 < d)), h0r],
                      (hX_iff _ (Nat.mod_lt _ (by omega))).mpr ⟨a, haA, rfl⟩⟩
                  have h1 : 1 ≤ cardZ d (fun r => decide (r % d = 0)) :=
                    (cardZ_pos_iff _).mpr ⟨0, by omega, by simp [inZ]⟩
                  have ht_def : t = cardZ d X := rfl
                  omega
                omega
            have hd_dvd_1 : d ∣ 1 := by rw [← hgcd]; exact dvd_listGcd_of_all hall_dvd
            have := Nat.le_of_dvd (by omega) hd_dvd_1; omega
          · omega
        -- Slice sizes M_r = (A.filter (fun a => decide (a % d = r))).length!
        let slice (r : Nat) : List Nat := A.filter (fun a => decide (a % d = r))
        have hslice_le : ∀ r < d, (slice r).length ≤ if r = 0 then q + 1 else q := by
          intro r hrd
          by_cases hr0 : r = 0
          · subst hr0; simp only [↓reduceIte]
            let T := (List.range (q + 1)).map (fun j => j * d)
            have hsub : ∀ a ∈ slice 0, a ∈ T := by
              intro a ha
              have ha' := List.mem_filter.mp ha
              have ha0 : a % d = 0 := of_decide_eq_true ha'.2
              have hale : a ≤ m := hmax a ha'.1
              rcases Nat.dvd_of_mod_eq_zero ha0 with ⟨j, rfl⟩
              have hjle : j ≤ q := by
                rw [← hdqm] at hale; exact Nat.le_of_mul_le_mul_left hale (by omega)
              exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), (Nat.mul_comm d j).symm⟩
            have hle := length_le_of_nodup_subset (List.filter_sublist.nodup hAnd) hsub
            simpa [T] using hle
          · simp only [hr0, ↓reduceIte]
            let T := (List.range q).map (fun j => j * d + r)
            have hsub : ∀ a ∈ slice r, a ∈ T := by
              intro a ha
              have ha' := List.mem_filter.mp ha
              have har : a % d = r := of_decide_eq_true ha'.2
              have hale : a ≤ m := hmax a ha'.1
              have hdiv : (a / d) * d + r = a := by
                have := Nat.div_add_mod a d; rw [har, Nat.mul_comm] at this; exact this
              have hjlt : a / d < q := by
                have h1 : (a / d) * d < q * d := by
                  rw [Nat.mul_comm q d, hdqm]; omega
                exact Nat.lt_of_mul_lt_mul_right h1
              exact List.mem_map.mpr ⟨a / d, List.mem_range.mpr hjlt, hdiv⟩
            have hle := length_le_of_nodup_subset (List.filter_sublist.nodup hAnd) hsub
            simpa [T] using hle
        -- Sum of slice sizes over r ∈ X equals k!
        have hslice_sum : listSum (((List.range d).filter (inZ d X)).map (fun r => (slice r).length)) = k := by
          have hgen : ∀ (L : List Nat),
              (∀ a ∈ L, a % d ∈ (List.range d).filter (inZ d X)) →
              listSum (((List.range d).filter (inZ d X)).map (fun r => (L.filter (fun a => decide (a % d = r))).length)) = L.length := by
            intro L
            induction L with
            | nil => intro _; simp [listSum_map_const]
            | cons a as iha =>
              intro hL
              have ha_in := hL a (List.mem_cons_self ..)
              have hndX : ((List.range d).filter (inZ d X)).Nodup := List.filter_sublist.nodup List.nodup_range
              have hstep : listSum (((List.range d).filter (inZ d X)).map (fun r => ((a :: as).filter (fun x => decide (x % d = r))).length)) =
                  1 + listSum (((List.range d).filter (inZ d X)).map (fun r => (as.filter (fun x => decide (x % d = r))).length)) := by
                have hadd : ∀ (rs : List Nat), rs.Nodup → (a % d ∈ rs) →
                    listSum (rs.map (fun r => ((a :: as).filter (fun x => decide (x % d = r))).length)) =
                    1 + listSum (rs.map (fun r => (as.filter (fun x => decide (x % d = r))).length)) := by
                  intro rs
                  induction rs with
                  | nil => intro _ h; cases h
                  | cons r rs' ihrs =>
                    intro hnd hmem
                    have hndc := List.nodup_cons.mp hnd
                    simp only [List.map_cons, listSum_cons]
                    by_cases hEq : a % d = r
                    · subst hEq
                      have hhead : ((a :: as).filter (fun x => decide (x % d = a % d))).length =
                          (as.filter (fun x => decide (x % d = a % d))).length + 1 := by
                        simp
                      have hrest : rs'.map (fun r' => ((a :: as).filter (fun x => decide (x % d = r'))).length) =
                          rs'.map (fun r' => (as.filter (fun x => decide (x % d = r'))).length) := by
                        apply List.map_congr_left; intro r' hr'
                        have hne : a % d ≠ r' := fun h => hndc.1 (h ▸ hr')
                        simp [hne]
                      rw [hhead, hrest]; omega
                    · have hhead : ((a :: as).filter (fun x => decide (x % d = r))).length =
                          (as.filter (fun x => decide (x % d = r))).length := by
                        simp [hEq]
                      rw [hhead]
                      have hmem' : a % d ∈ rs' := by
                        rcases List.mem_cons.mp hmem with h | h
                        · exact absurd h hEq
                        · exact h
                      rw [ihrs hndc.2 hmem']; omega
                exact hadd _ hndX ha_in
              rw [hstep, iha (fun x hx => hL x (List.mem_cons_of_mem a hx)), List.length_cons]; omega
          exact hgen A (fun a haA => List.mem_filter.mpr
            ⟨List.mem_range.mpr (Nat.mod_lt _ (by omega)), (hX_iff _ (Nat.mod_lt _ (by omega))).mpr ⟨a, haA, rfl⟩⟩)
        -- Deficit Δ = t * q + 1 - k ≥ 0!
        have hk_le_tq1 : k ≤ t * q + 1 := by
          have h0in : 0 ∈ (List.range d).filter (inZ d X) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hX0⟩
          have hperm := List.perm_cons_erase h0in
          have h1 : listSum (((List.range d).filter (inZ d X)).map (fun r => (slice r).length)) =
              (slice 0).length + listSum ((((List.range d).filter (inZ d X)).erase 0).map (fun r => (slice r).length)) := by
            rw [listSum_perm (hperm.map _), List.map_cons, listSum_cons]
          rw [hslice_sum] at h1
          have hle0 := hslice_le 0 (by omega); simp only [↓reduceIte] at hle0
          have hle_rest : listSum ((((List.range d).filter (inZ d X)).erase 0).map (fun r => (slice r).length)) ≤ (t - 1) * q := by
            have hbound := listSum_map_le (((List.range d).filter (inZ d X)).erase 0)
              (fun r => (slice r).length) (fun _ => q) (fun r hr => by
                have hndX : ((List.range d).filter (inZ d X)).Nodup := List.filter_sublist.nodup List.nodup_range
                have hr_ne0 : r ≠ 0 := fun h => (List.nodup_cons.mp (hperm.nodup_iff.mp hndX)).1 (h ▸ hr)
                have hr_in : r ∈ (List.range d).filter (inZ d X) := hperm.symm.subset (List.mem_cons_of_mem 0 hr)
                have hle := hslice_le r (List.mem_range.mp (List.mem_filter.mp hr_in).1)
                simpa [hr_ne0] using hle)
            rw [listSum_map_const] at hbound
            have hlen_er : (((List.range d).filter (inZ d X)).erase 0).length = t - 1 := by
              have := hperm.length_eq; simp only [List.length_cons] at this; unfold t cardZ; omega
            rw [hlen_er] at hbound; exact hbound
          have htq : (q + 1) + (t - 1) * q = t * q + 1 := by
            have : q + (t - 1) * q = t * q := by
              have := Nat.add_mul 1 (t - 1) q; rw [Nat.one_mul, show 1 + (t - 1) = t by omega] at this; exact this.symm
            omega
          omega
        let Δ := t * q + 1 - k
        -- From k + (2*t - 1)*q ≤ k + s*q = k + |B+B| ≤ |S| ≤ 3*k - 4: 2*Δ + 2 ≤ q!
        have hq_ge : 2 * Δ + 2 ≤ q := by
          have h1 : (2 * t - 1) * q ≤ s * q := Nat.mul_le_mul_right q hs_ge
          have h2 : s * q = cardZ m (sumsetZ m B B) := by rw [hBB_sq, Nat.mul_comm]
          have h3 : (2 * t - 1) * q + q = 2 * (t * q) := by
            have := Nat.add_mul (2 * t - 1) 1 q
            rw [Nat.one_mul, show 2 * t - 1 + 1 = 2 * t by omega, Nat.mul_assoc] at this; exact this.symm
          omega
        -- Helper: for ANY z ∈ Sd, ∃ x, y ∈ X with (x + y) % d = z!
        have hSd_iff : ∀ z < d, inZ d Sd z = true ↔ ∃ x < d, ∃ y < d, inZ d X x = true ∧ inZ d X y = true ∧ (x + y) % d = z := by
          intro z hzd
          have hdvd : d ∣ m := ⟨q, hdqm.symm⟩
          simp only [inZ, Sd, projZ, Nat.mod_eq_of_lt hzd, decide_eq_true_eq]
          constructor
          · rintro ⟨w, hwm, hBBw, hwz⟩
            rcases (inZ_sumsetZ_iff hm_pos B B w).mp hBBw with ⟨u, hum, v, hvm, hBu, hBv, huv⟩
            refine ⟨u % d, Nat.mod_lt _ (by omega), v % d, Nat.mod_lt _ (by omega), ?_, ?_, ?_⟩
            · simp only [inZ, X, projZ, Nat.mod_mod, decide_eq_true_eq]
              exact ⟨u, List.mem_range.mpr hum, hBu, rfl⟩
            · simp only [inZ, X, projZ, Nat.mod_mod, decide_eq_true_eq]
              exact ⟨v, List.mem_range.mpr hvm, hBv, rfl⟩
            · have h1 := congrArg (· % d) huv
              rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at h1
              rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, h1, hwz]
          · rintro ⟨x, hxd, y, hyd, hXx, hXy, hxyz⟩
            rcases (hX_iff x hxd).mp hXx with ⟨a, haA, hax⟩
            rcases (hX_iff y hyd).mp hXy with ⟨b, hbA, hby⟩
            refine ⟨(a + b) % m, List.mem_range.mpr (Nat.mod_lt _ hm_pos),
              (inZ_sumsetZ_iff hm_pos B B _).mpr ⟨a % m, Nat.mod_lt _ hm_pos, b % m, Nat.mod_lt _ hm_pos,
                by simp only [inZ, B, Nat.mod_mod, decide_eq_true_eq]; exact ⟨a, haA, rfl⟩,
                by simp only [inZ, B, Nat.mod_mod, decide_eq_true_eq]; exact ⟨b, hbA, rfl⟩,
                by simp only [Nat.add_mod, Nat.mod_mod]⟩, ?_⟩
            rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hax, hby, hxyz]
        -- Helper: for any x, y ∈ X with (x + y) % d = z, |{w ∈ S : w % d = z}| ≥ |slice x| + |slice y| - 1!
        have hcoset_S_ge : ∀ x y z : Nat, x < d → y < d → z < d →
            inZ d X x = true → inZ d X y = true → (x + y) % d = z →
            (slice x).length + (slice y).length - 1 ≤ (S.filter (fun w => decide (w % d = z))).length := by
          intro x y z hxd hyd hzd hXx hXy hxyz
          rcases (hX_iff x hxd).mp hXx with ⟨a, haA, hax⟩
          rcases (hX_iff y hyd).mp hXy with ⟨b, hbA, hby⟩
          have hx_pos : 1 ≤ (slice x).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨haA, decide_eq_true hax⟩)
          have hy_pos : 1 ≤ (slice y).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hbA, decide_eq_true hby⟩)
          refine nat_sumset_card_ge (slice x) (slice y) (S.filter (fun w => decide (w % d = z)))
            (List.filter_sublist.nodup hAnd) (List.filter_sublist.nodup hAnd) hx_pos hy_pos ?_
          intro u hu v hv
          have hu' := List.mem_filter.mp hu
          have hv' := List.mem_filter.mp hv
          refine List.mem_filter.mpr ⟨hcov u hu'.1 v hv'.1, decide_eq_true ?_⟩
          rw [Nat.add_mod, of_decide_eq_true hu'.2, of_decide_eq_true hv'.2, hxyz]
        -- Helper: partition S by a nodup list of residues mod d!
        have hsum_disj_mod : ∀ (rs : List Nat), rs.Nodup →
            listSum (rs.map (fun z => (S.filter (fun w => decide (w % d = z))).length)) ≤ S.length := by
          intro rs hnd
          have hgen : ∀ (L : List Nat),
              listSum (rs.map (fun z => (L.filter (fun w => decide (w % d = z))).length)) ≤ L.length := by
            intro L
            induction L with
            | nil => simp [listSum_map_const]
            | cons w ws ihw =>
              have hstep : listSum (rs.map (fun z => ((w :: ws).filter (fun u => decide (u % d = z))).length)) ≤
                  1 + listSum (rs.map (fun z => (ws.filter (fun u => decide (u % d = z))).length)) := by
                clear ihw
                induction rs with
                | nil => simp [listSum_nil]
                | cons r rs' ihrs =>
                  have hndc := List.nodup_cons.mp hnd
                  simp only [List.map_cons, listSum_cons]
                  by_cases hEq : w % d = r
                  · have hhead : ((w :: ws).filter (fun u => decide (u % d = r))).length =
                        (ws.filter (fun u => decide (u % d = r))).length + 1 := by
                      simp [hEq]
                    have hrest : rs'.map (fun z => ((w :: ws).filter (fun u => decide (u % d = z))).length) =
                        rs'.map (fun z => (ws.filter (fun u => decide (u % d = z))).length) := by
                      apply List.map_congr_left; intro z hz
                      have hne : w % d ≠ z := fun h => hndc.1 (hEq ▸ h ▸ hz)
                      simp [hne]
                    rw [hhead, hrest]; omega
                  · have hhead : ((w :: ws).filter (fun u => decide (u % d = r))).length =
                        (ws.filter (fun u => decide (u % d = r))).length := by
                      simp [hEq]
                    rw [hhead]
                    have := ihrs hndc.2; omega
              simp only [List.length_cons]; omega
          exact hgen S
        -- Split on t = 2 vs t ≥ 3!
        by_cases ht_eq2 : t = 2
        · -- Subcase 3a: t = 2 => X = {0, x1}, s ≥ 3 => 0, x1, (2*x1) % d are pairwise distinct!
          have h0in : 0 ∈ (List.range d).filter (inZ d X) := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hX0⟩
          have hndX : ((List.range d).filter (inZ d X)).Nodup := List.filter_sublist.nodup List.nodup_range
          have hperm := List.perm_cons_erase h0in
          have her_len : (((List.range d).filter (inZ d X)).erase 0).length = 1 := by
            have := hperm.length_eq; simp only [List.length_cons] at this; unfold t cardZ at ht_eq2; omega
          cases her : ((List.range d).filter (inZ d X)).erase 0 with
          | nil => rw [her] at her_len; simp at her_len
          | cons x1 rest =>
            cases rest with
            | cons _ _ => rw [her] at her_len; simp at her_len
            | nil =>
              have hx1_in : x1 ∈ (List.range d).filter (inZ d X) :=
                hperm.symm.subset (List.mem_cons_of_mem 0 (by rw [her]; exact List.mem_cons_self ..))
              have hx1d : x1 < d := List.mem_range.mp (List.mem_filter.mp hx1_in).1
              have hXx1 : inZ d X x1 = true := (List.mem_filter.mp hx1_in).2
              have hx1_ne0 : x1 ≠ 0 := fun h =>
                (List.nodup_cons.mp (hperm.nodup_iff.mp hndX)).1 (by rw [her, ← h]; exact List.mem_cons_self ..)
              let x2 := (2 * x1) % d
              have hx2d : x2 < d := Nat.mod_lt _ (by omega)
              have hx2_ne_x1 : x2 ≠ x1 := by
                intro hEq
                -- 2 * x1 ≡ x1 (mod d) => x1 ≡ 0 (mod d)!
                have h1 : (x1 + x1) % d = x1 := by rw [← Nat.two_mul]; exact hEq
                by_cases hs : x1 + x1 < d
                · rw [Nat.mod_eq_of_lt hs] at h1; omega
                · have hsub : (x1 + x1) % d = x1 + x1 - d := by
                    have h1 := Nat.mod_eq_sub_mod (by omega : d ≤ x1 + x1)
                    rwa [Nat.mod_eq_of_lt (by omega : x1 + x1 - d < d)] at h1
                  rw [hsub] at h1; omega
              have hx2_ne_0 : x2 ≠ 0 := by
                intro hEq
                -- If x2 = 0, then every z ∈ Sd is 0 or x1, so s ≤ 2 < 3 = 2*t - 1, contradiction!
                have hsub2 : ∀ z ∈ (List.range d).filter (inZ d Sd), z ∈ [0, x1] := by
                  intro z hz
                  have hz' := List.mem_filter.mp hz
                  have hzd := List.mem_range.mp hz'.1
                  rcases (hSd_iff z hzd).mp hz'.2 with ⟨u, hud, v, hvd, hXu, hXv, huv⟩
                  have hu_in : u ∈ [0, x1] := by
                    have h1 := hperm.subset (List.mem_filter.mpr ⟨List.mem_range.mpr hud, hXu⟩)
                    rw [her] at h1; exact h1
                  have hv_in : v ∈ [0, x1] := by
                    have h1 := hperm.subset (List.mem_filter.mpr ⟨List.mem_range.mpr hvd, hXv⟩)
                    rw [her] at h1; exact h1
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_in hv_in ⊢
                  rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
                  · left; rw [Nat.zero_add, Nat.zero_mod] at huv; exact huv.symm
                  · right; rw [Nat.zero_add, Nat.mod_eq_of_lt hx1d] at huv; exact huv.symm
                  · right; rw [Nat.add_zero, Nat.mod_eq_of_lt hx1d] at huv; exact huv.symm
                  · left; rw [← Nat.two_mul] at huv; rw [← huv]; exact hEq
                have hle2 := length_le_of_nodup_subset (List.filter_sublist.nodup List.nodup_range) hsub2
                simp only [List.length_cons, List.length_nil] at hle2
                unfold s cardZ at hs_ge; omega
              -- Slice sum: |slice 0| + |slice x1| = k!
              have hsum2 : (slice 0).length + (slice x1).length = k := by
                rw [← hslice_sum, listSum_perm (hperm.map _), her]
                simp [listSum_cons, listSum_nil]
              have hc0 := hcoset_S_ge 0 0 0 (by omega) (by omega) (by omega) hX0 hX0 (by simp)
              have hc1 := hcoset_S_ge 0 x1 x1 (by omega) hx1d hx1d hX0 hXx1 (by rw [Nat.zero_add, Nat.mod_eq_of_lt hx1d])
              have hc2 := hcoset_S_ge x1 x1 x2 hx1d hx1d hx2d hXx1 hXx1 (by rw [← Nat.two_mul])
              have hnd3 : ([0, x1, x2] : List Nat).Nodup :=
                List.nodup_cons.mpr ⟨by simp [Ne.symm hx1_ne0, Ne.symm hx2_ne_0],
                  List.nodup_cons.mpr ⟨by simp [Ne.symm hx2_ne_x1],
                    List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩
              have h3 := hsum_disj_mod [0, x1, x2] hnd3
              simp only [List.map_cons, List.map_nil, listSum_cons, listSum_nil, Nat.add_zero] at h3
              have hM0_pos : 1 ≤ (slice 0).length := List.length_pos_of_mem (List.mem_filter.mpr ⟨h0, decide_eq_true (Nat.zero_mod d)⟩)
              have hM1_pos : 1 ≤ (slice x1).length := by
                rcases (hX_iff x1 hx1d).mp hXx1 with ⟨a, haA, hax1⟩
                exact List.length_pos_of_mem (List.mem_filter.mpr ⟨haA, decide_eq_true hax1⟩)
              omega
        · -- Subcase 3b: t ≥ 3!
          have ht3 : 3 ≤ t := by omega
          -- Bound 1 on X-cosets: |{w ∈ S : w % d ∈ X}| ≥ t * q + k (by hmod_count applied to R = B + H)!
          have hBH_sub_BB : ∀ r < m, inZ m (sumsetZ m B H) r = true → inZ m (sumsetZ m B B) r = true := by
            intro r _ hr
            rcases (inZ_sumsetZ_iff hm_pos B H r).mp hr with ⟨b, hbm, h, hhm, hBb, hHh, hbh⟩
            have h1 := (inZ_sumsetZ_iff hm_pos B B b).mpr ⟨b, hbm, 0, hm_pos, hBb, hB0, by simp⟩
            have h2 := (inZ_stabZ_iff hm_pos (sumsetZ m B B) h).mp hHh b hbm
            rw [h1] at h2
            rwa [inZ_congr (sumsetZ m B B) hbh] at h2
          have hBound1 : t * q + k ≤ (S.filter (fun w => inZ d X (w % d))).length := by
            have hmc := hmod_count (sumsetZ m B H) hBH_sub_BB
              ((inZ_sumsetZ_iff hm_pos B H 0).mpr ⟨0, hm_pos, 0, hm_pos, hB0, stabZ_zero hm_pos _, by simp⟩)
              (fun a haA => (inZ_sumsetZ_iff hm_pos B H (a % m)).mpr
                ⟨a % m, Nat.mod_lt _ hm_pos, 0, hm_pos,
                  by simp only [inZ, B, Nat.mod_mod, decide_eq_true_eq]; exact ⟨a, haA, rfl⟩,
                  stabZ_zero hm_pos _, by simp⟩)
            rw [hBH.1, Nat.mul_comm q t] at hmc
            have hfilt_eq : (S.filter (fun w => inZ m (sumsetZ m B H) (w % m))).length =
                (S.filter (fun w => inZ d X (w % d))).length := by
              apply filter_len_congr; intro w _
              rw [hBH.2 (w % m) (Nat.mod_lt _ hm_pos)]
              have hdvd : d ∣ m := ⟨q, hdqm.symm⟩
              have hmod : w % m % d = w % d := Nat.mod_mod_of_dvd w hdvd
              rw [inZ_mod, inZ_congr X hmod]
            rw [← hfilt_eq]; exact hmc
          -- Bound 2 on (Sd \ X)-cosets (≥ t - 1 cosets): EVERY z ∈ Sd \ X has |{w ∈ S : w % d = z}| ≥ 2 * q - 2 * Δ - 1!
          -- First: for EVERY x ∈ X, q - |slice x| ≤ Δ!
          have hslice_deficit : ∀ x < d, inZ d X x = true → q ≤ (slice x).length + Δ := by
            intro x hxd hXx
            have hxin : x ∈ (List.range d).filter (inZ d X) := List.mem_filter.mpr ⟨List.mem_range.mpr hxd, hXx⟩
            have hperm := List.perm_cons_erase hxin
            have hndX : ((List.range d).filter (inZ d X)).Nodup := List.filter_sublist.nodup List.nodup_range
            have h1 : k = (slice x).length +
                listSum ((((List.range d).filter (inZ d X)).erase x).map (fun r => (slice r).length)) := by
              rw [← hslice_sum, listSum_perm (hperm.map _), List.map_cons, listSum_cons]
            -- Bound the remaining t - 1 slices by (t - 1) * q + 1 (at most one of them is r = 0, which adds +1)!
            have hrest_le : listSum ((((List.range d).filter (inZ d X)).erase x).map (fun r => (slice r).length)) ≤
                (t - 1) * q + 1 := by
              let E := ((List.range d).filter (inZ d X)).erase x
              have hElen : E.length = t - 1 := by
                have := hperm.length_eq; simp only [List.length_cons] at this; dsimp only [E]; unfold t cardZ; omega
              have hEnd : E.Nodup := (List.nodup_cons.mp (hperm.nodup_iff.mp hndX)).2
              change listSum (E.map (fun r => (slice r).length)) ≤ (t - 1) * q + 1
              by_cases h0E : 0 ∈ E
              · have hp0 := List.perm_cons_erase h0E
                have hs0 : listSum (E.map (fun r => (slice r).length)) =
                    (slice 0).length + listSum ((E.erase 0).map (fun r => (slice r).length)) := by
                  rw [listSum_perm (hp0.map _), List.map_cons, listSum_cons]
                have hle0 := hslice_le 0 (by omega); simp only [↓reduceIte] at hle0
                have hle_er := listSum_map_le (E.erase 0) (fun r => (slice r).length) (fun _ => q) (fun r hr => by
                  have hr_ne0 : r ≠ 0 := fun h => by
                    have h1 := (List.nodup_cons.mp (hp0.nodup_iff.mp hEnd)).1
                    rw [h] at hr; exact h1 hr
                  have hrE : r ∈ E := hp0.symm.subset (List.mem_cons_of_mem 0 hr)
                  have hrX : r ∈ (List.range d).filter (inZ d X) := hperm.symm.subset (List.mem_cons_of_mem x hrE)
                  have hle := hslice_le r (List.mem_range.mp (List.mem_filter.mp hrX).1)
                  simpa [hr_ne0] using hle)
                rw [listSum_map_const] at hle_er
                have her_len : (E.erase 0).length = t - 2 := by
                  have := hp0.length_eq; simp only [List.length_cons] at this; omega
                rw [her_len] at hle_er
                have ht1 : (q + 1) + (t - 2) * q = (t - 1) * q + 1 := by
                  have := Nat.add_mul 1 (t - 2) q; rw [Nat.one_mul, show 1 + (t - 2) = t - 1 by omega] at this; omega
                omega
              · have hle_all := listSum_map_le E (fun r => (slice r).length) (fun _ => q) (fun r hr => by
                  have hr_ne0 : r ≠ 0 := fun h => h0E (h ▸ hr)
                  have hrX : r ∈ (List.range d).filter (inZ d X) := hperm.symm.subset (List.mem_cons_of_mem x hr)
                  have hle := hslice_le r (List.mem_range.mp (List.mem_filter.mp hrX).1)
                  simpa [hr_ne0] using hle)
                rw [listSum_map_const, hElen] at hle_all; omega
            have htq : t * q = (t - 1) * q + q := by
              have := Nat.add_mul (t - 1) 1 q; rw [Nat.one_mul, show t - 1 + 1 = t by omega] at this; exact this
            omega
          let Sdiff := (List.range d).filter (inZ d (diffZ Sd X))
          have hX_sub_Sd : ∀ r < d, inZ d X r = true → inZ d Sd r = true := by
            intro r hrd hXr
            exact (hSd_iff r hrd).mpr ⟨0, by omega, r, hrd, hX0, hXr, by rw [Nat.zero_add, Nat.mod_eq_of_lt hrd]⟩
          have hSdiff_ge : t - 1 ≤ Sdiff.length := by
            have hd := cardZ_diff d Sd X
            have hint : cardZ d (interZ Sd X) = t := cardZ_congr (fun r hrd => by
              rw [inZ_interZ]; cases h : inZ d X r <;> simp [h, hX_sub_Sd r hrd])
            change Sdiff.length + cardZ d (interZ Sd X) = s at hd
            omega
          have hBound2 : (t - 1) * (2 * q - 2 * Δ - 1) ≤
              (S.filter (fun w => !inZ d X (w % d))).length := by
            -- Sum over z ∈ Sdiff! Each z ∈ Sdiff has w % d = z ∉ X!
            have hsum_le : listSum (Sdiff.map (fun z => ((S.filter (fun w => !inZ d X (w % d))).filter
                (fun w => decide (w % d = z))).length)) ≤ (S.filter (fun w => !inZ d X (w % d))).length := by
              have hndS : Sdiff.Nodup := List.filter_sublist.nodup List.nodup_range
              -- Reuse the exact disjoint-mod counting on S' = S.filter (!inZ d X)!
              let S' := S.filter (fun w => !inZ d X (w % d))
              have hgen : ∀ (L : List Nat),
                  listSum (Sdiff.map (fun z => (L.filter (fun w => decide (w % d = z))).length)) ≤ L.length := by
                intro L; induction L with
                | nil => simp [listSum_map_const]
                | cons w ws ihw =>
                  have hstep : listSum (Sdiff.map (fun z => ((w :: ws).filter (fun u => decide (u % d = z))).length)) ≤
                      1 + listSum (Sdiff.map (fun z => (ws.filter (fun u => decide (u % d = z))).length)) := by
                    clear ihw
                    have hgen2 : ∀ (rs : List Nat), rs.Nodup →
                        listSum (rs.map (fun z => ((w :: ws).filter (fun u => decide (u % d = z))).length)) ≤
                        1 + listSum (rs.map (fun z => (ws.filter (fun u => decide (u % d = z))).length)) := by
                      intro rs hnd; induction rs with
                      | nil => simp [listSum_nil]
                      | cons r rs' ihrs =>
                        have hndc := List.nodup_cons.mp hnd
                        simp only [List.map_cons, listSum_cons]
                        by_cases hEq : w % d = r
                        · have hhead : ((w :: ws).filter (fun u => decide (u % d = r))).length =
                              (ws.filter (fun u => decide (u % d = r))).length + 1 := by
                            simp [hEq]
                          have hrest : rs'.map (fun z => ((w :: ws).filter (fun u => decide (u % d = z))).length) =
                              rs'.map (fun z => (ws.filter (fun u => decide (u % d = z))).length) := by
                            apply List.map_congr_left; intro z hz
                            have hne : w % d ≠ z := fun h => hndc.1 (hEq ▸ h ▸ hz)
                            simp [hne]
                          rw [hhead, hrest]; omega
                        · have hhead : ((w :: ws).filter (fun u => decide (u % d = r))).length =
                              (ws.filter (fun u => decide (u % d = r))).length := by
                            simp [hEq]
                          rw [hhead]
                          have := ihrs hndc.2; omega
                    exact hgen2 Sdiff hndS
                  simp only [List.length_cons]; omega
              exact hgen S'
            have hterm_ge : ∀ z ∈ Sdiff, 2 * q - 2 * Δ - 1 ≤
                ((S.filter (fun w => !inZ d X (w % d))).filter (fun w => decide (w % d = z))).length := by
              intro z hz
              have hz' := List.mem_filter.mp hz
              have hzd := List.mem_range.mp hz'.1
              have hzSd := (Bool.and_eq_true_iff.mp hz'.2).1
              have hzNotX : inZ d X z = false :=
                of_not_eq_true (by simpa [inZ, diffZ] using (Bool.and_eq_true_iff.mp hz'.2).2)
              -- Since z ∉ X, filtering S by (w % d = z) is identical to filtering S' by (w % d = z)!
              have hfilt_same : ((S.filter (fun w => !inZ d X (w % d))).filter (fun w => decide (w % d = z))).length =
                  (S.filter (fun w => decide (w % d = z))).length := by
                rw [List.filter_filter]
                apply filter_len_congr; intro w _
                by_cases hEq : w % d = z
                · simp [hEq, hzNotX]
                · simp [hEq]
              rw [hfilt_same]
              rcases (hSd_iff z hzd).mp hzSd with ⟨x, hxd, y, hyd, hXx, hXy, hxyz⟩
              have h1 := hcoset_S_ge x y z hxd hyd hzd hXx hXy hxyz
              have hdx := hslice_deficit x hxd hXx
              have hdy := hslice_deficit y hyd hXy
              omega
            have hge := listSum_map_le Sdiff (fun _ => 2 * q - 2 * Δ - 1)
              (fun z => ((S.filter (fun w => !inZ d X (w % d))).filter (fun w => decide (w % d = z))).length)
              hterm_ge
            rw [listSum_map_const] at hge
            have hmul := Nat.mul_le_mul_right (2 * q - 2 * Δ - 1) hSdiff_ge
            omega
          -- Combine Bound 1 + Bound 2 = S.length!
          have hpart : (S.filter (fun w => inZ d X (w % d))).length +
              (S.filter (fun w => !inZ d X (w % d))).length = S.length := by
            have hgen : ∀ (L : List Nat),
                (L.filter (fun w => inZ d X (w % d))).length +
                (L.filter (fun w => !inZ d X (w % d))).length = L.length := by
              intro L; induction L with | nil => simp | cons w ws ih =>
                cases h : inZ d X (w % d) <;> simp [h] <;> omega
            exact hgen S
          have htot : (t * q + k) + (t - 1) * (2 * q - 2 * Δ - 1) ≤ S.length := by omega
          -- Exact polynomial identity: (t*q + k) + (t - 1)*(2*q - 2*Δ - 1) = (3*k - 3) + (t - 2)*(q - 2*Δ - 1)!
          have hid : (t * q + k) + (t - 1) * (2 * q - 2 * Δ - 1) =
              (3 * k - 3) + (t - 2) * (q - 2 * Δ - 1) := by
            -- Substitute t*q = k + Δ - 1!
            have htq_eq : t * q = k + Δ - 1 := by omega
            -- Expand (t - 1) * (2*q - 2*Δ - 1) = (t - 1) * q + (t - 1) * (q - 2*Δ - 1)!
            have hq_split : 2 * q - 2 * Δ - 1 = q + (q - 2 * Δ - 1) := by omega
            have ht1_split : (t - 1) * q + q = t * q := by
              have := Nat.add_mul (t - 1) 1 q; rw [Nat.one_mul, show t - 1 + 1 = t by omega] at this; exact this.symm
            have ht2_split : (t - 1) * (q - 2 * Δ - 1) = (t - 2) * (q - 2 * Δ - 1) + (q - 2 * Δ - 1) := by
              have := Nat.add_mul (t - 2) 1 (q - 2 * Δ - 1)
              rw [Nat.one_mul, show t - 2 + 1 = t - 1 by omega] at this; exact this
            rw [hq_split, Nat.mul_add, ht2_split]
            omega
          rw [hid] at htot
          have hpos_extra : 1 ≤ (t - 2) * (q - 2 * Δ - 1) :=
            Nat.mul_pos (by omega) (by omega)
          omega

/-- **THEOREM 2.4 — FREIMAN'S (1959) `3k - 4` THEOREM OVER `ℤ`**:
    For every finite `Nodup` list `A : List Int` with `|A| ≥ 2` and every sumset cover
    `S : List Int` (`∀ a ∈ A, ∀ b ∈ A, a + b ∈ S`) with `|S| ≤ 3 * |A| - 4`,
    there exist `a₀ : Int`, `d : Nat` (`1 ≤ d`), and `L : Nat` with `L ≤ |S| - |A| + 1`
    such that every `a ∈ A` belongs to the arithmetic progression `{a₀ + j * d : 0 ≤ j < L}`. -/
theorem freiman_3k_minus_4_integer (A S : List Int)
    (hAnd : A.Nodup) (hk2 : 2 ≤ A.length)
    (hcov : ∀ a ∈ A, ∀ b ∈ A, a + b ∈ S)
    (hS_bound : S.length ≤ 3 * A.length - 4) :
    ∃ (a₀ : Int) (d L : Nat), 1 ≤ d ∧ L ≤ S.length - A.length + 1 ∧
      ∀ a ∈ A, ∃ j : Nat, j < L ∧ a = a₀ + (↑(j * d) : Int) := by
  -- Step 1: Find minimum element a₀ ∈ A!
  have hex_min : ∀ (l : List Int), 1 ≤ l.length → ∃ a₀ ∈ l, ∀ a ∈ l, a₀ ≤ a := by
    intro l; induction l with
    | nil => intro h; simp at h
    | cons x t ih =>
      intro _; cases t with
      | nil => exact ⟨x, List.mem_cons_self .., fun a ha => by rcases List.mem_singleton.mp ha with rfl; exact Int.le_refl _⟩
      | cons y ys =>
        rcases ih (by simp) with ⟨m0, hm0, hle⟩
        by_cases hxm : x ≤ m0
        · exact ⟨x, List.mem_cons_self .., fun a ha => by
            rcases List.mem_cons.mp ha with rfl | hat
            · exact Int.le_refl _
            · exact Int.le_trans hxm (hle a hat)⟩
        · exact ⟨m0, List.mem_cons_of_mem x hm0, fun a ha => by
            rcases List.mem_cons.mp ha with rfl | hat
            · omega
            · exact hle a hat⟩
  rcases hex_min A (by omega) with ⟨a₀, ha₀A, ha₀_min⟩
  -- Shift A to A1 : List Nat via Int.toNat (a - a₀)!
  let A1 : List Nat := A.map (fun a => Int.toNat (a - a₀))
  have hA1_len : A1.length = A.length := List.length_map ..
  have hA1_nd : A1.Nodup := by
    refine nodup_map_on ?_ hAnd
    intro x hx y hy hxy
    have h1 := ha₀_min x hx; have h2 := ha₀_min y hy
    have hc1 : (↑(Int.toNat (x - a₀)) : Int) = x - a₀ := Int.toNat_of_nonneg (by omega)
    have hc2 : (↑(Int.toNat (y - a₀)) : Int) = y - a₀ := Int.toNat_of_nonneg (by omega)
    omega
  have h0_in_A1 : 0 ∈ A1 := List.mem_map.mpr ⟨a₀, ha₀A, by simp⟩
  -- Find gcd d = listGcd A1!
  let d := listGcd A1
  have hd_pos : 1 ≤ d := by
    by_cases hd0 : d = 0
    · exfalso
      -- If listGcd A1 = 0, every element of A1 is 0 (contradicting Nodup + |A1| ≥ 2)!
      have hall0 : ∀ u ∈ A1, u = 0 := fun u hu => by
        have := listGcd_dvd_mem hu; rw [show listGcd A1 = 0 from hd0] at this; exact Nat.eq_zero_of_zero_dvd this
      cases hA1 : A1 with
      | nil => simp [hA1] at hA1_len; omega
      | cons x rest =>
        cases rest with
        | nil => simp [hA1] at hA1_len; omega
        | cons y _ =>
          have hx0 := hall0 x (by rw [hA1]; exact List.mem_cons_self ..)
          have hy0 := hall0 y (by rw [hA1]; exact List.mem_cons_of_mem x (List.mem_cons_self ..))
          rw [hA1] at hA1_nd
          exact (List.nodup_cons.mp hA1_nd).1 (by rw [hx0, ← hy0]; exact List.mem_cons_self ..)
    · omega
  -- Divide A1 by d to get A2!
  let A2 : List Nat := A1.map (· / d)
  have hA2_len : A2.length = A.length := by simp [A2, hA1_len]
  have hA2_nd : A2.Nodup := by
    refine nodup_map_on ?_ hA1_nd
    intro x hx y hy hxy
    have hdx := listGcd_dvd_mem hx
    have hdy := listGcd_dvd_mem hy
    have h1 := Nat.mul_div_cancel' hdx
    have h2 := Nat.mul_div_cancel' hdy
    rw [← h1, hxy, h2]
  have h0_in_A2 : 0 ∈ A2 := List.mem_map.mpr ⟨0, h0_in_A1, Nat.zero_div d⟩
  have hgcd_A2 : listGcd A2 = 1 := by
    have hd_mul : d * listGcd A2 ∣ d := by
      have hall : ∀ u ∈ A1, d * listGcd A2 ∣ u := by
        intro u hu
        have hdu : d ∣ u := listGcd_dvd_mem hu
        have hg : listGcd A2 ∣ u / d := listGcd_dvd_mem (List.mem_map.mpr ⟨u, hu, rfl⟩)
        rcases hg with ⟨q, hq⟩
        exact ⟨q, by rw [← Nat.mul_div_cancel' hdu, hq, Nat.mul_assoc]⟩
      exact dvd_listGcd_of_all hall
    have hle := Nat.le_of_dvd (by omega) hd_mul
    have hpos2 : 1 ≤ listGcd A2 := by
      by_cases h0 : listGcd A2 = 0
      · rw [h0, Nat.mul_zero] at hd_mul; have := Nat.eq_zero_of_zero_dvd hd_mul; omega
      · omega
    have hmul_le : d * listGcd A2 ≤ d * 1 := by simpa using hle
    have := Nat.le_of_mul_le_mul_left hmul_le (by omega)
    omega
  -- Find max m ∈ A2!
  have hex_max : ∀ (l : List Nat), 1 ≤ l.length → ∃ m ∈ l, ∀ x ∈ l, x ≤ m := by
    intro l; induction l with
    | nil => intro h; simp at h
    | cons x t ih =>
      intro _; cases t with
      | nil => exact ⟨x, List.mem_cons_self .., fun a ha => by rcases List.mem_singleton.mp ha with rfl; exact Nat.le_refl _⟩
      | cons y ys =>
        rcases ih (by simp) with ⟨m1, hm1, hge⟩
        by_cases hmx : m1 ≤ x
        · exact ⟨x, List.mem_cons_self .., fun a ha => by
            rcases List.mem_cons.mp ha with rfl | hat
            · exact Nat.le_refl _
            · exact Nat.le_trans (hge a hat) hmx⟩
        · exact ⟨m1, List.mem_cons_of_mem x hm1, fun a ha => by
            rcases List.mem_cons.mp ha with rfl | hat
            · omega
            · exact hge a hat⟩
  rcases hex_max A2 (by omega) with ⟨m, hmA2, hmax_A2⟩
  -- Build S2 : List Nat of length S.length covering A2 + A2!
  let S2 : List Nat := S.map (fun s => Int.toNat (s - 2 * a₀) / d)
  have hS2_len : S2.length = S.length := List.length_map ..
  have hS2_cov : ∀ u ∈ A2, ∀ v ∈ A2, u + v ∈ S2 := by
    intro u hu v hv
    rcases List.mem_map.mp hu with ⟨u1, hu1, rfl⟩
    rcases List.mem_map.mp hv with ⟨v1, hv1, rfl⟩
    rcases List.mem_map.mp hu1 with ⟨a, haA, rfl⟩
    rcases List.mem_map.mp hv1 with ⟨b, hbA, rfl⟩
    have hdu : d ∣ Int.toNat (a - a₀) := listGcd_dvd_mem hu1
    have hdv : d ∣ Int.toNat (b - a₀) := listGcd_dvd_mem hv1
    have h1 := ha₀_min a haA; have h2 := ha₀_min b hbA
    have hab_s : Int.toNat (a + b - 2 * a₀) = Int.toNat (a - a₀) + Int.toNat (b - a₀) := by
      have c1 : (↑(Int.toNat (a - a₀)) : Int) = a - a₀ := Int.toNat_of_nonneg (by omega)
      have c2 : (↑(Int.toNat (b - a₀)) : Int) = b - a₀ := Int.toNat_of_nonneg (by omega)
      have c3 : (↑(Int.toNat (a + b - 2 * a₀)) : Int) = a + b - 2 * a₀ := Int.toNat_of_nonneg (by omega)
      omega
    have hdiv_add : (Int.toNat (a - a₀) + Int.toNat (b - a₀)) / d =
        Int.toNat (a - a₀) / d + Int.toNat (b - a₀) / d := by
      rcases hdu with ⟨qu, hqu⟩
      rcases hdv with ⟨qv, hqv⟩
      rw [hqu, hqv, ← Nat.mul_add, Nat.mul_div_right _ hd_pos, Nat.mul_div_right _ hd_pos, Nat.mul_div_right _ hd_pos]
    exact List.mem_map.mpr ⟨a + b, hcov a haA b hbA, by rw [hab_s, hdiv_add]⟩
  have hm_le := freiman_3k_minus_4_normalized A2 S2 m hA2_nd (by omega) h0_in_A2 hmA2 hmax_A2 hgcd_A2
    hS2_cov (by rw [hS2_len, hA2_len]; exact hS_bound)
  rw [hS2_len, hA2_len] at hm_le
  refine ⟨a₀, d, m + 1, hd_pos, by omega, ?_⟩
  intro a haA
  have hu1 : Int.toNat (a - a₀) ∈ A1 := List.mem_map.mpr ⟨a, haA, rfl⟩
  let j := Int.toNat (a - a₀) / d
  have hjA2 : j ∈ A2 := List.mem_map.mpr ⟨Int.toNat (a - a₀), hu1, rfl⟩
  have hjle := hmax_A2 j hjA2
  refine ⟨j, by omega, ?_⟩
  have hdu : d ∣ Int.toNat (a - a₀) := listGcd_dvd_mem hu1
  have hmul : j * d = Int.toNat (a - a₀) := by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hdu
  have h1 := ha₀_min a haA
  have hc : (↑(Int.toNat (a - a₀)) : Int) = a - a₀ := Int.toNat_of_nonneg (by omega)
  rw [hmul, hc]; omega

end InverseFrontier.FreimanVosperPollard
