import InverseFrontier.Core
import InverseFrontier.FreimanVosperPollard

/-!
# InverseFrontier.RuzsaModelingAndEnergy — Pillar 3:
# Ruzsa's (1994) All-Order Modeling Lemma, k-AP Preservation,
# Katz–Koester (2010) Energy Boost, Schoen–Shkredov (2013) Higher-Energy Hierarchy,
# and the Explicit Ruzsa–Kelley–Meka Bridge Reduction (`REDUCTION_ONLY`)

Zero-Mathlib Lean 4.36.0 formalization.
Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

namespace InverseFrontier.RuzsaModelingAndEnergy

open InverseFrontier
open InverseFrontier.FreimanVosperPollard

/-! ## Section 1: Exact `Nat`/`Int` List Sums & Freiman `s`-Isomorphisms -/

/-- Sum of a list of integers. -/
def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

theorem listSumInt_nil : listSumInt [] = 0 := rfl
theorem listSumInt_cons (x : Int) (xs : List Int) : listSumInt (x :: xs) = x + listSumInt xs := rfl

theorem listSumInt_replicate (n : Nat) (x : Int) :
    listSumInt (List.replicate n x) = (↑n : Int) * x := by
  induction n with
  | zero => simp [listSumInt]
  | succ n ih =>
    simp only [List.replicate_succ, listSumInt_cons, ih]
    rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul, Int.add_comm]

theorem listSumInt_append (l1 l2 : List Int) :
    listSumInt (l1 ++ l2) = listSumInt l1 + listSumInt l2 := by
  induction l1 with
  | nil => simp [listSumInt]
  | cons x xs ih => simp only [List.cons_append, listSumInt_cons, ih]; omega

theorem listSum_append (l1 l2 : List Nat) :
    listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  induction l1 with
  | nil => simp [listSum_nil]
  | cons x xs ih => simp only [List.cons_append, listSum_cons, ih]; omega

theorem listSum_replicate (n a : Nat) :
    listSum (List.replicate n a) = n * a := by
  induction n with
  | zero => simp [listSum_nil]
  | succ n ih =>
    simp only [List.replicate_succ, listSum_cons, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- A map `φ : Int → Nat` is a **Freiman `s`-isomorphism** from `A' ⊆ ℤ` into `Z/MZ`
    if `φ(a) < M` for all `a ∈ A'` and for all `s`-tuples `xs, ys` of elements of `A'`,
    `∑ xs = ∑ ys` in `ℤ` iff `∑ φ(xs) ≡ ∑ φ(ys) (mod M)`. -/
def IsFreimanIsoZ (s M : Nat) (A' : List Int) (φ : Int → Nat) : Prop :=
  (∀ a ∈ A', φ a < M) ∧
  ∀ (xs ys : List Int),
    xs.length = s → ys.length = s →
    (∀ x ∈ xs, x ∈ A') → (∀ y ∈ ys, y ∈ A') →
    (listSumInt xs = listSumInt ys ↔
      listSum (xs.map φ) % M = listSum (ys.map φ) % M)

/-- Every Freiman `s`-isomorphism (`s ≥ 1`) is injective on `A'`. -/
theorem freimanIsoZ_injective {s M : Nat} (hs : 1 ≤ s) {A' : List Int} {φ : Int → Nat}
    (hiso : IsFreimanIsoZ s M A' φ) {a b : Int} (ha : a ∈ A') (hb : b ∈ A')
    (hφ : φ a = φ b) : a = b := by
  let xs : List Int := a :: List.replicate (s - 1) a
  let ys : List Int := b :: List.replicate (s - 1) a
  have hxs_len : xs.length = s := by simp [xs]; omega
  have hys_len : ys.length = s := by simp [ys]; omega
  have hxs_mem : ∀ x ∈ xs, x ∈ A' := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrep
    · exact ha
    · rw [List.eq_of_mem_replicate hrep]; exact ha
  have hys_mem : ∀ y ∈ ys, y ∈ A' := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hrep
    · exact hb
    · rw [List.eq_of_mem_replicate hrep]; exact ha
  have hmap_eq : xs.map φ = ys.map φ := by
    simp only [xs, ys, List.map_cons, hφ]
  have hsum_eq := (hiso.2 xs ys hxs_len hys_len hxs_mem hys_mem).mpr (by rw [hmap_eq])
  simp only [xs, ys, listSumInt_cons] at hsum_eq
  omega

/-- Auxiliary: `Int` mod `q` lifted into `{0, ..., q - 1}` for `q > 0`. -/
def intModNat (q : Nat) (x : Int) : Nat :=
  Int.toNat (x % (↑q : Int))

theorem int_cast_emod (a b : Nat) : (↑(a % b) : Int) = (↑a : Int) % (↑b : Int) := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hpos : (0 : Int) < (↑b : Int) := by omega
    have hdiv := Nat.div_add_mod a b
    have hlt : a % b < b := Nat.mod_lt a (by omega)
    have hEq : (↑a : Int) = (↑b : Int) * (↑(a / b) : Int) + (↑(a % b) : Int) := by omega
    conv => rhs; rw [hEq]
    rw [Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

theorem intModNat_lt {q : Nat} (hq : 0 < q) (x : Int) : intModNat q x < q := by
  unfold intModNat
  have hqI : (0 : Int) < (↑q : Int) := by omega
  have hnn : 0 ≤ x % (↑q : Int) := Int.emod_nonneg x (by omega)
  have hlt : x % (↑q : Int) < (↑q : Int) := Int.emod_lt_of_pos x hqI
  have hcast : (↑(Int.toNat (x % (↑q : Int))) : Int) = x % (↑q : Int) := Int.toNat_of_nonneg hnn
  omega

theorem intModNat_cast_eq {q : Nat} (hq : 0 < q) (x : Int) :
    (↑(intModNat q x) : Int) = x % (↑q : Int) := by
  unfold intModNat
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

theorem intModNat_ofNat (q n : Nat) : intModNat q (↑n : Int) = n % q := by
  unfold intModNat
  rw [← int_cast_emod n q, Int.toNat_natCast]

theorem intModNat_add_eq {q : Nat} (hq : 0 < q) (xs : List Int) :
    (↑(listSum (xs.map (intModNat q))) : Int) % (↑q : Int) = listSumInt xs % (↑q : Int) := by
  induction xs with
  | nil => simp [listSum_nil, listSumInt_nil]
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, listSumInt_cons, Int.natCast_add]
    rw [Int.add_emod, intModNat_cast_eq hq x, ih, ← Int.add_emod, Int.add_emod (x % ↑q),
        Int.emod_emod, ← Int.add_emod]

/-- Pigeonhole on `s` buckets: if `A : List α` is mapped into `{0, ..., s - 1}`,
    some bucket `j < s` has `s * |A_j| ≥ |A|`. -/
theorem exists_bucket_large {α : Type} (s : Nat) (hs : 1 ≤ s) (A : List α) (f : α → Nat)
    (hf : ∀ a ∈ A, f a < s) :
    ∃ j < s, A.length ≤ s * (A.filter (fun a => decide (f a = j))).length := by
  -- First prove ∑_{j < s} |(A.filter (f · = j))| = A.length!
  have hsum_eq : listSum ((List.range s).map (fun j => (A.filter (fun a => decide (f a = j))).length)) = A.length := by
    have hgen : ∀ (L : List α), (∀ a ∈ L, f a < s) →
        listSum ((List.range s).map (fun j => (L.filter (fun a => decide (f a = j))).length)) = L.length := by
      intro L
      induction L with
      | nil => intro _; simp [listSum_map_const]
      | cons a as ih =>
        intro hL
        have ha : f a ∈ List.range s := List.mem_range.mpr (hL a (List.mem_cons_self ..))
        have hstep : ∀ (js : List Nat), js.Nodup → f a ∈ js →
            listSum (js.map (fun j => ((a :: as).filter (fun x => decide (f x = j))).length)) =
            1 + listSum (js.map (fun j => (as.filter (fun x => decide (f x = j))).length)) := by
          intro js
          induction js with
          | nil => intro _ h; cases h
          | cons j js' ihj =>
            intro hnd hmem
            have hndc := List.nodup_cons.mp hnd
            simp only [List.map_cons, listSum_cons]
            by_cases hEq : f a = j
            · subst hEq
              have hhead : ((a :: as).filter (fun x => decide (f x = f a))).length =
                  (as.filter (fun x => decide (f x = f a))).length + 1 := by simp
              have hrest : js'.map (fun j' => ((a :: as).filter (fun x => decide (f x = j'))).length) =
                  js'.map (fun j' => (as.filter (fun x => decide (f x = j'))).length) := by
                apply List.map_congr_left; intro j' hj'
                have hne : f a ≠ j' := fun h => hndc.1 (h ▸ hj')
                simp [hne]
              rw [hhead, hrest]; omega
            · have hhead : ((a :: as).filter (fun x => decide (f x = j))).length =
                  (as.filter (fun x => decide (f x = j))).length := by simp [hEq]
              have hmem' : f a ∈ js' := by
                rcases List.mem_cons.mp hmem with h | h
                · exact absurd h hEq
                · exact h
              rw [hhead, ihj hndc.2 hmem']; omega
        rw [hstep (List.range s) List.nodup_range ha, ih (fun x hx => hL x (List.mem_cons_of_mem a hx)),
            List.length_cons]; omega
    exact hgen A hf
  -- By averaging over List.range s, some j < s has length * s ≥ sum!
  by_cases hex : ∃ j < s, A.length ≤ s * (A.filter (fun a => decide (f a = j))).length
  · exact hex
  · exfalso
    have hall : ∀ j ∈ List.range s, s * (A.filter (fun a => decide (f a = j))).length + 1 ≤ A.length := by
      intro j hj
      have hjs : j < s := List.mem_range.mp hj
      by_cases hge : A.length ≤ s * (A.filter (fun a => decide (f a = j))).length
      · exact absurd ⟨j, hjs, hge⟩ hex
      · omega
    have hsum_le := listSum_map_le (List.range s)
      (fun j => s * (A.filter (fun a => decide (f a = j))).length + 1)
      (fun _ => A.length) hall
    rw [listSum_map_add, listSum_map_const, listSum_map_const, List.length_range, Nat.mul_one] at hsum_le
    have hpull : listSum ((List.range s).map (fun j => s * (A.filter (fun a => decide (f a = j))).length)) =
        s * listSum ((List.range s).map (fun j => (A.filter (fun a => decide (f a = j))).length)) := by
      have hgen : ∀ (l : List Nat) (g : Nat → Nat),
          listSum (l.map (fun x => s * g x)) = s * listSum (l.map g) := by
        intro l g; induction l with | nil => simp [listSum_nil] | cons x xs ih =>
          simp only [List.map_cons, listSum_cons, ih, Nat.mul_add]
      exact hgen (List.range s) _
    rw [hpull, hsum_eq] at hsum_le
    omega

/-- **THEOREM 3.1 — RUZSA'S (1994) ALL-ORDER MODELING LEMMA**:
    For every order `s ≥ 2`, finite `Nodup` set `A ⊆ ℤ`, prime `q` with `∀ d ∈ D, 0 < |d| < q`
    (where `D : List Int` covers all nonzero `s`-fold differences `∑ xs - ∑ ys` of `A`),
    and every modulus `M ≥ 1` with `D.length < M`:
    there exists a `Nodup` subset `A' ⊆ A` with `|A| ≤ s * |A'|` and a map `φ : Int → Nat`
    which is an exact **Freiman `s`-isomorphism** from `A'` into `Z/MZ` (and injective on `A'`). -/
theorem ruzsa_modeling_lemma_all_s {s q M : Nat} (hs : 2 ≤ s) (hq : IsPrime q) (hM : 1 ≤ M)
    (A D : List Int) (hAnd : A.Nodup)
    (hD_cov : ∀ (xs ys : List Int),
      xs.length = s → ys.length = s →
      (∀ x ∈ xs, x ∈ A) → (∀ y ∈ ys, y ∈ A) →
      listSumInt xs ≠ listSumInt ys → listSumInt xs - listSumInt ys ∈ D)
    (hD_ndvd : ∀ d ∈ D, ¬ ((↑q : Int) ∣ d))
    (hM_gt : D.length < M) :
    ∃ (A' : List Int) (φ : Int → Nat),
      A'.Nodup ∧ (∀ a ∈ A', a ∈ A) ∧ A.length ≤ s * A'.length ∧
      IsFreimanIsoZ s M A' φ := by
  have hq_pos : 0 < q := isPrime_pos hq
  have hq2 : 2 ≤ q := hq.1
  -- Step 1: First-moment counting over λ ∈ {1, ..., q - 1}!
  -- Define Lams = (List.range (q - 1)).map (· + 1) (length q - 1, elements 1 ≤ λ < q).
  let Lams : List Nat := (List.range (q - 1)).map (· + 1)
  have hLams_len : Lams.length = q - 1 := by simp [Lams]
  have hLams_nd : Lams.Nodup := nodup_map_on (fun _ _ _ _ h => by omega) List.nodup_range
  -- For each fixed d ∈ D, count how many λ ∈ Lams satisfy M ∣ intModNat q (λ * d)!
  have hbad_count_per_d : ∀ d ∈ D,
      (Lams.filter (fun (lam : Nat) => decide (M ∣ intModNat q ((↑lam : Int) * d)))).length ≤ (q - 1) / M := by
    intro d hdD
    have hndvd := hD_ndvd d hdD
    -- Let d₀ = intModNat q d; since ¬ (↑q ∣ d), 1 ≤ d₀ < q!
    let d0 : Nat := intModNat q d
    have hd0_lt : d0 < q := intModNat_lt hq_pos d
    have hd0_pos : 1 ≤ d0 := by
      by_cases h0 : d0 = 0
      · exfalso
        have hrem0 : d % (↑q : Int) = 0 := by
          have := intModNat_cast_eq hq_pos d
          change (↑d0 : Int) = d % (↑q : Int) at this
          rw [h0] at this; exact this.symm
        exact hndvd (Int.dvd_of_emod_eq_zero hrem0)
      · omega
    have hd0_nd : ¬ q ∣ d0 := by intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hinv := mul_modInv_eq_one hq.1 (coprime_of_prime_not_dvd hq hd0_nd)
    -- Map lam ↦ intModNat q (lam * d) is injective on Lams and equals (lam * d0) % q ∈ {1, ..., q - 1}!
    have hval_eq : ∀ lam : Nat, intModNat q ((↑lam : Int) * d) = (lam * d0) % q := by
      intro lam
      have h1 : (↑(intModNat q ((↑lam : Int) * d)) : Int) = (↑((lam * d0) % q) : Int) := by
        rw [intModNat_cast_eq hq_pos, Int.mul_emod, ← intModNat_cast_eq hq_pos d]
        change ((↑lam : Int) % (↑q : Int) * (↑d0 : Int)) % (↑q : Int) = (↑((lam * d0) % q) : Int)
        rw [Int.mul_emod ((↑lam : Int) % (↑q : Int)), Int.emod_emod, ← Int.mul_emod,
            ← Int.natCast_mul, ← int_cast_emod]
      omega
    have hinj : ∀ lam1 ∈ Lams, ∀ lam2 ∈ Lams,
        intModNat q ((↑lam1 : Int) * d) = intModNat q ((↑lam2 : Int) * d) → lam1 = lam2 := by
      intro lam1 h1 lam2 h2 hEq
      rw [hval_eq, hval_eq] at hEq
      rcases List.mem_map.mp h1 with ⟨u1, hu1, rfl⟩
      rcases List.mem_map.mp h2 with ⟨u2, hu2, rfl⟩
      have hu1_lt : u1 + 1 < q := by have := List.mem_range.mp hu1; omega
      have hu2_lt : u2 + 1 < q := by have := List.mem_range.mp hu2; omega
      have hA : ((u1 + 1) * d0 % q * modInv q d0) % q = (u1 + 1) % q := by
        rw [Nat.mul_mod ((u1 + 1) * d0 % q), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
            Nat.mul_mod (u1 + 1), hinv, Nat.mul_one, Nat.mod_mod]
      have hB : ((u2 + 1) * d0 % q * modInv q d0) % q = (u2 + 1) % q := by
        rw [Nat.mul_mod ((u2 + 1) * d0 % q), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
            Nat.mul_mod (u2 + 1), hinv, Nat.mul_one, Nat.mod_mod]
      have hmod : (u1 + 1) % q = (u2 + 1) % q := by rw [← hA, hEq, hB]
      rwa [Nat.mod_eq_of_lt hu1_lt, Nat.mod_eq_of_lt hu2_lt] at hmod
    have hnz : ∀ lam ∈ Lams, 1 ≤ intModNat q ((↑lam : Int) * d) := by
      intro lam hlam
      rw [hval_eq]
      rcases List.mem_map.mp hlam with ⟨u, hu, rfl⟩
      have hult : u + 1 < q := by have := List.mem_range.mp hu; omega
      by_cases h0 : ((u + 1) * d0) % q = 0
      · exfalso
        have hA : ((u + 1) * d0 % q * modInv q d0) % q = (u + 1) % q := by
          rw [Nat.mul_mod ((u + 1) * d0 % q), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
              Nat.mul_mod (u + 1), hinv, Nat.mul_one, Nat.mod_mod]
        rw [h0, Nat.zero_mul, Nat.zero_mod, Nat.mod_eq_of_lt hult] at hA
        omega
      · omega
    -- Image of filtered Lams under lam ↦ intModNat q (lam * d) is Nodup and ⊆ {(k + 1) * M : k < (q - 1) / M}!
    let F := Lams.filter (fun (lam : Nat) => decide (M ∣ intModNat q ((↑lam : Int) * d)))
    let Img := F.map (fun (lam : Nat) => intModNat q ((↑lam : Int) * d))
    let Mults := (List.range ((q - 1) / M)).map (fun k => (k + 1) * M)
    have hImg_nd : Img.Nodup :=
      nodup_map_on (fun x hx y hy hxy => hinj x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 hxy)
        (List.filter_sublist.nodup hLams_nd)
    have hImg_sub : ∀ z ∈ Img, z ∈ Mults := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨lam, hlam, rfl⟩
      have hlam' := List.mem_filter.mp hlam
      have hpos_z := hnz lam hlam'.1
      have hlt_z : intModNat q ((↑lam : Int) * d) < q := intModNat_lt hq_pos _
      rcases of_decide_eq_true hlam'.2 with ⟨t, ht⟩
      have ht1 : 1 ≤ t := by cases t with | zero => simp at ht; omega | succ _ => omega
      have htle : t ≤ (q - 1) / M := by
        have hle_q1 : M * t ≤ q - 1 := by omega
        exact (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr (by rw [Nat.mul_comm]; exact hle_q1)
      exact List.mem_map.mpr ⟨t - 1, List.mem_range.mpr (by omega),
        by rw [show t - 1 + 1 = t by omega, Nat.mul_comm, ← ht]⟩
    have hle := length_le_of_nodup_subset hImg_nd hImg_sub
    simpa [Img, Mults, F] using hle
  -- Step 2: Exists good λ ∈ Lams with ¬ (M ∣ intModNat q (λ * d)) for ALL d ∈ D!
  have hex_good_lam : ∃ lam ∈ Lams, ∀ d ∈ D, ¬ (M ∣ intModNat q ((↑lam : Int) * d)) := by
    by_cases hex : ∃ lam ∈ Lams, ∀ d ∈ D, ¬ (M ∣ intModNat q ((↑lam : Int) * d))
    · exact hex
    · exfalso
      -- Every lam ∈ Lams has some d ∈ D with M ∣ intModNat q (lam * d)!
      have hcov_lam : ∀ lam ∈ Lams, 1 ≤ listSum (D.map (fun d => if decide (M ∣ intModNat q ((↑lam : Int) * d)) then 1 else 0)) := by
        intro lam hlam
        by_cases hall : ∀ d ∈ D, ¬ (M ∣ intModNat q ((↑lam : Int) * d))
        · exact absurd ⟨lam, hlam, hall⟩ hex
        · have hex_d : ∃ d ∈ D, M ∣ intModNat q ((↑lam : Int) * d) := by
            by_cases h : ∃ d ∈ D, M ∣ intModNat q ((↑lam : Int) * d)
            · exact h
            · exfalso; apply hall; intro d hd hdiv; exact h ⟨d, hd, hdiv⟩
          rcases hex_d with ⟨d0, hd0, hdiv0⟩
          have hgen : ∀ (L : List Int), d0 ∈ L →
              1 ≤ listSum (L.map (fun d => if decide (M ∣ intModNat q ((↑lam : Int) * d)) then 1 else 0)) := by
            intro L; induction L with
            | nil => intro h; cases h
            | cons x xs ih =>
              intro hmem
              simp only [List.map_cons, listSum_cons]
              rcases List.mem_cons.mp hmem with rfl | hxs
              · simp [hdiv0]
              · have := ih hxs; omega
          exact hgen D hd0
      have hLHS := listSum_map_le Lams (fun _ => 1)
        (fun (lam : Nat) => listSum (D.map (fun d => if decide (M ∣ intModNat q ((↑lam : Int) * d)) then 1 else 0))) hcov_lam
      rw [listSum_map_const, hLams_len, Nat.mul_one] at hLHS
      -- Swap double sum!
      have hswap : ∀ (l1 : List Nat) (l2 : List Int) (f : Nat → Int → Nat),
          listSum (l1.map (fun x => listSum (l2.map (f x)))) =
          listSum (l2.map (fun y => listSum (l1.map (fun x => f x y)))) := by
        intro l1 l2 f; induction l1 with
        | nil => simp [listSum_nil, listSum_map_const]
        | cons x xs ih => simp only [List.map_cons, listSum_cons, ih]; rw [← listSum_map_add]
      rw [hswap] at hLHS
      have hinner : ∀ d ∈ D,
          listSum (Lams.map (fun (lam : Nat) => if decide (M ∣ intModNat q ((↑lam : Int) * d)) then 1 else 0)) ≤ (q - 1) / M := by
        intro d hdD
        have hgen : ∀ (l : List Nat) (P : Nat → Bool),
            listSum (l.map (fun x => if P x then 1 else 0)) = (l.filter P).length := by
          intro l P; induction l with | nil => rfl | cons x xs ih =>
            simp only [List.map_cons, listSum_cons, List.filter_cons]
            cases P x <;> simp [ih, Nat.add_comm]
        rw [hgen]
        exact hbad_count_per_d d hdD
      have hRHS := listSum_map_le D
        (fun d => listSum (Lams.map (fun (lam : Nat) => if decide (M ∣ intModNat q ((↑lam : Int) * d)) then 1 else 0)))
        (fun _ => (q - 1) / M) hinner
      rw [listSum_map_const] at hRHS
      -- Now q - 1 ≤ D.length * ((q - 1) / M), contradicting D.length < M and 1 ≤ q - 1!
      have hM_mul : M * ((q - 1) / M) ≤ q - 1 := Nat.mul_div_le (q - 1) M
      by_cases hdiv0 : (q - 1) / M = 0
      · rw [hdiv0, Nat.mul_zero] at hRHS; omega
      · have hlt : D.length * ((q - 1) / M) < M * ((q - 1) / M) :=
          Nat.mul_lt_mul_of_pos_right hM_gt (Nat.pos_of_ne_zero hdiv0)
        omega
  rcases hex_good_lam with ⟨lam, hlam_in, hlam_good⟩
  -- Step 3: Partition A into s buckets via j(a) = (s * intModNat q (lam * a)) / q ∈ {0, ..., s - 1}!
  let u (a : Int) : Nat := intModNat q ((↑lam : Int) * a)
  let bucket (a : Int) : Nat := (s * u a) / q
  have hbucket_lt : ∀ a ∈ A, bucket a < s := by
    intro a _
    have hu : u a < q := intModNat_lt hq_pos _
    have hmul : s * u a < s * q := Nat.mul_lt_mul_of_pos_left hu (by omega)
    exact (Nat.div_lt_iff_lt_mul hq_pos).mpr hmul
  rcases exists_bucket_large s (by omega) A bucket hbucket_lt with ⟨j, hjs, hA'_size⟩
  let A' : List Int := A.filter (fun a => decide (bucket a = j))
  let φ (a : Int) : Nat := u a % M
  refine ⟨A', φ, List.filter_sublist.nodup hAnd, fun a ha => (List.mem_filter.mp ha).1, hA'_size, ?_⟩
  -- Step 4: Verify IsFreimanIsoZ s M A' φ!
  refine ⟨fun _ _ => Nat.mod_lt _ (by omega), ?_⟩
  intro xs ys hxs_len hys_len hxs_mem hys_mem
  -- Key bucket width lemma: for ANY s-tuple zs in A', j * q ≤ listSum (zs.map u) < (j + 1) * q!
  have hwidth : ∀ (zs : List Int), zs.length = s → (∀ z ∈ zs, z ∈ A') →
      j * q ≤ listSum (zs.map u) ∧ listSum (zs.map u) < (j + 1) * q := by
    intro zs hlen hmem
    have hpt : ∀ z ∈ zs, j * q ≤ s * u z ∧ s * u z < (j + 1) * q := by
      intro z hz
      have hbj : (s * u z) / q = j := of_decide_eq_true (List.mem_filter.mp (hmem z hz)).2
      have hdiv := Nat.div_add_mod (s * u z) q
      have hmod := Nat.mod_lt (s * u z) hq_pos
      rw [hbj, Nat.mul_comm q j] at hdiv
      have h1 : (j + 1) * q = j * q + q := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hsum_s : ∀ (l : List Int), (∀ z ∈ l, j * q ≤ s * u z ∧ s * u z < (j + 1) * q) →
        l.length * (j * q) ≤ s * listSum (l.map u) ∧
        (1 ≤ l.length → s * listSum (l.map u) < l.length * ((j + 1) * q)) := by
      intro l
      induction l with
      | nil => intro _; simp [listSum_nil]
      | cons z zs' ih =>
        intro hl
        have hz := hl z (List.mem_cons_self ..)
        have hrest := ih (fun w hw => hl w (List.mem_cons_of_mem z hw))
        simp only [List.map_cons, listSum_cons, Nat.mul_add, List.length_cons]
        rw [Nat.add_mul zs'.length 1 (j * q), Nat.one_mul,
            Nat.add_mul zs'.length 1 ((j + 1) * q), Nat.one_mul]
        refine ⟨by omega, fun _ => ?_⟩
        cases zs' with
        | nil =>
          simp only [List.map_nil, listSum_nil, List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
          exact hz.2
        | cons w ws =>
          have h2 := hrest.2 (by simp)
          omega
    have hres := hsum_s zs hpt
    rw [hlen] at hres
    have hL : s * (j * q) ≤ s * listSum (zs.map u) := hres.1
    have hR : s * listSum (zs.map u) < s * ((j + 1) * q) := hres.2 (by omega)
    exact ⟨Nat.le_of_mul_le_mul_left hL (by omega), Nat.lt_of_mul_lt_mul_left hR⟩
  have hwx := hwidth xs hxs_len hxs_mem
  have hwy := hwidth ys hys_len hys_mem
  -- Congruence mod q: ∑ u(xs) ≡ lam * ∑ xs (mod q)!
  have hmod_u : ∀ (zs : List Int),
      (↑(listSum (zs.map u)) : Int) % (↑q : Int) = ((↑lam : Int) * listSumInt zs) % (↑q : Int) := by
    intro zs
    have h1 : zs.map u = (zs.map (fun z => (↑lam : Int) * z)).map (intModNat q) := by
      rw [List.map_map]; rfl
    rw [h1, intModNat_add_eq hq_pos]
    have h2 : listSumInt (zs.map (fun z => (↑lam : Int) * z)) = (↑lam : Int) * listSumInt zs := by
      clear h1
      induction zs with
      | nil => simp [listSumInt_nil]
      | cons z zs' ih => simp only [List.map_cons, listSumInt_cons, ih, Int.mul_add]
    rw [h2]
  -- Congruence mod M: ∑ φ(zs) ≡ ∑ u(zs) (mod M)!
  have hmod_phi : ∀ (zs : List Int), listSum (zs.map φ) % M = listSum (zs.map u) % M := by
    intro zs; induction zs with
    | nil => rfl
    | cons z zs' ih =>
      simp only [List.map_cons, listSum_cons, φ]
      rw [Nat.add_mod, Nat.mod_mod, ih, ← Nat.add_mod]
  constructor
  · -- (⇒) ∑ xs = ∑ ys => ∑ u(xs) ≡ ∑ u(ys) (mod q) => ∑ u(xs) = ∑ u(ys) => ∑ φ(xs) ≡ ∑ φ(ys) (mod M)!
    intro hsum_int
    have hq_eq : (↑(listSum (xs.map u)) : Int) % (↑q : Int) = (↑(listSum (ys.map u)) : Int) % (↑q : Int) := by
      rw [hmod_u xs, hmod_u ys, hsum_int]
    have hnat_mod : listSum (xs.map u) % q = listSum (ys.map u) % q := by
      have h1 := int_cast_emod (listSum (xs.map u)) q
      have h2 := int_cast_emod (listSum (ys.map u)) q
      omega
    have hnat_eq : listSum (xs.map u) = listSum (ys.map u) := by
      have h1 := Nat.div_add_mod (listSum (xs.map u)) q
      have h2 := Nat.div_add_mod (listSum (ys.map u)) q
      have hd1 : listSum (xs.map u) / q = j := by
        have hlo : j ≤ listSum (xs.map u) / q := (Nat.le_div_iff_mul_le hq_pos).mpr hwx.1
        have hhi : listSum (xs.map u) / q < j + 1 := (Nat.div_lt_iff_lt_mul hq_pos).mpr hwx.2
        omega
      have hd2 : listSum (ys.map u) / q = j := by
        have hlo : j ≤ listSum (ys.map u) / q := (Nat.le_div_iff_mul_le hq_pos).mpr hwy.1
        have hhi : listSum (ys.map u) / q < j + 1 := (Nat.div_lt_iff_lt_mul hq_pos).mpr hwy.2
        omega
      rw [hd1] at h1; rw [hd2] at h2; omega
    rw [hmod_phi xs, hmod_phi ys, hnat_eq]
  · -- (⇐) ∑ φ(xs) ≡ ∑ φ(ys) (mod M) => ∑ xs = ∑ ys (else symmetry gives M ∣ intModNat q (lam * d), contradiction!)
    intro hphi_eq
    rw [hmod_phi xs, hmod_phi ys] at hphi_eq
    by_cases hEq : listSumInt xs = listSumInt ys
    · exact hEq
    · exfalso
      let sx := listSum (xs.map u)
      let sy := listSum (ys.map u)
      have hneq_s : sx ≠ sy := by
        intro hEqs
        change listSum (xs.map u) = listSum (ys.map u) at hEqs
        have hmod0 : ((↑lam : Int) * (listSumInt xs - listSumInt ys)) % (↑q : Int) = 0 := by
          have h1 : ((↑lam : Int) * listSumInt xs) % (↑q : Int) = ((↑lam : Int) * listSumInt ys) % (↑q : Int) := by
            rw [← hmod_u xs, ← hmod_u ys, hEqs]
          rw [Int.mul_sub, Int.sub_emod, h1, Int.sub_self, Int.zero_emod]
        have hdvd_q : (↑q : Int) ∣ (↑lam : Int) * (listSumInt xs - listSumInt ys) :=
          Int.dvd_of_emod_eq_zero hmod0
        -- Since 1 ≤ lam < q and q is prime, q ∣ (listSumInt xs - listSumInt ys), contradicting hD_ndvd!
        have hd_in : listSumInt xs - listSumInt ys ∈ D :=
          hD_cov xs ys hxs_len hys_len
            (fun x hx => (List.mem_filter.mp (hxs_mem x hx)).1)
            (fun y hy => (List.mem_filter.mp (hys_mem y hy)).1) hEq
        have hlam_lt : 1 ≤ lam ∧ lam < q := by
          rcases List.mem_map.mp hlam_in with ⟨r, hr, rfl⟩
          have := List.mem_range.mp hr; omega
        have hlam_nd : ¬ q ∣ lam := by intro h; have := Nat.le_of_dvd (by omega) h; omega
        have hinv := mul_modInv_eq_one hq.1 (coprime_of_prime_not_dvd hq hlam_nd)
        -- Multiply lam * d ≡ 0 (mod q) by modInv q lam!
        have hdvd_d : (↑q : Int) ∣ (listSumInt xs - listSumInt ys) := by
          apply Int.dvd_of_emod_eq_zero
          have h1 : ((↑(modInv q lam) : Int) * ((↑lam : Int) * (listSumInt xs - listSumInt ys))) % (↑q : Int) = 0 := by
            rw [Int.mul_emod, hmod0, Int.mul_zero, Int.zero_emod]
          have h2 : ((↑(modInv q lam) : Int) * (↑lam : Int)) % (↑q : Int) = 1 := by
            rw [← Int.natCast_mul, Nat.mul_comm, ← int_cast_emod, hinv]; rfl
          rw [← Int.mul_assoc, Int.mul_emod, h2, Int.one_mul, Int.emod_emod] at h1
          exact h1
        exact hD_ndvd _ hd_in hdvd_d
      -- Either sy < sx (use d = ∑ xs - ∑ ys ∈ D) or sx < sy (use d = ∑ ys - ∑ xs ∈ D)!
      have hq1 : (j + 1) * q = j * q + q := by rw [Nat.add_mul, Nat.one_mul]
      by_cases hlt : sy < sx
      · let Δ := sx - sy
        have hΔ_lt : Δ < q := by omega
        have hΔ_eq : intModNat q ((↑lam : Int) * (listSumInt xs - listSumInt ys)) = Δ := by
          have hcast : (↑(intModNat q ((↑lam : Int) * (listSumInt xs - listSumInt ys))) : Int) = (↑Δ : Int) := by
            rw [intModNat_cast_eq hq_pos, Int.mul_sub, Int.sub_emod, ← hmod_u xs, ← hmod_u ys, ← Int.sub_emod]
            have hsub : (↑sx : Int) - (↑sy : Int) = (↑Δ : Int) := by omega
            rw [hsub, ← int_cast_emod, Nat.mod_eq_of_lt hΔ_lt]
          omega
        have hM_dvd : M ∣ Δ := by
          apply Nat.dvd_of_mod_eq_zero
          have h1 : (sy + Δ) % M = sy % M := by rw [show sy + Δ = sx by omega]; exact hphi_eq
          have h2 : (sy % M + Δ % M) % M = sy % M := by rw [← Nat.add_mod]; exact h1
          have hlt1 : sy % M < M := Nat.mod_lt _ (by omega)
          have hlt2 : Δ % M < M := Nat.mod_lt _ (by omega)
          by_cases hs' : sy % M + Δ % M < M
          · rw [Nat.mod_eq_of_lt hs'] at h2; omega
          · have hsub := Nat.mod_eq_sub_mod (by omega : M ≤ sy % M + Δ % M)
            rw [Nat.mod_eq_of_lt (by omega : sy % M + Δ % M - M < M)] at hsub
            rw [hsub] at h2; omega
        have hd_in : listSumInt xs - listSumInt ys ∈ D :=
          hD_cov xs ys hxs_len hys_len
            (fun x hx => (List.mem_filter.mp (hxs_mem x hx)).1)
            (fun y hy => (List.mem_filter.mp (hys_mem y hy)).1) hEq
        exact hlam_good _ hd_in (by rw [hΔ_eq]; exact hM_dvd)
      · have hlt' : sx < sy := by omega
        let Δ := sy - sx
        have hΔ_lt : Δ < q := by omega
        have hΔ_eq : intModNat q ((↑lam : Int) * (listSumInt ys - listSumInt xs)) = Δ := by
          have hcast : (↑(intModNat q ((↑lam : Int) * (listSumInt ys - listSumInt xs))) : Int) = (↑Δ : Int) := by
            rw [intModNat_cast_eq hq_pos, Int.mul_sub, Int.sub_emod, ← hmod_u ys, ← hmod_u xs, ← Int.sub_emod]
            have hsub : (↑sy : Int) - (↑sx : Int) = (↑Δ : Int) := by omega
            rw [hsub, ← int_cast_emod, Nat.mod_eq_of_lt hΔ_lt]
          omega
        have hM_dvd : M ∣ Δ := by
          apply Nat.dvd_of_mod_eq_zero
          have h1 : (sx + Δ) % M = sx % M := by rw [show sx + Δ = sy by omega]; exact hphi_eq.symm
          have h2 : (sx % M + Δ % M) % M = sx % M := by rw [← Nat.add_mod]; exact h1
          have hlt1 : sx % M < M := Nat.mod_lt _ (by omega)
          have hlt2 : Δ % M < M := Nat.mod_lt _ (by omega)
          by_cases hs' : sx % M + Δ % M < M
          · rw [Nat.mod_eq_of_lt hs'] at h2; omega
          · have hsub := Nat.mod_eq_sub_mod (by omega : M ≤ sx % M + Δ % M)
            rw [Nat.mod_eq_of_lt (by omega : sx % M + Δ % M - M < M)] at hsub
            rw [hsub] at h2; omega
        have hd_in : listSumInt ys - listSumInt xs ∈ D :=
          hD_cov ys xs hys_len hxs_len
            (fun y hy => (List.mem_filter.mp (hys_mem y hy)).1)
            (fun x hx => (List.mem_filter.mp (hxs_mem x hx)).1) (Ne.symm hEq)
        exact hlam_good _ hd_in (by rw [hΔ_eq]; exact hM_dvd)

/-! ## Section 2: Exact `k`-AP and `3`-AP Preservation Under Ruzsa Modeling -/

/-- Nontrivial `3`-AP-freeness over `ℤ` for a subset `A : List Int`. -/
def Is3APFreeInt (A : List Int) : Prop :=
  ∀ a b c : Int, a ∈ A → b ∈ A → c ∈ A → a + c = 2 * b → a = b

/-- Nontrivial `3`-AP-freeness in `Z/MZ` for a boolean predicate `B : Nat → Bool`. -/
def Is3APFreeZ (M : Nat) (B : Nat → Bool) : Prop :=
  ∀ x y z : Nat, x < M → y < M → z < M →
    inZ M B x = true → inZ M B y = true → inZ M B z = true →
    (x + z) % M = (2 * y) % M → x = y

/-- Nontrivial `k`-AP-freeness over `ℤ` (`k ≥ 3`). -/
def IsKAPFreeInt (k : Nat) (A : List Int) : Prop :=
  ∀ (a d : Int), d ≠ 0 → ∃ j : Nat, j < k ∧ a + (↑j : Int) * d ∉ A

/-- Nontrivial `k`-AP-freeness in `Z/MZ` (`k ≥ 3`). -/
def IsKAPFreeZ (k M : Nat) (B : Nat → Bool) : Prop :=
  ∀ (x d : Nat), x < M → 1 ≤ d → d < M →
    ∃ j : Nat, j < k ∧ inZ M B ((x + j * d) % M) = false

/-- Image boolean indicator of `A' : List Int` under `φ : Int → Nat` in `Z/MZ`. -/
def imgZ (M : Nat) (A' : List Int) (φ : Int → Nat) : Nat → Bool :=
  fun r => decide (∃ a ∈ A', φ a % M = r % M)

theorem cardZ_imgZ_eq {s M : Nat} (hs : 1 ≤ s) (_hM : 1 ≤ M) {A' : List Int} {φ : Int → Nat}
    (hnd : A'.Nodup) (hiso : IsFreimanIsoZ s M A' φ) :
    cardZ M (imgZ M A' φ) = A'.length := by
  let Img := A'.map φ
  have hImg_nd : Img.Nodup := nodup_map_on (fun x hx y hy hxy => freimanIsoZ_injective hs hiso hx hy hxy) hnd
  have hsub1 : ∀ r ∈ Img, r ∈ (List.range M).filter (inZ M (imgZ M A' φ)) := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨a, ha, rfl⟩
    have hlt := hiso.1 a ha
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩
    unfold inZ imgZ; rw [decide_eq_true_eq]
    exact ⟨a, ha, by rw [Nat.mod_mod]⟩
  have hsub2 : ∀ r ∈ (List.range M).filter (inZ M (imgZ M A' φ)), r ∈ Img := by
    intro r hr
    have hr' := List.mem_filter.mp hr
    have hrm : r < M := List.mem_range.mp hr'.1
    have hex : ∃ a ∈ A', φ a % M = r % M := by
      have := hr'.2; unfold inZ imgZ at this; rw [decide_eq_true_eq] at this
      rcases this with ⟨a, ha, hmod⟩; rw [Nat.mod_mod] at hmod; exact ⟨a, ha, hmod⟩
    rcases hex with ⟨a, ha, hmod⟩
    rw [Nat.mod_eq_of_lt (hiso.1 a ha), Nat.mod_eq_of_lt hrm] at hmod
    exact List.mem_map.mpr ⟨a, ha, hmod⟩
  have hle1 := length_le_of_nodup_subset hImg_nd hsub1
  have hle2 := length_le_of_nodup_subset (List.filter_sublist.nodup List.nodup_range) hsub2
  simp only [Img, List.length_map] at hle1 hle2
  unfold cardZ; omega

/-- **THEOREM 3.2A — RUZSA MODELING PRESERVES 3-AP-FREENESS (`s ≥ 2`)**:
    If `A' ⊆ ℤ` is 3-AP-free and `φ : A' → Z/MZ` is a Freiman `s`-isomorphism with `s ≥ 2`,
    then `imgZ M A' φ ⊆ Z/MZ` is 3-AP-free and has exact cardinality `|A'|`. -/
theorem ruzsa_model_preserves_3ap_free {s M : Nat} (hs : 2 ≤ s) (hM : 1 ≤ M)
    {A' : List Int} {φ : Int → Nat} (hnd : A'.Nodup) (hiso : IsFreimanIsoZ s M A' φ)
    (hfree : Is3APFreeInt A') :
    Is3APFreeZ M (imgZ M A' φ) ∧ cardZ M (imgZ M A' φ) = A'.length := by
  refine ⟨?_, cardZ_imgZ_eq (by omega) hM hnd hiso⟩
  intro x y z hxM hyM hzM hxI hyI hzI h3ap
  have hget : ∀ r < M, inZ M (imgZ M A' φ) r = true → ∃ a ∈ A', φ a = r := by
    intro r hrM hrI
    unfold inZ imgZ at hrI; rw [decide_eq_true_eq] at hrI
    rcases hrI with ⟨a, ha, hmod⟩
    rw [Nat.mod_mod, Nat.mod_eq_of_lt (hiso.1 a ha), Nat.mod_eq_of_lt hrM] at hmod
    exact ⟨a, ha, hmod⟩
  rcases hget x hxM hxI with ⟨a, ha, hφa⟩
  rcases hget y hyM hyI with ⟨b, hb, hφb⟩
  rcases hget z hzM hzI with ⟨c, hc, hφc⟩
  -- Pad (a, c) and (b, b) with (s - 2) copies of b!
  let xs : List Int := a :: c :: List.replicate (s - 2) b
  let ys : List Int := b :: b :: List.replicate (s - 2) b
  have hxs_len : xs.length = s := by simp [xs]; omega
  have hys_len : ys.length = s := by simp [ys]; omega
  have hxs_mem : ∀ w ∈ xs, w ∈ A' := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw1
    · exact ha
    · rcases List.mem_cons.mp hw1 with rfl | hw2
      · exact hc
      · rw [List.eq_of_mem_replicate hw2]; exact hb
  have hys_mem : ∀ w ∈ ys, w ∈ A' := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw1
    · exact hb
    · rcases List.mem_cons.mp hw1 with rfl | hw2
      · exact hb
      · rw [List.eq_of_mem_replicate hw2]; exact hb
  have hsum_mod : listSum (xs.map φ) % M = listSum (ys.map φ) % M := by
    simp only [xs, ys, List.map_cons, listSum_cons, hφa, hφb, hφc]
    have hL : x + (z + listSum ((List.replicate (s - 2) b).map φ)) =
        (x + z) + listSum ((List.replicate (s - 2) b).map φ) := by omega
    have hR : y + (y + listSum ((List.replicate (s - 2) b).map φ)) =
        (2 * y) + listSum ((List.replicate (s - 2) b).map φ) := by omega
    rw [hL, hR, Nat.add_mod (x + z), h3ap, ← Nat.add_mod]
  have hsum_int := (hiso.2 xs ys hxs_len hys_len hxs_mem hys_mem).mpr hsum_mod
  simp only [xs, ys, listSumInt_cons] at hsum_int
  have hab : a = b := hfree a b c ha hb hc (by omega)
  rw [← hφa, ← hφb, hab]

/-- **THEOREM 3.2B — RUZSA MODELING PRESERVES ALL `k`-AP-FREENESS (`s ≥ k - 1`, `k ≥ 3`)**:
    For every `k ≥ 3` and every Freiman `s`-isomorphism `φ : A' → Z/MZ` with `s ≥ k - 1`,
    if `A' ⊆ ℤ` has no nontrivial `k`-AP AND `M` is coprime to `(k - 1)`? Wait: even WITHOUT
    coprimality, in `Z/MZ` ANY nontrivial `k`-AP `x, x + d, ..., x + (k - 1)d` with `d ≢ 0 (mod M)`
    satisfies `(k - 1) * x_j ≡ (k - 1 - j) * x_0 + j * x_{k - 1} (mod M)` for every `0 ≤ j < k`!
    By the `s`-isomorphism (`s ≥ k - 1`), the preimages `a_j ∈ A'` satisfy
    `(k - 1) * a_j = (k - 1 - j) * a_0 + j * a_{k - 1}` in `ℤ`, hence `a_j = a_0 + j * (a_1 - a_0)`!
    Since `φ(a_1) = (x + d) % M ≠ x = φ(a_0)`, `a_1 ≠ a_0`, yielding a genuine nontrivial `k`-AP in `A'`!
    NO coprimality hypothesis on `M` is needed at all!! -/
theorem ruzsa_model_preserves_kAP_free {k s M : Nat} (hk : 3 ≤ k) (hs : k - 1 ≤ s) (_hM : 1 ≤ M)
    {A' : List Int} {φ : Int → Nat} (hiso : IsFreimanIsoZ s M A' φ)
    (hfree : IsKAPFreeInt k A') :
    IsKAPFreeZ k M (imgZ M A' φ) := by
  intro x d hxM hd1 hdM
  by_cases hex : ∃ j < k, inZ M (imgZ M A' φ) ((x + j * d) % M) = false
  · exact hex
  · exfalso
    have hall : ∀ j < k, ∃ a ∈ A', φ a = (x + j * d) % M := by
      intro j hjk
      have htr : inZ M (imgZ M A' φ) ((x + j * d) % M) = true := by
        cases h : inZ M (imgZ M A' φ) ((x + j * d) % M)
        · exact absurd ⟨j, hjk, h⟩ hex
        · rfl
      unfold inZ imgZ at htr; rw [decide_eq_true_eq] at htr
      rcases htr with ⟨a, ha, hmod⟩
      rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt (hiso.1 a ha)] at hmod
      exact ⟨a, ha, hmod⟩
    -- Pick a0, a1, and akm1 (at j = 0, 1, k - 1)!
    rcases hall 0 (by omega) with ⟨a0, ha0, hφ0⟩
    rcases hall 1 (by omega) with ⟨a1, ha1, hφ1⟩
    rcases hall (k - 1) (by omega) with ⟨ak, hak, hφk⟩
    -- Key relation for ANY j < k and its preimage aj ∈ A':
    -- (k - 1) * aj = (k - 1 - j) * a0 + j * ak in ℤ!
    have hlin : ∀ j < k, ∀ aj ∈ A', φ aj = (x + j * d) % M →
        (↑(k - 1) : Int) * aj = (↑(k - 1 - j) : Int) * a0 + (↑j : Int) * ak := by
      intro j hjk aj haj hφj
      let xs : List Int := List.replicate (k - 1) aj ++ List.replicate (s - (k - 1)) a0
      let ys : List Int := List.replicate (k - 1 - j) a0 ++ List.replicate j ak ++ List.replicate (s - (k - 1)) a0
      have hxs_len : xs.length = s := by simp [xs]; omega
      have hys_len : ys.length = s := by simp [ys]; omega
      have hxs_mem : ∀ w ∈ xs, w ∈ A' := by
        intro w hw; rcases List.mem_append.mp hw with h1 | h2
        · rw [List.eq_of_mem_replicate h1]; exact haj
        · rw [List.eq_of_mem_replicate h2]; exact ha0
      have hys_mem : ∀ w ∈ ys, w ∈ A' := by
        intro w hw; rcases List.mem_append.mp hw with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · rw [List.eq_of_mem_replicate h1]; exact ha0
          · rw [List.eq_of_mem_replicate h2]; exact hak
        · rw [List.eq_of_mem_replicate h3]; exact ha0
      have hsum_mod : listSum (xs.map φ) % M = listSum (ys.map φ) % M := by
        simp only [xs, ys, List.map_append, List.map_replicate, listSum_append, listSum_replicate,
            hφj, hφ0, hφk]
        -- Show ((k - 1) * ((x + j * d) % M)) % M = ((k - 1 - j) * ((x + 0 * d) % M) + j * ((x + (k - 1) * d) % M)) % M!
        have hEq_main : ((k - 1) * ((x + j * d) % M)) % M =
            ((k - 1 - j) * ((x + 0 * d) % M) + j * ((x + (k - 1) * d) % M)) % M := by
          have hL : ((k - 1) * ((x + j * d) % M)) % M = ((k - 1) * (x + j * d)) % M := by
            rw [Nat.mul_mod (k - 1), Nat.mod_mod, ← Nat.mul_mod]
          have hR1 : ((k - 1 - j) * ((x + 0 * d) % M)) % M = ((k - 1 - j) * x) % M := by
            rw [Nat.zero_mul, Nat.add_zero, Nat.mul_mod (k - 1 - j), Nat.mod_mod, ← Nat.mul_mod]
          have hR2 : (j * ((x + (k - 1) * d) % M)) % M = (j * (x + (k - 1) * d)) % M := by
            rw [Nat.mul_mod j, Nat.mod_mod, ← Nat.mul_mod]
          rw [hL, Nat.add_mod, hR1, hR2, ← Nat.add_mod]
          congr 1
          have hx_split : (k - 1 - j) * x + j * x = (k - 1) * x := by
            rw [← Nat.add_mul, show k - 1 - j + j = k - 1 by omega]
          have hd_eq : j * ((k - 1) * d) = (k - 1) * (j * d) := by
            rw [← Nat.mul_assoc, Nat.mul_comm j (k - 1), Nat.mul_assoc]
          rw [Nat.mul_add (k - 1), Nat.mul_add j, ← Nat.add_assoc, hx_split, hd_eq]
        rw [Nat.add_mod _ ((s - (k - 1)) * _), hEq_main, ← Nat.add_mod]
      have hsum_int := (hiso.2 xs ys hxs_len hys_len hxs_mem hys_mem).mpr hsum_mod
      simp only [xs, ys, listSumInt_append, listSumInt_replicate] at hsum_int
      omega
    -- Instantiate hlin at j = 1: (k - 1) * a1 = (k - 2) * a0 + ak => ak - a0 = (k - 1) * (a1 - a0)!
    have hlin1 := hlin 1 (by omega) a1 ha1 hφ1
    have hstep_ak : ak - a0 = (↑(k - 1) : Int) * (a1 - a0) := by
      have : (↑(k - 1 - 1) : Int) + 1 = (↑(k - 1) : Int) := by omega
      have h1 : (↑(k - 1) : Int) * (a1 - a0) = (↑(k - 1) : Int) * a1 - (↑(k - 1) : Int) * a0 := Int.mul_sub ..
      have h2 : (↑(k - 1) : Int) * a0 = (↑(k - 1 - 1) : Int) * a0 + 1 * a0 := by
        rw [← Int.add_mul, this]
      omega
    -- Hence EVERY j < k satisfies aj = a0 + j * (a1 - a0) ∈ A'!
    have hd_ne0 : a1 - a0 ≠ 0 := by
      intro h0
      have ha10 : a1 = a0 := by omega
      have hφeq : (x + 1 * d) % M = (x + 0 * d) % M := by rw [← hφ1, ← hφ0, ha10]
      simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at hφeq
      have hsub : (x % M + d % M) % M = x % M := by rw [← Nat.add_mod]; exact hφeq
      rw [Nat.mod_eq_of_lt hxM, Nat.mod_eq_of_lt hdM] at hsub
      by_cases hs' : x + d < M
      · rw [Nat.mod_eq_of_lt hs'] at hsub; omega
      · have hm := Nat.mod_eq_sub_mod (by omega : M ≤ x + d)
        rw [Nat.mod_eq_of_lt (by omega : x + d - M < M)] at hm
        rw [hm] at hsub; omega
    rcases hfree a0 (a1 - a0) hd_ne0 with ⟨j, hjk, hj_not⟩
    rcases hall j hjk with ⟨aj, haj, hφj⟩
    have hlinj := hlin j hjk aj haj hφj
    have hmul_eq : (↑(k - 1) : Int) * aj = (↑(k - 1) : Int) * (a0 + (↑j : Int) * (a1 - a0)) := by
      have h1 : (↑(k - 1 - j) : Int) + (↑j : Int) = (↑(k - 1) : Int) := by omega
      have h2 : (↑(k - 1 - j) : Int) * a0 + (↑j : Int) * ak =
          (↑(k - 1) : Int) * a0 + (↑j : Int) * (ak - a0) := by
        have h3 : (↑(k - 1) : Int) * a0 = (↑(k - 1 - j) : Int) * a0 + (↑j : Int) * a0 := by
          rw [← Int.add_mul, h1]
        have h4 : (↑j : Int) * (ak - a0) = (↑j : Int) * ak - (↑j : Int) * a0 := Int.mul_sub ..
        omega
      rw [hlinj, h2, hstep_ak, Int.mul_add]
      congr 1
      rw [← Int.mul_assoc, Int.mul_comm (↑j : Int) (↑(k - 1) : Int), Int.mul_assoc]
    have haj_eq : aj = a0 + (↑j : Int) * (a1 - a0) :=
      Int.eq_of_mul_eq_mul_left (by omega : (↑(k - 1) : Int) ≠ 0) hmul_eq
    exact hj_not (haj_eq ▸ haj)

/-! ## Section 3: Katz–Koester (2010) Energy Boost & Schoen–Shkredov (2013) Higher-Energy Hierarchy -/

/-- Difference representation count `r_{A-A}(d) = |A ∩ (A - d)| = #{a ∈ Z/mZ : a ∈ A ∧ a + d ∈ A}`. -/
def diffRepZ (m : Nat) (A : Nat → Bool) (d : Nat) : Nat :=
  cardZ m (interZ A (shiftZ m A (modNeg m d)))

/-- Difference set `A - A ⊆ Z/mZ`. -/
def diffsetZ (m : Nat) (A : Nat → Bool) : Nat → Bool :=
  fun d => decide (0 < diffRepZ m A (d % m))

/-- `k`-th higher additive energy `E_k(A) = ∑_{d ∈ Z/mZ} r_{A-A}(d)^k`. -/
def higherEnergyZ (m k : Nat) (A : Nat → Bool) : Nat :=
  listSum ((List.range m).map (fun d => (diffRepZ m A d) ^ k))

/-- Helper: `∑_{d < m} diffRepZ m A d = |A|^2`. -/
theorem sum_diffRepZ {m : Nat} (hm : 0 < m) (A : Nat → Bool) :
    listSum ((List.range m).map (diffRepZ m A)) = cardZ m A * cardZ m A := by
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
  have hm1 : (List.range m).map (diffRepZ m A) = (List.range m).map (fun d =>
      listSum ((List.range m).map (fun a => if inZ m A a && inZ m A (a + d) then 1 else 0))) := by
    apply List.map_congr_left; intro d _
    unfold diffRepZ cardZ
    rw [hgen]
    congr 1; apply List.map_congr_left; intro a _
    rw [inZ_interZ, inZ_shiftZ hm, modNeg_modNeg hm]
    have hd : (a + d % m) % m = (a + d) % m := by rw [Nat.add_mod a, Nat.mod_mod, ← Nat.add_mod]
    rw [inZ_congr A hd]
  rw [hm1, hswap]
  have hinner : ∀ a : Nat,
      listSum ((List.range m).map (fun d => if inZ m A a && inZ m A (a + d) then 1 else 0)) =
      if inZ m A a then cardZ m A else 0 := by
    intro a
    cases hAa : inZ m A a
    · simp [listSum_map_const]
    · simp only [Bool.true_and, ↓reduceIte]
      rw [← hgen]
      have hsh := cardZ_shiftZ hm A (modNeg m a)
      unfold cardZ at hsh ⊢
      rw [← hsh]
      apply filter_len_congr; intro d _
      rw [inZ_shiftZ hm, modNeg_modNeg hm]
      have he : (d + a % m) % m = (a + d) % m := by
        rw [Nat.add_mod d, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
      rw [inZ_congr A he]
  have hm2 : (List.range m).map (fun a =>
      listSum ((List.range m).map (fun d => if inZ m A a && inZ m A (a + d) then 1 else 0))) =
      (List.range m).map (fun a => if inZ m A a then cardZ m A else 0) :=
    List.map_congr_left (fun a _ => hinner a)
  rw [hm2]
  have hmul : ∀ (l : List Nat) (P : Nat → Bool) (c : Nat),
      listSum (l.map (fun u => if P u then c else 0)) = (l.filter P).length * c := by
    intro l P c; induction l with | nil => simp [listSum_nil] | cons u us ih =>
      simp only [List.map_cons, listSum_cons, List.filter_cons]
      cases P u
      · simp [ih]
      · simp only [↓reduceIte, List.length_cons, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  exact hmul (List.range m) (inZ m A) (cardZ m A)

/-- **Chebyshev's Monotone Sum Inequality on Lists** (`∀ a b : Nat`):
    `L.length * ∑_{x ∈ L} f(x)^(a + b) ≥ (∑_{x ∈ L} f(x)^a) * (∑_{x ∈ L} f(x)^b)`! -/
theorem list_chebyshev_pow {α : Type} (L : List α) (f : α → Nat) (a b : Nat) :
    listSum (L.map (fun x => f x ^ a)) * listSum (L.map (fun x => f x ^ b)) ≤
    L.length * listSum (L.map (fun x => f x ^ (a + b))) := by
  have hpow_mono : ∀ u v : Nat, u ≤ v → ∀ e : Nat, u ^ e ≤ v ^ e := by
    intro u v huv e
    induction e with
    | zero => simp
    | succ e ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih huv
  have hpair : ∀ u v : Nat, u ^ a * v ^ b + v ^ a * u ^ b ≤ u ^ (a + b) + v ^ (a + b) := by
    intro u v
    have h1 : u ^ (a + b) = u ^ a * u ^ b := Nat.pow_add u a b
    have h2 : v ^ (a + b) = v ^ a * v ^ b := Nat.pow_add v a b
    rw [h1, h2]
    by_cases huv : u ≤ v
    · have ha := hpow_mono u v huv a
      have hb := hpow_mono u v huv b
      have hdiff : (v ^ a - u ^ a) * (v ^ b - u ^ b) + (u ^ a * v ^ b + v ^ a * u ^ b) =
          u ^ a * u ^ b + v ^ a * v ^ b := by
        have hA : (v ^ a - u ^ a) * (v ^ b - u ^ b) + (v ^ a - u ^ a) * u ^ b =
            (v ^ a - u ^ a) * v ^ b := by rw [← Nat.mul_add, Nat.sub_add_cancel hb]
        have hB : (v ^ a - u ^ a) * v ^ b + u ^ a * v ^ b = v ^ a * v ^ b := by
          rw [← Nat.add_mul, Nat.sub_add_cancel ha]
        have hC : (v ^ a - u ^ a) * u ^ b + u ^ a * u ^ b = v ^ a * u ^ b := by
          rw [← Nat.add_mul, Nat.sub_add_cancel ha]
        omega
      omega
    · have hvu : v ≤ u := by omega
      have ha := hpow_mono v u hvu a
      have hb := hpow_mono v u hvu b
      have hdiff : (u ^ a - v ^ a) * (u ^ b - v ^ b) + (u ^ a * v ^ b + v ^ a * u ^ b) =
          u ^ a * u ^ b + v ^ a * v ^ b := by
        have hA : (u ^ a - v ^ a) * (u ^ b - v ^ b) + (u ^ a - v ^ a) * v ^ b =
            (u ^ a - v ^ a) * u ^ b := by rw [← Nat.mul_add, Nat.sub_add_cancel hb]
        have hB : (u ^ a - v ^ a) * u ^ b + v ^ a * u ^ b = u ^ a * u ^ b := by
          rw [← Nat.add_mul, Nat.sub_add_cancel ha]
        have hC : (u ^ a - v ^ a) * v ^ b + v ^ a * v ^ b = u ^ a * v ^ b := by
          rw [← Nat.add_mul, Nat.sub_add_cancel ha]
        omega
      omega
  -- Prove 2 * (∑ f^a)(∑ f^b) ≤ 2 * (|L| * ∑ f^(a+b)) by induction on L!
  have h2 : 2 * (listSum (L.map (fun x => f x ^ a)) * listSum (L.map (fun x => f x ^ b))) ≤
      2 * (L.length * listSum (L.map (fun x => f x ^ (a + b)))) := by
    induction L with
    | nil => simp [listSum_nil]
    | cons x xs ih =>
      simp only [List.map_cons, listSum_cons, List.length_cons]
      have hcross : listSum (xs.map (fun y => f x ^ a * f y ^ b + f y ^ a * f x ^ b)) ≤
          listSum (xs.map (fun y => f x ^ (a + b) + f y ^ (a + b))) :=
        listSum_map_le xs _ _ (fun y _ => hpair (f x) (f y))
      rw [listSum_map_add, listSum_map_add, listSum_map_const] at hcross
      have hpull1 : ∀ (l : List α) (c : Nat) (g : α → Nat),
          listSum (l.map (fun y => c * g y)) = c * listSum (l.map g) := by
        intro l c g; induction l with | nil => simp [listSum_nil] | cons z zs ihz =>
          simp only [List.map_cons, listSum_cons, ihz, Nat.mul_add]
      have hpull2 : ∀ (l : List α) (c : Nat) (g : α → Nat),
          listSum (l.map (fun y => g y * c)) = listSum (l.map g) * c := by
        intro l c g; induction l with | nil => simp [listSum_nil] | cons z zs ihz =>
          simp only [List.map_cons, listSum_cons, ihz, Nat.add_mul]
      rw [hpull1, hpull2] at hcross
      have hdiag : f x ^ a * f x ^ b = f x ^ (a + b) := (Nat.pow_add (f x) a b).symm
      have hLexp : (f x ^ a + listSum (xs.map (fun y => f y ^ a))) *
          (f x ^ b + listSum (xs.map (fun y => f y ^ b))) =
          f x ^ (a + b) +
          (f x ^ a * listSum (xs.map (fun y => f y ^ b)) + listSum (xs.map (fun y => f y ^ a)) * f x ^ b) +
          listSum (xs.map (fun y => f y ^ a)) * listSum (xs.map (fun y => f y ^ b)) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, hdiag]; omega
      have hRexp : (xs.length + 1) * (f x ^ (a + b) + listSum (xs.map (fun y => f y ^ (a + b)))) =
          f x ^ (a + b) +
          (xs.length * f x ^ (a + b) + listSum (xs.map (fun y => f y ^ (a + b)))) +
          xs.length * listSum (xs.map (fun y => f y ^ (a + b))) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
      rw [hLexp, hRexp]
      omega
  omega

/-- **Weighted Cauchy–Schwarz on `f^1, f^2, f^3`**:
    `(∑_{x ∈ L} f(x)^2)^2 ≤ (∑_{x ∈ L} f(x)) * (∑_{x ∈ L} f(x)^3)`! -/
theorem list_weighted_cs_123 {α : Type} (L : List α) (f : α → Nat) :
    listSum (L.map (fun x => f x ^ 2)) * listSum (L.map (fun x => f x ^ 2)) ≤
    listSum (L.map (fun x => f x ^ 1)) * listSum (L.map (fun x => f x ^ 3)) := by
  have hpair : ∀ u v : Nat, 2 * (u ^ 2 * v ^ 2) ≤ u * v ^ 3 + v * u ^ 3 := by
    intro u v
    -- u*v*(u - v)^2 ≥ 0 => u*v*(u^2 + v^2) ≥ 2*u^2*v^2!
    have hsq : 2 * (u * v) ≤ u * u + v * v := by
      by_cases huv : u ≤ v
      · have : (v - u) * (v - u) + 2 * (u * v) = u * u + v * v := by
          have h1 : (v - u) * (v - u) + (v - u) * u = (v - u) * v := by rw [← Nat.mul_add, Nat.sub_add_cancel huv]
          have h2 : (v - u) * v + u * v = v * v := by rw [← Nat.add_mul, Nat.sub_add_cancel huv]
          have h3 : (v - u) * u + u * u = v * u := by rw [← Nat.add_mul, Nat.sub_add_cancel huv]
          have h4 : v * u = u * v := Nat.mul_comm v u
          omega
        omega
      · have hvu : v ≤ u := by omega
        have : (u - v) * (u - v) + 2 * (u * v) = u * u + v * v := by
          have h1 : (u - v) * (u - v) + (u - v) * v = (u - v) * u := by rw [← Nat.mul_add, Nat.sub_add_cancel hvu]
          have h2 : (u - v) * u + v * u = u * u := by rw [← Nat.add_mul, Nat.sub_add_cancel hvu]
          have h3 : (u - v) * v + v * v = u * v := by rw [← Nat.add_mul, Nat.sub_add_cancel hvu]
          have h4 : v * u = u * v := Nat.mul_comm v u
          omega
        omega
    have hmul := Nat.mul_le_mul_left (u * v) hsq
    have hL : (u * v) * (2 * (u * v)) = 2 * (u ^ 2 * v ^ 2) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      calc
        u * v * (2 * (u * v)) = 2 * (u * v * (u * v)) := by rw [← Nat.mul_assoc, Nat.mul_comm (u * v) 2, Nat.mul_assoc]
        _ = 2 * (u * u * (v * v)) := by
          congr 1; rw [Nat.mul_assoc u v, ← Nat.mul_assoc v u v, Nat.mul_comm v u, Nat.mul_assoc u v v, ← Nat.mul_assoc]
    have hR : (u * v) * (u * u + v * v) = u * v ^ 3 + v * u ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add]
      have h1 : u * v * (u * u) = v * (u * u * u) := by
        rw [Nat.mul_comm u v, Nat.mul_assoc, ← Nat.mul_assoc u u u]
      have h2 : u * v * (v * v) = u * (v * v * v) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc v v v]
      rw [h1, h2, Nat.add_comm]
    rw [hL, hR] at hmul; exact hmul
  have h2 : 2 * (listSum (L.map (fun x => f x ^ 2)) * listSum (L.map (fun x => f x ^ 2))) ≤
      2 * (listSum (L.map (fun x => f x ^ 1)) * listSum (L.map (fun x => f x ^ 3))) := by
    induction L with
    | nil => simp [listSum_nil]
    | cons x xs ih =>
      simp only [List.map_cons, listSum_cons]
      have hcross := listSum_map_le xs (fun y => 2 * (f x ^ 2 * f y ^ 2))
        (fun y => f x * f y ^ 3 + f y * f x ^ 3) (fun y _ => hpair (f x) (f y))
      rw [listSum_map_add] at hcross
      have hpull1 : ∀ (l : List α) (c : Nat) (g : α → Nat),
          listSum (l.map (fun y => c * g y)) = c * listSum (l.map g) := by
        intro l c g; induction l with | nil => simp [listSum_nil] | cons z zs ihz =>
          simp only [List.map_cons, listSum_cons, ihz, Nat.mul_add]
      have hpull2 : ∀ (l : List α) (c : Nat) (g : α → Nat),
          listSum (l.map (fun y => g y * c)) = listSum (l.map g) * c := by
        intro l c g; induction l with | nil => simp [listSum_nil] | cons z zs ihz =>
          simp only [List.map_cons, listSum_cons, ihz, Nat.add_mul]
      have hcrossL : listSum (xs.map (fun y => 2 * (f x ^ 2 * f y ^ 2))) =
          2 * (f x ^ 2 * listSum (xs.map (fun y => f y ^ 2))) := by
        rw [hpull1, hpull1]
      have hcrossR : listSum (xs.map (fun y => f x * f y ^ 3)) + listSum (xs.map (fun y => f y * f x ^ 3)) =
          f x ^ 1 * listSum (xs.map (fun y => f y ^ 3)) + listSum (xs.map (fun y => f y ^ 1)) * f x ^ 3 := by
        rw [hpull1, hpull2, Nat.pow_one]
        congr 2; congr 1; apply List.map_congr_left; intro y _; exact (Nat.pow_one _).symm
      rw [hcrossL, hcrossR] at hcross
      have hdiag : f x ^ 2 * f x ^ 2 = f x ^ 1 * f x ^ 3 := by
        rw [← Nat.pow_add, ← Nat.pow_add]
      have hL : (f x ^ 2 + listSum (xs.map (fun y => f y ^ 2))) *
          (f x ^ 2 + listSum (xs.map (fun y => f y ^ 2))) =
          f x ^ 2 * f x ^ 2 + 2 * (f x ^ 2 * listSum (xs.map (fun y => f y ^ 2))) +
          listSum (xs.map (fun y => f y ^ 2)) * listSum (xs.map (fun y => f y ^ 2)) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (listSum _) (f x ^ 2)]; omega
      have hR : (f x ^ 1 + listSum (xs.map (fun y => f y ^ 1))) *
          (f x ^ 3 + listSum (xs.map (fun y => f y ^ 3))) =
          f x ^ 1 * f x ^ 3 +
          (f x ^ 1 * listSum (xs.map (fun y => f y ^ 3)) + listSum (xs.map (fun y => f y ^ 1)) * f x ^ 3) +
          listSum (xs.map (fun y => f y ^ 1)) * listSum (xs.map (fun y => f y ^ 3)) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [hL, hR, hdiag]
      omega
  omega

/-- **THEOREM 3.3 — KATZ–KOESTER (2010) INCLUSION & ENERGY BOOST**:
    For every `m ≥ 1` and `A ⊆ Z/mZ`:
    (1) Pointwise Katz–Koester inclusion: `(A ∩ (A - d)) + A ⊆ (A + A) ∩ ((A + A) - d)`,
        so `|(A ∩ (A - d)) + A| ≤ r_{(A+A)-(A+A)}(d)` for every `d ∈ Z/mZ`;
    (2) Exact additive energy duality `E_2(A) = ∑_d r_{A-A}(d)^2 = ∑_x r_{A+A}(x)^2`;
    (3) Katz–Koester weighted energy boost:
        `∑_{d < m} r_{A-A}(d) * |(A ∩ (A - d)) + A| ≤ ∑_{d < m} r_{A-A}(d) * r_{(A+A)-(A+A)}(d)`;
    (4) Classical Cauchy–Schwarz energy floor: `|A|^4 ≤ |A + A| * E_2(A)` and `|A|^4 ≤ |A - A| * E_2(A)`. -/
theorem katz_koester_inclusion_and_energy_boost {m : Nat} (hm : 0 < m) (A : Nat → Bool) :
    (∀ d : Nat,
      cardZ m (sumsetZ m (interZ A (shiftZ m A (modNeg m d))) A) ≤
      diffRepZ m (sumsetZ m A A) d) ∧
    higherEnergyZ m 2 A = listSum ((List.range m).map (fun x => sumRepZ m A A x * sumRepZ m A A x)) ∧
    listSum ((List.range m).map (fun d =>
      diffRepZ m A d * cardZ m (sumsetZ m (interZ A (shiftZ m A (modNeg m d))) A))) ≤
    listSum ((List.range m).map (fun d =>
      diffRepZ m A d * diffRepZ m (sumsetZ m A A) d)) ∧
    cardZ m A ^ 4 ≤ cardZ m (sumsetZ m A A) * higherEnergyZ m 2 A ∧
    cardZ m A ^ 4 ≤ cardZ m (diffsetZ m A) * higherEnergyZ m 2 A := by
  -- (1) Pointwise Katz–Koester inclusion!
  have hKK : ∀ d : Nat,
      cardZ m (sumsetZ m (interZ A (shiftZ m A (modNeg m d))) A) ≤
      diffRepZ m (sumsetZ m A A) d := by
    intro d
    unfold diffRepZ
    apply cardZ_le_of_sub
    intro z hzm hz
    rcases (inZ_sumsetZ_iff hm _ A z).mp hz with ⟨a, ham, b, hbm, ha_int, hAb, hab⟩
    have ha' := Bool.and_eq_true_iff.mp (by simpa only [inZ_interZ] using ha_int)
    have hAa : inZ m A a = true := ha'.1
    have hAad : inZ m A (a + d) = true := by
      have h1 := ha'.2
      rw [inZ_shiftZ hm, modNeg_modNeg hm] at h1
      have hEq : (a + d % m) % m = (a + d) % m := by rw [Nat.add_mod a, Nat.mod_mod, ← Nat.add_mod]
      rwa [inZ_congr A hEq] at h1
    rw [inZ_interZ, inZ_shiftZ hm, modNeg_modNeg hm, Bool.and_eq_true]
    refine ⟨(inZ_sumsetZ_iff hm A A z).mpr ⟨a, ham, b, hbm, hAa, hAb, hab⟩, ?_⟩
    have hzd : (z + d % m) % m = ((a + d) % m + b) % m := by
      rw [Nat.add_mod z, Nat.mod_mod, ← hab, ← Nat.add_mod,
          Nat.add_mod ((a + d) % m), Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [inZ_congr (sumsetZ m A A) hzd]
    exact (inZ_sumsetZ_iff hm A A _).mpr ⟨(a + d) % m, Nat.mod_lt _ hm, b, hbm,
      by rw [inZ_mod]; exact hAad, hAb, rfl⟩
  -- (2) Additive energy duality: E_2(A) = ∑ r_{A+A}(x)^2!
  have hE2_eq : higherEnergyZ m 2 A =
      listSum ((List.range m).map (fun x => sumRepZ m A A x * sumRepZ m A A x)) := by
    rw [additive_energy_shift_eq hm A A]
    unfold higherEnergyZ diffRepZ
    congr 1; apply List.map_congr_left; intro d _
    simp [Nat.pow_succ, Nat.pow_zero]
  -- (3) Weighted Katz–Koester boost!
  have hboost : listSum ((List.range m).map (fun d =>
      diffRepZ m A d * cardZ m (sumsetZ m (interZ A (shiftZ m A (modNeg m d))) A))) ≤
    listSum ((List.range m).map (fun d =>
      diffRepZ m A d * diffRepZ m (sumsetZ m A A) d)) :=
    listSum_map_le (List.range m) _ _ (fun d _ => Nat.mul_le_mul_left _ (hKK d))
  -- (4a) |A|^4 ≤ |A + A| * E_2(A)!
  have hCS_sum : cardZ m A ^ 4 ≤ cardZ m (sumsetZ m A A) * higherEnergyZ m 2 A := by
    let supp := (List.range m).filter (inZ m (sumsetZ m A A))
    have hcs := list_cauchy_schwarz supp (sumRepZ m A A)
    have hsum_s : listSum (supp.map (sumRepZ m A A)) = cardZ m A * cardZ m A := by
      have hgen : ∀ (l : List Nat),
          (∀ x ∈ l, inZ m (sumsetZ m A A) x = false → sumRepZ m A A x = 0) →
          listSum ((l.filter (inZ m (sumsetZ m A A))).map (sumRepZ m A A)) = listSum (l.map (sumRepZ m A A)) := by
        intro l hl; induction l with | nil => rfl | cons u us ih =>
          simp only [List.filter_cons, List.map_cons, listSum_cons]
          cases h : inZ m (sumsetZ m A A) u
          · rw [hl u (List.mem_cons_self ..) h, Nat.zero_add]; exact ih (fun v hv => hl v (List.mem_cons_of_mem u hv))
          · simp only [↓reduceIte, List.map_cons, listSum_cons]; rw [ih (fun v hv => hl v (List.mem_cons_of_mem u hv))]
      rw [hgen (List.range m) (fun x hx hf => by
        have hxm := List.mem_range.mp hx
        simp only [inZ, sumsetZ, Nat.mod_eq_of_lt hxm, decide_eq_false_iff_not] at hf; omega)]
      exact sum_sumRepZ hm A A
    have hsq_s : listSum (supp.map (fun x => sumRepZ m A A x * sumRepZ m A A x)) = higherEnergyZ m 2 A := by
      have hgen : ∀ (l : List Nat),
          (∀ x ∈ l, inZ m (sumsetZ m A A) x = false → sumRepZ m A A x = 0) →
          listSum ((l.filter (inZ m (sumsetZ m A A))).map (fun x => sumRepZ m A A x * sumRepZ m A A x)) =
          listSum (l.map (fun x => sumRepZ m A A x * sumRepZ m A A x)) := by
        intro l hl; induction l with | nil => rfl | cons u us ih =>
          simp only [List.filter_cons, List.map_cons, listSum_cons]
          cases h : inZ m (sumsetZ m A A) u
          · rw [hl u (List.mem_cons_self ..) h, Nat.mul_zero, Nat.zero_add]; exact ih (fun v hv => hl v (List.mem_cons_of_mem u hv))
          · simp only [↓reduceIte, List.map_cons, listSum_cons]; rw [ih (fun v hv => hl v (List.mem_cons_of_mem u hv))]
      rw [hgen (List.range m) (fun x hx hf => by
        have hxm := List.mem_range.mp hx
        simp only [inZ, sumsetZ, Nat.mod_eq_of_lt hxm, decide_eq_false_iff_not] at hf; omega), ← hE2_eq]
    rw [hsum_s, hsq_s] at hcs
    have h4 : cardZ m A ^ 4 = (cardZ m A * cardZ m A) * (cardZ m A * cardZ m A) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [h4]; exact hcs
  -- (4b) |A|^4 ≤ |A - A| * E_2(A)!
  have hCS_diff : cardZ m A ^ 4 ≤ cardZ m (diffsetZ m A) * higherEnergyZ m 2 A := by
    let supp := (List.range m).filter (inZ m (diffsetZ m A))
    have hcs := list_cauchy_schwarz supp (diffRepZ m A)
    have hsum_d : listSum (supp.map (diffRepZ m A)) = cardZ m A * cardZ m A := by
      have hgen : ∀ (l : List Nat),
          (∀ d ∈ l, inZ m (diffsetZ m A) d = false → diffRepZ m A d = 0) →
          listSum ((l.filter (inZ m (diffsetZ m A))).map (diffRepZ m A)) = listSum (l.map (diffRepZ m A)) := by
        intro l hl; induction l with | nil => rfl | cons u us ih =>
          simp only [List.filter_cons, List.map_cons, listSum_cons]
          cases h : inZ m (diffsetZ m A) u
          · rw [hl u (List.mem_cons_self ..) h, Nat.zero_add]; exact ih (fun v hv => hl v (List.mem_cons_of_mem u hv))
          · simp only [↓reduceIte, List.map_cons, listSum_cons]; rw [ih (fun v hv => hl v (List.mem_cons_of_mem u hv))]
      rw [hgen (List.range m) (fun d hd hf => by
        have hdm := List.mem_range.mp hd
        simp only [inZ, diffsetZ, Nat.mod_eq_of_lt hdm, decide_eq_false_iff_not] at hf; omega)]
      exact sum_diffRepZ hm A
    have hsq_d : listSum (supp.map (fun d => diffRepZ m A d * diffRepZ m A d)) = higherEnergyZ m 2 A := by
      have hgen : ∀ (l : List Nat),
          (∀ d ∈ l, inZ m (diffsetZ m A) d = false → diffRepZ m A d = 0) →
          listSum ((l.filter (inZ m (diffsetZ m A))).map (fun d => diffRepZ m A d * diffRepZ m A d)) =
          listSum (l.map (fun d => diffRepZ m A d * diffRepZ m A d)) := by
        intro l hl; induction l with | nil => rfl | cons u us ih =>
          simp only [List.filter_cons, List.map_cons, listSum_cons]
          cases h : inZ m (diffsetZ m A) u
          · rw [hl u (List.mem_cons_self ..) h, Nat.mul_zero, Nat.zero_add]; exact ih (fun v hv => hl v (List.mem_cons_of_mem u hv))
          · simp only [↓reduceIte, List.map_cons, listSum_cons]; rw [ih (fun v hv => hl v (List.mem_cons_of_mem u hv))]
      rw [hgen (List.range m) (fun d hd hf => by
        have hdm := List.mem_range.mp hd
        simp only [inZ, diffsetZ, Nat.mod_eq_of_lt hdm, decide_eq_false_iff_not] at hf; omega)]
      unfold higherEnergyZ; congr 1; apply List.map_congr_left; intro d _
      simp [Nat.pow_succ, Nat.pow_zero]
    rw [hsum_d, hsq_d] at hcs
    have h4 : cardZ m A ^ 4 = (cardZ m A * cardZ m A) * (cardZ m A * cardZ m A) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [h4]; exact hcs
  exact ⟨hKK, hE2_eq, hboost, hCS_sum, hCS_diff⟩

/-- **THEOREM 3.4 — SCHOEN–SHKREDOV (2013) HIGHER-ENERGY HIERARCHY**:
    For every `m ≥ 1`, every subset `A ⊆ Z/mZ`, and EVERY integer `k ≥ 1`:
    (1) All-order Hölder/Chebyshev bound: `|A|^(2k) ≤ |A - A|^(k - 1) * E_k(A)`;
    (2) Schoen–Shkredov `E_3`–`E_2` weighted Cauchy–Schwarz bound: `E_2(A)^2 ≤ |A|^2 * E_3(A)`;
    (3) Schoen–Shkredov `E_3`–`|A-A|` Chebyshev bound: `|A|^2 * E_2(A) ≤ |A - A| * E_3(A)`;
    (4) Quartic Cauchy–Schwarz bound: `E_2(A)^2 ≤ |A - A| * E_4(A)`. -/
theorem shkredov_higher_energy_hierarchy {m : Nat} (hm : 0 < m) (A : Nat → Bool) :
    (∀ k : Nat, 1 ≤ k →
      cardZ m A ^ (2 * k) ≤ cardZ m (diffsetZ m A) ^ (k - 1) * higherEnergyZ m k A) ∧
    higherEnergyZ m 2 A * higherEnergyZ m 2 A ≤ cardZ m A ^ 2 * higherEnergyZ m 3 A ∧
    cardZ m A ^ 2 * higherEnergyZ m 2 A ≤ cardZ m (diffsetZ m A) * higherEnergyZ m 3 A ∧
    higherEnergyZ m 2 A * higherEnergyZ m 2 A ≤ cardZ m (diffsetZ m A) * higherEnergyZ m 4 A := by
  let supp := (List.range m).filter (inZ m (diffsetZ m A))
  have hsupp_len : supp.length = cardZ m (diffsetZ m A) := rfl
  -- For any e ≥ 1, summing diffRepZ^e over supp equals higherEnergyZ m e A!
  have hEk_supp : ∀ e : Nat, 1 ≤ e →
      listSum (supp.map (fun d => diffRepZ m A d ^ e)) = higherEnergyZ m e A := by
    intro e he
    have hgen : ∀ (l : List Nat),
        (∀ d ∈ l, inZ m (diffsetZ m A) d = false → diffRepZ m A d = 0) →
        listSum ((l.filter (inZ m (diffsetZ m A))).map (fun d => diffRepZ m A d ^ e)) =
        listSum (l.map (fun d => diffRepZ m A d ^ e)) := by
      intro l hl; induction l with | nil => rfl | cons u us ih =>
        simp only [List.filter_cons, List.map_cons, listSum_cons]
        cases h : inZ m (diffsetZ m A) u
        · rw [hl u (List.mem_cons_self ..) h, Nat.zero_pow (by omega), Nat.zero_add]
          exact ih (fun v hv => hl v (List.mem_cons_of_mem u hv))
        · simp only [↓reduceIte, List.map_cons, listSum_cons]
          rw [ih (fun v hv => hl v (List.mem_cons_of_mem u hv))]
    exact hgen (List.range m) (fun d hd hf => by
      have hdm := List.mem_range.mp hd
      simp only [inZ, diffsetZ, Nat.mod_eq_of_lt hdm, decide_eq_false_iff_not] at hf; omega)
  have hE1 : higherEnergyZ m 1 A = cardZ m A ^ 2 := by
    unfold higherEnergyZ
    have hm1 : (List.range m).map (fun d => diffRepZ m A d ^ 1) = (List.range m).map (diffRepZ m A) :=
      List.map_congr_left (fun d _ => Nat.pow_one _)
    rw [hm1, sum_diffRepZ hm A, Nat.pow_two]
  -- (1) All-order induction via list_chebyshev_pow!
  have hall_k : ∀ k : Nat, 1 ≤ k →
      cardZ m A ^ (2 * k) ≤ cardZ m (diffsetZ m A) ^ (k - 1) * higherEnergyZ m k A := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul, hE1]
        exact Nat.le_refl _
      | succ k' =>
        have ih' := ih (by omega)
        have hcheb := list_chebyshev_pow supp (diffRepZ m A) (k' + 1) 1
        rw [hsupp_len, hEk_supp (k' + 1) (by omega), hEk_supp 1 (by omega), hE1,
            hEk_supp (k' + 1 + 1) (by omega)] at hcheb
        have hmul := Nat.mul_le_mul_right (cardZ m A ^ 2) ih'
        have hmul2 := Nat.mul_le_mul_left (cardZ m (diffsetZ m A) ^ k') hcheb
        have hL : cardZ m A ^ (2 * (k' + 1 + 1)) = cardZ m A ^ (2 * (k' + 1)) * cardZ m A ^ 2 := by
          rw [← Nat.pow_add, Nat.mul_add]
        have hR : cardZ m (diffsetZ m A) ^ (k' + 1) * higherEnergyZ m (k' + 1 + 1) A =
            cardZ m (diffsetZ m A) ^ k' * (cardZ m (diffsetZ m A) * higherEnergyZ m (k' + 1 + 1) A) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        have hM : cardZ m (diffsetZ m A) ^ k' * higherEnergyZ m (k' + 1) A * cardZ m A ^ 2 =
            cardZ m (diffsetZ m A) ^ k' * (higherEnergyZ m (k' + 1) A * cardZ m A ^ 2) :=
          Nat.mul_assoc _ _ _
        have hsub : k' + 1 - 1 = k' := by omega
        have hsub2 : k' + 1 + 1 - 1 = k' + 1 := by omega
        rw [hsub] at hmul
        rw [hsub2, hL, hR]
        exact Nat.le_trans hmul (by rw [hM]; exact hmul2)
  -- (2) E_2^2 ≤ |A|^2 * E_3 via list_weighted_cs_123!
  have h123 : higherEnergyZ m 2 A * higherEnergyZ m 2 A ≤ cardZ m A ^ 2 * higherEnergyZ m 3 A := by
    have h := list_weighted_cs_123 (List.range m) (diffRepZ m A)
    rw [show listSum ((List.range m).map (fun x => diffRepZ m A x ^ 1)) = higherEnergyZ m 1 A from rfl,
        show listSum ((List.range m).map (fun x => diffRepZ m A x ^ 2)) = higherEnergyZ m 2 A from rfl,
        show listSum ((List.range m).map (fun x => diffRepZ m A x ^ 3)) = higherEnergyZ m 3 A from rfl,
        hE1] at h
    exact h
  -- (3) |A|^2 * E_2 ≤ |A - A| * E_3 via list_chebyshev_pow (a = 1, b = 2)!
  have hE3_diff : cardZ m A ^ 2 * higherEnergyZ m 2 A ≤ cardZ m (diffsetZ m A) * higherEnergyZ m 3 A := by
    have h := list_chebyshev_pow supp (diffRepZ m A) 1 2
    rw [hsupp_len, hEk_supp 1 (by omega), hEk_supp 2 (by omega), hEk_supp 3 (by omega), hE1] at h
    exact h
  -- (4) E_2^2 ≤ |A - A| * E_4 via list_chebyshev_pow (a = 2, b = 2)!
  have hE4_diff : higherEnergyZ m 2 A * higherEnergyZ m 2 A ≤ cardZ m (diffsetZ m A) * higherEnergyZ m 4 A := by
    have h := list_chebyshev_pow supp (diffRepZ m A) 2 2
    rw [hsupp_len, hEk_supp 2 (by omega), hEk_supp 4 (by omega)] at h
    exact h
  exact ⟨hall_k, h123, hE3_diff, hE4_diff⟩

/-! ## Section 4: Explicit Ruzsa–Kelley–Meka Bridge Reduction (`REDUCTION_ONLY`) -/

/-- **THEOREM 3.5 — EXPLICIT RUZSA–KELLEY–MEKA BRIDGE REDUCTION (`REDUCTION_ONLY`)**:
    Honest separation of proved machinery vs. cyclic analytic hypothesis:
    - **Proved (`H1`)**: Ruzsa's (1994) Modeling Lemma (`s = 2`) + `3`-AP-freeness preservation.
    - **Explicit Hypothesis (`H2`)**: Any cyclic `3`-AP density bound `Φ(M)` on `Z/MZ`
      (e.g., Kelley–Meka 2023 or Bloom–Sisask 2023 when instantiated on `Z/MZ`).
    - **Conclusion**: Every `3`-AP-free finite `Nodup` integer set `A ⊆ ℤ` admitting a nonzero
      `2`-fold difference cover `D` with `|D| < M` and prime `q` not dividing any `d ∈ D`
      satisfies `|A| ≤ 2 * Φ(M)`.
    (Tagged `REDUCTION_ONLY`: does NOT prove Erdős #142 or Kelley–Meka's analytic cyclic bound;
    it machine-checks the exact Ruzsa modeling reduction from integer `r_3` to cyclic `Z/MZ`.) -/
theorem erdos142_ruzsa_km_bridge_reduction {q M bound : Nat} (hq : IsPrime q) (hM : 1 ≤ M)
    (A D : List Int) (hAnd : A.Nodup) (hfree : Is3APFreeInt A)
    (hD_cov : ∀ (xs ys : List Int),
      xs.length = 2 → ys.length = 2 →
      (∀ x ∈ xs, x ∈ A) → (∀ y ∈ ys, y ∈ A) →
      listSumInt xs ≠ listSumInt ys → listSumInt xs - listSumInt ys ∈ D)
    (hD_ndvd : ∀ d ∈ D, ¬ ((↑q : Int) ∣ d))
    (hM_gt : D.length < M)
    (h_cyclic_bound : ∀ B : Nat → Bool, Is3APFreeZ M B → cardZ M B ≤ bound) :
    A.length ≤ 2 * bound := by
  rcases ruzsa_modeling_lemma_all_s (Nat.le_refl 2) hq hM A D hAnd hD_cov hD_ndvd hM_gt with
    ⟨A', φ, hA'nd, hA'sub, hA'_size, hiso⟩
  have hA'free : Is3APFreeInt A' := fun a b c ha hb hc h3 =>
    hfree a b c (hA'sub a ha) (hA'sub b hb) (hA'sub c hc) h3
  have hmod := ruzsa_model_preserves_3ap_free (Nat.le_refl 2) hM hA'nd hiso hA'free
  have hcb := h_cyclic_bound (imgZ M A' φ) hmod.1
  rw [hmod.2] at hcb
  omega

end InverseFrontier.RuzsaModelingAndEnergy
