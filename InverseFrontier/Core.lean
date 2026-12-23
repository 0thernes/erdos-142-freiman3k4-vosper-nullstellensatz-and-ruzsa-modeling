/-!
# InverseFrontier.Core — Zero-Mathlib Primality, Finite-Field Arithmetic,
# Binomial Coefficients, Finite-Set Cardinality & Integer Counting Primitives

Self-contained zero-Mathlib Lean 4.36.0 foundations shared across all four
pillars of the Freiman 3k-4, Vosper, Multivariate Nullstellensatz, Chevalley-Warning,
Ruzsa Modeling, Affine Ovals, and Positional-Game Phase Inversion suite.
Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

namespace InverseFrontier

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrime_pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

theorem isPrime_ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 := by
  have := hp.1; omega

theorem isPrime_of_check {p : Nat} (h2 : 2 ≤ p)
    (h : ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0) : IsPrime p := by
  refine ⟨h2, fun d hd => ?_⟩
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases hp : d = p
    · exact Or.inr hp
    · exfalso
      exact h d (by omega) (by omega) (Nat.mod_eq_zero_of_dvd hd)

theorem isPrime_two : IsPrime 2 :=
  isPrime_of_check (by omega) (fun d h1 h2 => by omega)

theorem isPrime_three : IsPrime 3 :=
  isPrime_of_check (by omega) (fun d h1 h2 => by
    have : d = 2 := by omega
    subst this; decide)

theorem isPrime_five : IsPrime 5 :=
  isPrime_of_check (by omega) (fun d h1 h2 => by
    have : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases this with rfl | rfl | rfl <;> decide)

theorem isPrime_seven : IsPrime 7 :=
  isPrime_of_check (by omega) (fun d h1 h2 => by
    have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide)

theorem isPrime_eleven : IsPrime 11 :=
  isPrime_of_check (by omega) (fun d h1 h2 => by
    have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

theorem isPrime_thirteen : IsPrime 13 :=
  isPrime_of_check (by omega) (fun d h1 h2 => by
    have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

/-- Every `n ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hprim : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hprim⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        by_cases h : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
        · exact h
        · exfalso; apply hprim; intro d hd
          by_cases h1 : d = 1
          · exact Or.inl h1
          · by_cases h2 : d = n
            · exact Or.inr h2
            · exact absurd ⟨d, hd, h1, h2⟩ h
      rcases hex with ⟨d, hdn, hd1, hdn_ne⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
      have hdlt : d < n := by omega
      have hd2 : 2 ≤ d := by omega
      rcases ih d hdlt hd2 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hdn⟩

/-- Extended Euclidean algorithm returning `(g, x, y)` with `g = gcd a b` and `a*x + b*y = g`. -/
def egcd (a b : Nat) : Nat × Int × Int :=
  if h : b = 0 then
    (a, 1, 0)
  else
    let _ := h
    let r := egcd b (a % b)
    (r.1, r.2.2, r.2.1 - (↑(a / b) : Int) * r.2.2)
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

theorem egcd_spec (a b : Nat) :
    (egcd a b).1 = Nat.gcd a b ∧
    (↑a : Int) * (egcd a b).2.1 + (↑b : Int) * (egcd a b).2.2 = ↑(egcd a b).1 := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    unfold egcd
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, ↓reduceDIte]
      have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      have hrec := ih (a % b) hlt b
      have hg : (egcd b (a % b)).1 = Nat.gcd b (a % b) := hrec.1
      have hbez : (↑b : Int) * (egcd b (a % b)).2.1 +
          (↑(a % b) : Int) * (egcd b (a % b)).2.2 = ↑(egcd b (a % b)).1 := hrec.2
      refine ⟨?_, ?_⟩
      · rw [hg, Nat.gcd_comm b (a % b), ← Nat.gcd_rec, Nat.gcd_comm]
      · have hdiv : (↑a : Int) = (↑b : Int) * (↑(a / b) : Int) + (↑(a % b) : Int) := by
          have := Nat.div_add_mod a b
          omega
        have h1 : ((↑b : Int) * (↑(a / b) : Int) + (↑(a % b) : Int)) * (egcd b (a % b)).2.2 =
            (↑b : Int) * (↑(a / b) : Int) * (egcd b (a % b)).2.2 +
            (↑(a % b) : Int) * (egcd b (a % b)).2.2 := Int.add_mul _ _ _
        have h2 : (↑b : Int) * ((egcd b (a % b)).2.1 - (↑(a / b) : Int) * (egcd b (a % b)).2.2) =
            (↑b : Int) * (egcd b (a % b)).2.1 -
            (↑b : Int) * ((↑(a / b) : Int) * (egcd b (a % b)).2.2) := Int.mul_sub _ _ _
        have h3 : (↑b : Int) * ((↑(a / b) : Int) * (egcd b (a % b)).2.2) =
            (↑b : Int) * (↑(a / b) : Int) * (egcd b (a % b)).2.2 := (Int.mul_assoc _ _ _).symm
        calc
          (↑a : Int) * (egcd b (a % b)).2.2 +
              (↑b : Int) * ((egcd b (a % b)).2.1 - (↑(a / b) : Int) * (egcd b (a % b)).2.2)
              = ((↑b : Int) * (↑(a / b) : Int) + (↑(a % b) : Int)) * (egcd b (a % b)).2.2 +
                (↑b : Int) * ((egcd b (a % b)).2.1 - (↑(a / b) : Int) * (egcd b (a % b)).2.2) := by
                  rw [← hdiv]
          _ = (↑b : Int) * (egcd b (a % b)).2.1 +
              (↑(a % b) : Int) * (egcd b (a % b)).2.2 := by omega
          _ = ↑(egcd b (a % b)).1 := hbez

/-- Modular inverse of `a` modulo `m` (valid whenever `Nat.gcd a m = 1` and `m ≥ 2`). -/
def modInv (m a : Nat) : Nat :=
  let x := (egcd a m).2.1
  Int.toNat (((x % (↑m : Int)) + (↑m : Int)) % (↑m : Int))

theorem modInv_lt {m a : Nat} (hm : 0 < m) : modInv m a < m := by
  unfold modInv
  dsimp only
  have hmI : (0 : Int) < (↑m : Int) := by omega
  have h1 : 0 ≤ (((egcd a m).2.1 % (↑m : Int)) + (↑m : Int)) % (↑m : Int) :=
    Int.emod_nonneg _ (by omega)
  have h2 : (((egcd a m).2.1 % (↑m : Int)) + (↑m : Int)) % (↑m : Int) < (↑m : Int) :=
    Int.emod_lt_of_pos _ hmI
  have hcast : (↑((((egcd a m).2.1 % (↑m : Int)) + (↑m : Int)) % (↑m : Int)).toNat : Int) =
      (((egcd a m).2.1 % (↑m : Int)) + (↑m : Int)) % (↑m : Int) :=
    Int.toNat_of_nonneg h1
  omega

theorem mul_modInv_eq_one {m a : Nat} (hm : 2 ≤ m) (hcop : Nat.gcd a m = 1) :
    (a * modInv m a) % m = 1 := by
  have hspec := egcd_spec a m
  have hg : (egcd a m).1 = 1 := by rw [hspec.1, hcop]
  have hbez : (↑a : Int) * (egcd a m).2.1 + (↑m : Int) * (egcd a m).2.2 = 1 := by
    rw [hspec.2, hg]; rfl
  let x : Int := (egcd a m).2.1
  let r : Int := ((x % (↑m : Int)) + (↑m : Int)) % (↑m : Int)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr_eq : (↑(modInv m a) : Int) = r := by
    unfold modInv
    exact Int.toNat_of_nonneg hr_nonneg
  have hr_mod : r % (↑m : Int) = x % (↑m : Int) := by
    change (((x % (↑m : Int)) + (↑m : Int)) % (↑m : Int)) % (↑m : Int) = x % (↑m : Int)
    rw [Int.emod_emod, Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod, Int.emod_emod]
  have hprod : ((↑a : Int) * r) % (↑m : Int) = 1 % (↑m : Int) := by
    rw [Int.mul_emod, hr_mod, ← Int.mul_emod]
    have hax : (↑a : Int) * x = 1 - (↑m : Int) * (egcd a m).2.2 := by
      change (↑a : Int) * (egcd a m).2.1 = 1 - (↑m : Int) * (egcd a m).2.2
      omega
    rw [hax]
    have : (1 - (↑m : Int) * (egcd a m).2.2) % (↑m : Int) =
        (1 + (↑m : Int) * (-(egcd a m).2.2)) % (↑m : Int) := by
      congr 1; rw [Int.mul_neg]; omega
    rw [this, Int.add_mul_emod_self_left]
  have h1mod : (1 : Int) % (↑m : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1mod] at hprod
  have hcast : ((↑(a * modInv m a) : Int) % (↑m : Int)) = 1 := by
    rw [Int.natCast_mul, hr_eq]; exact hprod
  have hnat : (↑((a * modInv m a) % m) : Int) = 1 := by
    rw [Int.natCast_emod]; exact hcast
  omega

/-- Prime coprimality: if `p` is prime and `¬ (p ∣ a)`, then `Nat.gcd a p = 1`. -/
theorem coprime_of_prime_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd a p = 1 := by
  have hdvd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 (Nat.gcd a p) hdvd with h1 | hp_eq
  · exact h1
  · exfalso; apply hnd
    rw [← hp_eq]
    exact Nat.gcd_dvd_left a p

/-- Euclid's lemma for prime `p`: `p ∣ a * b → p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop := coprime_of_prime_not_dvd hp ha
    have hinv := mul_modInv_eq_one hp.1 hcop
    have h1 : (a * b) % p = 0 := Nat.mod_eq_zero_of_dvd hd
    have h2 : (modInv p a * (a * b)) % p = 0 := by
      rw [Nat.mul_mod, h1, Nat.mul_zero, Nat.zero_mod]
    have h3 : (modInv p a * (a * b)) % p = b % p := by
      have hassoc : modInv p a * (a * b) = (a * modInv p a) * b := by
        rw [← Nat.mul_assoc, Nat.mul_comm (modInv p a) a]
      rw [hassoc, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod]
    rw [h3] at h2
    exact Nat.dvd_of_mod_eq_zero h2

theorem mul_mod_eq_zero_of_prime {p a b : Nat} (hp : IsPrime p)
    (h : (a * b) % p = 0) : a % p = 0 ∨ b % p = 0 := by
  have hd := Nat.dvd_of_mod_eq_zero h
  rcases prime_dvd_mul hp hd with ha | hb
  · exact Or.inl (Nat.mod_eq_zero_of_dvd ha)
  · exact Or.inr (Nat.mod_eq_zero_of_dvd hb)

theorem prime_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    have : p ≤ 1 := Nat.le_of_dvd (by omega) h
    have := hp.1; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

/-- Self-contained factorial and binomial coefficients. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem prime_not_dvd_fact {p n : Nat} (hp : IsPrime p) (hn : n < p) :
    ¬ p ∣ fact n := by
  induction n with
  | zero =>
    intro hd
    have : p ≤ 1 := Nat.le_of_dvd (by omega) hd
    have := hp.1; omega
  | succ n ih =>
    intro hd
    simp only [fact] at hd
    rcases prime_dvd_mul hp hd with h1 | h2
    · have : p ≤ n + 1 := Nat.le_of_dvd (by omega) h1
      omega
    · exact ih (by omega) h2

/-- Binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgt : ∀ m k, m < k → choose m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ k => rfl
      | succ m ihm =>
        intro k hk; cases k with
        | zero => omega
        | succ k => simp [choose, ihm k (by omega), ihm (k + 1) (by omega)]
    simp [choose, ih, hgt n (n + 1) (by omega)]

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [choose]
      rw [ih (k := k) (by omega), ih (k := k + 1) (by omega)]

/-- Exact factorial identity: `choose n k * fact k * fact (n - k) = fact n` for `k ≤ n`. -/
theorem choose_mul_fact (n k : Nat) (h : k ≤ n) :
    choose n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ n ih =>
    cases k with
    | zero => simp [choose_zero_right, fact]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        rw [choose_self, Nat.sub_self, Nat.one_mul]
        simp [fact]
      · have hle1 : k ≤ n := by omega
        have hle2 : k + 1 ≤ n := by omega
        have h1 := ih k hle1
        have h2 := ih (k + 1) hle2
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub]
        simp only [choose]
        rw [Nat.add_mul, Nat.add_mul]
        have t1 : choose n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
          simp only [fact]
          calc
            choose n k * ((k + 1) * fact k) * fact (n - k)
                = (k + 1) * (choose n k * fact k * fact (n - k)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (choose n k) (k + 1), Nat.mul_assoc,
                      Nat.mul_assoc, Nat.mul_assoc]
            _ = (k + 1) * fact n := by rw [h1]
        have t2 : choose n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
          have hf : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
            have hstep : fact ((n - (k + 1)) + 1) = ((n - (k + 1)) + 1) * fact (n - (k + 1)) := rfl
            rw [← hsub2] at hstep
            exact hstep
          rw [hf]
          calc
            choose n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1)))
                = (n - k) * (choose n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by
                  rw [Nat.mul_comm (n - k) (fact (n - (k + 1))), ← Nat.mul_assoc,
                      Nat.mul_comm _ (n - k)]
            _ = (n - k) * fact n := by rw [h2]
        rw [t1, t2, ← Nat.add_mul]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        rw [hsum]; rfl

theorem prime_not_dvd_choose {p n k : Nat} (hp : IsPrime p) (hkn : k ≤ n) (hn : n < p) :
    ¬ p ∣ choose n k := by
  intro hd
  have hmul := choose_mul_fact n k hkn
  have hd2 : p ∣ choose n k * fact k * fact (n - k) :=
    Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd hd _) _
  rw [hmul] at hd2
  exact prime_not_dvd_fact hp hn hd2

/-- Absorption identity: `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k`. -/
theorem succ_mul_choose_succ (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  by_cases h : k ≤ n
  · have h1 := choose_mul_fact (n + 1) (k + 1) (by omega)
    have h2 := choose_mul_fact n k h
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub] at h1
    have hfk : fact (k + 1) = (k + 1) * fact k := rfl
    have hfn : fact (n + 1) = (n + 1) * fact n := rfl
    rw [hfk, hfn] at h1
    have hpos : 0 < fact k * fact (n - k) := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
    have hEq : ((k + 1) * choose (n + 1) (k + 1)) * (fact k * fact (n - k)) =
        ((n + 1) * choose n k) * (fact k * fact (n - k)) := by
      have hL : ((k + 1) * choose (n + 1) (k + 1)) * (fact k * fact (n - k)) =
          choose (n + 1) (k + 1) * ((k + 1) * fact k) * fact (n - k) := by
        rw [Nat.mul_comm (k + 1) (choose (n + 1) (k + 1)), Nat.mul_assoc,
            ← Nat.mul_assoc (k + 1), ← Nat.mul_assoc]
      have hR : ((n + 1) * choose n k) * (fact k * fact (n - k)) =
          (n + 1) * (choose n k * fact k * fact (n - k)) := by
        rw [Nat.mul_assoc (n + 1), ← Nat.mul_assoc (choose n k)]
      rw [hL, h1, hR, h2]
    exact Nat.eq_of_mul_eq_mul_right hpos hEq
  · rw [choose_eq_zero_of_lt (by omega), choose_eq_zero_of_lt (by omega),
        Nat.mul_zero, Nat.mul_zero]

/-- Key Erdős–Heilbronn binomial difference identity:
    `a * choose (a + b) a = (a + b) * choose (a + b - 1) (a - 1)` for `a ≥ 1`. -/
theorem mul_choose_eq_sum_mul_choose_pred {a b : Nat} (ha : 1 ≤ a) :
    a * choose (a + b) a = (a + b) * choose (a + b - 1) (a - 1) := by
  have h := succ_mul_choose_succ (a + b - 1) (a - 1)
  have ha1 : a - 1 + 1 = a := by omega
  have hab1 : a + b - 1 + 1 = a + b := by omega
  rw [ha1, hab1] at h
  exact h

/-- List `Nodup` preservation under injective maps on list elements. -/
theorem nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hnd : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons]
    have ha_not : a ∉ t := (List.nodup_cons.mp hnd).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
    refine ⟨?_, ih (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy) ht_nd⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hya : y = a := hinj y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hfy
    exact ha_not (hya ▸ hy)

/-- Product of a list modulo `p`. -/
def listProdMod (p : Nat) : List Nat → Nat
  | [] => 1 % p
  | x :: xs => (x * listProdMod p xs) % p

theorem listProdMod_mod (p : Nat) (l : List Nat) :
    listProdMod p l % p = listProdMod p l := by
  cases l with
  | nil => simp [listProdMod]
  | cons _ _ => simp [listProdMod]

theorem listProdMod_append (p : Nat) (l₁ l₂ : List Nat) :
    listProdMod p (l₁ ++ l₂) = (listProdMod p l₁ * listProdMod p l₂) % p := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, listProdMod]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul, listProdMod_mod]
  | cons x xs ih =>
    simp only [List.cons_append, listProdMod, ih]
    rw [Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.mul_mod (x * listProdMod p xs % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]

theorem listProdMod_perm (p : Nat) {l₁ l₂ : List Nat} (h : l₁.Perm l₂) :
    listProdMod p l₁ = listProdMod p l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [listProdMod, ih]
  | swap x y l =>
    simp only [listProdMod]
    rw [Nat.mul_mod y, Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod]
    rw [← Nat.mul_assoc, Nat.mul_comm y x, Nat.mul_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem listProdMod_map_mul (p a : Nat) (l : List Nat) :
    listProdMod p (l.map (fun x => (a * x) % p)) = (a ^ l.length * listProdMod p l) % p := by
  induction l with
  | nil => simp [listProdMod]
  | cons x xs ih =>
    simp only [List.map_cons, listProdMod, ih, List.length_cons]
    rw [Nat.pow_succ]
    have hL : ((a * x % p) * (a ^ xs.length * listProdMod p xs % p)) % p =
        (a * x * (a ^ xs.length * listProdMod p xs)) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hR : (a ^ xs.length * a * (x * listProdMod p xs % p)) % p =
        (a ^ xs.length * a * (x * listProdMod p xs)) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hL, hR]
    congr 1
    calc
      a * x * (a ^ xs.length * listProdMod p xs)
          = a * (x * (a ^ xs.length * listProdMod p xs)) := Nat.mul_assoc _ _ _
      _ = a * (a ^ xs.length * (x * listProdMod p xs)) := by
            congr 1; rw [← Nat.mul_assoc, Nat.mul_comm x (a ^ xs.length), Nat.mul_assoc]
      _ = a * a ^ xs.length * (x * listProdMod p xs) := (Nat.mul_assoc _ _ _).symm
      _ = a ^ xs.length * a * (x * listProdMod p xs) := by rw [Nat.mul_comm a (a ^ xs.length)]

/-- The nonzero residue list `[1, 2, ..., p - 1]`. -/
def nzList (p : Nat) : List Nat :=
  (List.range (p - 1)).map (· + 1)

theorem mem_nzList {p x : Nat} : x ∈ nzList p ↔ 1 ≤ x ∧ x < p := by
  unfold nzList
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩

theorem nodup_nzList (p : Nat) : (nzList p).Nodup := by
  unfold nzList
  exact nodup_map_on (fun a _ b _ h => by omega) List.nodup_range

theorem length_nzList (p : Nat) : (nzList p).length = p - 1 := by
  simp [nzList]

theorem listProdMod_nzList_not_dvd {p : Nat} (hp : IsPrime p) :
    ¬ p ∣ listProdMod p (nzList p) := by
  have haux : ∀ k : Nat, k < p → ¬ p ∣ listProdMod p ((List.range k).map (· + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _ hd
      simp only [List.range_zero, List.map_nil, listProdMod] at hd
      have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.1
      rw [h1] at hd
      have : p ≤ 1 := Nat.le_of_dvd (by omega) hd
      have := hp.1; omega
    | succ k ih =>
      intro hk hd
      rw [List.range_succ, List.map_append, List.map_singleton, listProdMod_append] at hd
      have hmod0 : (listProdMod p ((List.range k).map (· + 1)) * listProdMod p [k + 1]) % p = 0 := by
        have h0 := Nat.mod_eq_zero_of_dvd hd
        rw [Nat.mod_mod] at h0
        exact h0
      rcases mul_mod_eq_zero_of_prime hp hmod0 with h1 | h2
      · exact ih (by omega) (Nat.dvd_of_mod_eq_zero h1)
      · simp only [listProdMod] at h2
        have h1m : 1 % p = 1 := Nat.mod_eq_of_lt hp.1
        rw [h1m, Nat.mul_one, Nat.mod_mod] at h2
        have hk1 : (k + 1) % p = k + 1 := Nat.mod_eq_of_lt hk
        omega
  exact haux (p - 1) (by have := hp.1; omega)

/-- Sublist/bijection helper: two nodup lists of equal length with mutual membership are permutations. -/
theorem perm_of_nodup_subset_eq_len {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hlen : l₁.length = l₂.length)
    (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hlen
  | cons a t ih =>
    have ha_in : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hnot : a ∉ t := (List.nodup_cons.mp h1).1
    have ht_nodup : t.Nodup := (List.nodup_cons.mp h1).2
    have hperm_l2 : l₂.Perm (a :: l₂.erase a) := List.perm_cons_erase ha_in
    have h2' : (a :: l₂.erase a).Nodup := hperm_l2.nodup_iff.mp h2
    have her_nodup : (l₂.erase a).Nodup := (List.nodup_cons.mp h2').2
    have hlen' : t.length = (l₂.erase a).length := by
      have hlp := hperm_l2.length_eq
      simp only [List.length_cons] at hlen hlp
      omega
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hx2 : x ∈ l₂ := hsub x (List.mem_cons_of_mem a hx)
      have hxne : x ≠ a := fun heq => hnot (heq ▸ hx)
      have hxin : x ∈ a :: l₂.erase a := hperm_l2.subset hx2
      rcases List.mem_cons.mp hxin with hxa | hxer
      · exact absurd hxa hxne
      · exact hxer
    have hrec : t.Perm (l₂.erase a) := ih ht_nodup her_nodup hlen' hsub'
    exact (List.Perm.cons a hrec).trans hperm_l2.symm

/-- **Fermat's Little Theorem** for every prime `p` and `¬ p ∣ a`: `a ^ (p - 1) % p = 1`. -/
theorem fermat_little {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    a ^ (p - 1) % p = 1 := by
  let L := nzList p
  let M := L.map (fun x => (a * x) % p)
  have hM_nodup : M.Nodup := by
    refine nodup_map_on ?_ (nodup_nzList p)
    intro x hx y hy hxy
    have hx' := mem_nzList.mp hx
    have hy' := mem_nzList.mp hy
    have hcop := coprime_of_prime_not_dvd hp hnd
    have hinv := mul_modInv_eq_one hp.1 hcop
    have hm1 : (modInv p a * ((a * x) % p)) % p = x % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have : modInv p a * (a * x) = (a * modInv p a) * x := by
        rw [← Nat.mul_assoc, Nat.mul_comm (modInv p a) a]
      rw [this, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod]
    have hm2 : (modInv p a * ((a * y) % p)) % p = y % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have : modInv p a * (a * y) = (a * modInv p a) * y := by
        rw [← Nat.mul_assoc, Nat.mul_comm (modInv p a) a]
      rw [this, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod]
    have hxeq : x % p = y % p := by rw [← hm1, hxy, hm2]
    rw [Nat.mod_eq_of_lt hx'.2, Nat.mod_eq_of_lt hy'.2] at hxeq
    exact hxeq
  have hM_sub : ∀ z ∈ M, z ∈ L := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    have hx' := mem_nzList.mp hx
    refine mem_nzList.mpr ⟨?_, Nat.mod_lt _ (isPrime_pos hp)⟩
    have hnz : (a * x) % p ≠ 0 := by
      intro h0
      rcases mul_mod_eq_zero_of_prime hp h0 with ha0 | hx0
      · exact hnd (Nat.dvd_of_mod_eq_zero ha0)
      · rw [Nat.mod_eq_of_lt hx'.2] at hx0; omega
    omega
  have hperm : M.Perm L :=
    perm_of_nodup_subset_eq_len hM_nodup (nodup_nzList p) (by simp [M]) hM_sub
  have hprod_eq : listProdMod p M = listProdMod p L := listProdMod_perm p hperm
  have hmap := listProdMod_map_mul p a L
  rw [length_nzList] at hmap
  rw [hmap] at hprod_eq
  let P := listProdMod p L
  have hP_nd : ¬ p ∣ P := listProdMod_nzList_not_dvd hp
  have hP_cop := coprime_of_prime_not_dvd hp hP_nd
  have hP_inv := mul_modInv_eq_one hp.1 hP_cop
  have hmul : ((a ^ (p - 1) * P % p) * modInv p P) % p = (P * modInv p P) % p := by
    rw [hprod_eq]
  rw [hP_inv] at hmul
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc] at hmul
  rw [Nat.mul_mod (a ^ (p - 1)), hP_inv, Nat.mul_one, Nat.mod_mod] at hmul
  exact hmul

/-- Modular negation in `Z/mZ`. -/
def modNeg (m a : Nat) : Nat := (m - a % m) % m

theorem modNeg_lt {m a : Nat} (hm : 0 < m) : modNeg m a < m :=
  Nat.mod_lt _ hm

theorem add_modNeg {m a : Nat} (hm : 0 < m) : (a + modNeg m a) % m = 0 := by
  unfold modNeg
  have hlt : a % m < m := Nat.mod_lt a hm
  rw [Nat.add_mod, Nat.mod_mod]
  by_cases ha : a % m = 0
  · simp [ha]
  · have hlt2 : m - a % m < m := by omega
    rw [Nat.mod_eq_of_lt hlt2]
    have hsum : a % m + (m - a % m) = m := by omega
    rw [hsum, Nat.mod_self]

/-- Deduplicated finite list-set summation helpers. -/
def listSum (l : List Nat) : Nat := l.foldl (· + ·) 0

theorem listSum_nil : listSum [] = 0 := rfl

theorem listSum_cons (a : Nat) (l : List Nat) : listSum (a :: l) = a + listSum l := by
  unfold listSum
  have hgen : ∀ (acc : Nat) (xs : List Nat), xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + y), ih y, Nat.add_assoc]
  simp only [List.foldl_cons, Nat.zero_add]
  exact hgen a l

theorem listSum_append (l₁ l₂ : List Nat) : listSum (l₁ ++ l₂) = listSum l₁ + listSum l₂ := by
  induction l₁ with
  | nil => simp [listSum_nil]
  | cons a t ih => simp [listSum_cons, ih, Nat.add_assoc]

theorem listSum_map_const {α : Type} (l : List α) (c : Nat) :
    listSum (l.map (fun _ => c)) = l.length * c := by
  induction l with
  | nil => simp [listSum_nil]
  | cons _ t ih =>
    simp only [List.map_cons, listSum_cons, ih, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem listSum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum (l.map (fun x => f x + g x)) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => simp [listSum_nil]
  | cons a t ih =>
    simp only [List.map_cons, listSum_cons, ih]
    omega

theorem listSum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : listSum (l.map f) ≤ listSum (l.map g) := by
  induction l with
  | nil => simp [listSum_nil]
  | cons a t ih =>
    simp only [List.map_cons, listSum_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem listSum_map_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    listSum (l.map (fun x => c * f x)) = c * listSum (l.map f) := by
  induction l with
  | nil => simp [listSum_nil]
  | cons a t ih =>
    simp only [List.map_cons, listSum_cons, ih, Nat.mul_add]

theorem listSum_map_mod {α : Type} (p : Nat) (l : List α) (f : α → Nat) :
    listSum (l.map (fun x => f x % p)) % p = listSum (l.map f) % p := by
  induction l with
  | nil => simp [listSum_nil]
  | cons a t ih =>
    simp only [List.map_cons, listSum_cons]
    rw [Nat.add_mod, Nat.mod_mod, ih, ← Nat.add_mod]

theorem listSum_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : listSum l₁ = listSum l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [listSum_cons, ih]
  | swap x y l => simp [listSum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases hle : a ≤ b
  · have h1 : (b - a) * b + a * b = b * b := by rw [← Nat.add_mul, Nat.sub_add_cancel hle]
    have h2 : (b - a) * (b - a) + (b - a) * a = (b - a) * b := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    have h3 : (b - a) * a + a * a = b * a := by rw [← Nat.add_mul, Nat.sub_add_cancel hle]
    have h4 : b * a = a * b := Nat.mul_comm _ _
    have h0 : 0 ≤ (b - a) * (b - a) := Nat.zero_le _
    omega
  · have hle' : b ≤ a := by omega
    have h1 : (a - b) * a + b * a = a * a := by rw [← Nat.add_mul, Nat.sub_add_cancel hle']
    have h2 : (a - b) * (a - b) + (a - b) * b = (a - b) * a := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle']
    have h3 : (a - b) * b + b * b = a * b := by rw [← Nat.add_mul, Nat.sub_add_cancel hle']
    have h4 : b * a = a * b := Nat.mul_comm _ _
    have h0 : 0 ≤ (a - b) * (a - b) := Nat.zero_le _
    omega

/-- Finite-list Cauchy–Schwarz inequality: `(∑ f)^2 ≤ |l| * ∑ f^2`. -/
theorem list_cauchy_schwarz {α : Type} (l : List α) (f : α → Nat) :
    listSum (l.map f) * listSum (l.map f) ≤ l.length * listSum (l.map (fun x => f x * f x)) := by
  induction l with
  | nil => simp [listSum_nil]
  | cons a t ih =>
    simp only [List.map_cons, listSum_cons, List.length_cons]
    have hcross : 2 * (f a * listSum (t.map f)) ≤
        t.length * (f a * f a) + listSum (t.map (fun x => f x * f x)) := by
      clear ih
      induction t with
      | nil => simp [listSum_nil]
      | cons b u ihu =>
        simp only [List.map_cons, listSum_cons, List.length_cons] at *
        have hsq := two_mul_le_sq_add_sq (f a) (f b)
        have hstep : 2 * (f a * (f b + listSum (u.map f))) =
            2 * (f a * f b) + 2 * (f a * listSum (u.map f)) := by
          rw [Nat.mul_add, Nat.mul_add]
        have hstep2 : (u.length + 1) * (f a * f a) = u.length * (f a * f a) + f a * f a := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
    have hL : (f a + listSum (t.map f)) * (f a + listSum (t.map f)) =
        f a * f a + 2 * (f a * listSum (t.map f)) + listSum (t.map f) * listSum (t.map f) := by
      have h1 : (f a + listSum (t.map f)) * (f a + listSum (t.map f)) =
          f a * f a + f a * listSum (t.map f) + listSum (t.map f) * f a +
          listSum (t.map f) * listSum (t.map f) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have h2 : listSum (t.map f) * f a = f a * listSum (t.map f) := Nat.mul_comm _ _
      omega
    have hR : (t.length + 1) * (f a * f a + listSum (t.map (fun x => f x * f x))) =
        f a * f a + (t.length * (f a * f a) + listSum (t.map (fun x => f x * f x))) +
        t.length * listSum (t.map (fun x => f x * f x)) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
    omega

/-- Length upper bound for a nodup subset of another list. -/
theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hnot : a ∉ t := (List.nodup_cons.mp h1).1
    have ht : t.Nodup := (List.nodup_cons.mp h1).2
    have hperm : l₂.Perm (a :: l₂.erase a) := List.perm_cons_erase ha
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hx2 : x ∈ l₂ := hsub x (List.mem_cons_of_mem a hx)
      have hne : x ≠ a := fun h => hnot (h ▸ hx)
      rcases List.mem_cons.mp (hperm.subset hx2) with hxa | hxer
      · exact absurd hxa hne
      · exact hxer
    have hle := ih ht hsub'
    have hlp := hperm.length_eq
    simp only [List.length_cons] at hlp ⊢
    omega

/-- Pigeonhole principle on nodup lists: if `|l₁| > |l₂|`, some element of `l₁` is not in `l₂`. -/
theorem exists_not_mem_of_nodup_lt {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (hlt : l₂.length < l₁.length) : ∃ x ∈ l₁, x ∉ l₂ := by
  by_cases hex : ∃ x ∈ l₁, x ∉ l₂
  · exact hex
  · exfalso
    have hsub : ∀ x ∈ l₁, x ∈ l₂ := by
      intro x hx
      by_cases h : x ∈ l₂
      · exact h
      · exact absurd ⟨x, hx, h⟩ hex
    have hle := length_le_of_nodup_subset h1 hsub
    omega

end InverseFrontier
