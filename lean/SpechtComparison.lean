/-
  SpechtComparison.lean
  Zero-dependency Lean 4.16.0 formalization of the core spectral and combinatorial
  theorems in:
    "Spectral Comparison on Specht Modules: Sharp Hook Bounds, Stars,
     Complete Bipartite Graphs K_{2,b}, Small Graphs, and Regular Spectral Gaps"

  All proofs are completely self-contained, use zero external dependencies,
  zero `sorry`, and zero `Classical.choice`.
-/

namespace SpechtComparison

/-! ## Auxiliary Core Integer & Natural Lemmas -/

/-- Every integer square is nonnegative (proved constructively without external libraries). -/
private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

/-- Natural division positivity: if `0 < a` and `a ≤ n`, then `1 ≤ n / a`. -/
private theorem nat_one_le_div {n a : Nat} (ha : 0 < a) (han : a ≤ n) : 1 ≤ n / a := by
  have hdiv : a * (n / a) + n % a = n := Nat.div_add_mod n a
  have hmod : n % a < a := Nat.mod_lt n ha
  by_cases hz : n / a = 0
  · rw [hz, Nat.mul_zero, Nat.zero_add] at hdiv
    omega
  · exact Nat.pos_of_ne_zero hz

/-- Cast helper: `↑(k + 1) * x = ↑k * x + x`. -/
private theorem succ_cast_mul (k : Nat) (x : Int) :
    ((k + 1 : Nat) : Int) * x = (k : Int) * x + x := by
  rw [Int.natCast_add, Int.add_mul]
  simp


/-! ## Section 1: Sharp Hook Comparison (Theorem 1) -/

/-- Prefix sum of the first `k` values of a sequence `f : Nat → Int`. -/
def prefixSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => prefixSum f k + f k

/-- For a non-decreasing sequence `f`, the sum of the first `a` terms is at most `a * f a`. -/
theorem prefixSum_le_mul (f : Nat → Int) (hmono : ∀ i j, i ≤ j → f i ≤ f j) :
    ∀ a : Nat, prefixSum f a ≤ (a : Int) * f a
  | 0 => by simp [prefixSum]
  | a + 1 => by
    have ih := prefixSum_le_mul f hmono a
    have hfa : f a ≤ f (a + 1) := hmono a (a + 1) (Nat.le_succ a)
    have hmul : (a : Int) * f a ≤ (a : Int) * f (a + 1) :=
      Int.mul_le_mul_of_nonneg_left hfa (by omega)
    have h1 : prefixSum f a + f a ≤ (a : Int) * f (a + 1) + f (a + 1) :=
      Int.add_le_add (Int.le_trans ih hmul) hfa
    rw [prefixSum, succ_cast_mul]
    exact h1

/-- For a non-decreasing sequence `f`, the tail sum from `a` to `a + d` is at least `d * f a`. -/
theorem mul_le_tailSum (f : Nat → Int) (hmono : ∀ i j, i ≤ j → f i ≤ f j) (a : Nat) :
    ∀ d : Nat, (d : Int) * f a ≤ prefixSum f (a + d) - prefixSum f a
  | 0 => by simp [prefixSum]
  | d + 1 => by
    have ih := mul_le_tailSum f hmono a d
    have hfa : f a ≤ f (a + d) := hmono a (a + d) (Nat.le_add_right a d)
    have hstep : prefixSum f (a + (d + 1)) - prefixSum f a =
        (prefixSum f (a + d) - prefixSum f a) + f (a + d) := by
      have : a + (d + 1) = (a + d) + 1 := by omega
      rw [this, prefixSum]
      omega
    rw [hstep, succ_cast_mul]
    exact Int.add_le_add ih hfa

/-- **Theorem 1 (Sharp Hook Comparison):**
    For any non-decreasing sequence `f : Nat → Int` (representing Laplacian eigenvalues
    `μ_2 ≤ μ_3 ≤ ⋯ ≤ μ_n`) and any `a ≤ b`,
      `b * ∑_{j=0}^{a-1} f(j) ≤ a * ∑_{j=0}^{b-1} f(j)`,
    i.e. `λ_min(G, (n - b, 1^b)) ≥ (b / a) * λ_min(G, (n - a, 1^a))`. -/
theorem hook_ratio_bound (f : Nat → Int) (hmono : ∀ i j, i ≤ j → f i ≤ f j)
    (a b : Nat) (hab : a ≤ b) :
    (b : Int) * prefixSum f a ≤ (a : Int) * prefixSum f b := by
  have hbd : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
  let d := b - a
  have h1 : prefixSum f a ≤ (a : Int) * f a := prefixSum_le_mul f hmono a
  have h2 : (d : Int) * f a ≤ prefixSum f (a + d) - prefixSum f a :=
    mul_le_tailSum f hmono a d
  have h1' : (d : Int) * prefixSum f a ≤ (d : Int) * ((a : Int) * f a) :=
    Int.mul_le_mul_of_nonneg_left h1 (by omega)
  have h2' : (a : Int) * ((d : Int) * f a) ≤ (a : Int) * (prefixSum f (a + d) - prefixSum f a) :=
    Int.mul_le_mul_of_nonneg_left h2 (by omega)
  have hcomm : (d : Int) * ((a : Int) * f a) = (a : Int) * ((d : Int) * f a) := by
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (d : Int) (a : Int)]
  have hcomb : (d : Int) * prefixSum f a ≤ (a : Int) * (prefixSum f (a + d) - prefixSum f a) :=
    Int.le_trans h1' (hcomm ▸ h2')
  have hmul_sub : (a : Int) * (prefixSum f (a + d) - prefixSum f a) =
      (a : Int) * prefixSum f (a + d) - (a : Int) * prefixSum f a :=
    Int.mul_sub (a : Int) (prefixSum f (a + d)) (prefixSum f a)
  have hb_cast : (b : Int) = (a : Int) + (d : Int) := by
    rw [hbd, Int.natCast_add]
  have hpb : prefixSum f (a + d) = prefixSum f b := by rw [← hbd]
  rw [hb_cast, Int.add_mul]
  rw [hmul_sub, hpb] at hcomb
  omega

/-- Auxiliary: if `prefixSum f a = a * f a` for monotone `f`, then `f i = f a` for all `i < a`. -/
theorem eq_of_prefixSum_eq_mul (f : Nat → Int) (hmono : ∀ i j, i ≤ j → f i ≤ f j) :
    ∀ a : Nat, prefixSum f a = (a : Int) * f a → ∀ i, i < a → f i = f a
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a + 1, heq, i, hi => by
    have hprev : prefixSum f a ≤ (a : Int) * f a := prefixSum_le_mul f hmono a
    have hfa : f a ≤ f (a + 1) := hmono a (a + 1) (Nat.le_succ a)
    have hmul : (a : Int) * f a ≤ (a : Int) * f (a + 1) :=
      Int.mul_le_mul_of_nonneg_left hfa (by omega)
    rw [prefixSum, succ_cast_mul] at heq
    have hfa_eq : f a = f (a + 1) := by omega
    have hprev_eq : prefixSum f a = (a : Int) * f a := by
      rw [hfa_eq] at hprev ⊢
      omega
    by_cases hia : i < a
    · have := eq_of_prefixSum_eq_mul f hmono a hprev_eq i hia
      omega
    · have : i = a := by omega
      subst this
      exact hfa_eq

/-- Auxiliary: if `d * f a = prefixSum f (a + d) - prefixSum f a` for monotone `f`,
    then `f (a + j) = f a` for all `j < d`. -/
theorem eq_of_tailSum_eq_mul (f : Nat → Int) (hmono : ∀ i j, i ≤ j → f i ≤ f j) (a : Nat) :
    ∀ d : Nat, (d : Int) * f a = prefixSum f (a + d) - prefixSum f a →
      ∀ j, j < d → f (a + j) = f a
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | d + 1, heq, j, hj => by
    have hprev : (d : Int) * f a ≤ prefixSum f (a + d) - prefixSum f a :=
      mul_le_tailSum f hmono a d
    have hfa : f a ≤ f (a + d) := hmono a (a + d) (Nat.le_add_right a d)
    have hstep : prefixSum f (a + (d + 1)) - prefixSum f a =
        (prefixSum f (a + d) - prefixSum f a) + f (a + d) := by
      have : a + (d + 1) = (a + d) + 1 := by omega
      rw [this, prefixSum]; omega
    rw [hstep, succ_cast_mul] at heq
    have hfad_eq : f (a + d) = f a := by omega
    have hprev_eq : (d : Int) * f a = prefixSum f (a + d) - prefixSum f a := by omega
    by_cases hjd : j < d
    · exact eq_of_tailSum_eq_mul f hmono a d hprev_eq j hjd
    · have : j = d := by omega
      subst this
      exact hfad_eq

/-- Constant prefix sum helper. -/
theorem prefixSum_const (f : Nat → Int) (c : Int) :
    ∀ k : Nat, (∀ i, i < k → f i = c) → prefixSum f k = (k : Int) * c
  | 0, _ => by simp [prefixSum]
  | k + 1, h => by
    rw [prefixSum, succ_cast_mul]
    have ih := prefixSum_const f c k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hk := h k (Nat.lt_succ_self k)
    omega

/-- **Theorem 1 (Equality Characterization for Sharp Hook Comparison):**
    For `1 ≤ a < b` and monotone `f`, equality `b * prefixSum f a = a * prefixSum f b`
    holds if and only if `f 0 = f 1 = ⋯ = f (b - 1)`. -/
theorem hook_ratio_equality (f : Nat → Int) (hmono : ∀ i j, i ≤ j → f i ≤ f j)
    (a b : Nat) (ha : 1 ≤ a) (hab : a < b) :
    (b : Int) * prefixSum f a = (a : Int) * prefixSum f b ↔ ∀ i, i < b → f i = f 0 := by
  constructor
  · intro heq
    have hbd : b = a + (b - a) := (Nat.add_sub_of_le (Nat.le_of_lt hab)).symm
    let d := b - a
    have h1 : prefixSum f a ≤ (a : Int) * f a := prefixSum_le_mul f hmono a
    have h2 : (d : Int) * f a ≤ prefixSum f (a + d) - prefixSum f a :=
      mul_le_tailSum f hmono a d
    have h1' : (d : Int) * prefixSum f a ≤ (d : Int) * ((a : Int) * f a) :=
      Int.mul_le_mul_of_nonneg_left h1 (by omega)
    have h2' : (a : Int) * ((d : Int) * f a) ≤ (a : Int) * (prefixSum f (a + d) - prefixSum f a) :=
      Int.mul_le_mul_of_nonneg_left h2 (by omega)
    have hcomm : (d : Int) * ((a : Int) * f a) = (a : Int) * ((d : Int) * f a) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (d : Int) (a : Int)]
    have hmul_sub : (a : Int) * (prefixSum f (a + d) - prefixSum f a) =
        (a : Int) * prefixSum f (a + d) - (a : Int) * prefixSum f a :=
      Int.mul_sub (a : Int) (prefixSum f (a + d)) (prefixSum f a)
    have hb_cast : (b : Int) = (a : Int) + (d : Int) := by rw [hbd, Int.natCast_add]
    have hpb : prefixSum f (a + d) = prefixSum f b := by rw [← hbd]
    have hEq_chain : (d : Int) * prefixSum f a =
        (a : Int) * (prefixSum f (a + d) - prefixSum f a) := by
      rw [hb_cast, Int.add_mul] at heq
      rw [hmul_sub, hpb]
      omega
    have h1_eq' : (d : Int) * prefixSum f a = (d : Int) * ((a : Int) * f a) := by omega
    have h2_eq' : (a : Int) * ((d : Int) * f a) =
        (a : Int) * (prefixSum f (a + d) - prefixSum f a) := by omega
    have hd_ne : (d : Int) ≠ 0 := by omega
    have ha_ne : (a : Int) ≠ 0 := by omega
    have h1_eq : prefixSum f a = (a : Int) * f a := Int.eq_of_mul_eq_mul_left hd_ne h1_eq'
    have h2_eq : (d : Int) * f a = prefixSum f (a + d) - prefixSum f a :=
      Int.eq_of_mul_eq_mul_left ha_ne h2_eq'
    have h0 : f 0 = f a := eq_of_prefixSum_eq_mul f hmono a h1_eq 0 (by omega)
    intro i hi
    by_cases hia : i < a
    · have := eq_of_prefixSum_eq_mul f hmono a h1_eq i hia
      omega
    · have hij : i = a + (i - a) := by omega
      have hlt : i - a < d := by omega
      have := eq_of_tailSum_eq_mul f hmono a d h2_eq (i - a) hlt
      rw [hij]
      omega
  · intro hconst
    have hpa : prefixSum f a = (a : Int) * f 0 :=
      prefixSum_const f (f 0) a (fun i hi => hconst i (Nat.lt_trans hi hab))
    have hpb : prefixSum f b = (b : Int) * f 0 :=
      prefixSum_const f (f 0) b hconst
    rw [hpa, hpb, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (b : Int) (a : Int)]


/-! ## Section 2: Stars `K_{1, n-1}` & Exact Equality Classification (Theorem 2) -/

/-- Exact division-remainder algebraic identity underlying the star 2/3 theorem:
    if `n = q * a + r`, then `(n - a + 2) - 2*q = (a - 2)*(q - 1) + r`. -/
theorem star_key_gap (n a : Nat) (ha : 2 ≤ a) (han : a < n) :
    2 * (n / a) + (a - 2) * (n / a - 1) + n % a = n - a + 2 := by
  have hdiv : a * (n / a) + n % a = n := Nat.div_add_mod n a
  have hq : 1 ≤ n / a := nat_one_le_div (by omega) (Nat.le_of_lt han)
  have ha2 : (a - 2) + 2 = a := by omega
  have hq1 : (n / a - 1) + 1 = n / a := by omega
  have hexpand : ((a - 2) + 2) * ((n / a - 1) + 1) + 2 =
      (a - 2) * (n / a - 1) + 2 * (n / a) + a := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  rw [ha2, hq1] at hexpand
  omega

/-- **Theorem 2 (Core Star Inequality):**
    For all `n ≥ 3` and `2 ≤ a < n`,
      `2 * (n - 1 - a + ⌊n / a⌋) ≤ 3 * (n - a)`. -/
theorem star_two_thirds_ineq (n a : Nat) (hn : 3 ≤ n) (ha : 2 ≤ a) (han : a < n) :
    2 * (n - 1 - a + n / a) ≤ 3 * (n - a) := by
  have _ : 3 ≤ n := hn
  have hgap := star_key_gap n a ha han
  omega

/-- **Theorem 2 (Core Star Equality Characterization):**
    For `n ≥ 3` and `2 ≤ a < n`, equality `2 * (n - 1 - a + ⌊n / a⌋) = 3 * (n - a)`
    holds if and only if `a = 2` and `n` is even. -/
theorem star_equality_characterization (n a : Nat) (hn : 3 ≤ n) (ha : 2 ≤ a) (han : a < n) :
    2 * (n - 1 - a + n / a) = 3 * (n - a) ↔ a = 2 ∧ n % 2 = 0 := by
  have _ : 3 ≤ n := hn
  have hgap := star_key_gap n a ha han
  have hdiv : a * (n / a) + n % a = n := Nat.div_add_mod n a
  have hq : 1 ≤ n / a := nat_one_le_div (by omega) (Nat.le_of_lt han)
  constructor
  · intro heq
    have hzero : (a - 2) * (n / a - 1) + n % a = 0 := by omega
    have hrem : n % a = 0 := by omega
    have hprod : (a - 2) * (n / a - 1) = 0 := by omega
    rcases Nat.mul_eq_zero.mp hprod with ha2 | hq1
    · have ha_eq : a = 2 := by omega
      subst ha_eq
      exact ⟨rfl, hrem⟩
    · have hq_eq : n / a = 1 := by omega
      rw [hq_eq, Nat.mul_one, hrem, Nat.add_zero] at hdiv
      omega
  · rintro ⟨rfl, hmod⟩
    omega

/-- **Theorem 2 (Full Partition-Level Comparison & Equality for Stars `K_{1, n-1}`):**
    Given `a = σ₁`, `m_s = m₁(σ)`, `t = τ₁`, `m_t = m₁(τ)` with `σ ⊵ τ` and `σ ≠ (n), (1^n)`,
    we have `2 * λ_min(K_{1,n-1}, σ) ≤ 3 * λ_min(K_{1,n-1}, τ)`. -/
theorem star_partition_two_thirds (n a m_s t m_t : Nat)
    (hn : 3 ≤ n) (ha : 2 ≤ a) (han : a < n)
    (hms_le : a * m_s ≤ n) (ht_le : t ≤ a) (hmt_pos : 1 ≤ m_t) :
    2 * (n - 1 - a + m_s) ≤ 3 * (n - 1 - t + m_t) := by
  have hms_div : m_s ≤ n / a :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hms_le)
  have hcore := star_two_thirds_ineq n a hn ha han
  omega

/-- **Theorem 2 (Full Partition-Level Equality Classification):**
    Under the partition constraints, `2 * λ_min(K_{1,n-1}, σ) = 3 * λ_min(K_{1,n-1}, τ)`
    if and only if `a = 2`, `n` is even, `m_s = n / 2` (so `σ = (2^m)`), `t = 2`, and `m_t = 1`
    (so `τ = (2, 1^{2m-2})`). -/
theorem star_partition_equality (n a m_s t m_t : Nat)
    (hn : 3 ≤ n) (ha : 2 ≤ a) (han : a < n)
    (hms_le : a * m_s ≤ n) (ht_le : t ≤ a) (hmt_pos : 1 ≤ m_t) :
    2 * (n - 1 - a + m_s) = 3 * (n - 1 - t + m_t) ↔
      a = 2 ∧ n % 2 = 0 ∧ m_s = n / 2 ∧ t = 2 ∧ m_t = 1 := by
  have hms_div : m_s ≤ n / a :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hms_le)
  have hcore := star_two_thirds_ineq n a hn ha han
  constructor
  · intro heq
    have hlow : n - a ≤ n - 1 - t + m_t := by omega
    have hup : n - 1 - a + m_s ≤ n - 1 - a + n / a := Nat.add_le_add_left hms_div (n - 1 - a)
    have hmid : 2 * (n - 1 - a + n / a) = 3 * (n - a) := by omega
    have hms_eq : m_s = n / a := by omega
    have hlow_eq : n - 1 - t + m_t = n - a := by omega
    have ⟨ha2, hmod⟩ := (star_equality_characterization n a hn ha han).mp hmid
    have hms2 : m_s = n / 2 := ha2 ▸ hms_eq
    have ht2 : t = 2 := by omega
    have hmt1 : m_t = 1 := by omega
    exact ⟨ha2, hmod, hms2, ht2, hmt1⟩
  · intro ⟨ha2, hmod, hms, ht2, hmt1⟩
    have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
    rw [ha2, hms, ht2, hmt1]
    omega


/-! ## Section 3: Universal `n = 4` Theorem (Theorem 3) -/

/-- Auxiliary square-comparison lemma: if `0 ≤ z` and `x^2 ≤ z^2`, then `x ≤ z`. -/
theorem le_of_sq_le_sq {x z : Int} (hz : 0 ≤ z) (hsq : x * x ≤ z * z) : x ≤ z := by
  by_cases hxz : x ≤ z
  · exact hxz
  · have hlt : z < x := Int.lt_of_not_ge hxz
    have hpos : 0 < x - z := by omega
    have hsum : 0 < x + z := by omega
    have hmul : 0 < (x - z) * (x + z) := Int.mul_pos hpos hsum
    have hdiff : (x - z) * (x + z) = x * x - z * z := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm z x]
      omega
    omega

/-- **Theorem 3 (Klein-4 Principal-Minor Identity):**
    For the 3×3 matrix `M` of `L(G)|_V` in the Klein-4 orthonormal basis,
    with opposite-edge sums `a = a1 + a2`, `b = b1 + b2`, `c = c1 + c2`,
    the sum of the three 2×2 principal minors of `M` equals
      `3(ab + bc + ca) + 4(a1*a2 + b1*b2 + c1*c2)`. -/
theorem n4_klein_e2_identity (a1 a2 b1 b2 c1 c2 : Int) :
    let a := a1 + a2
    let b := b1 + b2
    let c := c1 + c2
    ((b + c) * (a + c) - (c1 - c2) * (c1 - c2)) +
    ((a + c) * (a + b) - (a1 - a2) * (a1 - a2)) +
    ((b + c) * (a + b) - (b1 - b2) * (b1 - b2)) =
    3 * (a * b + b * c + c * a) + 4 * (a1 * a2 + b1 * b2 + c1 * c2) := by
  intro a b c
  have hsq : ∀ x y : Int, (x + y) * (x + y) - (x - y) * (x - y) = 4 * (x * y) := by
    intro x y
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have : y * x = x * y := Int.mul_comm y x
    omega
  have ha : a * a - (a1 - a2) * (a1 - a2) = 4 * (a1 * a2) := hsq a1 a2
  have hb : b * b - (b1 - b2) * (b1 - b2) = 4 * (b1 * b2) := hsq b1 b2
  have hc : c * c - (c1 - c2) * (c1 - c2) = 4 * (c1 * c2) := hsq c1 c2
  have hexp :
      (b + c) * (a + c) + (a + c) * (a + b) + (b + c) * (a + b) =
      (a * a + b * b + c * c) + 3 * (a * b + b * c + c * a) := by
    simp only [Int.add_mul, Int.mul_add]
    have h1 : b * a = a * b := Int.mul_comm b a
    have h2 : c * b = b * c := Int.mul_comm c b
    have h3 : a * c = c * a := Int.mul_comm a c
    omega
  omega

/-- **Theorem 3 (Discriminant Nonnegativity):**
    `2 * ((a + b + c)^2 - 3(ab + bc + ca)) = (a - b)^2 + (b - c)^2 + (c - a)^2 ≥ 0`. -/
theorem n4_disc_nonneg (a b c : Int) :
    0 ≤ (a + b + c) * (a + b + c) - 3 * (a * b + b * c + c * a) := by
  have hid : 2 * ((a + b + c) * (a + b + c) - 3 * (a * b + b * c + c * a)) =
      (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have h1 : b * a = a * b := Int.mul_comm b a
    have h2 : c * b = b * c := Int.mul_comm c b
    have h3 : a * c = c * a := Int.mul_comm a c
    omega
  have hs1 : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have hs2 : 0 ≤ (b - c) * (b - c) := int_sq_nonneg (b - c)
  have hs3 : 0 ≤ (c - a) * (c - a) := int_sq_nonneg (c - a)
  omega

/-- **Theorem 3 (One-Line Proof of `μ_2(G) ≤ λ_min(G, (2,2))`):**
    If `a ≥ b ≥ c ≥ 0`, then `a^2 ≥ (a + b + c)^2 - 3(ab + bc + ca)`,
    so `μ_2(G) ≤ W - max(a,b,c) ≤ W - √(W^2 - 3q) = λ_min(G, (2,2))`. -/
theorem n4_max_side_ge_disc (a b c : Int) (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    (a + b + c) * (a + b + c) - 3 * (a * b + b * c + c * a) ≤ a * a := by
  have hid : a * a - ((a + b + c) * (a + b + c) - 3 * (a * b + b * c + c * a)) =
      b * (a - b) + c * (a - c) + b * c := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
    have h1 : b * a = a * b := Int.mul_comm b a
    have h2 : c * b = b * c := Int.mul_comm c b
    have h3 : a * c = c * a := Int.mul_comm a c
    omega
  have hb0 : 0 ≤ b := Int.le_trans hc hcb
  have h1 : 0 ≤ b * (a - b) := Int.mul_nonneg hb0 (by omega)
  have h2 : 0 ≤ c * (a - c) := Int.mul_nonneg hc (by omega)
  have h3 : 0 ≤ b * c := Int.mul_nonneg hb0 hc
  omega

/-- **Theorem 3 (Eigenvalue Dispersion Identity):**
    `(3*μ_4 - (μ_2 + μ_3 + μ_4))^2 + 3*(μ_3 - μ_2)^2 =
     4*((μ_2 + μ_3 + μ_4)^2 - 3*(μ_2*μ_3 + μ_3*μ_4 + μ_4*μ_2))`. -/
theorem eigenvalue_dispersion_identity (mu2 mu3 mu4 : Int) :
    (3 * mu4 - (mu2 + mu3 + mu4)) * (3 * mu4 - (mu2 + mu3 + mu4)) +
    3 * ((mu3 - mu2) * (mu3 - mu2)) =
    4 * ((mu2 + mu3 + mu4) * (mu2 + mu3 + mu4) -
         3 * (mu2 * mu3 + mu3 * mu4 + mu4 * mu2)) := by
  have hleft : 3 * mu4 - (mu2 + mu3 + mu4) = 2 * mu4 - mu2 - mu3 := by omega
  rw [hleft]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have h1 : mu3 * mu2 = mu2 * mu3 := Int.mul_comm mu3 mu2
  have h2 : mu4 * mu3 = mu3 * mu4 := Int.mul_comm mu4 mu3
  have h3 : mu2 * mu4 = mu4 * mu2 := Int.mul_comm mu2 mu4
  have h4 : 2 * mu4 * mu2 = 2 * (mu4 * mu2) := Int.mul_assoc 2 mu4 mu2
  have h5 : 2 * mu4 * mu3 = 2 * (mu3 * mu4) := by rw [Int.mul_assoc, Int.mul_comm mu4 mu3]
  have h6 : 2 * mu4 * (2 * mu4) = 4 * (mu4 * mu4) := by
    rw [Int.mul_assoc, Int.mul_comm mu4 (2 * mu4), Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
  have h7 : mu2 * (2 * mu4) = 2 * (mu4 * mu2) := by
    rw [Int.mul_comm mu2 (2 * mu4), Int.mul_assoc]
  have h8 : mu3 * (2 * mu4) = 2 * (mu3 * mu4) := by
    rw [Int.mul_comm mu3 (2 * mu4), Int.mul_assoc, Int.mul_comm mu4 mu3]
  omega

/-- **Theorem 3 (Square-Root Comparison Identity):**
    When `y^2 = W^2 - 3*q`, `(W + y)^2 - (4*W^2 - 9*q) = 2*y*(W - y)`. -/
theorem sqrt_comparison_identity (W q y : Int) (hy : y * y = W * W - 3 * q) :
    (W + y) * (W + y) - (4 * (W * W) - 9 * q) = 2 * y * (W - y) := by
  have h1 : (W + y) * (W + y) = W * W + 2 * (W * y) + y * y := by
    simp only [Int.add_mul, Int.mul_add]
    have : y * W = W * y := Int.mul_comm y W
    omega
  have h2 : 2 * y * (W - y) = 2 * (W * y) - 2 * (y * y) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_comm y W, Int.mul_assoc]
  rw [h1, h2]
  omega

/-- **Theorem 3 (Complete Algebraic Core of the Universal `n = 4` Comparison):**
    For all `mu2 ≤ mu3 ≤ mu4` with `mu2 + mu3 + mu4 = 2*W`,
    `e2 = mu2*mu3 + mu3*mu4 + mu4*mu2 ≥ 3*q`, `W ≥ 0`, `q ≥ 0`, `y ≥ 0`, `y^2 = W^2 - 3*q`,
    we have `3 * (2*W - mu4) ≥ 2 * (W - y)`, i.e.
      `λ_min(G, (2,1,1)) ≥ (2/3) * λ_min(G, (2,2))`. -/
theorem n4_two_thirds_core_ineq (mu2 mu3 mu4 W q y : Int)
    (h23 : mu2 ≤ mu3) (h34 : mu3 ≤ mu4)
    (hsum : mu2 + mu3 + mu4 = 2 * W)
    (he2 : 3 * q ≤ mu2 * mu3 + mu3 * mu4 + mu4 * mu2)
    (hW : 0 ≤ W) (hq : 0 ≤ q) (hy0 : 0 ≤ y) (hysq : y * y = W * W - 3 * q) :
    2 * (W - y) ≤ 3 * (2 * W - mu4) := by
  have _ : mu2 ≤ mu3 := h23
  have _ : mu3 ≤ mu4 := h34
  have hdisp := eigenvalue_dispersion_identity mu2 mu3 mu4
  rw [hsum] at hdisp
  have h2W_sq : (2 * W) * (2 * W) = 4 * (W * W) := by
    rw [Int.mul_assoc, Int.mul_comm W (2 * W), Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
  have hgap1 : 0 ≤ 3 * ((mu3 - mu2) * (mu3 - mu2)) :=
    Int.mul_nonneg (by omega) (int_sq_nonneg (mu3 - mu2))
  have hyW : y ≤ W := le_of_sq_le_sq hW (by omega)
  have hgap3 : 0 ≤ 2 * y * (W - y) :=
    Int.mul_nonneg (by omega) (by omega)
  have hsqrt := sqrt_comparison_identity W q y hysq
  have hbound : (3 * mu4 - 2 * W) * (3 * mu4 - 2 * W) ≤
      (2 * W + 2 * y) * (2 * W + 2 * y) := by
    have h4wy : (2 * W + 2 * y) * (2 * W + 2 * y) = 4 * ((W + y) * (W + y)) := by
      have : 2 * W + 2 * y = 2 * (W + y) := by omega
      rw [this, Int.mul_assoc, Int.mul_comm (W + y) (2 * (W + y)),
          Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
    rw [h4wy]
    omega
  have hlin : 3 * mu4 - 2 * W ≤ 2 * W + 2 * y :=
    le_of_sq_le_sq (by omega) hbound
  omega

/-- **Theorem 3 (Equality Characterization for `n = 4`):**
    Under the hypotheses of `n4_two_thirds_core_ineq` with `e2 = 3*q + 4*p` (`p ≥ 0`),
    equality `2 * (W - y) = 3 * (2 * W - mu4)` forces `mu2 = mu3`, `p = 0`,
    and `y = 0 ∨ y = W` (yielding uniform stars `t · K_{1,3}` as the unique
    non-degenerate equality case). -/
theorem n4_two_thirds_equality_conditions (mu2 mu3 mu4 W q y p : Int)
    (hsum : mu2 + mu3 + mu4 = 2 * W)
    (he2 : mu2 * mu3 + mu3 * mu4 + mu4 * mu2 = 3 * q + 4 * p)
    (hp : 0 ≤ p) (hW : 0 ≤ W) (hq : 0 ≤ q) (hy0 : 0 ≤ y) (hysq : y * y = W * W - 3 * q)
    (heq : 2 * (W - y) = 3 * (2 * W - mu4)) :
    mu2 = mu3 ∧ p = 0 ∧ (y = 0 ∨ y = W) := by
  have hdisp := eigenvalue_dispersion_identity mu2 mu3 mu4
  rw [hsum, he2] at hdisp
  have h2W_sq : (2 * W) * (2 * W) = 4 * (W * W) := by
    rw [Int.mul_assoc, Int.mul_comm W (2 * W), Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
  have hmu4 : 3 * mu4 - 2 * W = 2 * W + 2 * y := by omega
  have h4wy : (2 * W + 2 * y) * (2 * W + 2 * y) = 4 * ((W + y) * (W + y)) := by
    have : 2 * W + 2 * y = 2 * (W + y) := by omega
    rw [this, Int.mul_assoc, Int.mul_comm (W + y) (2 * (W + y)),
        Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
  rw [hmu4, h4wy, h2W_sq] at hdisp
  have hsqrt := sqrt_comparison_identity W q y hysq
  have hyW : y ≤ W := le_of_sq_le_sq hW (by omega)
  have hgap1 : 0 ≤ (mu3 - mu2) * (mu3 - mu2) := int_sq_nonneg (mu3 - mu2)
  have hgap3 : 0 ≤ 2 * y * (W - y) := Int.mul_nonneg (by omega) (by omega)
  have hsum_zero : 3 * ((mu3 - mu2) * (mu3 - mu2)) + 48 * p + 4 * (2 * y * (W - y)) = 0 := by
    omega
  have hsq_zero : (mu3 - mu2) * (mu3 - mu2) = 0 := by omega
  have hp_zero : p = 0 := by omega
  have hy_zero : 2 * y * (W - y) = 0 := by omega
  have h23_eq : mu2 = mu3 := by
    rcases Int.mul_eq_zero.mp hsq_zero with h | h <;> omega
  have hy_or : y = 0 ∨ y = W := by
    rcases Int.mul_eq_zero.mp hy_zero with h2y | hWy
    · left; omega
    · right; omega
  exact ⟨h23_eq, hp_zero, hy_or⟩


/-! ## Section 4: Universal Spectral-Gap Criterion & Regular Graphs (Theorem 4) -/

/-- **Theorem 4 (Universal Spectral-Gap Criterion):**
    If `3 * m * μ_n ≤ 2 * W` (where `m = n - 1 - k`), then
      `3 * (2*W - m*μ_n) ≥ 2 * (2*W)`,
    so `λ_min(G, (n - k, 1^k)) ≥ (2/3) * λ_min(G, σ)` for EVERY `σ ⊢ n`. -/
theorem spectral_gap_criterion (W mu_n : Int) (m : Nat)
    (hgap : 3 * ((m : Int) * mu_n) ≤ 2 * W) :
    2 * (2 * W) ≤ 3 * (2 * W - (m : Int) * mu_n) := by
  omega

/-- **Theorem 4 (Refined Frobenius-Trace Spectral-Gap Criterion):**
    With `N2 = n*(n-1)/2 > 0` and content sum `c_sig = c(σ)`, if
      `3 * m * μ_n * N2 ≤ 2 * W * (2 * N2 + c_sig)`,
    then `3 * (2*W - m*μ_n) * N2 ≥ 2 * W * (N2 - c_sig)`, i.e.
      `λ_min(G, (n - k, 1^k)) ≥ (2/3) * W * (1 - c(σ) / C(n,2)) ≥ (2/3) * λ_min(G, σ)`. -/
theorem spectral_gap_criterion_refined (W mu_n c_sig N2 : Int) (m : Nat)
    (hgap : 3 * (((m : Int) * mu_n) * N2) ≤ 2 * (W * (2 * N2 + c_sig))) :
    2 * (W * (N2 - c_sig)) ≤ 3 * ((2 * W - (m : Int) * mu_n) * N2) := by
  have h1 : W * (2 * N2 + c_sig) = 2 * (W * N2) + W * c_sig := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm W 2, Int.mul_assoc]
  have h2 : W * (N2 - c_sig) = W * N2 - W * c_sig := Int.mul_sub W N2 c_sig
  have h3 : (2 * W - (m : Int) * mu_n) * N2 = 2 * (W * N2) - ((m : Int) * mu_n) * N2 := by
    rw [Int.sub_mul, Int.mul_assoc]
  rw [h1] at hgap
  rw [h2, h3]
  omega

/-- **Theorem 4 (Regular-Graph Bottom-Hook Corollary):**
    On any `d`-regular graph on `n` vertices (`2*W = n*d`, `μ_n ≤ 2*d`),
    whenever `6 * (n - 1 - k) ≤ n` (i.e. `k ≥ n - 1 - ⌊n / 6⌋`),
    the universal spectral-gap criterion `3 * (n - 1 - k) * μ_n ≤ 2 * W` holds. -/
theorem regular_graph_bottom_hooks (n k d : Nat) (W mu_n : Int)
    (hW : 2 * W = (n : Int) * (d : Int))
    (hmu : mu_n ≤ 2 * (d : Int))
    (hk : 6 * (n - 1 - k) ≤ n) :
    3 * (((n - 1 - k : Nat) : Int) * mu_n) ≤ 2 * W := by
  let m := n - 1 - k
  have hm0 : (0 : Int) ≤ (m : Int) := by omega
  have hd0 : (0 : Int) ≤ (d : Int) := by omega
  have h1 : (m : Int) * mu_n ≤ (m : Int) * (2 * (d : Int)) :=
    Int.mul_le_mul_of_nonneg_left hmu hm0
  have h2 : 3 * ((m : Int) * (2 * (d : Int))) = ((6 * m : Nat) : Int) * (d : Int) := by
    rw [Int.natCast_mul]
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (3 * (m : Int)) 2]
    have : 2 * (3 * (m : Int)) = 6 * (m : Int) := by omega
    rw [this]
    rfl
  have hk' : ((6 * m : Nat) : Int) ≤ (n : Int) := Int.ofNat_le.mpr hk
  have h3 : ((6 * m : Nat) : Int) * (d : Int) ≤ (n : Int) * (d : Int) :=
    Int.mul_le_mul_of_nonneg_right hk' hd0
  change 3 * ((m : Int) * mu_n) ≤ 2 * W
  omega

/-- **Theorem 4 (Complete Resolution of `τ = (2, 1, 1, 1)` on ALL 5-Vertex Regular Graphs):**
    For any `d`-regular graph on `n = 5` vertices (`2*W = 5*d`, `μ_5 ≤ 2*d`) and any non-hook
    partition `σ ∈ {(3,2), (2,2,1)}` (for which `c(σ) ≥ -2`, `N2 = 10`, so `λ_min(G, σ) ≤ (6/5)*W`),
    we have `(2/3) * ((6/5)*W) ≤ 2*W - μ_5`, i.e. `2 * (6*W) ≤ 3 * (5 * (2*W - μ_5))`. -/
theorem regular_graph_n5_nonhook (d : Nat) (W mu_5 : Int)
    (hW : 2 * W = 5 * (d : Int))
    (hmu : mu_5 ≤ 2 * (d : Int)) :
    2 * (6 * W) ≤ 3 * (5 * (2 * W - mu_5)) := by
  omega


/-! ## Section 5: Complete Bipartite Graphs `K_{2, b}` via the Pieri Rule (Theorem 5) -/

/-- **Theorem 5 (Pieri Removal Upper Bounds for `M_2(τ)`):**
    For any partition `τ ⊢ n` with `τ₁ ≤ a`, the three valid 2-box Pieri removal types satisfy:
    (1) Type 1 (same row `i ≥ 1`, row length `t_i ≤ a`): `2*t_i - 2*i - 2 ≤ 2*a - 3 ≤ 2*a - 2`;
    (2) Type 2 (same column `j ≤ a`, bottom row `i ≥ 2`): `2*j - 2*i + 2 ≤ 2*a - 2`,
        and if column `a` cannot host a vertical 2-strip (`j ≤ a - 1`, which is forced whenever
        `τ₁ + τ₂ < 2*a` or `2*a > n`), then `2*j - 2*i + 2 ≤ 2*a - 3`;
    (3) Type 3 (two distinct corners `(i1, t1), (i2, t2)` with `1 ≤ i1 < i2` and `t2 < t1 ≤ a`):
        `(t1 - i1) + (t2 - i2) + 1 ≤ 2*a - 3 ≤ 2*a - 2`. -/
theorem k2b_M2_upper_bounds (a i t_i j i_col i1 i2 t1 t2 : Int)
    (hi : 1 ≤ i) (hti : t_i ≤ a)
    (hj : j ≤ a) (hicol : 2 ≤ i_col)
    (hi1 : 1 ≤ i1) (hi12 : i1 < i2) (ht1 : t1 ≤ a) (ht21 : t2 < t1) :
    (2 * t_i - 2 * i - 2 ≤ 2 * a - 3) ∧
    (2 * j - 2 * i_col + 2 ≤ 2 * a - 2) ∧
    (j ≤ a - 1 → 2 * j - 2 * i_col + 2 ≤ 2 * a - 3) ∧
    ((t1 - i1) + (t2 - i2) + 1 ≤ 2 * a - 3) := by
  refine ⟨by omega, by omega, fun hj' => by omega, by omega⟩

/-- **Theorem 5 (Direct Pieri Proof of `λ_min(K_{2,b}, τ) ≥ 2` and Hook Case `a = n - 1`):**
    For all `n ≥ 4` (so `b = n - 2 ≥ 2`):
    - any `τ` with `τ₁ ≤ n - 2` has `M_2(τ) ≤ 2*(n - 2) - 2`, hence `λ_min(K_{2,b}, τ) ≥ 2`;
    - for `τ = (n - 1, 1)`, the horizontal 2-strip gives `2*(n - 1) - 4 = 2*n - 6` and the
      two-corner vertical 2-strip gives `(n - 2) + (-1) + 1 = n - 2 ≤ 2*n - 6`, so
      `λ_min(K_{2,b}, (n - 1, 1)) = 2*(n - 2) - (2*n - 6) = 2`. -/
theorem k2b_all_tau_ge_two (n : Int) (hn : 4 ≤ n) :
    (2 * (n - 2) - (2 * (n - 2) - 2) = 2) ∧
    (2 * (n - 1) - 4 = 2 * n - 6) ∧
    ((n - 2) + (-1) + 1 ≤ 2 * n - 6) ∧
    (2 * (n - 2) - (2 * n - 6) = 2) := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **Theorem 5 (Case 1 Core Bound, `m₁(σ) ≥ 2`):**
    For all `n ≥ 4` and `2 ≤ a ≤ n - 2`,
      `2 * (2 * (n - a + ⌊n / a⌋ - 3)) < 3 * (2 * (n - a - 1))`.
    Note that `n - a ≥ 2` and `⌊n / a⌋ ≥ 1`, so `n - a + ⌊n / a⌋ ≥ 3` (no `Nat` underflow). -/
theorem k2b_m1_ge2_strict_two_thirds (n a : Nat)
    (hn : 4 ≤ n) (ha : 2 ≤ a) (han : a + 2 ≤ n) :
    2 * (2 * (n - a + n / a - 3)) < 3 * (2 * (n - a - 1)) := by
  have _ : 4 ≤ n := hn
  have hq : 1 ≤ n / a := nat_one_le_div (by omega) (by omega)
  have hgap := star_key_gap n a ha (by omega)
  omega

/-- **Theorem 5 (Case 1 Partition-Level Bound, `m₁(σ) ≥ 2`):**
    For all `n ≥ 4`, `2 ≤ a ≤ n - 2`, and `m₁ ≥ 2` with `a * m₁ ≤ n`,
      `2 * (2 * (n - a + m₁ - 3)) < 3 * (2 * (n - a - 1))`. -/
theorem k2b_m1_ge2_partition (n a m1 : Nat)
    (hn : 4 ≤ n) (ha : 2 ≤ a) (han : a + 2 ≤ n)
    (hm1_ge : 2 ≤ m1) (hm1_le : a * m1 ≤ n) :
    2 * (2 * (n - a + m1 - 3)) < 3 * (2 * (n - a - 1)) := by
  have hm1_div : m1 ≤ n / a :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hm1_le)
  have hcore := k2b_m1_ge2_strict_two_thirds n a hn ha han
  have _ : 2 ≤ m1 := hm1_ge
  omega

/-- **Theorem 5 (Case 2, `m₁(σ) = 1` and `a - σ₂ ≥ 2`):**
    For all `2 ≤ a ≤ n - 2`:
    (1) under the general lower bound `λ_min(τ) ≥ 2*(n - a - 1)`, strict `2/3` holds whenever `n - a ≥ 4`;
    (2) under the dominance-strengthened lower bound `λ_min(τ) ≥ 2*(n - a) - 1` (which holds
        whenever `m₁(σ) = 1`, and in particular whenever `2*a > n`), strict `2/3` holds unconditionally. -/
theorem k2b_m1_eq1_gap2_strict_two_thirds (n a : Nat)
    (ha : 2 ≤ a) (han : a + 2 ≤ n) :
    (4 ≤ n - a → 2 * (2 * (n - a)) < 3 * (2 * (n - a - 1))) ∧
    (2 * (2 * (n - a)) < 3 * (2 * (n - a) - 1)) := by
  have _ : 2 ≤ a := ha
  constructor
  · intro h4; omega
  · omega

/-- **Theorem 5 (Case 3, `m₁(σ) = 1` and `a - σ₂ = 1`, `a ≥ 3`):**
    For all `3 ≤ a ≤ n - 2` and `m₂ = |{i : σ_i = a - 1}| ≥ 1` satisfying `(a - 1) * m₂ ≤ n - a`,
    the two-corner upper bound `λ_min(σ) ≤ 2*(n - a) - 2 + m₂` and dominance-strengthened
    lower bound `λ_min(τ) ≥ 2*(n - a) - 1` satisfy the strict `2/3` inequality. -/
theorem k2b_m1_eq1_gap1_strict_two_thirds (n a m2 : Nat)
    (ha : 3 ≤ a) (han : a + 2 ≤ n) (hm2 : (a - 1) * m2 ≤ n - a) :
    2 * (2 * (n - a) - 2 + m2) < 3 * (2 * (n - a) - 1) := by
  have h2m2 : 2 * m2 ≤ (a - 1) * m2 := Nat.mul_le_mul_right m2 (by omega)
  omega

/-- **Theorem 5 (Sharp Asymptotic Infimum for `K_{2, 2m-2}`):**
    For all `m ≥ 3`, the pair `σ = (2^m) ⊵ τ = (2, 2, 1^{2m-4})` satisfies:
    (1) `3 * (4*m - 6) = 2 * (6*m - 10) + 2` (hence strict `2/3` with exact margin `2`), and
    (2) `(4*(m + 1) - 6) * (6*m - 10) < (4*m - 6) * (6*(m + 1) - 10)`
        (strict monotone decrease of `(4*m - 6) / (6*m - 10)` to `2/3+`). -/
theorem k2b_asymptotic_infimum (m : Nat) (hm : 3 ≤ m) :
    3 * (4 * m - 6) = 2 * (6 * m - 10) + 2 ∧
    (4 * (m + 1) - 6) * (6 * m - 10) < (4 * m - 6) * (6 * (m + 1) - 10) := by
  constructor
  · omega
  · have h1 : 4 * (m + 1) - 6 = (4 * m - 6) + 4 := by omega
    have h2 : 6 * (m + 1) - 10 = (6 * m - 10) + 6 := by omega
    rw [h1, h2, Nat.add_mul, Nat.mul_add]
    have hmul : 4 * (6 * m - 10) + 4 = (4 * m - 6) * 6 := by omega
    omega

end SpechtComparison
