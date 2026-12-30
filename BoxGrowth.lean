module
public import Box
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Field.Rat

/-!
Section 2. Coefficient growth and duality for products of finite
geometric series. For a coefficient sequence H, the expression
(1 + z)H' - nH has nonnegative coefficients after n positive factors.
The lemmas below work coefficientwise over the natural numbers.
-/
@[expose] public section
namespace Froberg

/-- Convolution with the coefficients of 1 + z + ... + z^a. -/
def geomBox (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => f 0
  | 0, j+1 => f (j+1)
  | a+1, j+1 => f (j+1) + geomBox f a j

theorem geomBox_ge (f : ℕ → ℕ) (a j : ℕ) : f j ≤ geomBox f a j := by
  cases j with
  | zero => rw [geomBox]
  | succ j =>
    cases a with
    | zero => exact Nat.le_refl _
    | succ a => rw [geomBox]; exact Nat.le_add_right _ _

theorem geomBox_expansion (f : ℕ → ℕ) (a j : ℕ) :
    geomBox f a j =
      boxDegree (fun i : Fin (j + 1) => if i.val ≤ a then f (j - i.val) else 0) := by
  induction j generalizing a with
  | zero => rw [geomBox]; rfl
  | succ j ih =>
    rw [boxDegree]
    cases a with
    | zero =>
      have he (i : Fin (j+1)) : ¬ i.succ.val ≤ 0 := by simp
      simp only [geomBox, Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero, he, ite_false,
        boxDegree_zero, Nat.add_zero]
    | succ a =>
      rw [geomBox, ih]
      simp only [Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero, Fin.val_succ,
        Nat.succ_le_succ_iff, Nat.add_sub_add_right]

theorem boxCoeff_cons {n : ℕ} (a : Fin (n+1) → ℕ) (j : ℕ) :
    boxCoeff a j = geomBox (boxCoeff (fun i => a i.succ)) (a 0) j := by
  rw [geomBox_expansion, boxCoeff]

def growthCondition (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ j, n * f j ≤ (j+1) * f (j+1) + j * f j

/-- Nonnegative convolution preserves the old coefficient inequality. -/
theorem geomBox_preserve {f : ℕ → ℕ} {n : ℕ} (hf : growthCondition n f) (a : ℕ) :
    growthCondition n (geomBox f a) := by
  intro j
  induction j generalizing a with
  | zero =>
    have h := hf 0
    have he := geomBox_ge f a 1
    rw [geomBox]
    change n * f 0 ≤ 1 * geomBox f a 1 + 0 * f 0
    simp only [Nat.zero_add, Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h ⊢
    omega
  | succ j ih =>
    cases a with
    | zero => exact hf (j+1)
    | succ a =>
      have h := hf (j+1)
      have ht := ih a
      rw [geomBox, geomBox]
      simp only [Nat.mul_add, Nat.succ_mul] at h ht ⊢
      omega

/-- A positive cap contributes a further copy of the product itself. -/
theorem geomBox_growth {f : ℕ → ℕ} {n : ℕ} (hf : growthCondition n f) (a : ℕ) :
    growthCondition (n+1) (geomBox f (a+1)) := by
  intro j
  cases j with
  | zero =>
    have h := hf 0
    rw [geomBox, geomBox, geomBox]
    change (n+1) * f 0 ≤ 1 * (f 1 + f 0) + 0 * f 0
    simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.succ_mul] at h ⊢
    omega
  | succ j =>
    have h := hf (j+1)
    have ht := geomBox_preserve hf a j
    have he := geomBox_ge f a (j+1)
    rw [geomBox, geomBox]
    simp only [Nat.mul_add, Nat.succ_mul] at h ht ⊢
    omega

theorem boxCoeff_growth_aux {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) :
    growthCondition n (boxCoeff a) := by
  induction n with
  | zero =>
    intro j
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  | succ n ih =>
    intro j
    have ht := ih (fun i => a i.succ) (fun i => ha i.succ)
    have h := geomBox_growth ht (a 0 - 1) j
    rw [Nat.sub_add_cancel (ha 0)] at h
    rw [boxCoeff_cons, boxCoeff_cons]
    exact h

theorem boxCoeff_growth {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) (j : ℕ) :
    (n - j) * boxCoeff a j ≤ (j + 1) * boxCoeff a (j + 1) := by
  have h := boxCoeff_growth_aux a ha j
  rw [Nat.sub_mul]
  omega

theorem boxCoeff_choose {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) (j : ℕ) :
    n.choose j ≤ boxCoeff a j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => exact Nat.le_refl _
    | succ j => rw [Nat.choose_zero_succ]; exact Nat.zero_le _
  | succ n ih =>
    cases j with
    | zero => rw [Nat.choose_zero_right, boxCoeff_zero]
    | succ j =>
      let t := fun i : Fin n => a i.succ
      have ht (i : Fin n) : 1 ≤ t i := ha i.succ
      have h1 := ih t ht j
      have h2 := ih t ht (j+1)
      have hg := geomBox_ge (boxCoeff t) (a 0 - 1) j
      rw [Nat.choose_succ_succ', boxCoeff_cons]
      conv => rhs; arg 2; rw [← Nat.sub_add_cancel (ha 0)]
      rw [geomBox]
      change n.choose j + n.choose (j+1) ≤ boxCoeff t (j+1) + geomBox (boxCoeff t) (a 0 - 1) j
      omega


theorem geomBox_right (f : ℕ → ℕ) (a j : ℕ) :
    geomBox f (a+1) j =
      geomBox f a j + (if a+1 ≤ j then f (j - (a+1)) else 0) := by
  induction j generalizing a with
  | zero => simp [geomBox]
  | succ j ih =>
    cases a with
    | zero => cases j <;> simp [geomBox]
    | succ a =>
      rw [geomBox, ih, geomBox, Nat.add_assoc]
      simp only [Nat.succ_le_succ_iff, Nat.add_sub_add_right]

def symmetricBox (s : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ j, s < j → f j = 0) ∧ (∀ j k, j + k = s → f j = f k)

theorem geomBox_symmetric {s : ℕ} {f : ℕ → ℕ} (hf : symmetricBox s f) (a : ℕ) :
    symmetricBox (a+s) (geomBox f a) := by
  induction a with
  | zero =>
    have h : geomBox f 0 = f := by
      funext j
      cases j <;> rw [geomBox]
    rw [h, Nat.zero_add]
    exact hf
  | succ a ih =>
    constructor
    · intro j hj
      rw [geomBox_right, ih.1 j (by omega), ite_eq_left (by omega : a+1 ≤ j),
        hf.1 _ (by omega), Nat.zero_add]
    · intro j k hjk
      rw [geomBox_right f a k]
      have hleft : f j = (if a+1 ≤ k then f (k - (a+1)) else 0) := by
        split
        · exact hf.2 j _ (by omega)
        · exact hf.1 j (by omega)
      cases j with
      | zero => rw [geomBox, ih.1 k (by omega), Nat.zero_add]; exact hleft
      | succ j => rw [geomBox, ih.2 j k (by omega), Nat.add_comm, hleft]

theorem boxCoeff_symmetric_aux {n : ℕ} (a : Fin n → ℕ) :
    symmetricBox (boxDegree a) (boxCoeff a) := by
  induction n with
  | zero =>
    constructor
    · intro j hj
      rw [boxDegree] at hj
      rw [boxCoeff, ite_eq_right (by omega : j ≠ 0)]
    · intro j k hjk
      rw [boxDegree] at hjk
      rw [show j = k by omega]
  | succ n ih =>
    rw [boxDegree, funext (boxCoeff_cons a)]
    exact geomBox_symmetric (ih (fun i => a i.succ)) (a 0)

theorem boxCoeff_duality {n : ℕ} (a : Fin n → ℕ) (j : ℕ) (hj : j ≤ boxDegree a) :
    boxCoeff a j = boxCoeff a (boxDegree a - j) :=
  (boxCoeff_symmetric_aux a).2 j _ (Nat.add_sub_of_le hj)

theorem boxCoeff_vanish {n : ℕ} (a : Fin n → ℕ) (j : ℕ) (hj : boxDegree a < j) :
    boxCoeff a j = 0 :=
  (boxCoeff_symmetric_aux a).1 j hj


theorem boxCoeff_pos_iff {n : ℕ} (a : Fin n → ℕ) (j : ℕ) :
    0 < boxCoeff a j ↔ j ≤ boxDegree a := by
  constructor
  · intro h
    by_contra h'
    rw [boxCoeff_vanish a j (by omega)] at h
    omega
  · induction n generalizing j with
    | zero =>
      intro hj
      rw [boxDegree] at hj
      rw [show j = 0 by omega, boxCoeff_zero]
      exact Nat.zero_lt_one
    | succ n ih =>
      intro hj
      rw [boxDegree] at hj
      rw [boxCoeff]
      let i : Fin (j+1) := ⟨min j (a 0), by omega⟩
      apply Nat.lt_of_lt_of_le _ (boxCoord_le _ i)
      have hi : i.val ≤ a 0 := Nat.min_le_right _ _
      rw [ite_eq_left hi]
      apply ih
      dsimp [i]
      omega

/-- Pairwise formulation of monotonicity up to the center, using symmetry. -/
def centralGrowth (s : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ j k, j ≤ k → j + k ≤ s → f j ≤ f k

theorem centralGrowth_of_step {s : ℕ} {f : ℕ → ℕ} (hs : symmetricBox s f)
    (hstep : ∀ j, j+j+1 ≤ s → f j ≤ f (j+1)) : centralGrowth s f := by
  have hmono (j k : ℕ) (hjk : j ≤ k) (hk : k+k ≤ s) : f j ≤ f k := by
    induction k with
    | zero => rw [show j = 0 by omega]
    | succ k ih =>
      by_cases h : j = k+1
      · rw [h]
      · exact Nat.le_trans (ih (by omega) (by omega)) (hstep k (by omega))
  intro j k hjk h
  by_cases hk : k+k ≤ s
  · exact hmono j k hjk hk
  · rw [hs.2 k (s-k) (by omega)]
    exact hmono j _ (by omega) (by omega)

theorem geomBox_central {s : ℕ} {f : ℕ → ℕ} (hs : symmetricBox s f)
    (hf : centralGrowth s f) (a : ℕ) : centralGrowth (a+s) (geomBox f a) := by
  apply centralGrowth_of_step (geomBox_symmetric hs a)
  intro j hj
  cases a with
  | zero =>
    have h : geomBox f 0 = f := by
      funext k
      cases k <;> rw [geomBox]
    rw [h]
    exact hf _ _ (by omega) (by omega)
  | succ a =>
    rw [geomBox_right f a j, geomBox]
    split
    · have := hf (j - (a+1)) (j+1) (by omega) (by omega)
      omega
    · omega

theorem boxCoeff_central {n : ℕ} (a : Fin n → ℕ) :
    centralGrowth (boxDegree a) (boxCoeff a) := by
  induction n with
  | zero =>
    intro j k _ h
    rw [boxDegree] at h
    rw [show j = k by omega]
  | succ n ih =>
    rw [boxDegree, funext (boxCoeff_cons a)]
    exact geomBox_central (boxCoeff_symmetric_aux _) (ih (fun i => a i.succ)) (a 0)

/-- In the lower half of the k-window the single-form source dimension
does not exceed the target dimension h_(k-i). -/
theorem boxCoeff_window {n : ℕ} (a : Fin n → ℕ) (k i : ℕ)
    (hk : k ≤ boxDegree a) (hi : 2*i ≤ k) :
    boxCoeff a i ≤ boxCoeff a (k-i) :=
  boxCoeff_central a i (k-i) (by omega) (by omega)


/-- The squarefree box realizes the lower bound at every degree. -/
theorem boxCoeff_squarefree (n j : ℕ) :
    boxCoeff (fun _ : Fin n => 1) j = n.choose j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => rfl
  | succ n ih =>
    cases j with
    | zero => rw [boxCoeff_zero, Nat.choose_zero_right]
    | succ j =>
      rw [Nat.choose_succ_succ', boxCoeff_cons, geomBox]
      have h0 (f : ℕ → ℕ) : geomBox f 0 j = f j := by cases j <;> rw [geomBox]
      rw [h0, ih, ih, Nat.add_comm]

/-- The ratio h_e / h_d is bounded by the corresponding binomial ratio
after clearing denominators, even if the larger degree exceeds n. -/
theorem boxCoeff_ratio {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) (e d : ℕ)
    (hed : e ≤ d) : boxCoeff a e * n.choose d ≤ n.choose e * boxCoeff a d := by
  induction d with
  | zero => rw [show e = 0 by omega, Nat.mul_comm]
  | succ d ih =>
    by_cases he : e = d+1
    · rw [he, Nat.mul_comm]
    have hi := ih (by omega)
    have hg := boxCoeff_growth a ha d
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
    calc
      _ = (boxCoeff a e * n.choose d) * (n-d) := by
        rw [Nat.mul_assoc, Nat.choose_succ_right_eq, Nat.mul_assoc]
      _ ≤ (n.choose e * boxCoeff a d) * (n-d) := Nat.mul_le_mul_right _ hi
      _ = n.choose e * ((n-d) * boxCoeff a d) := by rw [Nat.mul_assoc, Nat.mul_comm (boxCoeff a d)]
      _ ≤ n.choose e * ((d+1) * boxCoeff a (d+1)) := Nat.mul_le_mul_left _ hg
      _ = _ := by rw [Nat.mul_comm (d+1), Nat.mul_assoc]

theorem boxCoeff_relative {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) (e d : ℕ)
    (hed : e ≤ d) (hd : d ≤ n) :
    (boxCoeff a e : ℚ) / boxCoeff a d ≤ (n.choose e : ℚ) / n.choose d := by
  have hn := Nat.choose_pos hd
  have hg := hn.trans_le (boxCoeff_choose a ha d)
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hg) (Nat.cast_pos.mpr hn)).mpr
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (boxCoeff_ratio a ha e d hed)

theorem boxCoeff_growth_rat {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) (d : ℕ)
    (hd : 1 ≤ d) (hn : d ≤ n) :
    (boxCoeff a (d-1) : ℚ) * ((n : ℚ) - d + 1) ≤ (d : ℚ) * boxCoeff a d := by
  have h := boxCoeff_growth a ha (d-1)
  rw [Nat.sub_add_cancel hd, show n - (d-1) = n - d + 1 by omega, Nat.mul_comm (n-d+1)] at h
  have hk : (↑(boxCoeff a (d-1) * (n-d+1)) : ℚ) ≤ ↑(d * boxCoeff a d) := Nat.cast_le.mpr h
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hn, Nat.cast_one] using hk

end Froberg
