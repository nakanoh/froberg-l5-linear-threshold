module
public import Threshold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section
namespace Froberg.Threshold

/-- The certificate uses no recursive Pascal expansion. -/
theorem falling_eq (n j : ℕ) : falling n j = n.descFactorial j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [falling, Nat.descFactorial_succ, ih, Nat.mul_comm]

theorem falling_binom (n j : ℕ) : falling n j = falling j j * n.choose j := by
  rw [falling_eq, falling_eq, Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose]

namespace Fraction

def val (a : Fraction) : ℚ := (a.num : ℚ) / a.den

theorem pos_cast (a : Fraction) : 0 < (a.den : ℚ) := Nat.cast_pos.mpr a.pos

theorem val_small (a : Fraction) : a.small ↔ a.val < 1 := by
  rw [val, div_lt_one₀ a.pos_cast, Nat.cast_lt, small, decide_eq_true_eq]

theorem val_lt (a b : Fraction) : a.lt b ↔ a.val < b.val := by
  rw [val, val, div_lt_div_iff₀ a.pos_cast b.pos_cast, ← Nat.cast_mul, ← Nat.cast_mul,
    Nat.cast_lt, lt, decide_eq_true_eq]

theorem val_gap (a : Fraction) (h : a.small) : a.gap.val = 1 - a.val := by
  rw [small, decide_eq_true_eq] at h
  simp only [gap, val, Nat.cast_sub h.le, sub_div, div_self (ne_of_gt a.pos_cast)]

theorem val_times (a b : Fraction) : (a.times b).val = a.val * b.val := by
  simp only [times, val, div_mul_div_comm, Nat.cast_mul]

theorem val_plus (a b : Fraction) : (a.plus b).val = a.val + b.val := by
  simp only [plus, val, div_add_div _ _ (ne_of_gt a.pos_cast) (ne_of_gt b.pos_cast),
    Nat.cast_add, Nat.cast_mul, mul_comm (b.num : ℚ) (a.den : ℚ)]

theorem val_ratio {x y : ℕ} (hy : 0 < y) : (ratio x y).val = (x : ℚ) / y := by
  simp only [ratio, val, max_eq_left (show 1 ≤ y from hy)]

theorem ratio_equiv {x y a b : ℕ} (hy : 0 < y) (hb : 0 < b)
    (he : x*b = a*y) : (ratio x y).val = (a : ℚ) / b := by
  rw [val_ratio hy, div_eq_div_iff (Nat.cast_ne_zero.mpr hy.ne') (Nat.cast_ne_zero.mpr hb.ne'),
    ← Nat.cast_mul, ← Nat.cast_mul, he]

end Fraction

theorem val_quotient {n d e j : ℕ} (h : j ≤ n) :
    (quotient n d e j).val = ((d+e).choose e : ℚ) / n.choose j := by
  apply Fraction.ratio_equiv (Nat.mul_pos (falling_pos le_rfl) (falling_pos h)) (Nat.choose_pos h)
  rw [falling_binom (d+e) e, falling_binom n j]
  ac_rfl

theorem val_Q {n d e : ℕ} (he : e ≤ d) (hd : d ≤ n) :
    (Q n d e).val = (n.choose e : ℚ) / n.choose d := by
  apply Fraction.ratio_equiv (Nat.mul_pos (falling_pos le_rfl) (falling_pos (by omega)))
    (Nat.choose_pos hd)
  rw [← falling_binom, Nat.mul_left_comm, ← Nat.mul_assoc,
    ← falling_binom, ← falling_split, Nat.add_sub_of_le he]

/-- The three comparisons as rational inequalities, with Mathlib binomials. -/
def rationalRectangle (n d e : ℕ) : Prop :=
  let c : ℚ := (d+e).choose e
  let x : ℚ := (d : ℚ)*e / ((n : ℚ)-e+1) + c / n.choose d
  let y : ℚ := (d : ℚ)*e / ((n : ℚ)-d+1) + c / n.choose e
  let q : ℚ := (n.choose e : ℚ) / n.choose d
  x < 1 ∧ q < 1 ∧ y < (1-x)*(1-q)

theorem rectangle_correct {n d e : ℕ} (he : e ≤ d) (hd : d ≤ n) :
    rectangle n d e ↔ rationalRectangle n d e := by
  have hx : (X n d e).val =
      (d : ℚ)*e / ((n : ℚ)-e+1) + ((d+e).choose e : ℚ) / n.choose d := by
    rw [X, Fraction.val_plus, Fraction.val_ratio (Nat.succ_pos _), val_quotient hd,
      Nat.cast_mul, Nat.cast_succ, Nat.cast_sub (he.trans hd)]
  have hy : (Y n d e).val =
      (d : ℚ)*e / ((n : ℚ)-d+1) + ((d+e).choose e : ℚ) / n.choose e := by
    rw [Y, Fraction.val_plus, Fraction.val_ratio (Nat.succ_pos _), val_quotient (he.trans hd),
      Nat.cast_mul, Nat.cast_succ, Nat.cast_sub hd]
  unfold rationalRectangle
  dsimp only
  rw [← hx, ← hy, ← val_Q he hd, rectangle, Bool.and_eq_true, Bool.and_eq_true,
    Fraction.val_lt, Fraction.val_times, ← Fraction.val_small, ← Fraction.val_small]
  constructor
  · rintro ⟨⟨x,q⟩,y⟩
    rw [Fraction.val_gap _ x, Fraction.val_gap _ q] at y
    exact ⟨x,q,y⟩
  · rintro ⟨x,q,y⟩
    rw [Fraction.val_gap _ x, Fraction.val_gap _ q]
    exact ⟨⟨x,q⟩,y⟩

/-- Section 6 in the stated domain n ≥ 2k. -/
def elementary (n k : ℕ) : Prop :=
  2*k ≤ n ∧
    (k%2 = 1 ∨ (3*(k/2)+1)*(k/2) ≤ n-k/2+1) ∧
    ∀ i e : ℕ, 1 ≤ e → e ≤ i → 2*i < k → rationalRectangle n (k-i) e

theorem certificate_correct (n k : ℕ) : sufficient n k ↔ elementary n k := by
  rw [sufficient_iff]
  constructor
  · rintro ⟨hn,hk,h⟩
    exact ⟨hn,hk,fun i e he hi h2 =>
      (rectangle_correct (by omega) (by omega)).mp (h i e he hi h2)⟩
  · rintro ⟨hn,hk,h⟩
    exact ⟨hn,hk,fun i e he hi h2 =>
      (rectangle_correct (by omega) (by omega)).mpr (h i e he hi h2)⟩

theorem elementary_mono {n m k : ℕ} (h : n ≤ m) (hs : elementary n k) :
    elementary m k :=
  (certificate_correct m k).mp (sufficient_mono h ((certificate_correct n k).mpr hs))

theorem exact_thresholds (n : ℕ) :
    (elementary n 5 ↔ 17 ≤ n) ∧ (elementary n 6 ↔ 32 ≤ n) ∧
    (elementary n 7 ↔ 30 ≤ n) ∧ (elementary n 9 ↔ 47 ≤ n) := by
  simp only [← certificate_correct, threshold_5, threshold_6, threshold_7, threshold_9,
    iff_self, and_self]

/-- The threshold comparison only, with no claim that a rank theorem follows in Lean. -/
theorem domain_comparison (k : ℕ) (hk : 5 ≤ k) :
    (∀ n, old k ≤ n → 6*k ≤ n ∨ elementary n k) ∧
    (∃ n, n < old k ∧ (6*k ≤ n ∨ elementary n k)) := by
  simp only [← certificate_correct]
  obtain ⟨n,hn,ho⟩ := strict_enlargement k hk
  exact ⟨fun _ h => old_included hk h, n, ho, hn⟩

end Froberg.Threshold
