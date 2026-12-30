module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import BoxGrowth
public import Growth
public import ThresholdRank

/-! Thresholds applied to actual boxed Hilbert coefficients. -/
@[expose] public section
namespace Froberg

theorem linear_window {n k : ℕ} (a : Fin n → ℕ) (ha : ∀ j, 1 ≤ a j) (hn : 6*k ≤ n)
    (i e : ℕ) (he : 1 ≤ e) (hi : e ≤ i) (hk : 2*i < k) :
    let d := k-i
    6^d * (d+e).choose e ≤ boxCoeff a d ∧
    ((d+e).choose d : ℚ) < rectangleFactor n d e * boxCoeff a d ∧
    ((e+d).choose e : ℚ) < rectangleFactor n e d * boxCoeff a e := by
  have grow (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (h : 6*(u+v) ≤ n) :
      ((u+v).choose u : ℚ) < rectangleFactor n u v * boxCoeff a u := by
    have pos := pos_of_mul_pos_left
      (lt_trans (by norm_num) (rectangle_gain n u v hu hv h)) (by positivity)
    exact (linear_growth n u v hu hv h).trans_le (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (boxCoeff_choose a ha u)) pos.le)
  exact ⟨(Threshold.linear_binomial (by omega)).trans (boxCoeff_choose a ha _),
    grow _ _ (by omega) he (by omega),grow _ _ he (by omega) (by omega)⟩

/-- Numerical content of the simultaneous column count. The index may
enumerate repeated degrees. Each occurrence contributes a separate summand. -/
theorem column_count {ι : Type*} [Fintype ι] (H t v : ℚ) (h R : ι → ℚ)
    (hp : 0 < H) (tn : 0 ≤ t) (th : t ≤ H) (vn : 0 ≤ v)
    (cols : H - ∑ j, h j ≤ v) (inc : v + ∑ j, R j ≤ t)
    (slope : ∀ j, t * h j ≤ H * R j) :
    v = max 0 (H - ∑ j, h j) := by
  have bound : t * (∑ j, h j) ≤ H * (∑ j, R j) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => slope i)
  apply le_antisymm _ (max_le vn cols)
  apply le_of_mul_le_mul_left _ hp
  have main : H*v ≤ t*(H - ∑ j, h j) := by
    linarith only [bound,mul_le_mul_of_nonneg_left inc hp.le]
  exact main.trans ((mul_le_mul_of_nonneg_left (le_max_right _ _) tn).trans
    (mul_le_mul_of_nonneg_right th (le_max_left _ _)))

/-- The elementary criterion applied to the actual coefficient sequence.
All six remaining scalar inequalities are explicit. -/
theorem elementary_window {n k i e : ℕ} (a : Fin n → ℕ) (ha : ∀ j, 1 ≤ a j)
    (hw : Threshold.elementary n k) (he : 1 ≤ e) (hi : e ≤ i) (hk : 2*i < k)
    (t u r s : ℚ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ul : (boxCoeff a e : ℚ)-r ≤ u) (ub : u ≤ boxCoeff a e)
    (joint : t + (boxCoeff a e-r) ≤ u + boxCoeff a (k-i)-s)
    (left : t*(boxCoeff a e-r-(k-i : ℕ)*boxCoeff a (e-1)) ≤ (k-i+e).choose e * r)
    (right : u*(boxCoeff a (k-i)-s-e*boxCoeff a (k-i-1)) ≤ (k-i+e).choose e * s) :
    t*boxCoeff a e ≤ r*boxCoeff a (k-i) := by
  have hn := hw.1
  exact Threshold.elementary_slope hw he hi hk
    ⟨boxCoeff a (k-i),boxCoeff a e,boxCoeff a (k-i-1),boxCoeff a (e-1),t,u,r,s,
      Nat.cast_le.mpr (boxCoeff_choose a ha _),Nat.cast_le.mpr (boxCoeff_choose a ha _),
      boxCoeff_relative a ha _ _ (by omega) (by omega),
      boxCoeff_growth_rat a ha _ (by omega) (by omega),
      boxCoeff_growth_rat a ha _ he (by omega),hr,hs,ul,ub,joint,left,right⟩
end Froberg
