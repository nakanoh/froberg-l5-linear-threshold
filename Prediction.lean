module

public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
namespace Froberg

/-- Degree `t` of `(1+z)^n (1-z^D)`, before positive truncation. -/
def raw (n D t : ℕ) : ℤ :=
  (n.choose t : ℤ) - if D ≤ t then (n.choose (t-D) : ℤ) else 0

/-- Positive truncation discards the first nonpositive term and every later term. -/
def prediction (n D t : ℕ) : ℕ :=
  if ∀ u ≤ t, 0 < raw n D u then (raw n D t).toNat else 0

theorem choose_strict_before_middle (n a b : ℕ) (hab : a < b) (hb : 2*b ≤ n) :
    n.choose a < n.choose b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : n.choose b < n.choose (b+1) := by
      apply Nat.lt_of_mul_lt_mul_right (a := b+1)
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
    by_cases h : a = b
    · exact h.symm ▸ step
    · exact Nat.lt_trans (ih (by omega) (by omega)) step

/-- Compare a shifted pair of coefficients, reflecting the upper index when necessary. -/
theorem raw_pos (n D m t : ℕ) (hd : 0 < D) (hn : n = 2*m+D) (ht : t < m+D) :
    0 < raw n D t := by
  unfold raw
  by_cases h : D ≤ t
  · rw [ite_eq_left h]
    have hc : n.choose (t-D) < n.choose t := by
      by_cases h2 : 2*t ≤ n
      · exact choose_strict_before_middle n (t-D) t (by omega) h2
      · rw [← Nat.choose_symm (show t ≤ n by omega)]
        exact choose_strict_before_middle n (t-D) (n-t) (by omega) (by omega)
    omega
  · rw [ite_eq_right h]
    have hc : 0 < n.choose t := Nat.choose_pos (by omega)
    omega

theorem raw_cutoff (n D m : ℕ) (hn : n = 2*m+D) : raw n D (m+D) = 0 := by
  rw [raw, ite_eq_left (show D ≤ m+D by omega), Nat.add_sub_cancel,
    Nat.choose_symm_of_eq_add (show n = (m+D)+m by omega)]
  omega

/-- The first zero occurs at the square incidence matrix, degree `m+D`. -/
theorem prediction_eval (n D m t : ℕ) (hd : 0 < D) (hn : n = 2*m+D) :
    prediction n D t = if t < D then n.choose t
      else if t < m+D then n.choose t - n.choose (t-D) else 0 := by
  unfold prediction
  by_cases h : t < m+D
  · have hall : ∀ u ≤ t, 0 < raw n D u := fun u hu => raw_pos n D m u hd hn (by omega)
    rw [ite_eq_left hall, raw]
    by_cases h' : t < D
    · rw [ite_eq_right (show ¬ D ≤ t by omega), ite_eq_left h']
      omega
    · rw [ite_eq_left (show D ≤ t by omega), ite_eq_right h', ite_eq_left h, Int.toNat_sub]
  · have hnot : ¬ ∀ u ≤ t, 0 < raw n D u := by
      intro hall
      have he := hall (m+D) (by omega)
      rw [raw_cutoff n D m hn] at he
      omega
    rw [ite_eq_right hnot, ite_eq_right (show ¬ t < D by omega), ite_eq_right h]

end Froberg
