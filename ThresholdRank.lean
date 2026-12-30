module
public import ThresholdBridge
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
Numerical implications from Sections 4 and 6. The data are arbitrary
rational numbers satisfying explicit inequalities. No identification
with a dimension, a rank or a transcendence degree is assumed or proved.
-/
@[expose] public section
namespace Froberg.Threshold

/-- The density split of Section 4. -/
theorem density_split {β γ δ q : ℚ} (hu : β ≤ γ) (hg : γ ≤ 1)
    (hq : q ≤ 1/5) (h : 1-β-(γ-β)*q < δ) : 4/9 < β ∨ 4/9 < δ := by
  have hmul := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hu)
  by_cases hb : 4/9 < β
  · exact Or.inl hb
  · exact Or.inr (by linarith)

private theorem kernel_ub {H L r t p d e A C N : ℚ}
    (hN : 0 < N) (hH : N ≤ H) (hL : 0 < L) (hC : 0 < C)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hA : 0 < A)
    (slope : r*H < t*L) (prev : p*A ≤ e*L)
    (pairs : t*(L-r-d*p) ≤ C*r) :
    (L-r)/L < d*e/A + C/N := by
  have Hp := hN.trans_le hH
  have tp : 0 < t := pos_of_mul_pos_left ((mul_nonneg hr Hp.le).trans_lt slope) hL.le
  have key : (L-r-d*p)/L < C/H := by
    apply (div_lt_div_iff₀ hL Hp).mpr
    apply lt_of_mul_lt_mul_left _ tp.le
    linarith only [mul_le_mul_of_nonneg_right pairs Hp.le,
      mul_lt_mul_of_pos_left slope hC]
  have hprev : d*p/L ≤ d*e/A := by
    apply (div_le_div_iff₀ hL hA).mpr
    linarith only [mul_le_mul_of_nonneg_left prev hd]
  rw [sub_div] at key
  linarith only [key, hprev, div_le_div_of_nonneg_left hC.le hN hH]

/-- H and L represent the two dimension parameters, with H for the larger degree.
The remaining fields are the numerical premises of the rectangle argument. -/
structure RectangleData (n d e : ℕ) where
  H : ℚ
  L : ℚ
  Hprev : ℚ
  Lprev : ℚ
  t : ℚ
  u : ℚ
  r : ℚ
  s : ℚ
  Hmin : (n.choose d : ℚ) ≤ H
  Lmin : (n.choose e : ℚ) ≤ L
  relative : L/H ≤ (n.choose e : ℚ) / n.choose d
  growH : Hprev*((n : ℚ)-d+1) ≤ d*H
  growL : Lprev*((n : ℚ)-e+1) ≤ e*L
  rn : 0 ≤ r
  sn : 0 ≤ s
  ul : L-r ≤ u
  ub : u ≤ L
  joint : t + (L-r) ≤ u + H-s
  left : t*(L-r-d*Lprev) ≤ (d+e).choose e * r
  right : u*(H-s-e*Hprev) ≤ (d+e).choose e * s

theorem rectangle_slope {n d e : ℕ} (he : e ≤ d) (hd : d ≤ n)
    (hw : rationalRectangle n d e) (z : RectangleData n d e) : z.t * z.L ≤ z.r * z.H := by
  rcases z with ⟨H,L,Hp,Lp,t,u,r,s,hH,hL,relative,growH,growL,rn,sn,ul,ub,joint,left,right⟩
  dsimp only
  obtain ⟨hx,hq,hy⟩ := hw
  have nd : 0 < (n.choose d : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  have ne : 0 < (n.choose e : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (he.trans hd))
  have C : 0 < ((d+e).choose e : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left _ _))
  have Hp' := nd.trans_le hH
  have Lp' := ne.trans_le hL
  have hLH : L ≤ H := ((div_lt_one₀ Hp').mp (relative.trans_lt hq)).le
  have hd' : (d : ℚ) ≤ n := Nat.cast_le.mpr hd
  have he' : (e : ℚ) ≤ n := Nat.cast_le.mpr (he.trans hd)
  by_contra! bad
  have transposed : s*L < u*H := by
    linarith only [bad, mul_le_mul_of_nonneg_right joint Lp'.le,
      mul_nonneg (sub_nonneg.mpr hLH) (sub_nonneg.mpr ul)]
  have hβ := kernel_ub nd hH Lp' C rn (Nat.cast_nonneg _) (by linarith only [he'])
    bad growL left
  have hδ := kernel_ub ne hL Hp' C sn (Nat.cast_nonneg _) (by linarith only [hd'])
    transposed growH right
  rw [mul_comm (e : ℚ) (d : ℚ)] at hδ
  rw [sub_div, div_self Lp'.ne'] at hβ
  have gap : r/L * (1-L/H) < (H-s)/H := by
    field_simp
    linarith only [bad, mul_le_mul_of_nonneg_right joint Lp'.le,
      mul_le_mul_of_nonneg_right ub Lp'.le]
  have comp := mul_le_mul (sub_lt_comm.mp hβ).le (sub_le_sub_left relative 1)
    (sub_nonneg.mpr hq.le) (div_nonneg rn Lp'.le)
  exact (lt_irrefl _) (gap.trans (hδ.trans (hy.trans_le comp)))

/-- Every numerical rectangle in the elementary domain has the desired slope. -/
theorem elementary_slope {n k i e : ℕ} (hw : elementary n k)
    (he : 1 ≤ e) (hi : e ≤ i) (hk : 2*i < k) (z : RectangleData n (k-i) e) :
    z.t * z.L ≤ z.r * z.H := by
  have hn := hw.1
  exact rectangle_slope (by omega) (by omega) (hw.2.2 i e he hi hk) z

/-- Numerical part of the two-image estimate in the square case. -/
theorem square_slope {n m : ℕ} {h p b : ℚ} (hm : 0 < m)
    (cut : (3*m+1)*m ≤ n-m+1)
    (hp : 0 ≤ p) (growth : p*((n : ℚ)-m+1) ≤ m*h) (hb : b ≤ m*p)
    (two : 1 < b → 2*(h-m*p-b+1)-p ≤ h-b) : b ≤ 1 := by
  have hm' : 0 < (m : ℚ) := Nat.cast_pos.mpr hm
  have mn : m ≤ n := by
    have := Nat.mul_le_mul_right m (show 2 ≤ 3*m+1 by omega)
    omega
  have cut' : (3*(m : ℚ)+1)*m ≤ (n : ℚ)-m+1 := by
    have h' : (((3*m+1)*m : ℕ) : ℚ) ≤ (↑(n-m+1 : ℕ) : ℚ) := Nat.cast_le.mpr cut
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_sub mn] using h'
  have bound : (3*(m : ℚ)+1)*p ≤ h := by
    apply le_of_mul_le_mul_left _ hm'
    linarith only [growth, mul_le_mul_of_nonneg_left cut' hp]
  by_contra! bad
  linarith only [two bad, hb, bound]

/-- Special m = 2 case. The two-image and all-image bounds are incompatible
with b > 1 already at n = 13, and stay incompatible for every larger n. -/
theorem square_two {n h b : ℚ} (hn : 13 ≤ n) (hh : n*(n-1) ≤ 2*h)
    (hb : b ≤ 2*n) (two : 1 < b → 2*(h-2*n-b+1)-n ≤ h-b)
    (allPairs : b*(h-2*n-b+1) ≤ 6*(h-b)) : b ≤ 1 := by
  by_contra! bad
  have quadratic := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hn)
  have low : 15 ≤ b := by linarith only [two bad, hh, quadratic, hn]
  have pos : 0 ≤ h-4*n+7 := by linarith only [hh, quadratic, hn]
  linarith only [mul_le_mul_of_nonneg_right low pos,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ b by linarith only [bad]), allPairs,
    hh, quadratic, hn]

/-- A uniform comparison of falling products in Sections 4 and 5. -/
theorem falling_scale {n k a : ℕ} (ha : 1 ≤ a) (hn : a*k ≤ n) (d : ℕ) :
    a^d * falling k d ≤ falling n d := by
  induction d with
  | zero => simp [falling]
  | succ d ih =>
    have step : a*(k-d) ≤ n-d := by
      rw [Nat.mul_sub]
      have := Nat.mul_le_mul_right d ha
      omega
    rw [Nat.pow_succ, falling, falling, Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul ih step

theorem choose_scale {n d e a : ℕ} (ha : 1 ≤ a) (hn : a*(d+e) ≤ n) :
    a^d * (d+e).choose e ≤ n.choose d := by
  have step := falling_scale ha hn d
  rw [falling_binom (d+e) d, falling_binom n d, Nat.mul_left_comm, Nat.choose_symm_add] at step
  exact Nat.le_of_mul_le_mul_left step (falling_pos le_rfl)

theorem linear_binomial {n d e : ℕ} (hn : 6*(d+e) ≤ n) :
    6^d * (d+e).choose e ≤ n.choose d :=
  choose_scale (by decide) hn

end Froberg.Threshold
