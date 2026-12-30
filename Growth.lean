module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
Finite numerical estimates for Sections 3–5. We use Bernoulli's inequality
on rational numbers to bound the finite avoidance factors directly.
No real exponential or probabilistic coupling is used in these estimates.
-/

@[expose] public section
namespace Froberg

/-- Comparing consecutive factors of two falling factorials. -/
theorem choose_scale (n m a d : ℕ) (h : a*m ≤ n) :
    m.choose d * a^d ≤ n.choose d := by
  have aux : m.descFactorial d * a^d ≤ n.descFactorial d := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep : a * (m-d) ≤ n-d := by
        by_cases ha : a = 0
        · simp [ha]
        rw [Nat.mul_sub]
        have hed := Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero ha)
        omega
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
      calc
        _ = (a * (m-d)) * (m.descFactorial d * a^d) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul hstep ih
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_assoc] at aux
  exact Nat.le_of_mul_le_mul_left aux (Nat.factorial_pos d)

/-- The factor six in the rectangular comparison. -/
theorem choose_linear (n d e : ℕ) (hn : 6*(d+e) ≤ n) :
    (d+e).choose d * 6^d ≤ n.choose d :=
  choose_scale n (d+e) 6 d hn

private theorem bernoulli (n : ℕ) (x : ℚ) (hx : 0 ≤ 1+x) :
    1 + n*x ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hsq := mul_nonneg (Nat.cast_nonneg (α := ℚ) n) (sq_nonneg x)
    linarith only [hsq, mul_le_mul_of_nonneg_right ih hx]

/-- For a survival factor `r ≥ 1 / (1 + d/N)`, the survival probability
after `N` repetitions is at least `(4/11)^d`. The 48-fold subdivision
uses the exact rational inequality `(47/48)^48 ≥ 4/11`. -/
theorem survival_bound (d N : ℕ) (hN : 0 < N) (r : ℚ)
    (hr : 1 ≤ r * (1 + (d : ℚ)/N)) : (4/11 : ℚ)^d ≤ r^N := by
  let x : ℚ := 1 / (48 * N)
  have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
  have hx : 0 ≤ x := by unfold x; positivity
  have hxm : 0 ≤ 1-x := by
    unfold x
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by linarith only [hN'] : 0 < (48:ℚ) * N)]
    linarith only [hN']
  have hxp : 0 ≤ 1+x := by linarith only [hx]
  have hp : (47:ℚ)/48 ≤ (1-x)^N := by
    have h := bernoulli N (-x) (by simpa only [sub_eq_add_neg] using hxm)
    rw [← sub_eq_add_neg] at h
    refine le_trans ?_ h
    unfold x
    exact le_of_eq (by field_simp; ring)
  have hq : 1 + (d : ℚ)/N ≤ (1+x)^(48*d) := by
    refine le_trans ?_ (bernoulli (48*d) x hxp)
    rw [Nat.cast_mul, Nat.cast_ofNat]
    unfold x
    exact le_of_eq (by field_simp)
  have hsmall : (1-x)^(48*d) ≤ r := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 + (d : ℚ)/N by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left hq (pow_nonneg hxm _)) ?_
    rw [← mul_pow]
    have hxx : (1-x)*(1+x) ≤ 1 := by linarith only [sq_nonneg x]
    have hw := pow_le_pow_left₀ (mul_nonneg hxm hxp) hxx (48*d)
    rw [one_pow] at hw
    exact hw.trans hr
  calc
    (4/11 : ℚ)^d ≤ ((47/48 : ℚ)^48)^d :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) d
    _ = (47/48 : ℚ)^(48*d) := (pow_mul _ _ _).symm
    _ ≤ ((1-x)^N)^(48*d) := pow_le_pow_left₀ (by norm_num) hp _
    _ = ((1-x)^(48*d))^N := by rw [← pow_mul, Nat.mul_comm N, pow_mul]
    _ ≤ r^N := pow_le_pow_left₀ (pow_nonneg hxm _) hsmall _

/-- Disjointness factor for two independent, uniformly padded sets of sizes
`2*d` and `2*e`, in the product form of Section 3. -/
def paddedAvoidance (n d e : ℕ) : ℚ :=
  ∏ i ∈ Finset.range (2*e), (1 - 2*(d : ℚ)/((n : ℚ)-i))

/-- Finite product bound in the linear range, also valid when the two
degrees are exchanged. The weaker hypothesis covers the second range of (2). -/
theorem padded_lower (n d e : ℕ) (he : 0 < e) (hn : 2*d+6*e ≤ n) :
    (4/11 : ℚ)^d ≤ paddedAvoidance n d e := by
  have he' : 0 < (e : ℚ) := Nat.cast_pos.mpr he
  have hd' := Nat.cast_nonneg (α := ℚ) d
  have hn' : 2*(d : ℚ)+6*e ≤ n := by exact_mod_cast hn
  have den : 0 < (n : ℚ)-2*e := by linarith
  let r : ℚ := 1 - 2*d/((n : ℚ)-2*e)
  have h0 : 0 ≤ r := by
    unfold r
    rw [sub_nonneg, div_le_iff₀ den]
    linarith
  have hb : 1 ≤ r * (1 + (d : ℚ)/((2*e : ℕ) : ℚ)) := by
    unfold r
    rw [Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hn' hd']
  calc
    (4/11 : ℚ)^d ≤ r^(2*e) := survival_bound d (2*e) (by omega) r hb
    _ = ∏ _i ∈ Finset.range (2*e), r := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ paddedAvoidance n d e := by
      apply Finset.prod_le_prod₀ (fun _ _ => h0)
      intro i hi
      have hi' : (i : ℚ) < 2*e := by exact_mod_cast Finset.mem_range.mp hi
      exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) den
        (by linarith only [hi'])) 1

/-- The lower bound obtained by avoiding a fixed set of at most `e` points
at each of at most `d` sampling steps. -/
def fixedAvoidance (n d e : ℕ) : ℚ :=
  (1 - (e : ℚ)/((n : ℚ)-2*d+1))^d

theorem fixed_lower (n d e : ℕ) (hn : 2*d+6*e ≤ n) :
    (5/6 : ℚ)^d ≤ fixedAvoidance n d e := by
  have hn' : 2*(d : ℚ)+6*e ≤ n := by exact_mod_cast hn
  have hd := Nat.cast_nonneg (α := ℚ) d
  have he := Nat.cast_nonneg (α := ℚ) e
  have den : 0 < (n : ℚ)-2*d+1 := by linarith
  apply pow_le_pow_left₀ (by norm_num)
  have h : (e : ℚ)/((n : ℚ)-2*d+1) ≤ 1/6 := by
    rw [div_le_iff₀ den]
    linarith
  linarith only [h]

/-- The other orientation of the fixed-set sampling estimate. -/
theorem fixed_swap_lower (n d e : ℕ) (he : 0 < e) (hn : 2*d+6*e ≤ n) :
    (4/11 : ℚ)^d ≤ fixedAvoidance n e d := by
  have hn' : 2*(d : ℚ)+6*e ≤ n := by exact_mod_cast hn
  have hd := Nat.cast_nonneg (α := ℚ) d
  have he' : 0 < (e : ℚ) := Nat.cast_pos.mpr he
  have den : 0 < (n : ℚ)-2*e+1 := by linarith
  unfold fixedAvoidance
  apply survival_bound d e he
  field_simp
  have haux : (d : ℚ)+e ≤ (n : ℚ)-2*e+1 := by linarith
  linarith only [mul_le_mul_of_nonneg_left haux hd]

/-- Common lower factor for the padded-set calculation and either orientation
of the small-density argument. -/
def commonAvoidance (n d e : ℕ) : ℚ :=
  min (paddedAvoidance n d e) (min (fixedAvoidance n d e) (fixedAvoidance n e d))

theorem common_lower (n d e : ℕ) (he : 0 < e) (hn : 2*d+6*e ≤ n) :
    (4/11 : ℚ)^d ≤ commonAvoidance n d e := by
  have h : (4/11 : ℚ)^d ≤ (5/6 : ℚ)^d :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) d
  exact le_min (padded_lower n d e he hn)
    (le_min (h.trans (fixed_lower n d e hn)) (fixed_swap_lower n d e he hn))

/-- The lower bound per unit of density in Section 4, after the density
split. The second branch uses the finite disjointness product. -/
def rectangleFactor (n d e : ℕ) : ℚ :=
  if d < 3 then fixedAvoidance n d e - 5/9
  else (5/16)*(4/9)*commonAvoidance n d e

theorem rectangle_gain (n d e : ℕ) (hd : 0 < d) (he : 0 < e) (hn : 6*(d+e) ≤ n) :
    1 < rectangleFactor n d e * 6^d := by
  unfold rectangleFactor
  split
  next h =>
    have hsmall := fixed_lower n d e (by omega)
    have : d = 1 ∨ d = 2 := by omega
    rcases this with rfl | rfl <;> norm_num at hsmall ⊢ <;> linarith
  next h =>
    have hlarge := common_lower n d e he (by omega)
    have hp := pow_le_pow_right₀ (show (1:ℚ) ≤ 4/11*6 by norm_num)
      (show 3 ≤ d by omega)
    rw [mul_pow (4/11 : ℚ) 6 d] at hp
    linarith only [hp, mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (6:ℚ)^d by positivity)]

/-- Thus even the minimal binomial dimension beats the representation
multiplicity. The parameters `d` and `e` need not be ordered. -/
theorem linear_growth (n d e : ℕ) (hd : 0 < d) (he : 0 < e) (hn : 6*(d+e) ≤ n) :
    ((d+e).choose d : ℚ) < rectangleFactor n d e * n.choose d := by
  have gain := rectangle_gain n d e hd he hn
  have hp : 0 < rectangleFactor n d e :=
    pos_of_mul_pos_left (lt_trans (by norm_num) gain) (by positivity)
  have hc : 0 < ((d+e).choose d : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hg : ((d+e).choose d : ℚ) * 6^d ≤ n.choose d := by
    exact_mod_cast choose_linear n d e hn
  linarith only [mul_lt_mul_of_pos_left gain hc, mul_le_mul_of_nonneg_left hg hp.le]


/-- Numerical lower factor in the projected square argument, Section 5. -/
def projectionFactor (n e m : ℕ) : ℚ :=
  if e = 1 then (fixedAvoidance n e m - 4/21)*(21/4)
  else (7/48)*(21/4)*(17/21)*commonAvoidance n e m

theorem projection_gain (n e m : ℕ) (he : 0 < e) (hem : e < m) (hn : 8*m ≤ n) :
    1 < projectionFactor n e m * 4^e := by
  unfold projectionFactor
  split
  next h =>
    subst e
    have hs := fixed_lower n 1 m (by omega)
    norm_num at hs ⊢
    linarith
  next h =>
    have hlarge := common_lower n e m (by omega) (by omega)
    have hp := pow_le_pow_right₀ (show (1:ℚ) ≤ 4/11*4 by norm_num)
      (show 2 ≤ e by omega)
    rw [mul_pow (4/11 : ℚ) 4 e] at hp
    linarith only [hp, mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (4:ℚ)^e by positivity)]

/-- The second linear range of Section 3 suffices numerically for the
projected comparison against the representation multiplicity. -/
theorem projection_growth (n e m : ℕ) (he : 0 < e) (hem : e < m) (hn : 8*m ≤ n) :
    ((m+e).choose e : ℚ) < projectionFactor n e m * n.choose e := by
  have gain := projection_gain n e m he hem hn
  have hp : 0 < projectionFactor n e m :=
    pos_of_mul_pos_left (lt_trans (by norm_num) gain) (by positivity)
  have hc : 0 < ((m+e).choose e : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hg : ((m+e).choose e : ℚ) * 4^e ≤ n.choose e := by
    exact_mod_cast choose_scale n (m+e) 4 e (by omega)
  linarith only [mul_lt_mul_of_pos_left gain hc, mul_le_mul_of_nonneg_left hg hp.le]

end Froberg
