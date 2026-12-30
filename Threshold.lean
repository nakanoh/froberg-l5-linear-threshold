module
public import Std

/-!
The elementary sufficient conditions in Section 6, using exact fractions.
A failure means failure of this certificate, with no implication about rank.
-/
@[expose] public section
namespace Froberg.Threshold

/-- The falling factorial, with the usual zero continuation. -/
def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => falling n j * (n - j)

theorem falling_pos {j n : Nat} (h : j ≤ n) : 0 < falling n j := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih => exact Nat.mul_pos (ih (by omega)) (by omega)

theorem falling_mono {n m : Nat} (h : n ≤ m) (j : Nat) :
    falling n j ≤ falling m j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact Nat.mul_le_mul ih (Nat.sub_le_sub_right h j)

theorem falling_split (n i j : Nat) :
    falling n (i+j) = falling n i * falling (n-i) j := by
  induction j with
  | zero => exact (Nat.mul_one _).symm
  | succ j ih =>
    rw [← Nat.add_assoc, falling, falling, ih, Nat.mul_assoc, Nat.sub_sub]

/-- Every fraction below carries a strictly positive denominator. -/
structure Fraction where
  num : Nat
  den : Nat
  pos : 0 < den

namespace Fraction

def le (a b : Fraction) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : Fraction) : Bool := decide (a.num * b.den < b.num * a.den)
def small (a : Fraction) : Bool := decide (a.num < a.den)
def plus (a b : Fraction) : Fraction :=
  ⟨a.num*b.den + b.num*a.den, a.den*b.den, Nat.mul_pos a.pos b.pos⟩
def times (a b : Fraction) : Fraction :=
  ⟨a.num*b.num, a.den*b.den, Nat.mul_pos a.pos b.pos⟩
def gap (a : Fraction) : Fraction := ⟨a.den - a.num, a.den, a.pos⟩

variable {a b c d : Fraction}

theorem le_const_num {u v : Nat} (x : Nat) (hu : 0 < u) (hv : 0 < v) (h : u ≤ v) :
    le ⟨x, v, hv⟩ ⟨x, u, hu⟩ :=
  Nat.mul_le_mul_left x h

theorem plus_le (h : a.le b) (k : c.le d) : (a.plus c).le (b.plus d) := by
  unfold le at h k
  have hsum := Nat.add_le_add (Nat.mul_le_mul_right (c.den*d.den) h)
    (Nat.mul_le_mul_right (a.den*b.den) k)
  simp only [le, plus]
  grind only

theorem times_le (h : a.le b) (k : c.le d) : (a.times c).le (b.times d) := by
  unfold le at h k
  have hprod := Nat.mul_le_mul h k
  simp only [le, times]
  grind only

theorem gap_le (h : a.le b) : b.gap.le a.gap := by
  simp only [le, gap, Nat.sub_mul] at *
  rw [Nat.mul_comm b.den]
  exact Nat.sub_le_sub_left h _

theorem small_of_le (h : a.le b) (hb : b.small) : a.small := by
  simp only [small, decide_eq_true_eq] at hb ⊢
  apply Nat.lt_of_mul_lt_mul_right (a := b.den)
  rw [Nat.mul_comm a.den]
  exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right hb a.pos)

theorem sandwich (h : a.le b) (k : c.le d) (hbc : b.lt c) : a.lt d := by
  simp only [lt, decide_eq_true_eq] at hbc ⊢
  unfold le at h k
  have left := Nat.mul_le_mul_right (d.den*c.den) h
  have middle := Nat.mul_lt_mul_of_pos_right hbc (Nat.mul_pos a.pos d.pos)
  have right := Nat.mul_le_mul_right (b.den*a.den) k
  apply Nat.lt_of_mul_lt_mul_right (a := b.den*c.den)
  grind only

end Fraction

/-- The denominator guard is inactive throughout the range of the certificate. -/
def ratio (x y : Nat) : Fraction := ⟨x, max y 1, Nat.le_max_right _ _⟩

theorem ratio_anti {u v : Nat} (x : Nat) (h : u ≤ v) : (ratio x v).le (ratio x u) :=
  Fraction.le_const_num _ _ _ (by omega)

/-- The term C(d+e,e)/C(n,j), with both binomials expanded. -/
def quotient (n d e j : Nat) : Fraction :=
  ratio (falling (d+e) e * falling j j) (falling e e * falling n j)

def X (n d e : Nat) : Fraction :=
  (ratio (d*e) (n-e+1)).plus (quotient n d e d)
def Y (n d e : Nat) : Fraction :=
  (ratio (d*e) (n-d+1)).plus (quotient n d e e)

/-- Cancel the first e factors of both falling factorials in C(n,e)/C(n,d). -/
def Q (n d e : Nat) : Fraction :=
  ratio (falling d d) (falling e e * falling (n-e) (d-e))

def rectangle (n d e : Nat) : Bool :=
  (X n d e).small && (Q n d e).small &&
    (Y n d e).lt ((X n d e).gap.times (Q n d e).gap)

theorem quotient_anti {n m : Nat} (h : n ≤ m) (d e j : Nat) :
    (quotient m d e j).le (quotient n d e j) :=
  ratio_anti _ (Nat.mul_le_mul_left _ (falling_mono h _))

theorem rectangle_mono {n m d e : Nat} (h : n ≤ m) (hr : rectangle n d e) :
    rectangle m d e := by
  have hx : (X m d e).le (X n d e) :=
    Fraction.plus_le (ratio_anti _ (by omega)) (quotient_anti h d e d)
  have hy : (Y m d e).le (Y n d e) :=
    Fraction.plus_le (ratio_anti _ (by omega)) (quotient_anti h d e e)
  have hq : (Q m d e).le (Q n d e) :=
    ratio_anti _ (Nat.mul_le_mul_left _ (falling_mono (Nat.sub_le_sub_right h e) _))
  simp only [rectangle, Bool.and_eq_true] at hr ⊢
  exact ⟨⟨Fraction.small_of_le hx hr.1.1, Fraction.small_of_le hq hr.1.2⟩,
    Fraction.sandwich hy (Fraction.times_le (Fraction.gap_le hx) (Fraction.gap_le hq)) hr.2⟩

def square (n k : Nat) : Bool :=
  let m := k/2
  decide (k%2 = 1 ∨ (3*m+1)*m ≤ n-m+1)

/-- Includes *all* 1 ≤ e ≤ i, including the smaller columns. -/
def sufficient (n k : Nat) : Bool :=
  decide (2*k ≤ n) && square n k &&
    (List.range ((k-1)/2)).all fun a =>
      (List.range (a+1)).all fun b => rectangle n (k-(a+1)) (b+1)

theorem sufficient_iff (n k : Nat) :
    sufficient n k ↔ 2*k ≤ n ∧
      (k%2 = 1 ∨ (3*(k/2)+1)*(k/2) ≤ n-k/2+1) ∧
      ∀ i e : Nat, 1 ≤ e → e ≤ i → 2*i < k → rectangle n (k-i) e := by
  simp only [sufficient, Bool.and_eq_true, square, decide_eq_true_eq,
    List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    refine ⟨h1,h2,?_⟩
    intro i e he hi hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
    exact h3 j (by omega) b (by omega)
  · rintro ⟨h1,h2,h3⟩
    exact ⟨⟨h1,h2⟩, fun a ha b hb => h3 (a+1) (b+1) (by omega) (by omega) (by omega)⟩

theorem sufficient_mono {n m k : Nat} (h : n ≤ m) (hs : sufficient n k) :
    sufficient m k := by
  rw [sufficient_iff] at hs ⊢
  exact ⟨Nat.le_trans hs.1 h, by have := hs.2.1; omega,
    fun i e he hi hk => rectangle_mono h (hs.2.2 i e he hi hk)⟩

theorem sharp {k t : Nat} (ht : 0 < t) (pass : sufficient t k)
    (fail : sufficient (t-1) k = false) (n : Nat) : sufficient n k ↔ t ≤ n := by
  constructor
  · intro hs
    by_cases h : t ≤ n
    · exact h
    have := sufficient_mono (show n ≤ t-1 by omega) hs
    exact absurd this (by simp [fail])
  · exact fun h => sufficient_mono h pass

theorem threshold_5 (n : Nat) : sufficient n 5 ↔ 17 ≤ n :=
  sharp (by decide) (by decide) (by decide) n

theorem threshold_6 (n : Nat) : sufficient n 6 ↔ 32 ≤ n :=
  sharp (by decide) (by decide) (by decide) n

theorem threshold_7 (n : Nat) : sufficient n 7 ↔ 30 ≤ n :=
  sharp (by decide) (by decide) (by decide) n

theorem threshold_9 (n : Nat) : sufficient n 9 ↔ 47 ≤ n :=
  sharp (by decide) (by decide) (by decide) n

def old (k : Nat) : Nat := 3 * (k*k/4) + 2*k

theorem linear_improvement (k : Nat) (hk : 6 ≤ k) : 6*k < old k := by
  have h := Nat.mul_le_mul_right k hk
  unfold old
  omega

/-- The manuscript combines the linear regime and the elementary certificate. -/
def covered (n k : Nat) : Prop := 6*k ≤ n ∨ sufficient n k

theorem old_included {n k : Nat} (hk : 5 ≤ k) (hn : old k ≤ n) : covered n k := by
  by_cases h : k = 5
  · subst k
    exact Or.inr ((threshold_5 n).mpr (Nat.le_trans (by decide) hn))
  exact Or.inl (Nat.le_trans (Nat.le_of_lt (linear_improvement k (by omega))) hn)

theorem strict_enlargement (k : Nat) (hk : 5 ≤ k) : ∃ n, covered n k ∧ n < old k := by
  by_cases h : k = 5
  · subst k
    exact ⟨17, Or.inr ((threshold_5 17).mpr (by decide)), by decide⟩
  exact ⟨6*k, Or.inl (Nat.le_refl _), linear_improvement k (by omega)⟩

end Froberg.Threshold
