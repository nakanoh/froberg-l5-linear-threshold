module
public import Mathlib.Data.Nat.Choose.Lucas
@[expose] public section
namespace Froberg

theorem digit_choose (p : ℕ) [Fact p.Prime] (s n : ℕ) :
    n.choose (p^s) ≡ n / p^s [MOD p] := by
  induction s generalizing n with
  | zero => simp; rfl
  | succ s ih =>
    have hp : 0 < p := (Fact.out : p.Prime).pos
    apply (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := p^(s+1))).trans
    rw [pow_succ, Nat.mul_mod_left, Nat.choose_zero_right, one_mul,
      Nat.mul_div_cancel _ hp, mul_comm (p^s) p, ← Nat.div_div_eq_div_mul]
    exact ih (n/p)

theorem unit_before (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (s i : ℕ) (hi : i < (p-1)*p^s) : ((i+p^s).choose i : K) ≠ 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hD : 0 < p^s := Nat.pow_pos hp
  have hi' := (Nat.div_lt_iff_lt_mul hD).mpr hi
  rw [Nat.choose_symm_add, CharP.natCast_eq_natCast' K p (digit_choose p s _),
      Nat.add_div_right _ hD, Ne, CharP.cast_eq_zero_iff K p]
  exact fun h => absurd (Nat.le_of_dvd (Nat.succ_pos _) h) (by omega)

theorem zero_at_middle (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (s : ℕ) : (((p-1)*p^s+p^s).choose ((p-1)*p^s) : K) = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hD : 0 < p^s := Nat.pow_pos hp
  rw [Nat.choose_symm_add, CharP.natCast_eq_natCast' K p (digit_choose p s _),
      Nat.add_div_right _ hD,Nat.mul_div_cancel _ hD,Nat.sub_add_cancel hp,
      CharP.cast_eq_zero_iff K p]
end Froberg
