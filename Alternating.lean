module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
namespace Froberg

/-- On an odd finite set in characteristic two, a fixed-point-free
involution would make the sum of the constant one function vanish. -/
theorem odd_involution_fixed (K : Type*) [Field K] [CharP K 2]
    {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (hσ : σ⁻¹ = σ)
    (ho : Odd (Fintype.card ι)) : ∃ i, σ i = i := by
  by_contra! free
  have hz : ∑ _ : ι, (1 : K) = 0 := by
    apply Finset.sum_ninvolution σ (fun _ => CharTwo.add_self_eq_zero _)
      (fun i _ => free i) (fun _ => Finset.mem_univ _)
    intro i
    calc
      σ (σ i) = σ⁻¹ (σ i) := by rw [hσ]
      _ = i := σ.symm_apply_apply i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    CharP.cast_eq_zero_iff K 2] at hz
  exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hz)

/-- The determinant obstruction in Section 7. Symmetry pairs inverse
permutations. Each unpaired permutation has a zero diagonal factor. -/
theorem hollow_det {K ι : Type*} [Field K] [CharP K 2] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0)
    (ho : Odd (Fintype.card ι)) : A.det = 0 := by
  rw [Matrix.det_apply]
  apply Finset.sum_ninvolution (fun σ => σ⁻¹)
  · intro σ
    have h : (∏ i, A (σ i) i) = ∏ i, A (σ⁻¹ i) i := by
      apply Fintype.prod_equiv σ
      intro i
      rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i, hs]
    rw [Equiv.Perm.sign_inv, h, CharTwo.add_self_eq_zero]
  · intro σ hn hσ
    obtain ⟨i, hi⟩ := odd_involution_fixed K σ hσ ho
    have h : (∏ j, A (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, hz])
    exact hn (by rw [h, smul_zero])
  · exact fun σ => Finset.mem_univ _
  · exact fun σ => inv_inv σ

theorem hollow_rank {K ι : Type*} [Field K] [CharP K 2] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (hs : ∀ i j, A i j = A j i) (hz : ∀ i, A i i = 0)
    (ho : Odd (Fintype.card ι)) : A.rank < Fintype.card ι := by
  refine lt_of_le_of_ne A.rank_le_card_width ?_
  rw [ne_eq, ← Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.mulVec_surjective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, hollow_det A hs hz ho]
  exact not_isUnit_zero

end Froberg
