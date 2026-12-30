module
public import Alternating
public import BoxBasis
public import BoxGrowth

/-! The characteristic-two obstruction for the fixed box. -/
@[expose] public section
namespace Froberg
variable {n : ℕ} {K : Type*} [Field K] [CharP K 2]

/-- An odd, alternating middle block loses at least one dimension. -/
theorem middle_obstruction (a : Fin n → ℕ) (m : ℕ) (f : (Fin n → ℕ) → K)
    (hb : halfCapacity a < m) (ho : Odd (boxCoeff a m)) :
    (middle a m f).det = 0 ∧ (middle a m f).rank < boxCoeff a m := by
  have hc : Odd (Fintype.card (BasisIndex a m)) := (basis_count a m).symm ▸ ho
  have hs := middle_symmetric a m f
  have hz := middle_diagonal a m f hb
  exact ⟨hollow_det _ hs hz hc, (hollow_rank _ hs hz hc).trans_eq (basis_count a m)⟩

/-- At the boundary k=4, S=6, all three small-capacity cases have an obstruction. -/
theorem four_obstruction (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) (hs : boxDegree a = 6)
    (hb : halfCapacity a < 2) (f : (Fin n → ℕ) → K) :
    (middle a 2 f).rank < boxCoeff a 4 ∧ boundaryCenter (boxCoeff a 2) 1 0 = 0 := by
  have ho := (boundary_four a ha hs hb).2.1
  have hr := (middle_obstruction a 2 f hb (Nat.odd_iff.mpr ho)).2
  rw [boxCoeff_duality a 4 (by omega),hs]
  exact ⟨hr,by simp [boundaryCenter]⟩
end Froberg
