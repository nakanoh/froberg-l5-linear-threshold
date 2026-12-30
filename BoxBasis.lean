module
public import Box
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
namespace Froberg

variable {n : ℕ}

def BasisIndex (a : Fin n → ℕ) (m : ℕ) :=
  {u : Fin n → ℕ // boxDegree u = m ∧ ∀ i, u i ≤ a i}

noncomputable instance basisFinite (a : Fin n → ℕ) (m : ℕ) : Fintype (BasisIndex a m) :=
  Fintype.ofInjective
    (fun u : BasisIndex a m => fun i => (⟨u.val i, Nat.lt_succ_of_le (u.property.2 i)⟩ :
      Fin (a i + 1)))
    (fun _ _ h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

instance basisDec (a : Fin n → ℕ) (m : ℕ) : DecidableEq (BasisIndex a m) := by
  unfold BasisIndex
  infer_instance

theorem box_sum (u : Fin n → ℕ) : boxDegree u = ∑ i, u i := by
  induction n with
  | zero => simp [boxDegree]
  | succ n ih => rw [boxDegree,Fin.sum_univ_succ,ih]

abbrev Slices (a : Fin (n+1) → ℕ) (m : ℕ) :=
  Σ i : {i : Fin (m+1) // i.val ≤ a 0}, BasisIndex (fun j => a j.succ) (m-i.val.val)

def glue (a : Fin (n+1) → ℕ) (m : ℕ) (x : Slices a m) : BasisIndex a m := by
  rcases x with ⟨⟨i,hi⟩,u,hu,hb⟩
  refine ⟨Fin.cases i.val u,?_,?_⟩
  · simp only [boxDegree, Fin.cases_zero, Fin.cases_succ,hu]
    omega
  · intro j
    cases j using Fin.cases
    · exact hi
    · exact hb _

theorem glue_bijective (a : Fin (n+1) → ℕ) (m : ℕ) : Function.Bijective (glue a m) := by
  constructor
  · rintro ⟨⟨i,hi⟩,u,hu,hb⟩ ⟨⟨j,hj⟩,v,hv,hc⟩ he
    have e : i = j := Fin.ext (congrFun (congrArg Subtype.val he) 0)
    subst j
    have e' : u = v := funext fun l => congrFun (congrArg Subtype.val he) l.succ
    subst v
    rfl
  · rintro ⟨u,hu,hb⟩
    rw [boxDegree] at hu
    refine ⟨⟨⟨⟨u 0,by omega⟩,hb 0⟩,fun j => u j.succ,by dsimp; omega,fun i => hb _⟩,?_⟩
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> rfl

theorem basis_count (a : Fin n → ℕ) (m : ℕ) :
    Fintype.card (BasisIndex a m) = boxCoeff a m := by
  induction n generalizing m with
  | zero =>
    rw [boxCoeff]
    split
    · rename_i h
      exact Fintype.card_eq_one_iff.mpr
        ⟨⟨a,h.symm,fun _ => le_rfl⟩,fun _ => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    · rename_i h
      exact Fintype.card_eq_zero_iff.mpr ⟨fun x => h x.property.1.symm⟩
  | succ n ih =>
    rw [← Fintype.card_congr (Equiv.ofBijective _ (glue_bijective a m)),
      Fintype.card_sigma,boxCoeff,box_sum,← Finset.sum_filter]
    rw [Finset.sum_subtype _ (p := fun i : Fin (m+1) => i.val ≤ a 0) (by simp)]
    exact Finset.sum_congr rfl (fun i _ => ih _ _)

variable {K : Type*} [Field K]

/-- Central matrix after identifying the target with its complementary monomials.
The parameter f is the coefficient table of the degree S-2m form. -/
def middle (a : Fin n → ℕ) (m : ℕ) (f : (Fin n → ℕ) → K) :
    Matrix (BasisIndex a m) (BasisIndex a m) K :=
  Matrix.of fun u v =>
    if ∀ i, u.val i + v.val i ≤ a i then f (fun i => a i - (u.val i + v.val i)) else 0

theorem middle_symmetric (a : Fin n → ℕ) (m : ℕ) (f : (Fin n → ℕ) → K)
    (u v : BasisIndex a m) : middle a m f u v = middle a m f v u := by
  simp only [middle,Matrix.of_apply, Nat.add_comm (u.val _) (v.val _)]

theorem middle_diagonal (a : Fin n → ℕ) (m : ℕ) (f : (Fin n → ℕ) → K)
    (hb : halfCapacity a < m) (u : BasisIndex a m) : middle a m f u u = 0 := by
  refine ite_eq_right ?_
  intro h
  exact (no_surviving_square_iff a m).mpr hb
    ⟨u.val,u.property.1,fun i => by rw [two_mul]; exact h i⟩

end Froberg
