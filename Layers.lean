module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Finset.Powerset

/-! Multiplication on the squarefree basis. -/
@[expose] public section
namespace Froberg
open Finset
variable {K : Type*} [Field K] {n q t : ℕ}

abbrev Layer (n q : ℕ) := ↥((univ : Finset (Fin n)).powersetCard q)

theorem layer_card (n q : ℕ) : Fintype.card (Layer n q) = n.choose q := by
  rw [Fintype.card_coe, card_powersetCard,card_univ,Fintype.card_fin]

theorem degree (A : Layer n q) : A.val.card = q := (mem_powersetCard.mp A.property).2

def layerOf (A : Finset (Fin n)) (h : A.card = q) : Layer n q :=
  ⟨A,mem_powersetCard.mpr ⟨subset_univ _,h⟩⟩

/-- Each entry is the coefficient indexed by the missing variables. -/
def block (q t : ℕ) (f : Finset (Fin n) → K) : Matrix (Layer n t) (Layer n q) K :=
  Matrix.of fun S A => if A.val ⊆ S.val then f (S.val \ A.val) else 0

def extendLayer (x : Layer n q → K) (A : Finset (Fin n)) : K :=
  if h : A.card = q then x (layerOf A h) else 0

theorem block_apply (f : Finset (Fin n) → K) (x : Layer n q → K) (S : Layer n t) :
    (block q t f).mulVecLin x S =
    ∑ A ∈ S.val.powersetCard q, f (S.val \ A) * extendLayer x A := by
  change (∑ A : Layer n q, (if A.val ⊆ S.val then f (S.val \ A.val) else 0) * x A) = _
  simp only [ite_mul,zero_mul,← sum_filter]
  refine sum_bij (fun A _ => A.val) ?_ ?_ ?_ ?_
  · intro A ha
    exact mem_powersetCard.mpr ⟨(mem_filter.mp ha).2,degree A⟩
  · intro A _ B _ he
    exact Subtype.ext he
  · intro A ha
    obtain ⟨hs,hq⟩ := mem_powersetCard.mp ha
    exact ⟨layerOf A hq, mem_filter.mpr ⟨mem_univ _,hs⟩, rfl⟩
  · intro A _
    simp only [extendLayer,dite_eq_left (degree A)]
    rfl

theorem block_apply_complement (f : Finset (Fin n) → K) (x : Layer n q → K)
    (D : ℕ) (S : Layer n (q+D)) :
    (block q (q+D) f).mulVecLin x S =
    ∑ U ∈ (univ : Finset (Fin n)).powersetCard D,
      if U ⊆ S.val then f U * extendLayer x (S.val \ U) else 0 := by
  rw [block_apply,← sum_filter]
  refine sum_bij (fun A _ => S.val \ A) ?_ ?_ ?_ ?_
  · intro A ha
    obtain ⟨hs,hq⟩ := mem_powersetCard.mp ha
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,sdiff_subset⟩
    rw [card_sdiff_of_subset hs,degree,hq]; omega
  · intro A ha B hb he
    have h := congrArg (fun z => S.val \ z) he
    simpa only [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ha).1,
      Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hb).1] using h
  · intro U hu
    obtain ⟨hd,hs⟩ := mem_filter.mp hu
    refine ⟨S.val \ U,mem_powersetCard.mpr ⟨sdiff_subset,?_⟩,Finset.sdiff_sdiff_eq_self hs⟩
    rw [card_sdiff_of_subset hs,degree,(mem_powersetCard.mp hd).2]; omega
  · intro A ha
    rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ha).1]

def flipLayer (n q r : ℕ) (h : q+r = n) : Layer n q ≃ Layer n r where
  toFun A := layerOf A.valᶜ (by rw [card_compl,Fintype.card_fin,degree]; omega)
  invFun A := layerOf A.valᶜ (by rw [card_compl,Fintype.card_fin,degree]; omega)
  left_inv A := Subtype.ext (compl_compl _)
  right_inv A := Subtype.ext (compl_compl _)

theorem block_duality (f : Finset (Fin n) → K) {a b : ℕ}
    (hq : q+b=n) (ht : t+a=n) : (block q t f).rank = (block a b f).rank := by
  have he : block q t f = (block a b f).transpose.submatrix
      (flipLayer n t a ht) (flipLayer n q b hq) := by
    ext S A
    change (if A.val ⊆ S.val then f (S.val \ A.val) else 0) =
      (if S.valᶜ ⊆ A.valᶜ then f (A.valᶜ \ S.valᶜ) else 0)
    have heq : A.valᶜ \ S.valᶜ = S.val \ A.val := by ext; simp [and_comm]
    rw [heq]
    exact if_congr (by simp) rfl rfl
  rw [he,Matrix.rank_submatrix,Matrix.rank_transpose]

theorem rank_nullity (f : Finset (Fin n) → K) (q t : ℕ) :
    (block q t f).rank + Module.finrank K (LinearMap.ker (block q t f).mulVecLin) = n.choose q := by
  rw [← layer_card,← Module.finrank_pi K]
  exact LinearMap.finrank_range_add_finrank_ker _
end Froberg
