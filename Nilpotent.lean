module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas

/-!
Section 9.1. In the squarefree monomial basis, multiplication by a monomial
is a weighted shift on subsets. These endomorphisms commute and have zero
square in positive degree. The characteristic-p identity then applies to
their sum. A nonzero kernel vector in lower degree can be padded by one
more monomial to obtain the required degree.
-/

@[expose] public section
namespace Froberg
open Finset

variable {K : Type*} [Field K] {n : ℕ}

/-- Multiplication by the monomial indexed by U, with scalar coefficient a. -/
noncomputable def shift (U : Finset (Fin n)) (a : K) :
    Module.End K (Finset (Fin n) → K) where
  toFun x S := if U ⊆ S then a * x (S \ U) else 0
  map_add' x y := by
    funext S
    by_cases h : U ⊆ S <;> simp [h, mul_add]
  map_smul' b x := by
    funext S
    by_cases h : U ⊆ S <;> simp [h, mul_left_comm]

theorem shift_apply (U : Finset (Fin n)) (a : K) (x : Finset (Fin n) → K)
    (S : Finset (Fin n)) :
    shift U a x S = if U ⊆ S then a * x (S \ U) else 0 := rfl

/-- Multiplication by the degree-D part of f. -/
noncomputable def action (D : ℕ) (f : Finset (Fin n) → K) :
    Module.End K (Finset (Fin n) → K) :=
  ∑ U ∈ (univ : Finset (Fin n)).powersetCard D, shift U (f U)

theorem action_apply (D : ℕ) (f x : Finset (Fin n) → K) (S : Finset (Fin n)) :
    action D f x S =
      ∑ U ∈ (univ : Finset (Fin n)).powersetCard D,
        if U ⊆ S then f U * x (S \ U) else 0 := by
  rw [action, LinearMap.sum_apply, Finset.sum_apply]
  rfl

theorem shift_commute (U V : Finset (Fin n)) (a b : K) :
    Commute (shift U a) (shift V b) := by
  apply LinearMap.ext
  intro x
  funext S
  simp only [mul_apply_eq_comp, shift_apply]
  by_cases h : Disjoint U V
  · by_cases hU : U ⊆ S <;> by_cases hV : V ⊆ S <;>
      simp [subset_sdiff, h, h.symm, hU, hV]
    rw [sdiff_sdiff_comm, mul_left_comm]
  · have h' : ¬Disjoint V U := fun h'' => h h''.symm
    simp [subset_sdiff, h, h']

theorem shift_square_zero (U : Finset (Fin n)) (a : K) (h : U.Nonempty) :
    shift U a ^ 2 = 0 := by
  apply LinearMap.ext
  intro x
  funext S
  simp [pow_two, shift_apply, h.ne_empty]

theorem action_shift_commute (D : ℕ) (f : Finset (Fin n) → K)
    (U : Finset (Fin n)) (a : K) : Commute (action D f) (shift U a) :=
  Commute.sum_left _ _ _ (fun V _ => shift_commute V U (f V) a)

theorem action_pow_zero (p : ℕ) [Fact p.Prime] [CharP K p]
    (D : ℕ) (hD : 0 < D) (f : Finset (Fin n) → K) : action D f ^ p = 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  let _ : CharP (Module.End K (Finset (Fin n) → K)) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have aux (s : Finset (Finset (Fin n))) (hs : ∀ U ∈ s, U.Nonempty) :
      (∑ U ∈ s, shift U (f U)) ^ p = 0 := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty, zero_pow (by omega : p ≠ 0)]
    | @insert U s hu ih =>
      have hc : Commute (shift U (f U)) (∑ V ∈ s, shift V (f V)) :=
        Commute.sum_right _ _ _ (fun V _ => shift_commute U V (f U) (f V))
      have hx : shift U (f U) ^ p = 0 := by
        calc
          _ = shift U (f U) ^ (2 + (p - 2)) := by rw [Nat.add_sub_of_le hp]
          _ = 0 := by
            rw [pow_add, shift_square_zero U (f U) (hs U (mem_insert_self _ _)), zero_mul]
      rw [sum_insert hu, add_pow_char_of_commute p hc, hx,
        ih (fun V hv => hs V (mem_insert_of_mem hv)), zero_add]
  exact aux _ (fun U hU => card_pos.mp (by rw [(mem_powersetCard.mp hU).2]; exact hD))


theorem shift_supported (U : Finset (Fin n)) (a : K) (q : ℕ)
    (x : Finset (Fin n) → K) (hx : ∀ S, S.card ≠ q → x S = 0)
    (S : Finset (Fin n)) (hS : S.card ≠ q + U.card) : shift U a x S = 0 := by
  rw [shift_apply]
  split
  · rename_i hu
    have hsize := card_sdiff_add_card_eq_card hu
    rw [hx _ (by omega), mul_zero]
  · rfl

theorem action_supported (D q : ℕ) (f x : Finset (Fin n) → K)
    (hx : ∀ S, S.card ≠ q → x S = 0)
    (S : Finset (Fin n)) (hS : S.card ≠ q + D) : action D f x S = 0 := by
  rw [action, LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro U hu
  exact shift_supported U (f U) q x hx S (by rw [(mem_powersetCard.mp hu).2]; exact hS)

/-- The constant basis vector generates powers with the required homogeneous support. -/
theorem action_pow_supported (D j : ℕ) (f : Finset (Fin n) → K)
    (S : Finset (Fin n)) (hS : S.card ≠ j * D) :
    (action D f ^ j) (Pi.single ∅ 1) S = 0 := by
  induction j generalizing S with
  | zero =>
    rw [pow_zero]
    have hs : S ≠ ∅ := by
      intro h
      subst S
      exact hS (by simp)
    simp [hs]
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact action_supported D (j * D) f _ ih S (by rwa [Nat.succ_mul] at hS)

/-- Pick a monomial that pads a selected nonzero coefficient to the target degree.
Commutation ensures that the shifted vector stays in the kernel. -/
theorem pad_kernel (D q m : ℕ) (f x : Finset (Fin n) → K) (hqm : q ≤ m)
    (hm : m ≤ n) (hx : x ≠ 0) (hs : ∀ S, S.card ≠ q → x S = 0)
    (hk : action D f x = 0) :
    ∃ y : Finset (Fin n) → K, y ≠ 0 ∧ (∀ S, S.card ≠ m → y S = 0) ∧
      action D f y = 0 := by
  obtain ⟨S, hS⟩ := Function.ne_iff.mp hx
  have hsize : S.card = q := by
    by_contra h
    exact hS (hs S h)
  obtain ⟨T, hST, hT⟩ := Finset.exists_superset_card_eq (s := S) (n := m)
    (by omega) (by rwa [Fintype.card_fin])
  refine ⟨shift (T \ S) 1 x, ?_, ?_, ?_⟩
  · intro hzero
    have he := congrFun hzero T
    rw [shift_apply, ite_eq_left sdiff_subset, Finset.sdiff_sdiff_eq_self hST, one_mul] at he
    exact hS he
  · intro A hA
    have hcard := card_sdiff_add_card_eq_card hST
    exact shift_supported _ _ q x hs A (by omega)
  · rw [← mul_apply_eq_comp, (action_shift_commute _ _ _ _).eq, mul_apply_eq_comp, hk,
      map_zero]

/-- Every degree-D form gives a singular map on input degree (p-1)D whenever
that layer exists. The argument works for arbitrary positive D. -/
theorem action_kernel (p : ℕ) [Fact p.Prime] [CharP K p]
    (D : ℕ) (hD : 0 < D) (hn : (p - 1) * D ≤ n) (f : Finset (Fin n) → K) :
    ∃ x : Finset (Fin n) → K, x ≠ 0 ∧ (∀ S, S.card ≠ (p - 1) * D → x S = 0) ∧
      action D f x = 0 := by
  classical
  let u : Finset (Fin n) → K := Pi.single ∅ 1
  have hu : u ≠ 0 := by
    intro h
    have he := congrFun h ∅
    simp [u] at he
  have hp : (action D f ^ p) u = 0 := by rw [action_pow_zero p D hD f, LinearMap.zero_apply]
  have hz : ∃ j : ℕ, (action D f ^ j) u = 0 := ⟨p, hp⟩
  have hj : 0 < Nat.find hz := (Nat.find_pos hz).mpr (by rw [pow_zero]; exact hu)
  have hmax : Nat.find hz ≤ p := Nat.find_min' hz hp
  let k := Nat.find hz - 1
  have hk : k + 1 = Nat.find hz := Nat.sub_add_cancel hj
  have hsmall : k < Nat.find hz := by omega
  have hle : k ≤ p - 1 := by omega
  refine pad_kernel D (k * D) _ f ((action D f ^ k) u)
    (Nat.mul_le_mul_right D hle) hn (Nat.find_min hz hsmall)
    (action_pow_supported D k f) ?_
  rw [← mul_apply_eq_comp, ← pow_succ', hk]
  exact Nat.find_spec hz

end Froberg
