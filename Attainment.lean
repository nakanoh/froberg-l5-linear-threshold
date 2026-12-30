module
public import Layers
public import Digits
public import Incidence
public import Prediction

/-! The all-ones specialization attains the predicted values except at the middle. -/
@[expose] public section
namespace Froberg
open Finset
variable {K : Type*} [Field K] {n q D : ℕ}

def ones (n : ℕ) (K : Type*) [Field K] : Finset (Fin n) → K := fun _ => 1

theorem kernel_shape (hn : 2*q+D ≤ n)
    (units : ∀ i < q, ((i+D).choose i : K) ≠ 0)
    (x : Layer n q → K) (hx : x ∈ LinearMap.ker (block q (q+D) (ones n K)).mulVecLin) :
    ∃ a : K, (∀ A, x A = a) ∧ ((q+D).choose q : K) * a = 0 := by
  obtain ⟨a, ha, he⟩ := incidence_constant q D (univ : Finset (Fin n))
    (by simpa using hn) units (extendLayer x) (by
      intro S _ hS
      have eq := congrFun (LinearMap.mem_ker.mp hx) (layerOf S hS)
      simpa only [block_apply, ones, one_mul, layerOf, Pi.zero_apply] using eq)
  refine ⟨a, fun A => ?_, he⟩
  have h := ha A.val (subset_univ _) (degree A)
  rw [extendLayer, dite_eq_left (degree A)] at h
  exact h

theorem early_rank (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ)
    (hn : 2*q+p^s ≤ n) (hq : q < (p-1)*p^s) :
    (block q (q+p^s) (ones n K)).rank = n.choose q := by
  have hzero : Module.finrank K (LinearMap.ker (block q (q+p^s) (ones n K)).mulVecLin) = 0 := by
    rw [Submodule.finrank_eq_zero,Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨a,ha,he⟩ := kernel_shape hn (fun i hi => unit_before K p s i (hi.trans hq)) x hx
    funext A
    exact (ha A).trans ((mul_eq_zero.mp he).resolve_left (unit_before K p s q hq))
  simpa only [hzero,add_zero] using rank_nullity (ones n K) q (q+p^s)

theorem central_rank (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ)
    (hn : 2*q+p^s ≤ n) (hq : q = (p-1)*p^s) :
    (block q (q+p^s) (ones n K)).rank + 1 = n.choose q := by
  let T := (block q (q+p^s) (ones n K)).mulVecLin
  have hv : (fun _ : Layer n q => (1:K)) ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker]
    funext S
    unfold T
    rw [block_apply]
    have he : (∑ A ∈ S.val.powersetCard q, ones n K (S.val \ A) *
        extendLayer (fun _ : Layer n q => (1:K)) A) = ∑ _A ∈ S.val.powersetCard q, (1:K) := by
      apply sum_congr rfl
      intro A hA
      simp [ones,extendLayer,(mem_powersetCard.mp hA).2]
    rw [he,sum_const,nsmul_eq_mul,mul_one,card_powersetCard,degree,Pi.zero_apply]
    change ((q+p^s).choose q : K) = 0
    rw [hq]
    exact zero_at_middle K p s
  let v : LinearMap.ker T := ⟨_,hv⟩
  have hv' : v ≠ 0 := by
    obtain ⟨A⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Layer n q) by
      rw [layer_card]; exact Nat.choose_pos (by omega))
    exact fun he => one_ne_zero (congrFun (congrArg Subtype.val he) A)
  have h1 : Module.finrank K (LinearMap.ker T) = 1 := by
    apply finrank_eq_one v hv'
    intro w
    obtain ⟨a,ha,_⟩ := kernel_shape hn (fun i hi => unit_before K p s i (by omega)) w.val w.property
    refine ⟨a,Subtype.ext ?_⟩
    funext A
    change a * 1 = w.val A
    rw [mul_one,ha]
  rw [← h1]
  exact rank_nullity _ _ _
