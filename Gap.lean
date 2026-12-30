module
public import Attainment
public import Nilpotent

/-! Coefficientwise minimum of the graded quotients by a single form. -/
@[expose] public section
namespace Froberg
open Finset
variable {K : Type*} [Field K] {n D m : ℕ}

/-- Degree t of the squarefree algebra modulo the degree D part of f. -/
noncomputable def quotientDim (D t : ℕ) (f : Finset (Fin n) → K) : ℕ :=
  if t < D then Module.finrank K (Layer n t → K)
  else Module.finrank K ((Layer n t → K) ⧸ LinearMap.range (block (t-D) t f).mulVecLin)

theorem quotient_eval (D t : ℕ) (f : Finset (Fin n) → K) :
    quotientDim D t f = if t < D then n.choose t else
      n.choose t - (block (t-D) t f).rank := by
  unfold quotientDim
  split
  · rw [Module.finrank_pi,layer_card]
  · rw [Submodule.finrank_quotient,Module.finrank_pi,layer_card]
    rfl

theorem singular (p : ℕ) [Fact p.Prime] [CharP K p] (hd : 0 < D)
    (hm : m = (p-1)*D) (hn : m ≤ n) (f : Finset (Fin n) → K) :
    (block m (m+D) f).rank < n.choose m := by
  subst m
  obtain ⟨x,hx,hs,hk⟩ := action_kernel p D hd hn f
  let v : Layer n ((p-1)*D) → K := fun A => x A.val
  have hv : extendLayer v = x := by
    funext A
    unfold extendLayer
    split
    · rfl
    · rename_i h
      exact (hs A h).symm
  have hne : v ≠ 0 := by
    intro h
    apply hx
    rw [← hv,h]
    funext A
    simp [extendLayer]
  have he : v ∈ LinearMap.ker (block ((p-1)*D) ((p-1)*D+D) f).mulVecLin := by
    rw [LinearMap.mem_ker]
    funext S
    rw [block_apply_complement,hv,← action_apply,hk]
    rfl
  have hb := rank_nullity f ((p-1)*D) ((p-1)*D+D)
  by_contra! h
  have hz : Module.finrank K (LinearMap.ker (block ((p-1)*D) ((p-1)*D+D) f).mulVecLin) = 0 :=
    by omega
  rw [Submodule.finrank_eq_zero.mp hz] at he
  exact hne he

theorem attained (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ)
    (hd : D = p^s) (hm : m = (p-1)*D) (hn : n = 2*m+D) (t : ℕ) :
    quotientDim D t (ones n K) = prediction n D t + if t = m+D then 1 else 0 := by
  subst D
  have hp := (Fact.out : p.Prime).pos
  rw [quotient_eval,prediction_eval n _ m t (Nat.pow_pos hp) hn]
  by_cases ht : t < p^s
  · rw [ite_eq_left ht,ite_eq_left ht,ite_eq_right (by omega : t ≠ m+p^s),add_zero]
  rw [ite_eq_right ht,ite_eq_right ht]
  rcases lt_trichotomy t (m+p^s) with h | h | h
  · have e := early_rank K p s (n := n) (q := t-p^s) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : p^s ≤ t)] at e
    rw [e,ite_eq_left h,ite_eq_right h.ne,add_zero]
  · subst t
    rw [Nat.add_sub_cancel,ite_eq_right (lt_irrefl _),ite_eq_left rfl,
      Nat.choose_symm_of_eq_add (show n = m+p^s+m by omega)]
    have he := central_rank K p s (n := n) (q := m) (by omega) hm
    omega
  · rw [ite_eq_right h.le.not_gt,ite_eq_right h.ne']
    by_cases ht' : t ≤ n
    · have he := block_duality (ones n K) (q := t-p^s) (t := t) (a := n-t)
        (b := n-t+p^s) (by omega) (by omega)
      rw [he,early_rank K p s (by omega) (by omega),Nat.choose_symm ht',Nat.sub_self]
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < t),Nat.zero_sub]

theorem unavoidable (p : ℕ) [Fact p.Prime] [CharP K p] (hd : 0 < D)
    (hm : m = (p-1)*D) (hn : n = 2*m+D) (f : Finset (Fin n) → K) (t : ℕ) :
    prediction n D t + (if t = m+D then 1 else 0) ≤ quotientDim D t f := by
  rw [quotient_eval,prediction_eval n D m t hd hn]
  by_cases ht : t < D
  · rw [ite_eq_left ht,ite_eq_left ht,ite_eq_right (by omega : t ≠ m+D),add_zero]
  rw [ite_eq_right ht,ite_eq_right ht]
  rcases lt_trichotomy t (m+D) with h | h | h
  · rw [ite_eq_left h,ite_eq_right h.ne,add_zero]
    have he := (block (t-D) t f).rank_le_card_width
    rw [layer_card] at he
    omega
  · subst t
    rw [Nat.add_sub_cancel,ite_eq_right (lt_irrefl _),ite_eq_left rfl,
      Nat.choose_symm_of_eq_add (show n = m+D+m by omega)]
    have he := singular p hd hm (by omega : m ≤ n) f
    omega
  · rw [ite_eq_right h.le.not_gt,ite_eq_right h.ne']
    exact Nat.zero_le _

/-- Exact minimum in every degree, with one simultaneous witness. -/
theorem exact_gap (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (s D n : ℕ) (hd : D = p^s) (hn : n = (2*p-1)*D) :
    (∀ t, quotientDim D t (ones n K) =
      prediction n D t + if t = p*D then 1 else 0) ∧
    ∀ (f : Finset (Fin n) → K) (t : ℕ),
      prediction n D t + (if t = p*D then 1 else 0) ≤ quotientDim D t f := by
  have hp := (Fact.out : p.Prime).pos
  have hD : 0 < D := hd.symm ▸ Nat.pow_pos hp
  have e : (p-1)*D+D = p*D := by rw [← Nat.succ_mul,show (p-1).succ = p by omega]
  have size : n = 2*((p-1)*D)+D := by
    rw [hn,show 2*p-1 = 2*(p-1)+1 by omega,Nat.succ_mul,Nat.mul_assoc]
  constructor
  · intro t
    rw [← e]
    exact attained K p s hd rfl size t
  · intro f t
    rw [← e]
    exact unavoidable p hD rfl size f t
end Froberg
