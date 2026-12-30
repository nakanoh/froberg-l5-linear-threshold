module
public import Obstruction

/-! Identity submatrices for the characteristic-two boundary, in fixed coordinates. -/
@[expose] public section
namespace Froberg
namespace Minors

variable {n r : ℕ}

def fits (a x y : Fin n → ℕ) (terms : List (Fin n → ℕ)) : Bool :=
  decide (∀ i, x i + y i ≤ a i) &&
    terms.any (fun u => decide (∀ i, u i = a i - (x i + y i)))

def table (K : Type*) [Field K] (terms : List (Fin n → ℕ)) (v : Fin n → ℕ) : K :=
  if terms.any (fun u => decide (∀ i, u i = v i)) then 1 else 0

def valid (a : Fin n → ℕ) (x : Fin r → Fin n → ℕ) : Prop :=
  ∀ i, boxDegree (x i) = 2 ∧ ∀ j, x i j ≤ a j

instance (a : Fin n → ℕ) (x : Fin r → Fin n → ℕ) : Decidable (valid a x) := by
  unfold valid
  infer_instance

theorem identity_minor (K : Type*) [Field K] (a : Fin n → ℕ) (terms : List (Fin n → ℕ))
    (x y : Fin r → Fin n → ℕ) (hx : valid a x) (hy : valid a y)
    (cert : ∀ i j, fits a (x i) (y j) terms = decide (i=j)) :
    r ≤ (middle a 2 (table K terms)).rank := by
  let row (i) : BasisIndex a 2 := ⟨x i, hx i⟩
  let col (i) : BasisIndex a 2 := ⟨y i, hy i⟩
  have hm : (middle a 2 (table K terms)).submatrix row col = 1 := by
    ext i j
    have e := cert i j
    rw [Matrix.one_apply]
    change (if ∀ l, x i l + y j l ≤ a l then
      table K terms (fun l => a l - (x i l + y j l)) else 0) = _
    unfold fits at e
    unfold table
    by_cases h : ∀ l, x i l + y j l ≤ a l
    · rw [ite_eq_left h]
      simp only [decide_eq_true h,Bool.true_and] at e
      rw [e]
      simp
    · rw [ite_eq_right h]
      have ne : i ≠ j := by
        intro he
        subst j
        simp [h] at e
      rw [ite_eq_right ne]
  have h := Matrix.rank_submatrix_le (middle a 2 (table K terms)) row col
  rwa [hm,Matrix.rank_one,Fintype.card_fin] at h

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def caps4 : Fin 4 → ℕ := ![3, 1, 1, 1]
def terms4 : List (Fin 4 → ℕ) := [![2, 0, 0, 0]]
def rows4 : Fin 6 → Fin 4 → ℕ :=
  ![![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 0, 1, 0], ![1, 1, 0, 0]]
def cols4 : Fin 6 → Fin 4 → ℕ :=
  ![![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 1]]

theorem exact4 (K : Type*) [Field K] [CharP K 2] :
    (middle caps4 2 (table K terms4)).rank = 6 ∧
    ∀ f : (Fin 4 → ℕ) → K, (middle caps4 2 f).rank ≤ 6 := by
  have lower := identity_minor K caps4 terms4 rows4 cols4
    (by decide) (by decide) (by decide)
  have count : boxCoeff caps4 2 = 7 := by decide
  have upper (f : (Fin 4 → ℕ) → K) : (middle caps4 2 f).rank ≤ 6 := by
    have h := (middle_obstruction caps4 2 f (by decide)
      (Nat.odd_iff.mpr (by rw [count]))).2
    omega
  exact ⟨le_antisymm (upper _) lower, upper⟩

def caps5 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]
def terms5 : List (Fin 5 → ℕ) := [![0, 0, 0, 1, 1], ![0, 1, 1, 0, 0], ![2, 0, 0, 0, 0]]
def rows5 : Fin 10 → Fin 5 → ℕ :=
  ![![0, 0, 0, 1, 1], ![0, 0, 1, 0, 1], ![0, 0, 1, 1, 0], ![0, 1, 0, 0, 1], ![0, 1, 0, 1, 0], ![0, 1, 1, 0, 0], ![1, 0, 0, 0, 1], ![1, 0, 0, 1, 0], ![1, 0, 1, 0, 0], ![1, 1, 0, 0, 0]]
def cols5 : Fin 10 → Fin 5 → ℕ :=
  ![![0, 1, 1, 0, 0], ![0, 1, 0, 1, 0], ![0, 1, 0, 0, 1], ![0, 0, 1, 1, 0], ![0, 0, 1, 0, 1], ![0, 0, 0, 1, 1], ![1, 0, 0, 1, 0], ![1, 0, 0, 0, 1], ![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0]]

theorem exact5 (K : Type*) [Field K] [CharP K 2] :
    (middle caps5 2 (table K terms5)).rank = 10 ∧
    ∀ f : (Fin 5 → ℕ) → K, (middle caps5 2 f).rank ≤ 10 := by
  have lower := identity_minor K caps5 terms5 rows5 cols5
    (by decide) (by decide) (by decide)
  have count : boxCoeff caps5 2 = 11 := by decide
  have upper (f : (Fin 5 → ℕ) → K) : (middle caps5 2 f).rank ≤ 10 := by
    have h := (middle_obstruction caps5 2 f (by decide)
      (Nat.odd_iff.mpr (by rw [count]))).2
    omega
  exact ⟨le_antisymm (upper _) lower, upper⟩

def caps6 : Fin 6 → ℕ := ![1, 1, 1, 1, 1, 1]
def terms6 : List (Fin 6 → ℕ) := [![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 0, 0], ![1, 1, 0, 0, 0, 0]]
def rows6 : Fin 14 → Fin 6 → ℕ :=
  ![![0, 0, 0, 0, 1, 1], ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 1, 0], ![0, 0, 1, 0, 0, 1], ![0, 0, 1, 0, 1, 0], ![0, 0, 1, 1, 0, 0], ![0, 1, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0], ![0, 1, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0]]
def cols6 : Fin 14 → Fin 6 → ℕ :=
  ![![0, 0, 1, 1, 0, 0], ![0, 0, 1, 0, 1, 0], ![0, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1], ![0, 1, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0]]

theorem exact6 (K : Type*) [Field K] [CharP K 2] :
    (middle caps6 2 (table K terms6)).rank = 14 ∧
    ∀ f : (Fin 6 → ℕ) → K, (middle caps6 2 f).rank ≤ 14 := by
  have lower := identity_minor K caps6 terms6 rows6 cols6
    (by decide) (by decide) (by decide)
  have count : boxCoeff caps6 2 = 15 := by decide
  have upper (f : (Fin 6 → ℕ) → K) : (middle caps6 2 f).rank ≤ 14 := by
    have h := (middle_obstruction caps6 2 f (by decide)
      (Nat.odd_iff.mpr (by rw [count]))).2
    omega
  exact ⟨le_antisymm (upper _) lower, upper⟩


theorem degree_permute (u : Fin n → ℕ) (e : Equiv.Perm (Fin n)) :
    boxDegree (u ∘ e) = boxDegree u := by
  rw [box_sum,box_sum]
  exact Equiv.sum_comp e u

def move (a : Fin n → ℕ) (e : Equiv.Perm (Fin n)) (u : BasisIndex (a ∘ e) 2) :
    BasisIndex a 2 := by
  refine ⟨u.val ∘ e.symm, (degree_permute _ _).trans u.property.1, ?_⟩
  intro j
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using u.property.2 (e.symm j)

theorem move_bound {K : Type*} [Field K] (a : Fin n → ℕ) (e : Equiv.Perm (Fin n))
    (f : (Fin n → ℕ) → K) :
    (middle (a ∘ e) 2 f).rank ≤ (middle a 2 (fun v => f (v ∘ e))).rank := by
  let M := middle a 2 (fun v => f (v ∘ e))
  have eq : middle (a ∘ e) 2 f = M.submatrix (move a e) (move a e) := by
    ext i j
    change (if ∀ k, i.val k + j.val k ≤ a (e k) then
      f (fun k => a (e k) - (i.val k + j.val k)) else 0) =
      (if ∀ l, i.val (e.symm l) + j.val (e.symm l) ≤ a l then
        f (fun k => a (e k) - (i.val (e.symm (e k)) + j.val (e.symm (e k)))) else 0)
    simp only [Equiv.symm_apply_apply]
    refine if_congr ⟨fun h l => ?_,fun h k => ?_⟩ rfl rfl
    · simpa using h (e.symm l)
    · simpa using h (e k)
  rw [eq]
  exact Matrix.rank_submatrix_le _ _ _

theorem sort_caps (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) (hs : boxDegree a = 6)
    (hb : halfCapacity a < 2) (z : Fin n) :
    ∃ e : Equiv.Perm (Fin n), a ∘ e = fun j => 1 + if z = j then 6-n else 0 := by
  obtain ⟨i,hi⟩ : ∃ i, ∀ j, j ≠ i → a j = 1 := by
    by_cases h : ∃ i, 2 ≤ a i
    · obtain ⟨i,hi⟩ := h
      refine ⟨i, fun j hji => ?_⟩
      have := ha j
      by_contra hj
      have le : 1+1 ≤ halfCapacity a := by
        rw [← congrArg₂ (fun x y : ℕ => x + y) (boxDegree_delta i 1) (boxDegree_delta j 1),← boxDegree_add]
        apply boxDegree_le
        intro l
        by_cases h1 : i = l
        · subst l
          simp [hji]; omega
        · simp only [ite_eq_right h1,Nat.zero_add]
          split
          · rename_i he
            subst l
            omega
          · omega
      omega
    · push Not at h
      exact ⟨z, fun j _ => by have := h j; have := ha j; omega⟩
  have he : a = fun j => 1 + if i=j then a i-1 else 0 := by
    funext j
    split
    · subst j; have := ha i; omega
    · rw [hi j (by grind)]
  have size := congrArg boxDegree he
  rw [boxDegree_add,boxDegree_constant_one,boxDegree_delta] at size
  refine ⟨Equiv.swap z i,?_⟩
  funext j
  rw [Function.comp_apply]
  by_cases h : z=j
  · subst j; rw [Equiv.swap_apply_left,ite_eq_left rfl]; have := ha i; omega
  · have ne : Equiv.swap z i j ≠ i := by
      intro hx
      exact h ((Equiv.swap z i).injective ((Equiv.swap_apply_left z i).trans hx.symm))
    rw [hi _ ne,ite_eq_right h]

/-- Exact central deficiency in every ordering of the three exceptional cap profiles. -/
theorem exact_four_middle (K : Type*) [Field K] [CharP K 2]
    (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) (hs : boxDegree a = 6) (hb : halfCapacity a < 2) :
    (∃ f : (Fin n → ℕ) → K, (middle a 2 f).rank + 1 = boxCoeff a 4) ∧
    ∀ f : (Fin n → ℕ) → K, (middle a 2 f).rank < boxCoeff a 4 := by
  have upper (f : (Fin n → ℕ) → K) := (four_obstruction a ha hs hb f).1
  refine ⟨?_,upper⟩
  suffices h : ∃ f : (Fin n → ℕ) → K, boxCoeff a 2 ≤ (middle a 2 f).rank + 1 by
    obtain ⟨f,hf⟩ := h
    refine ⟨f, le_antisymm (upper f) ?_⟩
    rw [boxCoeff_duality a 4 (by omega),hs]
    exact hf
  rcases (boundary_four a ha hs hb).1 with
    ⟨rfl,_,count⟩ | ⟨rfl,_,count⟩ | ⟨rfl,_,count⟩
  · obtain ⟨e,h⟩ := sort_caps a ha hs hb 0
    have caps : a ∘ e = caps4 := h.trans (by decide)
    have hle := move_bound a e (table K terms4)
    rw [caps,(exact4 K).1] at hle
    exact ⟨_,count.le.trans (Nat.succ_le_succ hle)⟩
  · obtain ⟨e,h⟩ := sort_caps a ha hs hb 0
    have caps : a ∘ e = caps5 := h.trans (by decide)
    have hle := move_bound a e (table K terms5)
    rw [caps,(exact5 K).1] at hle
    exact ⟨_,count.le.trans (Nat.succ_le_succ hle)⟩
  · obtain ⟨e,h⟩ := sort_caps a ha hs hb 0
    have caps : a ∘ e = caps6 := h.trans (by decide)
    have hle := move_bound a e (table K terms6)
    rw [caps,(exact6 K).1] at hle
    exact ⟨_,count.le.trans (Nat.succ_le_succ hle)⟩
end Minors
end Froberg
