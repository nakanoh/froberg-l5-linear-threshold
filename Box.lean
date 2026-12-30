module

/-!
Exponent boxes and central squares in sections 7 and 8.
The proof is finite arithmetic. A route specifies the receiving variable of
each unit of overflow. Coordinates without overflow have zero weight.
-/

@[expose] public section

namespace Froberg

def boxDegree : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, u => u 0 + boxDegree (fun i => u i.succ)

variable {n : Nat}

theorem boxDegree_le {u v : Fin n → Nat} (h : ∀ i, u i ≤ v i) :
    boxDegree u ≤ boxDegree v := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [boxDegree, boxDegree]
    exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

theorem boxDegree_add (u v : Fin n → Nat) :
    boxDegree (fun i => u i + v i) = boxDegree u + boxDegree v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [boxDegree, ih (fun i => u i.succ) (fun i => v i.succ)]
    omega

theorem boxDegree_double (u : Fin n → Nat) :
    boxDegree (fun i => 2 * u i) = 2 * boxDegree u := by
  simp only [Nat.two_mul, boxDegree_add]

theorem boxDegree_zero (n : Nat) :
    boxDegree (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [boxDegree, ih, Nat.zero_add]

theorem boxCoord_le (u : Fin n → Nat) (i : Fin n) : u i ≤ boxDegree u := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [boxDegree]
    cases i using Fin.cases with
    | zero => exact Nat.le_add_right _ _
    | succ j => exact Nat.le_trans (ih (fun i => u i.succ) j) (Nat.le_add_left _ _)

theorem boxDegree_pos (u : Fin n → Nat) (h : 0 < boxDegree u) : ∃ i, 0 < u i := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ n ih =>
    rw [boxDegree] at h
    by_cases hp : 0 < u 0
    · exact ⟨0, hp⟩
    obtain ⟨j, hj⟩ := ih (fun i => u i.succ) (by omega)
    exact ⟨j.succ, hj⟩

/-- Greedily fill coordinates in order up to the requested degree. -/
def boxFill : {n : Nat} → (Fin n → Nat) → Nat → (Fin n → Nat)
  | 0, _, _ => Fin.elim0
  | _ + 1, a, m => Fin.cases (min (a 0) m)
    (boxFill (fun i => a i.succ) (m - a 0))

theorem boxFill_le (a : Fin n → Nat) (m : Nat) (i : Fin n) : boxFill a m i ≤ a i := by
  induction n generalizing m with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [boxFill]
    cases i using Fin.cases with
    | zero => exact Nat.min_le_left _ _
    | succ j => exact ih (fun i => a i.succ) (m - a 0) j

theorem boxFill_degree (a : Fin n → Nat) (m : Nat) (hm : m ≤ boxDegree a) :
    boxDegree (boxFill a m) = m := by
  induction n generalizing m with
  | zero => rw [boxDegree] at hm ⊢; omega
  | succ n ih =>
    rw [boxDegree] at hm
    rw [boxFill, boxDegree, Fin.cases_zero]
    simp only [Fin.cases_succ]
    rw [ih _ _ (by omega)]
    omega

def halfCapacity (a : Fin n → Nat) : Nat := boxDegree (fun i => a i / 2)

def survivingSquare (a u : Fin n → Nat) : Prop := ∀ i, 2 * u i ≤ a i

theorem surviving_square_iff (a : Fin n → Nat) (m : Nat) :
    (∃ u, boxDegree u = m ∧ survivingSquare a u) ↔ m ≤ halfCapacity a := by
  constructor
  · rintro ⟨u, rfl, hu⟩
    exact boxDegree_le (fun i => by have := hu i; omega)
  · intro hm
    let b := fun i => a i / 2
    refine ⟨boxFill b m, boxFill_degree b m hm, ?_⟩
    intro i
    have := boxFill_le b m i
    dsimp [b] at *
    omega

theorem no_surviving_square_iff (a : Fin n → Nat) (m : Nat) :
    (¬ ∃ u, boxDegree u = m ∧ survivingSquare a u) ↔ halfCapacity a < m := by
  rw [surviving_square_iff]
  omega

theorem boxDegree_parity (a : Fin n → Nat) :
    boxDegree a = 2 * halfCapacity a + boxDegree (fun i => a i % 2) := by
  unfold halfCapacity
  rw [← boxDegree_double, ← boxDegree_add]
  exact congrArg boxDegree (funext (fun i => by omega))

/-- The selected exponent has precisely m-B odd coordinates rounded up. -/
theorem rounded_exponent (a : Fin n → Nat) (m : Nat)
    (hb : halfCapacity a ≤ m) (hs : 2 * m ≤ boxDegree a) :
    ∃ u, boxDegree u = m ∧ (∀ i, u i ≤ a i) ∧ (∀ i, 2 * u i ≤ a i + 1) ∧
      boxDegree (fun i => 2 * u i - a i) = m - halfCapacity a := by
  let b := fun i => a i / 2
  let o := fun i => a i % 2
  let e := boxFill o (m - halfCapacity a)
  have he : boxDegree e = m - halfCapacity a := by
    apply boxFill_degree
    have := boxDegree_parity a
    dsimp [o]
    omega
  have he' (i : Fin n) : e i ≤ a i % 2 := boxFill_le _ _ _
  refine ⟨fun i => b i + e i, ?_, ?_, ?_, ?_⟩
  · rw [boxDegree_add, he]
    exact Nat.add_sub_of_le hb
  · intro i
    have := he' i
    dsimp [b]
    omega
  · intro i
    have := he' i
    dsimp [b]
    omega
  · refine Eq.trans (congrArg boxDegree (funext ?_)) he
    intro i
    have := he' i
    dsimp [b]
    omega

theorem boxDegree_delta (j : Fin n) (k : Nat) :
    boxDegree (fun i => if j = i then k else 0) = k := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      have hn (i : Fin n) : (0 : Fin (n + 1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
      simp only [boxDegree, ite_true, hn, ite_false, boxDegree_zero, Nat.add_zero]
    | succ j =>
      simp only [boxDegree, Fin.succ_ne_zero, ite_false, Fin.succ_inj, Nat.zero_add, ih]

/-- Total weight of coordinates assigned to j. -/
def boxLoad {p : Nat} (r : Fin n → Fin p) (w : Fin n → Nat) (j : Fin p) : Nat :=
  boxDegree (fun i => if r i = j then w i else 0)

theorem load_cons {p : Nat} (r : Fin (n + 1) → Fin p) (w : Fin (n + 1) → Nat)
    (j : Fin p) :
    boxLoad r w j = (if r 0 = j then w 0 else 0) +
      boxLoad (fun i => r i.succ) (fun i => w i.succ) j := by
  unfold boxLoad
  rw [boxDegree]

theorem boxLoad_degree {p : Nat} (r : Fin n → Fin p) (w : Fin n → Nat) :
    boxDegree (boxLoad r w) = boxDegree w := by
  induction n with
  | zero =>
    have h : boxLoad r w = (fun _ => 0) := rfl
    rw [h, boxDegree_zero, boxDegree]
  | succ n ih =>
    have h := funext (load_cons r w)
    rw [h, boxDegree_add, boxDegree_delta, ih]
    rfl

theorem assigned_le_load {p : Nat} (r : Fin n → Fin p) (w : Fin n → Nat) (i : Fin n) :
    w i ≤ boxLoad r w (r i) := by
  have h := boxCoord_le (fun k => if r k = r i then w k else 0) i
  rw [ite_eq_left rfl] at h
  exact h

/-- Route any collection of unit demands within the given total capacity. -/
theorem boxRoute {p : Nat} (fallback : Fin p) (w : Fin n → Nat) (c : Fin p → Nat)
    (hw : ∀ i, w i ≤ 1) (hc : boxDegree w ≤ boxDegree c) :
    ∃ r : Fin n → Fin p, ∀ j, boxLoad r w j ≤ c j := by
  induction n generalizing c with
  | zero => exact ⟨Fin.elim0, fun _ => Nat.zero_le _⟩
  | succ n ih =>
    rw [boxDegree] at hc
    obtain ⟨j, hj⟩ : ∃ j, w 0 ≤ c j := by
      by_cases hz : w 0 = 0
      · exact ⟨fallback, by omega⟩
      obtain ⟨i, hi⟩ := boxDegree_pos c (by omega)
      exact ⟨i, by have := hw 0; omega⟩
    let rest := fun i => c i - (if j = i then w 0 else 0)
    have hsum : w 0 + boxDegree rest = boxDegree c := by
      calc
        _ = boxDegree (fun i => (if j = i then w 0 else 0) + rest i) := by
          rw [boxDegree_add, boxDegree_delta]
        _ = boxDegree c := by
          apply congrArg boxDegree
          funext i
          dsimp [rest]
          by_cases h : j = i
          · subst i
            rw [ite_eq_left rfl, Nat.add_sub_of_le hj]
          · rw [ite_eq_right h, Nat.zero_add, Nat.sub_zero]
    obtain ⟨t, ht⟩ := ih (fun i => w i.succ) rest (fun i => hw i.succ) (by omega)
    refine ⟨Fin.cases j t, ?_⟩
    intro i
    rw [load_cons]
    change (if j = i then w 0 else 0) + boxLoad t (fun k => w k.succ) i ≤ c i
    have hti := ht i
    dsimp [rest] at hti
    by_cases h : j = i
    · subst i
      rw [ite_eq_left rfl] at hti ⊢
      omega
    · rw [ite_eq_right h] at hti ⊢
      omega

/-- An exponent y results when all prescribed reductions are made exactly once.
Writing this as an equality of natural numbers rules out truncated subtraction. -/
def shiftedSquare (loss gain x y : Fin n → Nat) : Prop :=
  ∀ i, y i + loss i = 2 * x i + gain i

theorem shifted_square_injective (loss gain x x' y : Fin n → Nat)
    (hx : shiftedSquare loss gain x y) (hx' : shiftedSquare loss gain x' y) :
    x = x' := by
  funext i
  have := hx i
  have := hx' i
  omega

theorem shifted_square_degree (r : Fin n → Fin n) (loss u v : Fin n → Nat)
    (h : shiftedSquare loss (boxLoad r loss) u v) :
    boxDegree v = 2 * boxDegree u := by
  have h' := congrArg boxDegree (funext h)
  rw [boxDegree_add, boxDegree_add, boxDegree_double, boxLoad_degree] at h'
  omega

def boxOverflow (a u : Fin n → Nat) : Fin n → Nat := fun i => 2 * u i - a i

theorem free_capacity (a u : Fin n → Nat) :
    boxDegree (fun i => a i - 2 * u i) + 2 * boxDegree u =
      boxDegree a + boxDegree (boxOverflow a u) := by
  rw [← boxDegree_double, ← boxDegree_add, ← boxDegree_add]
  unfold boxOverflow
  exact congrArg boxDegree (funext (fun i => by omega))

/-- Receivers of units of overflow are outside the overflow set.
All transferred units fit in the free capacity at the receiving coordinates. -/
def triangularRoute (a u : Fin n → Nat) (r : Fin n → Fin n) : Prop :=
  (∀ i, 2 * u i = a i + 1 → 2 * u (r i) ≤ a (r i)) ∧
  (∀ j, boxLoad r (boxOverflow a u) j ≤ a j - 2 * u j)

theorem route_overflow (a u : Fin n → Nat) (hu : ∀ i, 2 * u i ≤ a i + 1)
    (hs : 2 * boxDegree u ≤ boxDegree a) : ∃ r, triangularRoute a u r := by
  cases n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n =>
    have hsize := free_capacity a u
    obtain ⟨r, hr⟩ := boxRoute 0 (boxOverflow a u) (fun i => a i - 2 * u i)
      (fun i => by have := hu i; unfold boxOverflow; omega) (by omega)
    refine ⟨r, ?_, hr⟩
    intro i hi
    have h := Nat.le_trans (assigned_le_load r (boxOverflow a u) i) (hr (r i))
    unfold boxOverflow at h
    omega

/-- The reduced exponent of the square of the selected monomial fits the box. -/
theorem reduced_square (a u : Fin n → Nat) (r : Fin n → Fin n)
    (hr : triangularRoute a u r) :
    ∃ v, (∀ i, v i ≤ a i) ∧ boxDegree v = 2 * boxDegree u ∧
      shiftedSquare (boxOverflow a u) (boxLoad r (boxOverflow a u)) u v := by
  let g := boxLoad r (boxOverflow a u)
  let v := fun i => min (2 * u i) (a i) + g i
  have hv : shiftedSquare (boxOverflow a u) g u v := by
    intro i
    dsimp [v, boxOverflow]
    omega
  refine ⟨v, ?_, shifted_square_degree r _ _ _ hv, hv⟩
  intro i
  have hg : g i ≤ a i - 2 * u i := hr.2 i
  dsimp [v]
  omega

/-- Exponent-level witness for the coefficient of the squarefree parameter
product. No conclusion about ranks or the kernel vector is built into it. -/
theorem deformation_witness (a : Fin n → Nat) (m : Nat)
    (hb : halfCapacity a < m) (hs : 2 * m ≤ boxDegree a) :
    ∃ (u v : Fin n → Nat) (r : Fin n → Fin n),
      boxDegree u = m ∧ (∀ i, u i ≤ a i) ∧ (∀ i, 2 * u i ≤ a i + 1) ∧
      boxDegree (boxOverflow a u) = m - halfCapacity a ∧
      triangularRoute a u r ∧ boxDegree v = 2 * m ∧ (∀ i, v i ≤ a i) ∧
      shiftedSquare (boxOverflow a u) (boxLoad r (boxOverflow a u)) u v ∧
      ∀ x, shiftedSquare (boxOverflow a u) (boxLoad r (boxOverflow a u)) x v → x = u := by
  obtain ⟨u, hu, hau, hu', ho⟩ := rounded_exponent a m (Nat.le_of_lt hb) hs
  obtain ⟨r, hr⟩ := route_overflow a u hu' (by omega)
  obtain ⟨v, hav, hv, hred⟩ := reduced_square a u r hr
  exact ⟨u, v, r, hu, hau, hu', ho, hr, by omega, hav, hred,
    fun x hx => shifted_square_injective _ _ x u v hx hred⟩

/-- Raw central coefficient for D = m, including the two-generator term.
The argument s collects all contributions from the higher generators. -/
def boundaryCenter (h r s : Nat) : Int :=
  (h : Int) - (↑(r * h) : Int) + (↑(r * (r - 1) / 2) : Int) - (s : Int)

theorem boundary_center_nonpositive (h r s : Nat) (hr : 1 ≤ r) (hh : r < h) :
    boundaryCenter h r s ≤ 0 := by
  have hprod := Nat.mul_le_mul_right (r - 1) (Nat.le_of_lt hh)
  rw [Nat.mul_sub h r 1, Nat.mul_one, Nat.mul_comm h r] at hprod
  have hlarge := Nat.mul_le_mul_right h hr
  rw [Nat.one_mul] at hlarge
  unfold boundaryCenter
  omega

/-- Coefficients of the product of the finite geometric series for a box.
The first-coordinate multiplicity ranges from zero through the current degree. -/
def boxCoeff : {n : Nat} → (Fin n → Nat) → Nat → Nat
  | 0, _, d => if d = 0 then 1 else 0
  | _ + 1, a, d => boxDegree (fun i : Fin (d + 1) =>
      if i.val ≤ a 0 then boxCoeff (fun j => a j.succ) (d - i.val) else 0)

theorem boxCoeff_zero (a : Fin n → Nat) : boxCoeff a 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change boxCoeff (fun j => a j.succ) 0 + 0 = 1
    rw [ih]

theorem boxCoeff_one (a : Fin n → Nat) (ha : ∀ i, 1 ≤ a i) : boxCoeff a 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let t := fun j : Fin n => a j.succ
    change boxCoeff t 1 + ((if 1 ≤ a 0 then boxCoeff t 0 else 0) + 0) = n + 1
    rw [ite_eq_left (ha 0), boxCoeff_zero, ih t (fun j => ha j.succ)]


def usableDiagonal (a : Fin n → Nat) : Nat :=
  boxDegree (fun i => if 2 ≤ a i then 1 else 0)

theorem boxCoeff_two (a : Fin n → Nat) (ha : ∀ i, 1 ≤ a i) :
    boxCoeff a 2 = n * (n - 1) / 2 + usableDiagonal a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let t := fun j : Fin n => a j.succ
    have ht (j : Fin n) : 1 ≤ t j := ha j.succ
    have hd : usableDiagonal a = (if 2 ≤ a 0 then 1 else 0) + usableDiagonal t := by
      unfold usableDiagonal
      rw [boxDegree]
    have hx : boxCoeff a 2 = boxCoeff t 2 +
        ((if 1 ≤ a 0 then boxCoeff t 1 else 0) + ((if 2 ≤ a 0 then boxCoeff t 0 else 0) + 0)) :=
      rfl
    rw [hx, ite_eq_left (ha 0), boxCoeff_zero, boxCoeff_one t ht, ih t ht, hd,
      Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_sub, Nat.mul_one]
    have hsquare : n ≤ n * n := by
      cases n with
      | zero => exact Nat.le_refl 0
      | succ n => rw [Nat.succ_mul]; omega
    omega

theorem boxDegree_constant_one (n : Nat) :
    boxDegree (fun _ : Fin n => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [boxDegree, ih]; omega

theorem boxDegree_limits (a : Fin n → Nat) (ha : ∀ i, 1 ≤ a i) :
    n + usableDiagonal a ≤ boxDegree a ∧ boxDegree a ≤ n + 2 * halfCapacity a := by
  unfold usableDiagonal halfCapacity
  constructor
  · conv => lhs; lhs; rw [← boxDegree_constant_one n]
    rw [← boxDegree_add]
    apply boxDegree_le
    intro i
    have := ha i
    split <;> omega
  · conv => rhs; lhs; rw [← boxDegree_constant_one n]
    rw [← boxDegree_double, ← boxDegree_add]
    exact boxDegree_le (fun i => by omega)

theorem usableDiagonal_small (a : Fin n → Nat) (hb : halfCapacity a < 2) :
    usableDiagonal a = halfCapacity a := by
  unfold halfCapacity at hb ⊢
  unfold usableDiagonal
  apply congrArg boxDegree
  funext i
  have h := boxCoord_le (fun i => a i / 2) i
  split <;> omega

/-- The boundary in section 7 with k = 4 and S = 6. The parity test in
exception (E) follows from the capacity test in this case. -/
theorem boundary_four (a : Fin n → Nat) (ha : ∀ i, 1 ≤ a i) (hs : boxDegree a = 6)
    (hb : halfCapacity a < 2) :
    ((n = 4 ∧ halfCapacity a = 1 ∧ boxCoeff a 2 = 7) ∨
     (n = 5 ∧ halfCapacity a = 1 ∧ boxCoeff a 2 = 11) ∨
     (n = 6 ∧ halfCapacity a = 0 ∧ boxCoeff a 2 = 15)) ∧
    boxCoeff a 2 % 2 = 1 ∧
    (∀ r s, 1 ≤ r → r < boxCoeff a 2 → boundaryCenter (boxCoeff a 2) r s ≤ 0) := by
  have hl := boxDegree_limits a ha
  have hd := usableDiagonal_small a hb
  have hc := boxCoeff_two a ha
  refine ⟨?_, ?_, boundary_center_nonpositive (boxCoeff a 2)⟩
  all_goals
    have : n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases this with h | h | h <;> subst n <;> omega

end Froberg
