module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic

@[expose] public section
namespace Froberg

open Finset
variable {α K : Type*} [DecidableEq α] [Field K]

/-- Split a row sum according to whether a subset contains the new point. -/
theorem incidence_split (q : ℕ) (S : Finset α) (x : α) (hx : x ∉ S)
    (c : Finset α → K) :
    ∑ A ∈ (insert x S).powersetCard (q+1), c A =
      (∑ A ∈ S.powersetCard (q+1), c A) + ∑ A ∈ S.powersetCard q, c (insert x A) := by
  have hd : Disjoint (S.powersetCard (q+1)) ((S.powersetCard q).image (insert x)) := by
    apply disjoint_left.mpr
    intro A hA he
    obtain ⟨B, _, rfl⟩ := mem_image.mp he
    exact hx ((mem_powersetCard.mp hA).1 (mem_insert_self _ _))
  have hi : Set.InjOn (insert x : Finset α → Finset α) ↑(S.powersetCard q) := by
    apply (insert_injOn_notMem x).mono
    intro A hA
    exact fun h => hx ((mem_powersetCard.mp hA).1 h)
  rw [powersetCard_succ_insert hx, sum_union hd, sum_image hi]

omit [Field K] in
/-- Equality under single-point exchanges implies constancy on a level of the Boolean lattice. -/
theorem exchange_constant (q : ℕ) (Ω : Finset α) (c : Finset α → K)
    (step : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ C ⊆ Ω, x ∉ C → y ∉ C → C.card = q →
      c (insert x C) = c (insert y C))
    (A B : Finset α) (hA : A ⊆ Ω) (hB : B ⊆ Ω)
    (a : A.card = q+1) (b : B.card = q+1) : c A = c B := by
  by_cases hab : A = B
  · rw [hab]
  obtain ⟨x, hx, hxb⟩ := not_subset.mp (show ¬ A ⊆ B from
    fun h => hab (eq_of_subset_of_card_le h (by omega)))
  obtain ⟨y, hy, hya⟩ := not_subset.mp (show ¬ B ⊆ A from
    fun h => hab (eq_of_subset_of_card_le h (by omega)).symm)
  have hs : A.erase x ⊆ Ω := (erase_subset x A).trans hA
  have hy' : y ∉ A.erase x := fun h => hya (erase_subset x A h)
  have ha : (A.erase x).card = q := by rw [card_erase_of_mem hx, a, Nat.add_sub_cancel]
  have he := step x (hA hx) y (hB hy) (A.erase x) hs (notMem_erase x A) hy' ha
  rw [insert_erase hx] at he
  exact he.trans (exchange_constant q Ω c step (insert y (A.erase x)) B
    (insert_subset (hB hy) hs) hB (by rw [card_insert_of_notMem hy', ha]) b)
termination_by (A \ B).card
decreasing_by
  rw [insert_sdiff_of_mem _ hy, erase_sdiff_comm]
  exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨hx, hxb⟩)

/-- Section 9.1. Differences on two deleted points reduce the column degree by one.
The last multiplier is allowed to vanish, leaving exactly the constant functions. -/
theorem incidence_constant (q D : ℕ) (Ω : Finset α) (hn : 2*q+D ≤ Ω.card)
    (units : ∀ i < q, ((i+D).choose i : K) ≠ 0) (c : Finset α → K)
    (hz : ∀ S ⊆ Ω, S.card = q+D → ∑ A ∈ S.powersetCard q, c A = 0) :
    ∃ a : K, (∀ A ⊆ Ω, A.card = q → c A = a) ∧ ((q+D).choose q : K) * a = 0 := by
  induction q generalizing Ω c with
  | zero =>
    obtain ⟨S, hs, hd⟩ := exists_subset_card_eq (show 0+D ≤ Ω.card by omega)
    have he := hz S hs hd
    refine ⟨c ∅, ?_, ?_⟩
    · intro A _ hA
      rw [card_eq_zero.mp hA]
    · simpa using he
  | succ q ih =>
    have step : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ C ⊆ Ω, x ∉ C → y ∉ C → C.card = q →
        c (insert x C) = c (insert y C) := by
      intro x hx y hy C hC hxc hyc hq
      let V := (Ω.erase x).erase y
      have hv : 2*q + D ≤ V.card := by
        unfold V
        rw [card_erase_eq_ite, card_erase_of_mem hx]
        split <;> omega
      let g : Finset α → K := fun A => c (insert x A) - c (insert y A)
      have hg : ∀ S ⊆ V, S.card = q+D → ∑ A ∈ S.powersetCard q, g A = 0 := by
        intro S hs hd
        obtain ⟨hs', hys⟩ := subset_erase.mp hs
        obtain ⟨hs'', hxs⟩ := subset_erase.mp hs'
        have a := hz (insert x S) (insert_subset hx hs'')
          (by rw [card_insert_of_notMem hxs]; omega)
        have b := hz (insert y S) (insert_subset hy hs'')
          (by rw [card_insert_of_notMem hys]; omega)
        rw [incidence_split q S x hxs c] at a
        rw [incidence_split q S y hys c] at b
        unfold g
        rw [sum_sub_distrib, sub_eq_zero]
        exact add_left_cancel (a.trans b.symm)
      obtain ⟨t, ht, he⟩ := ih V hv (fun i hi => units i (by omega)) g hg
      have ht0 := (mul_eq_zero.mp he).resolve_left (units q (Nat.lt_succ_self q))
      have hcv : C ⊆ V := subset_erase.mpr ⟨subset_erase.mpr ⟨hC, hxc⟩, hyc⟩
      exact sub_eq_zero.mp ((ht C hcv hq).trans ht0)
    obtain ⟨B, hb, hbq⟩ := exists_subset_card_eq (show q+1 ≤ Ω.card by omega)
    have hc : ∀ A ⊆ Ω, A.card = q+1 → c A = c B := fun A ha haq =>
      exchange_constant q Ω c step A B ha hb haq hbq
    refine ⟨c B, hc, ?_⟩
    obtain ⟨S, hs, hd⟩ := exists_subset_card_eq (show q+1+D ≤ Ω.card by omega)
    have he := hz S hs hd
    have heq : ∑ A ∈ S.powersetCard (q+1), c A =
        ∑ _A ∈ S.powersetCard (q+1), c B := by
      apply sum_congr rfl
      intro A hA
      obtain ⟨ha, haq⟩ := mem_powersetCard.mp hA
      exact hc A (ha.trans hs) haq
    rw [heq, sum_const, nsmul_eq_mul, card_powersetCard, hd] at he
    exact he

end Froberg
