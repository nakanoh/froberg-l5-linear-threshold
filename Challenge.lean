module
public import Gap
public import Window
public import Minors

/-! Reference statements. All proofs are checked over the shared development. -/
@[expose] public section
namespace Froberg.Verified
open Froberg.Threshold Finset

section
variable {K : Type*} [Field K] {n D m : ℕ}

theorem exact_gap (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (s D n : ℕ) (hd : D = p^s) (hn : n = (2*p-1)*D) :
    (∀ t, quotientDim D t (ones n K) =
      prediction n D t + if t = p*D then 1 else 0) ∧
    ∀ (f : Finset (Fin n) → K) (t : ℕ),
      prediction n D t + (if t = p*D then 1 else 0) ≤ quotientDim D t f :=
  by exact Froberg.exact_gap K p s D n hd hn

theorem unavoidable (p : ℕ) [Fact p.Prime] [CharP K p] (hd : 0 < D)
    (hm : m = (p-1)*D) (hn : n = 2*m+D) (f : Finset (Fin n) → K) (t : ℕ) :
    prediction n D t + (if t = m+D then 1 else 0) ≤ quotientDim D t f :=
  by exact Froberg.unavoidable p hd hm hn f t

end

section
variable {K : Type*} [Field K] {n : ℕ}

theorem action_pow_zero (p : ℕ) [Fact p.Prime] [CharP K p]
    (D : ℕ) (hD : 0 < D) (f : Finset (Fin n) → K) : action D f ^ p = 0 :=
  by exact Froberg.action_pow_zero p D hD f

theorem action_kernel (p : ℕ) [Fact p.Prime] [CharP K p]
    (D : ℕ) (hD : 0 < D) (hn : (p - 1) * D ≤ n) (f : Finset (Fin n) → K) :
    ∃ x : Finset (Fin n) → K, x ≠ 0 ∧ (∀ S, S.card ≠ (p - 1) * D → x S = 0) ∧
      action D f x = 0 :=
  by exact Froberg.action_kernel p D hD hn f

end

section
variable {K : Type*} [Field K] {n q D : ℕ}

theorem early_rank (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ)
    (hn : 2*q+p^s ≤ n) (hq : q < (p-1)*p^s) :
    (block q (q+p^s) (ones n K)).rank = n.choose q :=
  by exact Froberg.early_rank K p s hn hq

theorem central_rank (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (s : ℕ)
    (hn : 2*q+p^s ≤ n) (hq : q = (p-1)*p^s) :
    (block q (q+p^s) (ones n K)).rank + 1 = n.choose q :=
  by exact Froberg.central_rank K p s hn hq

end

section
variable {K : Type*} [Field K] {n q t : ℕ}

theorem block_duality (f : Finset (Fin n) → K) {a b : ℕ}
    (hq : q+b=n) (ht : t+a=n) : (block q t f).rank = (block a b f).rank :=
  by exact Froberg.block_duality f hq ht

end

section
variable {α K : Type*} [DecidableEq α] [Field K]

theorem incidence_constant (q D : ℕ) (Ω : Finset α) (hn : 2*q+D ≤ Ω.card)
    (units : ∀ i < q, ((i+D).choose i : K) ≠ 0) (c : Finset α → K)
    (hz : ∀ S ⊆ Ω, S.card = q+D → ∑ A ∈ S.powersetCard q, c A = 0) :
    ∃ a : K, (∀ A ⊆ Ω, A.card = q → c A = a) ∧ ((q+D).choose q : K) * a = 0 :=
  by exact Froberg.incidence_constant q D Ω hn units c hz

end

section

theorem digit_choose (p : ℕ) [Fact p.Prime] (s n : ℕ) :
    n.choose (p^s) ≡ n / p^s [MOD p] :=
  by exact Froberg.digit_choose p s n

end

section

theorem prediction_eval (n D m t : ℕ) (hd : 0 < D) (hn : n = 2*m+D) :
    prediction n D t = if t < D then n.choose t
      else if t < m+D then n.choose t - n.choose (t-D) else 0 :=
  by exact Froberg.prediction_eval n D m t hd hn

end

section
variable {n : ℕ}
variable {K : Type*} [Field K]

theorem basis_count (a : Fin n → ℕ) (m : ℕ) :
    Fintype.card (BasisIndex a m) = boxCoeff a m :=
  by exact Froberg.basis_count a m

end

section

theorem boxCoeff_duality {n : ℕ} (a : Fin n → ℕ) (j : ℕ) (hj : j ≤ boxDegree a) :
    boxCoeff a j = boxCoeff a (boxDegree a - j) :=
  by exact Froberg.boxCoeff_duality a j hj

theorem boxCoeff_growth {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) (j : ℕ) :
    (n - j) * boxCoeff a j ≤ (j + 1) * boxCoeff a (j + 1) :=
  by exact Froberg.boxCoeff_growth a ha j

theorem boxCoeff_relative {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) (e d : ℕ)
    (hed : e ≤ d) (hd : d ≤ n) :
    (boxCoeff a e : ℚ) / boxCoeff a d ≤ (n.choose e : ℚ) / n.choose d :=
  by exact Froberg.boxCoeff_relative a ha e d hed hd

theorem boxCoeff_window {n : ℕ} (a : Fin n → ℕ) (k i : ℕ)
    (hk : k ≤ boxDegree a) (hi : 2*i ≤ k) :
    boxCoeff a i ≤ boxCoeff a (k-i) :=
  by exact Froberg.boxCoeff_window a k i hk hi

theorem boxCoeff_squarefree (n j : ℕ) :
    boxCoeff (fun _ : Fin n => 1) j = n.choose j :=
  by exact Froberg.boxCoeff_squarefree n j

end

section
variable {n : Nat}

theorem no_surviving_square_iff (a : Fin n → Nat) (m : Nat) :
    (¬ ∃ u, boxDegree u = m ∧ survivingSquare a u) ↔ halfCapacity a < m :=
  by exact Froberg.no_surviving_square_iff a m

theorem deformation_witness (a : Fin n → Nat) (m : Nat)
    (hb : halfCapacity a < m) (hs : 2 * m ≤ boxDegree a) :
    ∃ (u v : Fin n → Nat) (r : Fin n → Fin n),
      boxDegree u = m ∧ (∀ i, u i ≤ a i) ∧ (∀ i, 2 * u i ≤ a i + 1) ∧
      boxDegree (boxOverflow a u) = m - halfCapacity a ∧
      triangularRoute a u r ∧ boxDegree v = 2 * m ∧ (∀ i, v i ≤ a i) ∧
      shiftedSquare (boxOverflow a u) (boxLoad r (boxOverflow a u)) u v ∧
      ∀ x, shiftedSquare (boxOverflow a u) (boxLoad r (boxOverflow a u)) x v → x = u :=
  by exact Froberg.deformation_witness a m hb hs

theorem boundary_center_nonpositive (h r s : Nat) (hr : 1 ≤ r) (hh : r < h) :
    boundaryCenter h r s ≤ 0 :=
  by exact Froberg.boundary_center_nonpositive h r s hr hh

theorem boundary_four (a : Fin n → Nat) (ha : ∀ i, 1 ≤ a i) (hs : boxDegree a = 6)
    (hb : halfCapacity a < 2) :
    ((n = 4 ∧ halfCapacity a = 1 ∧ boxCoeff a 2 = 7) ∨
     (n = 5 ∧ halfCapacity a = 1 ∧ boxCoeff a 2 = 11) ∨
     (n = 6 ∧ halfCapacity a = 0 ∧ boxCoeff a 2 = 15)) ∧
    boxCoeff a 2 % 2 = 1 ∧
    (∀ r s, 1 ≤ r → r < boxCoeff a 2 → boundaryCenter (boxCoeff a 2) r s ≤ 0) :=
  by exact Froberg.boundary_four a ha hs hb

end

section
variable {n : ℕ} {K : Type*} [Field K] [CharP K 2]

theorem middle_obstruction (a : Fin n → ℕ) (m : ℕ) (f : (Fin n → ℕ) → K)
    (hb : halfCapacity a < m) (ho : Odd (boxCoeff a m)) :
    (middle a m f).det = 0 ∧ (middle a m f).rank < boxCoeff a m :=
  by exact Froberg.middle_obstruction a m f hb ho

theorem four_obstruction (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) (hs : boxDegree a = 6)
    (hb : halfCapacity a < 2) (f : (Fin n → ℕ) → K) :
    (middle a 2 f).rank < boxCoeff a 4 ∧ boundaryCenter (boxCoeff a 2) 1 0 = 0 :=
  by exact Froberg.four_obstruction a ha hs hb f

end

section

theorem padded_lower (n d e : ℕ) (he : 0 < e) (hn : 2*d+6*e ≤ n) :
    (4/11 : ℚ)^d ≤ paddedAvoidance n d e :=
  by exact Froberg.padded_lower n d e he hn

theorem linear_growth (n d e : ℕ) (hd : 0 < d) (he : 0 < e) (hn : 6*(d+e) ≤ n) :
    ((d+e).choose d : ℚ) < rectangleFactor n d e * n.choose d :=
  by exact Froberg.linear_growth n d e hd he hn

theorem projection_growth (n e m : ℕ) (he : 0 < e) (hem : e < m) (hn : 8*m ≤ n) :
    ((m+e).choose e : ℚ) < projectionFactor n e m * n.choose e :=
  by exact Froberg.projection_growth n e m he hem hn

end

section

theorem linear_improvement (k : Nat) (hk : 6 ≤ k) : 6*k < old k :=
  by exact Froberg.Threshold.linear_improvement k hk

end

section

theorem certificate_correct (n k : ℕ) : sufficient n k ↔ elementary n k :=
  by exact Froberg.Threshold.certificate_correct n k

theorem exact_thresholds (n : ℕ) :
    (elementary n 5 ↔ 17 ≤ n) ∧ (elementary n 6 ↔ 32 ≤ n) ∧
    (elementary n 7 ↔ 30 ≤ n) ∧ (elementary n 9 ↔ 47 ≤ n) :=
  by exact Froberg.Threshold.exact_thresholds n

theorem elementary_mono {n m k : ℕ} (h : n ≤ m) (hs : elementary n k) :
    elementary m k :=
  by exact Froberg.Threshold.elementary_mono h hs

theorem domain_comparison (k : ℕ) (hk : 5 ≤ k) :
    (∀ n, old k ≤ n → 6*k ≤ n ∨ elementary n k) ∧
    (∃ n, n < old k ∧ (6*k ≤ n ∨ elementary n k)) :=
  by exact Froberg.Threshold.domain_comparison k hk

end

section

theorem density_split {β γ δ q : ℚ} (hu : β ≤ γ) (hg : γ ≤ 1)
    (hq : q ≤ 1/5) (h : 1-β-(γ-β)*q < δ) : 4/9 < β ∨ 4/9 < δ :=
  by exact Froberg.Threshold.density_split hu hg hq h

theorem square_slope {n m : ℕ} {h p b : ℚ} (hm : 0 < m)
    (cut : (3*m+1)*m ≤ n-m+1)
    (hp : 0 ≤ p) (growth : p*((n : ℚ)-m+1) ≤ m*h) (hb : b ≤ m*p)
    (two : 1 < b → 2*(h-m*p-b+1)-p ≤ h-b) : b ≤ 1 :=
  by exact Froberg.Threshold.square_slope hm cut hp growth hb two

theorem square_two {n h b : ℚ} (hn : 13 ≤ n) (hh : n*(n-1) ≤ 2*h)
    (hb : b ≤ 2*n) (two : 1 < b → 2*(h-2*n-b+1)-n ≤ h-b)
    (allPairs : b*(h-2*n-b+1) ≤ 6*(h-b)) : b ≤ 1 :=
  by exact Froberg.Threshold.square_two hn hh hb two allPairs

end

section

theorem linear_window {n k : ℕ} (a : Fin n → ℕ) (ha : ∀ j, 1 ≤ a j) (hn : 6*k ≤ n)
    (i e : ℕ) (he : 1 ≤ e) (hi : e ≤ i) (hk : 2*i < k) :
    let d := k-i
    6^d * (d+e).choose e ≤ boxCoeff a d ∧
    ((d+e).choose d : ℚ) < rectangleFactor n d e * boxCoeff a d ∧
    ((e+d).choose e : ℚ) < rectangleFactor n e d * boxCoeff a e :=
  by exact Froberg.linear_window a ha hn i e he hi hk

theorem elementary_window {n k i e : ℕ} (a : Fin n → ℕ) (ha : ∀ j, 1 ≤ a j)
    (hw : Threshold.elementary n k) (he : 1 ≤ e) (hi : e ≤ i) (hk : 2*i < k)
    (t u r s : ℚ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ul : (boxCoeff a e : ℚ)-r ≤ u) (ub : u ≤ boxCoeff a e)
    (joint : t + (boxCoeff a e-r) ≤ u + boxCoeff a (k-i)-s)
    (left : t*(boxCoeff a e-r-(k-i : ℕ)*boxCoeff a (e-1)) ≤ (k-i+e).choose e * r)
    (right : u*(boxCoeff a (k-i)-s-e*boxCoeff a (k-i-1)) ≤ (k-i+e).choose e * s) :
    t*boxCoeff a e ≤ r*boxCoeff a (k-i) :=
  by exact Froberg.elementary_window a ha hw he hi hk t u r s hr hs ul ub joint left right

theorem column_count {ι : Type*} [Fintype ι] (H t v : ℚ) (h R : ι → ℚ)
    (hp : 0 < H) (tn : 0 ≤ t) (th : t ≤ H) (vn : 0 ≤ v)
    (cols : H - ∑ j, h j ≤ v) (inc : v + ∑ j, R j ≤ t)
    (slope : ∀ j, t * h j ≤ H * R j) :
    v = max 0 (H - ∑ j, h j) :=
  by exact Froberg.column_count H t v h R hp tn th vn cols inc slope

end

theorem exact_four_middle {n : ℕ} (K : Type*) [Field K] [CharP K 2]
    (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) (hs : boxDegree a = 6) (hb : halfCapacity a < 2) :
    (∃ f : (Fin n → ℕ) → K, (middle a 2 f).rank + 1 = boxCoeff a 4) ∧
    ∀ f : (Fin n → ℕ) → K, (middle a 2 f).rank < boxCoeff a 4 :=
  by exact Minors.exact_four_middle K a ha hs hb

end Froberg.Verified
