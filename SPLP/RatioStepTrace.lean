/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RatioDeletion
import SPLP.PriceScanSupport
import SPLP.StageArithmeticRegisters

namespace SPLP.RatioScan
noncomputable section
open Encoding
variable {κ : Type} [DecidableEq κ]

/-- The materialized routine computes all filter denominators, defined
ratios, scan comparisons, the complement, and both mixing products and sums.
The ratio table and mixing arrays are reused instead of recomputed. -/
def arithmeticTrace (A : Finset κ) (w z : κ → ℝ) : List ℝ :=
  A.toList.map (fun i => w i-z i) ++
  (candidateSet A w z).toList.map (fun i => w i/(w i-z i)) ++
  PriceScan.trace (price w z) none (candidates A w z) ++
  [1-step A w z] ++
  A.toList.map (fun i => (1-step A w z)*w i) ++
  A.toList.map (fun i => step A w z*z i) ++
  A.toList.map (fun i => mixWeights w z (step A w z) i)

omit [DecidableEq κ] in
theorem arithmeticTrace_length (A : Finset κ) (w z : κ → ℝ) :
    (arithmeticTrace A w z).length=4*A.card+2*(candidateSet A w z).card+1 := by
  simp only [arithmeticTrace,List.length_append,List.length_map,Finset.length_toList,
    PriceScan.trace_length,candidates,List.length_cons,List.length_nil]
  ring

omit [DecidableEq κ] in
theorem arithmeticTrace_length_le (A : Finset κ) (w z : κ → ℝ) :
    (arithmeticTrace A w z).length ≤ 6*A.card+1 := by
  have hc : (candidateSet A w z).card ≤ A.card := Finset.card_filter_le _ _
  rw [arithmeticTrace_length]
  omega

variable {ι : Type} [Fintype ι]

theorem price_fraction (p : κ → EuclideanSpace ℝ ι) (A : Finset κ) (w z : κ → ℝ)
    (hz : AffineProjectionOn p A z) {B : ℕ}
    (hb : ∀ x, StageScalar p A w x → FractionBound x (2^B))
    {j : Option κ} (hj : j ∈ none::candidates A w z) :
    FractionBound (price w z j) (2^B) := by
  rcases List.mem_cons.mp hj with rfl | hj
  · simpa only [price,Nat.cast_one] using FractionBound.nat_two_pow 1 B Nat.one_le_two_pow
  · obtain ⟨i,hi,hzi,rfl⟩ := (candidates_mem A w z _).mp hj
    exact hb _ (.ratio z hz i hi (sub_pos.mpr hzi).ne')

/-- Every executed arithmetic result is bounded, including comparisons
with the sentinel 1 and all zero-step/tied-boundary cases. -/
theorem arithmeticTrace_fraction (p : κ → EuclideanSpace ℝ ι)
    (A : Finset κ) (w z : κ → ℝ) (hz : AffineProjectionOn p A z)
    (hw : ∀ i ∈ A, 0 ≤ w i) {B : ℕ}
    (hb : ∀ x, StageScalar p A w x → FractionBound x (2^B))
    {x : ℝ} (hx : x ∈ arithmeticTrace A w z) :
    FractionBound x (2^((Fintype.card ι+5)*(2*B+2))) := by
  have hθ := step_spec A w z hw
  have ha {y : ℝ} (hy : StageArithmeticRegister p A w y) :
      FractionBound y (2^((Fintype.card ι+5)*(2*B+2))) := by
    simpa only [Nat.add_assoc,show 1+4=5 from rfl] using ArithmeticRegister.fraction hb hy
  simp only [arithmeticTrace,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,Finset.mem_toList,or_assoc] at hx
  rcases hx with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | hx | rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact ha (.difference (.warm i hi) (.projection z hz i hi))
  · obtain ⟨hi,hzi⟩ := Finset.mem_filter.mp hi
    exact ha (.read (.ratio z hz i hi (sub_pos.mpr hzi).ne'))
  · obtain ⟨i,hi,j,hj,rfl⟩ := PriceScan.trace_register_supported _ _ _ hx
    exact ((price_fraction p A w z hz hb hi).sub_two_pow
      (price_fraction p A w z hz hb hj)).mono_two_pow (by nlinarith)
  · exact ha (.complement (.step z hz _ hθ))
  · exact ha (.leftMix (.step z hz _ hθ) (.warm i hi))
  · exact ha (.product (.step z hz _ hθ) (.projection z hz i hi))
  · exact ha (.mix (.step z hz _ hθ) (.warm i hi) (.projection z hz i hi))

end
end SPLP.RatioScan
