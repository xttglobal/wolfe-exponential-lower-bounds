/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FinitePriceScan

namespace SPLP.RatioScan
noncomputable section
variable {κ : Type}

def candidateSet (A : Finset κ) (w z : κ → ℝ) : Finset κ :=
  A.filter (fun i => z i < w i)

def candidates (A : Finset κ) (w z : κ → ℝ) : List (Option κ) :=
  (candidateSet A w z).toList.map some

def price (w z : κ → ℝ) : Option κ → ℝ
  | none => 1
  | some i => w i/(w i-z i)

def selected (A : Finset κ) (w z : κ → ℝ) : Option κ :=
  PriceScan.execute (price w z) none (candidates A w z)

def step (A : Finset κ) (w z : κ → ℝ) : ℝ := price w z (selected A w z)

theorem candidates_mem (A : Finset κ) (w z : κ → ℝ) (j : Option κ) :
    j ∈ candidates A w z ↔ ∃ i ∈ A, z i < w i ∧ j=some i := by
  simp only [candidates,List.mem_map,Finset.mem_toList,candidateSet,Finset.mem_filter]
  constructor
  · rintro ⟨i,⟨hi,hzi⟩,rfl⟩;exact ⟨i,hi,hzi,rfl⟩
  · rintro ⟨i,hi,hzi,rfl⟩;exact ⟨i,⟨hi,hzi⟩,rfl⟩

theorem step_cases (A : Finset κ) (w z : κ → ℝ) :
    step A w z=1 ∨ ∃ i ∈ A, z i < w i ∧ step A w z=w i/(w i-z i) := by
  have hm := (PriceScan.execute_spec (price w z) none (candidates A w z)).1
  rcases List.mem_cons.mp hm with hn | hm
  · left;change price w z (selected A w z)=1;rw [show selected A w z=none from hn];rfl
  · obtain ⟨i,hi,hzi,he⟩ := (candidates_mem A w z _).mp hm
    right;refine ⟨i,hi,hzi,?_⟩
    change price w z (selected A w z)=_
    rw [show selected A w z=some i from he]
    rfl

theorem step_le_one (A : Finset κ) (w z : κ → ℝ) : step A w z ≤ 1 :=
  (PriceScan.execute_spec (price w z) none (candidates A w z)).2.1

theorem step_le_ratio (A : Finset κ) (w z : κ → ℝ) (i : κ)
    (hi : i ∈ A) (hzi : z i < w i) : step A w z ≤ w i/(w i-z i) :=
  (PriceScan.execute_spec (price w z) none (candidates A w z)).2.2 (some i)
    ((candidates_mem A w z _).mpr ⟨i,hi,hzi,rfl⟩)

/-- The actual finite scan computes the maximal feasible segment step.
Its sentinel handles the full step; a zero numerator handles zero moves. -/
theorem step_spec (A : Finset κ) (w z : κ → ℝ) (hw : ∀ i ∈ A, 0 ≤ w i) :
    MaximalFeasibleStep A w z (step A w z) := by
  have h0 : 0 ≤ step A w z := by
    rcases step_cases A w z with he | ⟨i,hi,hzi,he⟩
    · rw [he];norm_num
    · rw [he];exact div_nonneg (hw i hi) (sub_pos.mpr hzi).le
  have hfeas : ∀ i ∈ A, 0 ≤ mixWeights w z (step A w z) i := by
    intro i hi
    by_cases hzi : z i < w i
    · have hr := (le_div_iff₀ (sub_pos.mpr hzi)).mp (step_le_ratio A w z i hi hzi)
      unfold mixWeights
      nlinarith
    · have hr := mul_nonneg h0 (sub_nonneg.mpr (le_of_not_gt hzi))
      have hwi := hw i hi
      unfold mixWeights
      nlinarith
  refine ⟨h0,step_le_one A w z,hfeas,?_⟩
  intro t _ ht1 ht
  rcases step_cases A w z with he | ⟨i,hi,hzi,he⟩
  · rwa [he]
  · rw [he]
    apply (le_div_iff₀ (sub_pos.mpr hzi)).mpr
    have hf := ht i hi
    unfold mixWeights at hf
    nlinarith

theorem step_zero_coefficient (A : Finset κ) (w z : κ → ℝ)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hz : ∃ i ∈ A, z i ≤ 0) :
    ∃ i ∈ A, mixWeights w z (step A w z) i=0 := by
  rcases step_cases A w z with he | ⟨i,hi,hzi,he⟩
  · obtain ⟨i,hi,hzi⟩ := hz
    have hf := (step_spec A w z hw).2.2.1 i hi
    refine ⟨i,hi,?_⟩
    simp only [he,mixWeights,sub_self,zero_mul,one_mul,zero_add] at hf ⊢
    exact le_antisymm hzi hf
  · refine ⟨i,hi,?_⟩
    rw [he]
    have hd : w i-z i ≠ 0 := (sub_pos.mpr hzi).ne'
    unfold mixWeights
    field_simp
    ring

end
end SPLP.RatioScan
