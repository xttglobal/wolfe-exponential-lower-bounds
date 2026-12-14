/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FinitePriceScan

namespace SPLP.PriceScan
noncomputable section
variable {κ : Type}

/-- A trace subtraction uses only supplied candidate labels or the initial
incumbent. This matters when prices are defined by divisions valid only on
the candidate set. -/
theorem trace_register_supported (price : κ → ℝ) (best : κ) (candidates : List κ)
    {x : ℝ} (hx : x ∈ trace price best candidates) :
    ∃ i ∈ best::candidates, ∃ j ∈ best::candidates, x=price i-price j := by
  induction candidates generalizing best with
  | nil => simp [trace] at hx
  | cons candidate rest ih =>
    have hsub : ∀ j ∈ next price best candidate::rest, j ∈ best::candidate::rest := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rcases (next_spec price best candidate).1 with he | he
        · rw [he];simp
        · rw [he];simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)
    rcases List.mem_cons.mp hx with hx | hx
    · exact ⟨candidate,by simp,best,by simp,hx⟩
    · obtain ⟨i,hi,j,hj,he⟩ := ih _ hx
      exact ⟨i,hsub i hi,j,hsub j hj,he⟩

end
end SPLP.PriceScan
