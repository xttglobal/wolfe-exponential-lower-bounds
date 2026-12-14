/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.VertexLinopt

namespace SPLP.PriceScan
noncomputable section
variable {κ : Type}

/-- Scan a materialized price table. The subtraction is the one recorded
in the trace; signs and finite-table reads require no rational arithmetic. -/
def next (price : κ → ℝ) (best candidate : κ) : κ :=
  if price candidate-price best < 0 then candidate else best

def execute (price : κ → ℝ) : κ → List κ → κ
  | best, [] => best
  | best, candidate::rest => execute price (next price best candidate) rest

def trace (price : κ → ℝ) : κ → List κ → List ℝ
  | _, [] => []
  | best, candidate::rest =>
      (price candidate-price best)::trace price (next price best candidate) rest

theorem next_spec (price : κ → ℝ) (best candidate : κ) :
    (next price best candidate=best ∨ next price best candidate=candidate) ∧
    price (next price best candidate) ≤ price best ∧
    price (next price best candidate) ≤ price candidate := by
  unfold next
  split_ifs with h <;> constructor
  · exact Or.inr rfl
  · constructor <;> linarith
  · exact Or.inl rfl
  · constructor <;> linarith

theorem execute_spec (price : κ → ℝ) (best : κ) (candidates : List κ) :
    execute price best candidates ∈ best::candidates ∧
    price (execute price best candidates) ≤ price best ∧
    ∀ j ∈ candidates, price (execute price best candidates) ≤ price j := by
  induction candidates generalizing best with
  | nil => simp [execute]
  | cons candidate rest ih =>
    obtain ⟨hmem,hbest,hle⟩ := ih (next price best candidate)
    obtain ⟨hnext,hleft,hright⟩ := next_spec price best candidate
    refine ⟨?_,hbest.trans hleft,?_⟩
    · change execute price (next price best candidate) rest ∈ best::candidate::rest
      rcases List.mem_cons.mp hmem with he | he
      · rcases hnext with hn | hn
        · exact List.mem_cons.mpr (Or.inl (he.trans hn))
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl (he.trans hn)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hbest.trans hright
      · exact hle j hj

theorem trace_length (price : κ → ℝ) (best : κ) (candidates : List κ) :
    (trace price best candidates).length=candidates.length := by
  induction candidates generalizing best with
  | nil => rfl
  | cons candidate rest ih => simp only [trace,List.length_cons,ih]

theorem trace_register (price : κ → ℝ) (best : κ) (candidates : List κ)
    {x : ℝ} (hx : x ∈ trace price best candidates) :
    ∃ i j, x=price i-price j := by
  induction candidates generalizing best with
  | nil => simp [trace] at hx
  | cons candidate rest ih =>
    rcases List.mem_cons.mp hx with hx | hx
    · exact ⟨candidate,best,hx⟩
    · exact ih _ hx

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype κ]

def oracle (q : κ → E) (first : κ) (y : E) : E :=
  q (execute (fun j => inner ℝ (q j) y) first Finset.univ.toList)

/-- A genuine finite scan implements linopt; no minimizer is supplied as
an assumption and no optimization-oracle call is hidden in the definition. -/
theorem oracle_spec (q : κ → E) (first : κ) : IsVertexLinopt q (oracle q first) := by
  intro y
  refine ⟨Set.mem_range_self _,?_⟩
  intro j
  exact (execute_spec (fun l => inner ℝ (q l) y) first Finset.univ.toList).2.2 j
    (by simp)

end
end SPLP.PriceScan
