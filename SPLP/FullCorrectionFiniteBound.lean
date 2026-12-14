/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FullCorrection
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! The unnumbered finite-vertex upper bound for permanent-memory correction.
Exact minimization supplies the history inequalities; freshness is proved,
not assumed. Every finite improving prefix has at most `V.card - 1` calls.
-/
namespace SPLP.FullCorrection
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Necessity of the first-order certificate for the actual hull minimum. -/
theorem certificate_of_minimum {H : Set E} {y : E}
    (hy : y ∈ convexHull ℝ H)
    (hmin : ∀ z ∈ convexHull ℝ H, ‖y‖ ≤ ‖z‖) :
    ∀ v ∈ H, ‖y‖ ^ 2 ≤ inner ℝ v y := by
  letI : Nonempty (convexHull ℝ H) := ⟨⟨y,hy⟩⟩
  have hi : ‖(0 : E) - y‖ = ⨅ w : convexHull ℝ H, ‖(0 : E) - w.val‖ := by
    simp only [zero_sub, norm_neg]
    apply le_antisymm
    · exact le_ciInf (fun w => hmin w.val w.property)
    · have hb : BddBelow (Set.range (fun w : convexHull ℝ H => ‖w.val‖)) :=
        ⟨(0 : ℝ), by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩
      exact ciInf_le hb ⟨y,hy⟩
  intro v hv
  have h := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ H) hy).mp hi
    v (subset_convexHull ℝ H hv)
  simp only [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
  rw [real_inner_comm] at h
  linarith

variable [DecidableEq E]

/-- A finite improving prefix of permanent-memory exact correction.
The entering atom may be any improving member of `V`; in particular this
includes every vertex-valued linear minimization oracle and tie resolution.
The correction is literal norm minimization on the entire generated hull.
-/
structure Prefix (V : Finset E) (N : ℕ) where
  point : ℕ → E
  history : ℕ → Finset E
  entering : ℕ → E
  start_mem : point 0 ∈ V
  initial : history 0 = {point 0}
  entered : ∀ m < N, entering m ∈ V
  enlarge : ∀ m < N, history (m+1) = insert (entering m) (history m)
  correct : ∀ m ≤ N, point m ∈ convexHull ℝ (history m : Set E) ∧
    ∀ z ∈ convexHull ℝ (history m : Set E), ‖point m‖ ≤ ‖z‖
  improving : ∀ m < N, inner ℝ (entering m) (point m) < ‖point m‖ ^ 2

namespace Prefix
variable {V : Finset E} {N : ℕ} (run : Prefix V N)

theorem entering_new {m : ℕ} (hm : m < N) : run.entering m ∉ run.history m := by
  have hc := run.correct m hm.le
  exact SPLP.improving_vertex_new (certificate_of_minimum hc.1 hc.2) (run.improving m hm)

theorem history_card : ∀ m ≤ N, (run.history m).card = m+1 := by
  intro m
  induction m with
  | zero => intro _; simp [run.initial]
  | succ m ih =>
      intro hm
      rw [run.enlarge m (by omega), Finset.card_insert_of_notMem (run.entering_new (by omega)),
        ih (by omega)]

theorem history_subset : ∀ m ≤ N, run.history m ⊆ V := by
  intro m
  induction m with
  | zero => intro _; simpa [run.initial] using run.start_mem
  | succ m ih =>
      intro hm
      rw [run.enlarge m (by omega)]
      exact Finset.insert_subset (run.entered m (by omega)) (ih (by omega))

include run in
/-- Initialization and any final nonimproving certification call are excluded. -/
theorem improving_calls_le : N ≤ V.card - 1 := by
  have h := Finset.card_le_card (run.history_subset N le_rfl)
  rw [run.history_card N le_rfl] at h
  omega

end Prefix

/-- Arbitrarily long improving executions on a fixed finite atom set are impossible. -/
theorem not_arbitrarily_long (V : Finset E) : ¬∀ N, Nonempty (Prefix V N) := by
  intro h
  obtain ⟨run⟩ := h V.card
  have hcard := run.history_card V.card le_rfl
  have hsubset := Finset.card_le_card (run.history_subset V.card le_rfl)
  omega

end SPLP.FullCorrection
