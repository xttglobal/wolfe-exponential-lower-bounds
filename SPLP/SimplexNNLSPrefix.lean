/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NNLSCompletion
import SPLP.SimplexNNLSTheorem

namespace SPLP
noncomputable section

theorem nnls_trace_between {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]
    (p : κ → E) (b : E) (S : ℕ → Finset κ) (W : ℕ → κ → ℝ) (P : ℕ → List (Finset κ))
    (N : ℕ) (hstep : ∀ m < N, NNLSMajorStep p b (S m) (W m) (S (m+1)) (W (m+1)) (P m))
    (s n : ℕ) (h : s+n ≤ N) :
    NNLSTrace p b (S s) (W s) (S (s+n)) (W (s+n)) (nnlsSlice S (s+1) n) (nnlsSlice P s n) := by
  induction n generalizing s with
  | zero => simpa only [Nat.add_zero,nnlsSlice] using (NNLSTrace.nil : NNLSTrace p b (S s) (W s) (S s) (W s) [] [])
  | succ n ih =>
    have ht := ih (s+1) (by omega)
    have hh := NNLSTrace.step (hstep s (by omega)) ht
    convert hh using 1 <;> simp only [nnlsSlice,Nat.add_comm,Nat.add_left_comm]

namespace Simplex

theorem nnls_trace_final_mem {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]
    {p : κ → E} {b : E} {A B : Finset κ} {w u : κ → ℝ}
    {supports : List (Finset κ)} {paths : List (List (Finset κ))}
    (run : NNLSTrace p b A w B u supports paths) (hn : supports ≠ []) : B ∈ supports := by
  induction run with
  | nil => exact (hn rfl).elim
  | @step A w B u C v path supports paths major tail ih =>
    by_cases hs : supports = []
    · subst supports; cases tail; exact List.mem_cons_self
    · exact List.mem_cons_of_mem B (ih hs)

/-- Every executed prefix is a prefix of the printed recursive list.
There is no stopping or extendability premise: an actual completion is
constructed using strict descent, finite supports and next-step existence. -/
theorem nnls_trace_prefix (k : ℕ) {B : Finset (Coord k)} {u : Coord k → ℝ}
    {supports : List (Finset (Coord k))} {paths : List (List (Finset (Coord k)))}
    (run : NNLSTrace (nnlsColumns k) Lift.target ∅ 0 B u supports paths) :
    ∃ tail, nnlsSupportList k = supports++tail := by
  obtain ⟨C,v,ts,tp,hrest,hstop⟩ := run.complete_extension (Anchor.empty_projection _ _ _) (by simp)
  exact ⟨ts,(nnls_trace_supports_exact k (run.append hrest) hstop).symm⟩

theorem nnls_trace_prefix_length (k : ℕ) {B : Finset (Coord k)} {u : Coord k → ℝ}
    {supports : List (Finset (Coord k))} {paths : List (List (Finset (Coord k)))}
    (run : NNLSTrace (nnlsColumns k) Lift.target ∅ 0 B u supports paths) :
    supports.length ≤ 4*2^k-3 := by
  obtain ⟨tail,he⟩ := nnls_trace_prefix k run
  have hh := nnlsSupportList_length_add_three k
  rw [he,List.length_append] at hh
  omega

/-- The algorithm stops precisely at the printed count, for arbitrary
executed prefixes and all legal choices, not just for completed runs. -/
theorem nnls_prefix_stopping_iff (k : ℕ) {B : Finset (Coord k)} {u : Coord k → ℝ}
    {supports : List (Finset (Coord k))} {paths : List (List (Finset (Coord k)))}
    (run : NNLSTrace (nnlsColumns k) Lift.target ∅ 0 B u supports paths) :
    (∀ i, 0 ≤ nnlsGradient (nnlsColumns k) Lift.target B u i) ↔ supports.length = 4*2^k-3 := by
  constructor
  · intro hs
    have he := nnls_trace_supports_exact k run hs
    have hl := nnlsSupportList_length_add_three k
    rw [← he] at hl
    omega
  · intro he
    obtain ⟨C,v,ts,tp,hrest,hstop⟩ := run.complete_extension (Anchor.empty_projection _ _ _) (by simp)
    have hfull := nnls_trace_supports_exact k (run.append hrest) hstop
    have hl := nnlsSupportList_length_add_three k
    rw [← hfull,List.length_append] at hl
    have hz : ts = [] := by
      cases ts with
      | nil => rfl
      | cons a ts => simp only [List.length_cons] at hl; omega
    rw [hz] at hrest
    cases hrest
    exact hstop

/-- Strict entering uniqueness at every nonterminal executed prefix,
without a completed-run premise. -/
theorem nnls_prefix_unique_entering (k : ℕ) {B : Finset (Coord k)} {u : Coord k → ℝ}
    {supports : List (Finset (Coord k))} {paths : List (List (Finset (Coord k)))}
    (run : NNLSTrace (nnlsColumns k) Lift.target ∅ 0 B u supports paths)
    (hstop : ¬ ∀ i, 0 ≤ nnlsGradient (nnlsColumns k) Lift.target B u i) :
    ∃ i : Coord k, nnlsGradient (nnlsColumns k) Lift.target B u i < 0 ∧
      ∀ j, j ≠ i → nnlsGradient (nnlsColumns k) Lift.target B u i <
        nnlsGradient (nnlsColumns k) Lift.target B u j := by
  by_cases hn : supports = []
  · subst supports; cases run; exact ⟨none,nnls_zero_unique_entering k⟩
  · have hmem := nnls_trace_final_mem run hn
    obtain ⟨tail,ht⟩ := nnls_trace_prefix k run
    have hB : B ∈ nnlsSupportList k := by rw [ht]; exact List.mem_append_left tail hmem
    obtain ⟨a,ha,_,hd⟩ := nnlsSupportList_price_certificate k B hB
    have hw := (run.completed_state (Anchor.empty_projection _ _ _) (by simp)).1
    have hpoint := Lift.weighted_projection_point_on (vertices k) B a ha
      (nnlsWeight k) (nnlsWeight_pos k) u hw
    change weightedPoint (nnlsColumns k) B u = Lift.spanPoint (weightedPoint (vertices k) B a) at hpoint
    have hg (i : Coord k) : nnlsGradient (nnlsColumns k) Lift.target B u i =
        nnlsPrice k (weightedPoint (vertices k) B a) i := by
      unfold nnlsGradient
      rw [hpoint]
      rfl
    rcases hd with hs | hu
    · exact False.elim (hstop (fun i => by rw [hg]; exact hs i))
    · simpa only [hg] using hu

end Simplex
end
end SPLP
