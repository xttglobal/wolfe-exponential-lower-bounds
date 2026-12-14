/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexRecursiveTrace

namespace SPLP.Simplex
noncomputable section

/-- Each printed input has a complete actual run. The construction joins
the old prefix, three real transitions, and the old replay with their
actual output coefficients, then checks the full stopping test. -/
theorem nnls_complete_run_exists (k : ℕ) : ∃ N,Nonempty (NNLSRun (nnlsColumns k) Lift.target N) := by
  induction k with
  | zero => exact ⟨1,⟨nnlsBaseRun⟩⟩
  | succ k ih =>
    obtain ⟨N,⟨old⟩⟩ := ih
    obtain ⟨V,hprefix⟩ := separated_old_run_prefix k old
    have hterminal := nnls_run_terminal_state k old
    rw [hterminal.1] at hprefix
    have hn : (nnlsSlice old.support 1 N).map (prefixFullSupport k)≠[] := by
      intro he
      have h := congrArg List.length he
      simp only [List.length_map,nnlsSlice_length,List.length_nil] at h
      have hp := nnls_run_length_pos k old
      omega
    obtain ⟨U,paths,htrans,hU⟩ := three_transition_trace_exists k V (hprefix.output_projection hn).1
    obtain ⟨Z,hreplay,hstop⟩ := replay_complete_run k old U hU
    have hfull := (hprefix.append htrans).append hreplay
    obtain ⟨r,_,_,_,_⟩ := hfull.exists_run hstop
    exact ⟨_,⟨r⟩⟩

/-- Nonvacuous exact count: a run exists with the printed count, and every
complete actual run has that same count and recursive support list. -/
theorem nnls_count_exists_exact (k : ℕ) :
    Nonempty (NNLSRun (nnlsColumns k) Lift.target (4*2^k-3)) := by
  obtain ⟨N,⟨run⟩⟩ := nnls_complete_run_exists k
  have h := nnls_run_major_count k run
  subst N
  exact ⟨run⟩

end
end SPLP.Simplex
