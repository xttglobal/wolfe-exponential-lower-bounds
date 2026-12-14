/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexTransitionTrace
import SPLP.NNLSTraceRun

namespace SPLP.Simplex
noncomputable section

/-- Every complete actual next-level execution has two complete old
executions, separated by exactly the three proved transition supports. -/
theorem complete_trace_recursive_split (k : ℕ)
    {B : Finset (Coord (k+1))} {U : Coord (k+1) → ℝ}
    {supports : List (Finset (Coord (k+1)))} {paths : List (List (Finset (Coord (k+1))))}
    (run : NNLSTrace (nnlsColumns (k+1)) Lift.target ∅ 0 B U supports paths)
    (stop : ∀ i,0 ≤ nnlsGradient (nnlsColumns (k+1)) Lift.target B U i) :
    ∃ (B₁ B₂ : Finset (Coord k)) (U₁ U₂ : Coord k → ℝ)
      (s₁ s₂ : List (Finset (Coord k))) (p₁ p₂ : List (List (Finset (Coord k)))),
      NNLSTrace (nnlsColumns k) Lift.target ∅ 0 B₁ U₁ s₁ p₁ ∧
      (∀ i,0 ≤ nnlsGradient (nnlsColumns k) Lift.target B₁ U₁ i) ∧
      NNLSTrace (nnlsColumns k) Lift.target ∅ 0 B₂ U₂ s₂ p₂ ∧
      (∀ i,0 ≤ nnlsGradient (nnlsColumns k) Lift.target B₂ U₂ i) ∧
      supports=s₁.map (prefixFullSupport k)++
        [firstFullSupport k,psFullSupport k,replayFullSupport k ∅]++s₂.map (replayFullSupport k) := by
  obtain ⟨r,hB,hU,hs,hps⟩ := run.exists_run stop
  obtain ⟨B₁,U₁,Vm,s₁,p₁,rest,restp,hold,holdstop,hprefix,hrest,hlist,_⟩ :=
    separated_full_run_decomposition k r
  rw [hB,hU] at hrest
  rw [hs] at hlist
  have ht := nnls_trace_terminal_state k hold holdstop
  have hproj := (hprefix.output_projection (by
    intro he
    apply nnls_complete_trace_nonempty k hold holdstop
    exact List.map_eq_nil_iff.mp he)).1
  have hX : prefixFullSupport k B₁=prefixFullSupport k (terminalIndices k) := congrArg _ ht.1
  obtain ⟨V,pFirst,pReset,pLast,replay,replayp,hV,hreplay,hrestlist,_⟩ :=
    three_transition_trace_split k hrest hX hproj stop
  obtain ⟨B₂,U₂,s₂,p₂,_,hreplaylist,_,hold₂,hstop₂⟩ :=
    replay_complete_trace_pullback k hreplay rfl hV stop
  refine ⟨B₁,B₂,U₁,U₂,s₁,s₂,p₁,p₂,hold,holdstop,hold₂,hstop₂,?_⟩
  rw [hlist,hrestlist,hreplaylist]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

def nnlsSupportList : (k : ℕ) → List (Finset (Coord k))
  | 0 => [{none}]
  | k+1 => (nnlsSupportList k).map (prefixFullSupport k)++
      [firstFullSupport k,psFullSupport k,replayFullSupport k ∅]++
      (nnlsSupportList k).map (replayFullSupport k)

/-- The recursive completed-support list is forced for every complete
actual trace, including arbitrary legal minor-deletion choices. -/
theorem nnls_trace_supports_exact (k : ℕ)
    {B : Finset (Coord k)} {U : Coord k → ℝ}
    {supports : List (Finset (Coord k))} {paths : List (List (Finset (Coord k)))}
    (run : NNLSTrace (nnlsColumns k) Lift.target ∅ 0 B U supports paths)
    (stop : ∀ i,0 ≤ nnlsGradient (nnlsColumns k) Lift.target B U i) : supports=nnlsSupportList k := by
  induction k with
  | zero =>
    obtain ⟨r,_,_,hs,_⟩ := run.exists_run stop
    have h := nnls_base_run_exact r
    have hlen : supports.length=1 := h.1
    have hs' : nnlsSlice r.support 1 1=supports := by simpa only [hlen] using hs
    simpa only [nnlsSlice,h.2.1,nnlsSupportList] using hs'.symm
  | succ k ih =>
    obtain ⟨B₁,B₂,U₁,U₂,s₁,s₂,p₁,p₂,h₁,hs₁,h₂,hs₂,he⟩ := complete_trace_recursive_split k run stop
    rw [ih h₁ hs₁,ih h₂ hs₂] at he
    exact he

theorem nnls_run_supports_exact (k : ℕ) {N : ℕ} (run : NNLSRun (nnlsColumns k) Lift.target N) :
    nnlsSlice run.support 1 N=nnlsSupportList k := nnls_trace_supports_exact k run.full_trace run.terminal

theorem nnlsSupportList_length_add_three (k : ℕ) : (nnlsSupportList k).length+3=4*2^k := by
  induction k with
  | zero => norm_num [nnlsSupportList]
  | succ k ih =>
    simp only [nnlsSupportList,List.length_append,List.length_map,List.length_cons,List.length_nil]
    rw [pow_succ]
    omega

/-- The printed exact exponential major-cycle count, derived for every
actual run from its proved support list rather than stipulated in a run
definition or recursive schedule. -/
theorem nnls_run_major_count (k : ℕ) {N : ℕ} (run : NNLSRun (nnlsColumns k) Lift.target N) :
    N=4*2^k-3 := by
  have h := congrArg List.length (nnls_run_supports_exact k run)
  rw [nnlsSlice_length] at h
  have hc := nnlsSupportList_length_add_three k
  omega

end
end SPLP.Simplex
