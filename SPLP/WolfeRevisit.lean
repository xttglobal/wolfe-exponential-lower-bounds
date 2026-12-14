/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeTerminalOptimality

namespace SPLP
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem WolfeRun.point_mem_corral_affineSpan {o : E → E} {start : E} {N : ℕ}
    (run : WolfeRun o start N) {m : ℕ} (hm : m ≤ N) :
    run.point m ∈ affineSpan ℝ (run.corral m) := by
  cases m with
  | zero => rw [run.initial, run.initial_corral]; simp
  | succ m =>
    obtain ⟨_,ι,hι,hdec,p,w,B,u,_,_,_,_,_,_,_,hc,hB,hu⟩ := run.step m (by omega)
    rw [← hB, ← hu]
    exact weightedPoint_mem_affineSpan hc.output_projection.1.1

/-- An improving oracle output cannot already be in the completed corral. -/
theorem WolfeRun.entering_not_in_corral {o : E → E} {start : E} {N : ℕ}
    (run : WolfeRun o start N) {m : ℕ} (hm : m < N) :
    o (run.point m) ∉ run.corral m := by
  intro hv
  have he := affine_minimum_inner _ (run.point_mem_corral_affineSpan hm.le)
    (run.affine_minimum hm.le) _ (mem_affineSpan ℝ hv)
  have hi := (run.step m hm).1
  linarith

/-- More improving calls than input labels force a repeated entering vertex
which is absent from the later completed corral. It was generated earlier
and removed before this reinsertion. No counter-specific path is assumed. -/
theorem WolfeRun.revisits_of_card_lt {κ : Type} [Fintype κ] {q : κ → E}
    {o : E → E} {start : E} {N : ℕ} (run : WolfeRun o start N)
    (ho : IsVertexLinopt q o) (hN : Fintype.card κ < N) :
    ∃ m n : ℕ, m < n ∧ n < N ∧ o (run.point m) = o (run.point n) ∧
      o (run.point n) ∉ run.corral n := by
  choose label hl using (fun t : Fin N => (ho (run.point t.val)).1)
  have hn : ¬Function.Injective label := Fintype.not_injective_of_card_lt label (by simpa using hN)
  obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hn
  have hv : o (run.point a.val) = o (run.point b.val) :=
    (hl a).symm.trans ((congrArg q hab).trans (hl b))
  have hval : a.val ≠ b.val := fun he => hne (Fin.ext he)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · exact ⟨a.val,b.val,hlt,b.isLt,hv,run.entering_not_in_corral b.isLt⟩
  · exact ⟨b.val,a.val,hgt,a.isLt,hv.symm,run.entering_not_in_corral a.isLt⟩

end
end SPLP
