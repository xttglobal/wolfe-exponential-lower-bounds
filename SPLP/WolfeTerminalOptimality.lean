/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexWolfeCertificate
import SPLP.SimplexRunEncoding

namespace SPLP
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem WolfeRun.corral_subset_input {o : E → E} {start : E} {N : ℕ}
    (run : WolfeRun o start N) {S : Set E} (hstart : start ∈ S) (ho : ∀ y, o y ∈ S)
    {m : ℕ} (hm : m ≤ N) : run.corral m ⊆ S := by
  induction m with
  | zero => simpa only [run.initial_corral,Set.singleton_subset_iff] using hstart
  | succ m ih =>
    obtain ⟨_,ν,hν,hdec,p,w,B,u,hp,_,_,_,_,_,_,_,hB,_⟩ := run.step m (by omega)
    rintro x hx
    rw [← hB] at hx
    obtain ⟨i,_,rfl⟩ := hx
    have hi : p i ∈ insert (o (run.point m)) (run.corral m) := hp ▸ Set.mem_range_self i
    rcases hi with hi | hi
    · rw [hi]; exact ho _
    · exact ih (by omega) hi

theorem WolfeRun.point_mem_input_hull {o : E → E} {start : E} {N : ℕ}
    (run : WolfeRun o start N) {S : Set E} (hstart : start ∈ S) (ho : ∀ y, o y ∈ S)
    {m : ℕ} (hm : m ≤ N) : run.point m ∈ convexHull ℝ S := by
  cases m with
  | zero => rw [run.initial]; exact subset_convexHull ℝ S hstart
  | succ m =>
    obtain ⟨_,ν,hν,hdec,p,w,B,u,hp,_,_,_,_,_,_,hminor,_,hu⟩ := run.step m (by omega)
    have hs : (∑ i : B, u i.val) = 1 := by
      simpa only [Finset.sum_coe_sort] using hminor.output_projection.1.1
    have hpoint : (∑ i : B, u i.val • p i.val) = run.point (m+1) := by
      calc
        _ = ∑ i ∈ B, u i • p i := Finset.sum_coe_sort B (fun i => u i • p i)
        _ = _ := hu
    apply mem_convexHull_of_exists_fintype (fun i : B => u i.val) (fun i : B => p i.val)
      (fun i => (hminor.output_projection.2 i.val i.property).le) hs _ hpoint
    intro i
    have hi : p i.val ∈ insert (o (run.point m)) (run.corral m) := hp ▸ Set.mem_range_self i.val
    rcases hi with hi | hi
    · rw [hi]; exact ho _
    · exact run.corral_subset_input hstart ho (by omega) hi

/-- The actual stopping test and linopt property certify the terminal
point over the full input hull, from any valid initial vertex. -/
theorem WolfeRun.terminal_minimum {q : κ → E} {o : E → E} {start : E} {N : ℕ}
    (run : WolfeRun o start N) (ho : IsVertexLinopt q o) (hstart : start ∈ Set.range q) :
    run.point N ∈ convexHull ℝ (Set.range q) ∧
    (∀ v ∈ convexHull ℝ (Set.range q), ‖run.point N‖ ≤ ‖v‖) ∧
    (∀ v ∈ convexHull ℝ (Set.range q), ‖v‖ ≤ ‖run.point N‖ → v = run.point N) := by
  have hc : ∀ v ∈ Set.range q, ‖run.point N‖^2 ≤ inner ℝ v (run.point N) := by
    rintro v ⟨i,rfl⟩
    exact run.terminal.trans ((ho (run.point N)).2 i)
  refine ⟨run.point_mem_input_hull hstart (fun y => (ho y).1) le_rfl,?_,?_⟩
  · intro v hv
    have hh := norm_sq_add_distance_le (history_inner_ge hc v hv)
    nlinarith [sq_nonneg ‖v-run.point N‖,norm_nonneg v,norm_nonneg (run.point N)]
  · exact fun v hv hn => eq_of_history_and_norm_le hc hv hn

namespace Simplex

/-- Every completed run from any vertex has exactly the same explicit
terminal point, without assuming the unproved all-start cycle counts. -/
theorem wolfe_all_starts_terminal (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) (i : Option (Coord k)) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) :
    run.point N = wolfeOptimum k ∧ ‖run.point N‖^2 = a k/(1+a k) ∧
      RunBinaryEncoded run (500000000*(k+1)^9) := by
  have ht := run.terminal_minimum ho (Set.mem_range_self i)
  have he : run.point N = wolfeOptimum k :=
    ((wolfe_optimum_certificate k).2.2.2.2.2.2 (run.point N) ht.1
      (ht.2.1 _ (wolfeOptimum_mem_convexHull k)))
  exact ⟨he,by rw [he]; exact (wolfeOptimum_formula k).2.1,wolfe_run_binary_encoding k ho i run⟩

end Simplex
end
end SPLP
