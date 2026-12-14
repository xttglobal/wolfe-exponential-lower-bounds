/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFixedWordOracle

namespace SPLP.Window
noncomputable section
open scoped Classical

theorem word_pullback_value {c : ℝ} {q n k : ℕ} (hk : q + n = k) (hq : 0 < q)
    (τ : ℕ → Bool) (F : Rows (Fin n))
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (hw : RespectsWord c k τ o) :
    pullbackOracle (fixedCoordinates q n k hk) o (point (prefixWidths c q) (windowWidths c q n) F) =
      anchor - enteringColumn (prefixWidths c q) (windowWidths c q n) (fixedSupport F (fun i => τ (q + i.val))) := by
  apply (fixedCoordinates q n k hk).injective
  simp only [pullbackOracle, LinearIsometryEquiv.apply_symm_apply]
  rw [fixed_entering_vertex]
  exact hw q n hk hq F

theorem word_major_replace {c : ℝ} (hc : 10 ≤ c) {q n k : ℕ} (hk : q + n = k) (hq : 0 < q)
    (τ : ℕ → Bool) (F : Rows (Fin n)) (ν : Fin n)
    (hν : ν ∈ fixedSupport F (fun i => τ (q + i.val)))
    (hm : ∀ j ∈ fixedSupport F (fun i => τ (q + i.val)), j ≤ ν)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (hw : RespectsWord c k τ o)
    {C C' : Set (EuclideanSpace ℝ (Fin k))} {y y' : EuclideanSpace ℝ (Fin k)} {m : ℕ}
    (hs : Represents c q n k hk F C y) (run : WolfeMajorCycle o C y C' y' m) :
    m = 2 ∧ Represents c q n k hk (F.replace (fixedSupport F (fun i => τ (q + i.val))) ν hν hm) C' y' := by
  have hr := run
  rw [hs.1, hs.2] at hr
  obtain ⟨D, z, hlocal, hD, hz⟩ := fixed_major_pullback q n k hk o _ _ hr
  have ha := fixedSupport_admissible F (fun i => τ (q + i.val))
  have hg : gammaSum F (fixedSupport F (fun i => τ (q + i.val))) ≤ 0 := Finset.sum_nonpos ha.1
  have hi := exponential_major_replace_iff hc hq n F _ ν hg hν hm _
    (word_pullback_value hk hq τ F hw) D z m
  obtain ⟨hm', hset, hpoint⟩ := hi.mp hlocal
  exact ⟨hm', by rw [hD, hset], by rw [hz, hpoint]⟩

theorem word_major_grow {c : ℝ} (hc : 10 ≤ c) (r n k : ℕ)
    (hk : (r + 1) + n = k) (hk' : r + (n + 1) = k) (τ : ℕ → Bool) (F : Rows (Fin n))
    (he : fixedSupport F (fun i => τ (r + 1 + i.val)) = ∅)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (hw : RespectsWord c k τ o)
    {C C' : Set (EuclideanSpace ℝ (Fin k))} {y y' : EuclideanSpace ℝ (Fin k)} {m : ℕ}
    (hs : Represents c (r + 1) n k hk F C y) (run : WolfeMajorCycle o C y C' y' m) :
    m = 1 ∧ Represents c r (n + 1) k hk' F.grow C' y' := by
  have hr := run
  rw [hs.1, hs.2] at hr
  obtain ⟨D, z, hlocal, hD, hz⟩ := fixed_major_pullback (r + 1) n k hk o _ _ hr
  have hv := word_pullback_value hk (by omega) τ F hw
  rw [he] at hv
  obtain ⟨hm, hset, hpoint⟩ := (exponential_major_grow_iff hc (by omega) n F _ hv D z m).mp hlocal
  refine ⟨hm, ?_, ?_⟩
  · rw [hD, hset]
    exact fixed_growth_family c r n k hk hk' F
  · rw [hz, hpoint]
    exact exponential_growth_fixed_point hc r n k hk hk' F

theorem represented_run_before_terminal {c : ℝ} (hc : 10 ≤ c) {q n k : ℕ}
    (hk : q + n = k) (hq : 0 < q) (F : Rows (Fin n))
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (ho : IsVertexLinopt (boxVertices c k) o)
    {N : ℕ} (run : WolfeRun o (boxVertices c k ∅) N) (a : ℕ) (ha : a ≤ N)
    (hs : Represents c q n k hk F (run.corral a) (run.point a)) : a < N := by
  by_contra hn
  have he : a = N := by omega
  subst a
  have ht := run.terminal
  rw [hs.2] at ht
  have hzero := (fixed_window_stopping_iff hc q n k hk F ho).mp ht
  omega

end
end SPLP.Window
