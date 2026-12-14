/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarSchedule
import SPLP.CorrectionPathShape

namespace SPLP.Star
noncomputable section
open Counter

/-- Every legal box and star correction have identical complete support
paths, including the support after the sole deletion when one occurs. -/
theorem correction_paths_agree {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {B₀ B₁ : Finset (CycleIndex b m)} {u₀ u₁ : CycleIndex b m → ℝ}
    {path₀ path₁ : List (Finset (CycleIndex b m))}
    (h₀ : CorrectionPath (AffineProjectionOn (enlargedVertices c b m))
      Finset.univ (warmWeights c b m) B₀ u₀ path₀)
    (h₁ : CorrectionPath (AffineProjectionOn (cycleVertices c b m))
      Finset.univ (cycleWarm c b m) B₁ u₁ path₁) :
    B₁ = B₀ ∧ path₁ = path₀ := by
  have grow (hg : corralFamily b (m + 1) = insert (entering b m) (corralFamily b m)) :
      B₁ = B₀ ∧ path₁ = path₀ := by
    obtain ⟨hB₀, hn₀, _⟩ := (counter_minor_grow hc hm hg).2 _ _ _ h₀.to_minor
    obtain ⟨hB₁, hn₁, _⟩ := (star_minor_grow hc hm hg).2 _ _ _ h₁.to_minor
    exact ⟨hB₁.trans hB₀.symm,
      (h₁.eq_singleton_of_length_one hn₁).1.trans (h₀.eq_singleton_of_length_one hn₀).1.symm⟩
  rcases counter_increment hm with ⟨_, _, _, hg⟩ | ⟨ν, hν, hmax, _, hcases⟩
  · exact grow hg
  · rcases hcases with ⟨hactive, _⟩ | ⟨_, _, _, hg⟩
    · let v : {j : Fin (b + 1) // j ∈ corralIndices b m} := ⟨ν, hactive⟩
      obtain ⟨hB₀, hn₀, _⟩ := (counter_minor_replace hc hm v hν hmax).2 _ _ _ h₀.to_minor
      obtain ⟨hB₁, hn₁, _⟩ := (star_minor_replace hc hm v hν hmax).2 _ _ _ h₁.to_minor
      refine ⟨hB₁.trans hB₀.symm, ?_⟩
      rw [h₀.eq_pair_of_length_two hn₀, h₁.eq_pair_of_length_two hn₁, hB₀, hB₁]
    · exact grow hg

/-- Equality of support paths forces equality of the actual deletion sets;
the deletion predicate forbids deleting labels outside the maintained set. -/
theorem correction_deletions_agree {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {D₀ D₁ B₀ B₁ : Finset (CycleIndex b m)}
    {z₀ z₁ u₀ u₁ : CycleIndex b m → ℝ} {θ₀ θ₁ : ℝ}
    {path₀ path₁ : List (Finset (CycleIndex b m))}
    (hz₀ : AffineProjectionOn (enlargedVertices c b m) Finset.univ z₀)
    (hz₁ : AffineProjectionOn (cycleVertices c b m) Finset.univ z₁)
    (hb₀ : ∃ i ∈ Finset.univ, z₀ i ≤ 0) (hb₁ : ∃ i ∈ Finset.univ, z₁ i ≤ 0)
    (hs₀ : MaximalFeasibleStep Finset.univ (warmWeights c b m) z₀ θ₀)
    (hs₁ : MaximalFeasibleStep Finset.univ (cycleWarm c b m) z₁ θ₁)
    (hd₀ : AllowedDeletion Finset.univ (mixWeights (warmWeights c b m) z₀ θ₀) D₀)
    (hd₁ : AllowedDeletion Finset.univ (mixWeights (cycleWarm c b m) z₁ θ₁) D₁)
    (hn₀ : CorrectionPath (AffineProjectionOn (enlargedVertices c b m))
      (Finset.univ \ D₀) (mixWeights (warmWeights c b m) z₀ θ₀) B₀ u₀ path₀)
    (hn₁ : CorrectionPath (AffineProjectionOn (cycleVertices c b m))
      (Finset.univ \ D₁) (mixWeights (cycleWarm c b m) z₁ θ₁) B₁ u₁ path₁) : D₀ = D₁ := by
  have h := (correction_paths_agree hc hm
    (.delete hz₀ hb₀ hs₀ hd₀ hn₀) (.delete hz₁ hb₁ hs₁ hd₁ hn₁)).2
  have ht := (List.cons.inj h).2
  have hh := congrArg List.head? ht
  rw [hn₀.head_support, hn₁.head_support] at hh
  exact hd₀.eq_of_sdiff_eq hd₁ (Option.some.inj hh).symm

end
end SPLP.Star
