/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NegativePairMajor

namespace SPLP.NegativePair
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem point_comm {x y : E} (h : inner ℝ x y<0) : point x y=point y x := by
  have hr : inner ℝ y x<0 := by rwa [real_inner_comm]
  obtain ⟨ι,hι,p,w,_,_,_,_,_,hx,hminx,_⟩ := corral h
  have hc := corral hr
  rw [Set.pair_comm y x] at hc
  obtain ⟨κ,hκ,q,u,_,_,_,_,_,_,_,huniquey⟩ := hc
  exact huniquey _ hx (hminx _ (by
    obtain ⟨_,_,_,_,_,_,_,_,_,hy,_,_⟩ := corral hr
    simpa only [Set.pair_comm y x] using hy))

end
end SPLP.NegativePair
