/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BinaryFractionBounds

namespace SPLP.Encoding
noncomputable section

theorem FractionBound.sum_two_pow {κ : Type} (S : Finset κ) {x : κ → ℝ} {A : ℕ}
    (hx : ∀ i ∈ S, FractionBound (x i) (2^A)) :
    FractionBound (∑ i ∈ S, x i) (2^(S.card*(A+1))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using FractionBound.nat_two_pow 0 0 (by norm_num)
  | @insert i S hi ih =>
    have hs := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
    have hh := (hx i (Finset.mem_insert_self _ _)).add_two_pow hs
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    convert hh using 1
    congr 1
    ring

end
end SPLP.Encoding
