/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowDeferredScan

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem forall₂_ofFn_pointwise {α β : Type} (R : α → β → Prop) (k : ℕ)
    (f : Fin k → α) (g : Fin k → β) (h : ∀ i, R (f i) (g i)) :
    List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

theorem blockWords_marked_flip {depth n : ℕ} (w : BlockCoinIndex depth n → Bool)
    (r : Fin n) (t : Fin (depth + 1)) :
    List.Forall₂ (HiddenWordEq r)
      (blockWords (FiniteCoins.flipAt w (t, false, r.castSucc))) (blockWords w) := by
  apply forall₂_ofFn_pointwise
  intro i p hp
  apply FiniteCoins.flipAt_other
  intro he
  exact hp (congrArg Prod.snd he)

theorem deferredHistory_marked_flip {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (hz : F.gamma r.castSucc = 0) (w : BlockCoinIndex depth n → Bool) (t : Fin (depth + 1)) :
    (deferredScan r F (blockWords (FiniteCoins.flipAt w (t, false, r.castSucc)))).history =
      (deferredScan r F (blockWords w)).history :=
  (deferredScan_replay (blockWords_marked_flip w r t) ⟨fun _ => rfl, rfl⟩ hz).1

theorem lowerDrivingTape_marked_flip {depth n : ℕ} (w : BlockCoinIndex depth n → Bool)
    (r : Fin n) (t : Fin (depth + 1)) :
    lowerDrivingTape (FiniteCoins.flipAt w (t, false, r.castSucc)) = lowerDrivingTape w := by
  unfold lowerDrivingTape
  congr 1
  funext i j
  apply FiniteCoins.flipAt_other
  intro he
  have hh := congrArg (fun p : BlockCoinIndex depth n => p.2.1) he
  change true = false at hh
  cases hh

theorem initialTop_marked_flip {depth n : ℕ} (w : BlockCoinIndex depth n → Bool)
    (r : Fin n) (t : Fin (depth + 1)) :
    FiniteCoins.flipAt w (t, false, r.castSucc) (initialTopIndex depth n) = w (initialTopIndex depth n) := by
  apply FiniteCoins.flipAt_other
  intro he
  have hh := congrArg (fun p : BlockCoinIndex depth n => p.2.2) he
  change Fin.last n = r.castSucc at hh
  exact (Fin.castSucc_ne_last r).symm hh

end
end SPLP.Window.Fresh
