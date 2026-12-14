/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowGraphCoordinates
import SPLP.FiniteTwoLevelCoinTail
import Mathlib.Data.Nat.Choose.Basic

namespace SPLP.Window.GraphComparison
noncomputable section
open scoped Classical

/-- Count outgoing potential edges by their source. -/
theorem phase_potential_degree (n : ℕ) (B : Fin n → Bool) :
    (∑ e : Edge n, (B e.val.1).toNat) =
      ∑ i : Fin n, (n - 1 - i.val) * (B i).toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (edgeEquiv n).symm.sum_comp, Fintype.sum_sum_type]
    change (∑ e : Edge n, (B e.val.1.castSucc).toNat) +
      (∑ i : Fin n, (B i.castSucc).toNat) = _
    rw [ih (fun i => B i.castSucc)]
    have hr : (∑ i : Fin (n + 1), (n + 1 - 1 - i.val) * (B i).toNat) =
        ∑ i : Fin n, (n - i.val) * (B i.castSucc).toNat := by
      rw [Fin.sum_univ_castSucc]
      simp
    rw [hr, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi : n - i.val = (n - 1 - i.val) + 1 := by omega
    rw [hi, Nat.add_mul, one_mul]

theorem edge_card (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fintype.card_congr (edgeEquiv n), Fintype.card_sum, ih,
      Fintype.card_fin, Nat.choose_succ_succ]
    simp [Nat.add_comm]

theorem phase_degree_total (n : ℕ) :
    (∑ i : Fin n, (n - 1 - i.val)) = n.choose 2 := by
  simpa [edge_card] using (phase_potential_degree n (fun _ => true)).symm

end
end SPLP.Window.GraphComparison
