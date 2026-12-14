/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowDescent

namespace SPLP.Window
noncomputable section
open scoped Classical

instance rowsFinite {κ : Type} [Fintype κ] [LinearOrder κ] : Finite (Rows κ) := by
  apply Finite.of_injective (fun F : Rows κ => F.row)
  rintro ⟨a, ha, hla⟩ ⟨b, hb, hlb⟩ he
  dsimp at he
  cases he
  rfl

/-- A finite code for all literal windows, with no enumeration of vertices
or numerical norm certificates. Proof fields only assert q+n=k. -/
def StateCode (k : ℕ) := Σ q : Fin (k + 1), Σ n : Fin (k + 1),
  {F : Rows (Fin n.val) // q.val + n.val = k}

instance stateCodeFintype (k : ℕ) : Fintype (StateCode k) := by
  unfold StateCode
  exact Fintype.ofFinite _

def codePoint (c : ℝ) (k : ℕ) (s : StateCode k) : EuclideanSpace ℝ (Fin k) :=
  fixedCoordinates s.1.val s.2.1.val k s.2.2.property
    (point (prefixWidths c s.1.val) (windowWidths c s.1.val s.2.1.val) s.2.2.val)

theorem window_has_code {c : ℝ} {k : ℕ} {C : Set (EuclideanSpace ℝ (Fin k))}
    {y : EuclideanSpace ℝ (Fin k)} (h : IsWindowState c k C y) :
    ∃ s : StateCode k, codePoint c k s = y := by
  obtain ⟨q, n, hk, F, _, hy⟩ := h
  exact ⟨⟨⟨q, by omega⟩, ⟨n, by omega⟩, ⟨F, hk⟩⟩, hy.symm⟩

theorem prefix_norm_lt {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (ho : IsVertexLinopt (boxVertices c k) o)
    {N : ℕ} (run : WolfePrefix o (boxVertices c k ∅) N) (a b : ℕ) (hab : a < b) (hb : b ≤ N) :
    ‖run.point b‖ < ‖run.point a‖ := by
  have hs := (prefix_window_invariant hc k ho run).1
  induction b with
  | zero => omega
  | succ b ih =>
    have ht := window_major_norm_lt hc k ho (hs b (by omega)) (run.step b (by omega))
    by_cases he : a = b
    · subst a
      exact ht
    · exact ht.trans (ih (by omega) (by omega))

theorem prefix_length_bound {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (ho : IsVertexLinopt (boxVertices c k) o)
    {N : ℕ} (run : WolfePrefix o (boxVertices c k ∅) N) : N < Fintype.card (StateCode k) := by
  have hs := (prefix_window_invariant hc k ho run).1
  choose encode hencode using fun t : Fin (N + 1) => window_has_code (hs t.val (by omega))
  have hinj : Function.Injective encode := by
    intro a b he
    have hp : run.point a.val = run.point b.val := by rw [← hencode a, ← hencode b, he]
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hab | hba
    · have ht := prefix_norm_lt hc k ho run a.val b.val hab (by omega)
      rw [hp] at ht
      exact (lt_irrefl _ ht)
    · have ht := prefix_norm_lt hc k ho run b.val a.val hba (by omega)
      rw [hp] at ht
      exact (lt_irrefl _ ht)
  have hh := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_fin] at hh
  omega

theorem no_infinite_execution {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (ho : IsVertexLinopt (boxVertices c k) o)
    (y : ℕ → EuclideanSpace ℝ (Fin k)) (C : ℕ → Set (EuclideanSpace ℝ (Fin k))) (m : ℕ → ℕ)
    (hy : y 0 = boxVertices c k ∅) (hC : C 0 = {boxVertices c k ∅}) :
    ¬ (∀ t, WolfeMajorCycle o (C t) (y t) (C (t + 1)) (y (t + 1)) (m t)) := by
  intro hstep
  let run : WolfePrefix o (boxVertices c k ∅) (Fintype.card (StateCode k)) :=
    ⟨y, C, m, hy, hC, fun t _ => hstep t⟩
  exact (lt_irrefl _ (prefix_length_bound hc k ho run))

end
end SPLP.Window
