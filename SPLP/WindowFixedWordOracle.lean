/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowNaturalPhase
import SPLP.WindowUniqueSuccessor

namespace SPLP.Window
noncomputable section
open scoped Classical

def priceSupport {α : Type} [Fintype α] (τ : α → Bool) (y : EuclideanSpace ℝ α) : Finset α :=
  Finset.univ.filter (fun i => 0 < y i ∨ (y i = 0 ∧ τ i = true))

/-- Literal coordinatewise vertex linopt, with a fixed choice at zero. -/
def fixedTieOracle (c : ℝ) (k : ℕ) (τ : ℕ → Bool)
    (y : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  boxVertices c k (priceSupport (fun i => τ i.val) y)

theorem fixedTieOracle_linopt {c : ℝ} (hc : 10 ≤ c) (k : ℕ) (τ : ℕ → Bool) :
    IsVertexLinopt (boxVertices c k) (fixedTieOracle c k τ) := by
  intro y
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hwidth (i : Fin k) : 0 < Counter.width c (i.val + 1) := by
    change 0 < 1 + c ^ (i.val + 1)
    have hpos : 0 < c := by linarith
    positivity
  apply (cube_optimal_iff _ hwidth y _).mpr
  constructor
  · intro i hi
    have hh : 0 < y i ∨ (y i = 0 ∧ τ i.val = true) := by simpa [priceSupport] using hi
    rcases hh with hh | ⟨hh, _⟩
    · exact hh.le
    · exact hh.symm.le
  · intro i hi
    by_contra hh
    exact hi (by simp [priceSupport, lt_of_not_ge hh])

theorem priceSupport_fixed_coordinates (q n k : ℕ) (hk : q + n = k) (τ : ℕ → Bool)
    (y : EuclideanSpace ℝ (Fin q ⊕ Fin n)) :
    priceSupport (fun i : Fin k => τ i.val) (fixedCoordinates q n k hk y) =
      (priceSupport (fun i => τ (fixedEquiv q n k hk i).val) y).image (fixedEquiv q n k hk) := by
  ext i
  obtain ⟨j, rfl⟩ := (fixedEquiv q n k hk).surjective i
  simp [priceSupport, fixedCoordinates, coordinateMap_apply]

theorem fixedTieOracle_window {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n k : ℕ) (hk : q + n = k) (τ : ℕ → Bool) (F : Rows (Fin n)) :
    fixedTieOracle c k τ (fixedCoordinates q n k hk (point (prefixWidths c q) (windowWidths c q n) F)) =
      boxVertices c k (fullSupport q n k hk (fixedSupport F (fun i => τ (q + i.val)))) := by
  rw [fixedTieOracle, priceSupport_fixed_coordinates]
  apply congrArg (boxVertices c k)
  unfold fullSupport
  apply congrArg (fun S : Finset (Fin q ⊕ Fin n) => S.image (fixedEquiv q n k hk))
  ext i
  cases i with
  | inl i =>
    have hp := exponential_prefix_positive hc q n F i
    have hpos : 0 < point (prefixWidths c q) (windowWidths c q n) F (Sum.inl i) := by linarith
    simp [priceSupport, enteringSupport, hpos]
  | inr i =>
    have hs := exponential_window_signs hc hq n F i
    have hp : 0 < point (prefixWidths c q) (windowWidths c q n) F (Sum.inr i) ↔ F.gamma i < 0 := by
      simpa only [not_le] using not_congr hs.2
    have hz : point (prefixWidths c q) (windowWidths c q n) F (Sum.inr i) = 0 ↔ F.gamma i = 0 := by
      constructor
      · intro h
        exact le_antisymm (hs.1.mp h.symm.le) (hs.2.mp h.le)
      · intro h
        exact le_antisymm (hs.2.mpr h.symm.le) (hs.1.mpr h.le)
    simp [priceSupport, enteringSupport, fixedSupport, hp, hz, fixedEquiv]

/-- An oracle's exact behavior on every nonterminal window. The explicit
fixed-tie linopt satisfies this; other implementations may reuse the same
execution theorem by proving this concrete pointwise equality. -/
def RespectsWord (c : ℝ) (k : ℕ) (τ : ℕ → Bool)
    (o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) : Prop :=
  ∀ (q n : ℕ) (hk : q + n = k), 0 < q → ∀ F : Rows (Fin n),
    o (fixedCoordinates q n k hk (point (prefixWidths c q) (windowWidths c q n) F)) =
      boxVertices c k (fullSupport q n k hk (fixedSupport F (fun i => τ (q + i.val))))

theorem fixedTieOracle_respects {c : ℝ} (hc : 10 ≤ c) (k : ℕ) (τ : ℕ → Bool) :
    RespectsWord c k τ (fixedTieOracle c k τ) :=
  fun _ n hk hq F => fixedTieOracle_window hc hq n k hk τ F

end
end SPLP.Window
