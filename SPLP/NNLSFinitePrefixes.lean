/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NNLSDescent
import SPLP.AnchorRunPullback
import Mathlib.Data.Fintype.Powerset

namespace SPLP
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]

/-- Strict objective order throughout an arbitrary executed prefix. -/
theorem nnls_prefix_norm_lt (p : κ → E) (b : E) (S : ℕ → Finset κ) (W : ℕ → κ → ℝ)
    (P : ℕ → List (Finset κ)) (N : ℕ)
    (hproj : ∀ m ≤ N, LeastSquaresProjectionOn p b (S m) (W m))
    (hpos : ∀ m ≤ N, ∀ i ∈ S m, 0 < W m i)
    (hstep : ∀ m < N, NNLSMajorStep p b (S m) (W m) (S (m+1)) (W (m+1)) (P m))
    (a c : ℕ) (hac : a < c) (hc : c ≤ N) :
    ‖weightedPoint p (S c) (W c)-b‖ < ‖weightedPoint p (S a) (W a)-b‖ := by
  induction c with
  | zero => omega
  | succ c ih =>
    have hs := (hstep c (by omega)).norm_lt (hproj c (by omega)) (hpos c (by omega))
    by_cases he : a=c
    · subst a; exact hs
    · exact hs.trans (ih (by omega) (by omega))

/-- A stable support cannot recur: its least-squares minimum has a fixed
objective value, whereas each executed major step strictly decreases it. -/
theorem nnls_prefix_support_injective (p : κ → E) (b : E) (S : ℕ → Finset κ) (W : ℕ → κ → ℝ)
    (P : ℕ → List (Finset κ)) (N : ℕ)
    (hproj : ∀ m ≤ N, LeastSquaresProjectionOn p b (S m) (W m))
    (hpos : ∀ m ≤ N, ∀ i ∈ S m, 0 < W m i)
    (hstep : ∀ m < N, NNLSMajorStep p b (S m) (W m) (S (m+1)) (W (m+1)) (P m)) :
    Function.Injective (fun m : Fin (N+1) => S m.val) := by
  intro a c he
  apply Fin.ext
  by_contra hne
  have hlt (a c : Fin (N+1)) (hac : a.val < c.val) (he : S a.val = S c.val) : False := by
    have hs := nnls_prefix_norm_lt p b S W P N hproj hpos hstep a.val c.val hac (by omega)
    have hmin := hproj a.val (by omega) (W c.val)
    rw [he] at hmin
    rw [he] at hs
    exact not_lt_of_ge hmin hs
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt a c h he
  · exact hlt c a h he.symm

/-- Every actual prefix is finite with fewer than `2^card κ` updates.
No terminal test or existence of a completed run is assumed. -/
theorem nnls_prefix_length_bound [Fintype κ] (p : κ → E) (b : E)
    (S : ℕ → Finset κ) (W : ℕ → κ → ℝ) (P : ℕ → List (Finset κ)) (N : ℕ)
    (hproj : ∀ m ≤ N, LeastSquaresProjectionOn p b (S m) (W m))
    (hpos : ∀ m ≤ N, ∀ i ∈ S m, 0 < W m i)
    (hstep : ∀ m < N, NNLSMajorStep p b (S m) (W m) (S (m+1)) (W (m+1)) (P m)) :
    N < 2^Fintype.card κ := by
  have h := Fintype.card_le_of_injective _ (nnls_prefix_support_injective p b S W P N hproj hpos hstep)
  rw [Fintype.card_fin,Fintype.card_finset] at h
  omega

/-- Infinite sequences of legal improving updates from zero do not
exist, irrespective of entering ties or allowed zero-deletion choices. -/
theorem nnls_no_infinite_execution [Fintype κ] (p : κ → E) (b : E)
    (S : ℕ → Finset κ) (W : ℕ → κ → ℝ) (P : ℕ → List (Finset κ))
    (hS : S 0 = ∅) (hW : W 0 = 0) :
    ¬ (∀ m, NNLSMajorStep p b (S m) (W m) (S (m+1)) (W (m+1)) (P m)) := by
  intro hstep
  have hs (m : ℕ) : LeastSquaresProjectionOn p b (S m) (W m) ∧ ∀ i ∈ S m, 0 < W m i := by
    cases m with
    | zero => rw [hS,hW]; exact ⟨Anchor.empty_projection p b 0,by simp⟩
    | succ m => exact (hstep m).output_projection
  have h := nnls_prefix_length_bound p b S W P (2^Fintype.card κ)
    (fun m _ => (hs m).1) (fun m _ => (hs m).2) (fun m _ => hstep m)
  exact (lt_irrefl _ h)

namespace Anchor
variable [Fintype κ]

/-- Finite-prefix termination bound for the actual Wolfe interface,
obtained by pulling back only the executed prefix, with no stopping premise. -/
theorem wolfe_prefix_length_bound {p : κ → E} {b : E} (hp : LinearIndependent ℝ p)
    {R L : ℝ} (hL : 0 ≤ L) (hR : R = 2*(1+Fintype.card κ*L))
    (hproj : ∀ A z, LeastSquaresProjectionOn p b A z → ∀ i ∈ A, |z i| ≤ L)
    {oracle : E → E} (horacle : IsVertexLinopt (vertices p b R) oracle)
    {N : ℕ} (run : WolfePrefix oracle (-b) N) : N < 2^Fintype.card κ := by
  obtain ⟨S,W,P,_,_,hstep,hs,_⟩ := run_prefix hp hL hR hproj horacle run N le_rfl
  exact nnls_prefix_length_bound p b S W P N (fun m hm => (hs m hm).1)
    (fun m hm => (hs m hm).2.1) hstep

end Anchor
end
end SPLP
