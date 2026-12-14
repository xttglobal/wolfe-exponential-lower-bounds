/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeAffineTransfer
import SPLP.RunScalars

namespace SPLP
noncomputable section

namespace AffineNormTransfer
variable {E F κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [DecidableEq κ]

theorem minorStage_map (T : AffineNormTransfer E F) {p : κ → E}
    {A B C : Finset κ} {w u v : κ → ℝ} {n : ℕ}
    (h : MinorStage p A w B u n C v) : MinorStage (T.map ∘ p) A w B u n C v := by
  induction h with
  | first run => exact .first ((T.minorCorrection_iff _ _ _ _ _ _).mpr run)
  | after hz hbad hθ hD hn hv ih =>
    exact .after ((T.projection_iff _ _ _).mpr hz) hbad hθ hD
      ((T.minorCorrection_iff _ _ _ _ _ _).mpr hn) ih

end AffineNormTransfer

namespace Dilation
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def transfer (r : ℝ) (hr : r ≠ 0) : AffineNormTransfer E E where
  map := (r • LinearMap.id (R := ℝ) (M := E)).toAffineMap
  scale := r^2
  offset := 0
  scale_pos := sq_pos_of_ne_zero hr
  inner_eq x y := by
    change inner ℝ (r • x) (r • y) = r^2*inner ℝ x y+0
    rw [real_inner_smul_left,inner_smul_right]
    ring

@[simp] theorem transfer_apply (r : ℝ) (hr : r ≠ 0) (x : E) :
    (transfer r hr).map x = r • x := rfl

def oracle (r : ℝ) (o : E → E) (x : E) : E := r • o (r⁻¹ • x)

theorem oracle_commutes (r : ℝ) (hr : r ≠ 0) (o : E → E) (x : E) :
    oracle r o ((transfer r hr).map x) = (transfer r hr).map (o x) := by
  simp only [oracle,transfer_apply,smul_smul,inv_mul_cancel₀ hr,one_smul]

def mapRun (r : ℝ) (hr : r ≠ 0) {o : E → E} {start : E} {N : ℕ}
    (run : WolfeRun o start N) : WolfeRun (oracle r o) (r • start) N :=
  (transfer r hr).mapRun (oracle_commutes r hr o) run

@[simp] theorem mapRun_point (r : ℝ) (hr : r ≠ 0) {o : E → E} {start : E} {N : ℕ}
    (run : WolfeRun o start N) (m : ℕ) : (mapRun r hr run).point m = r • run.point m := rfl

@[simp] theorem mapRun_corral (r : ℝ) (hr : r ≠ 0) {o : E → E} {start : E} {N : ℕ}
    (run : WolfeRun o start N) (m : ℕ) : (mapRun r hr run).corral m = (fun x => r • x) '' run.corral m := rfl

@[simp] theorem mapRun_minorCount (r : ℝ) (hr : r ≠ 0) {o : E → E} {start : E} {N : ℕ}
    (run : WolfeRun o start N) (m : ℕ) : (mapRun r hr run).minorCount m = run.minorCount m := rfl

theorem weightedPoint {κ : Type} (r : ℝ) (p : κ → E) (A : Finset κ) (w : κ → ℝ) :
    SPLP.weightedPoint (fun i => r • p i) A w = r • SPLP.weightedPoint p A w := by
  simp only [SPLP.weightedPoint,Finset.smul_sum,smul_comm (w _) r]

end Dilation
end
end SPLP
