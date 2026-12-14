/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.DilationScalars
import SPLP.GeneralRunEncoding

namespace SPLP
noncomputable section
open Encoding

/-- Pull the integer-input encoding theorem back to an actual rational
run. The integer multiplier clears all input coordinates simultaneously;
its size is counted. All legal minor realizations are transported. -/
theorem WolfeRun.rational_fraction_encoding {ι : Type} [Fintype ι]
    {o : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {start : EuclideanSpace ℝ ι} {N D A : ℕ}
    (run : WolfeRun o start N) (hd : 1 ≤ Fintype.card ι) (hA : 1 ≤ A)
    (hD : 0 < D) (hDb : D ≤ 2^A)
    (hstart : IntegerVectorBound ((D : ℝ) • start) (2^A))
    (ho : ∀ y, IntegerVectorBound ((D : ℝ) • o y) (2^A))
    {x : ℝ} (hx : RunScalar run x) :
    FractionBound x (2^(A*(Fintype.card ι+1)*(800*Fintype.card ι^2)+2*A)) := by
  let d := Fintype.card ι
  let c := 2^A
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  let rrun := Dilation.mapRun (D : ℝ) hDr run
  have hc : 2 ≤ c := by
    change 2^1 ≤ 2^A
    exact Nat.pow_le_pow_right (by decide) hA
  have hH : 1 ≤ c := by omega
  have hHc : c ≤ c^d := Nat.le_self_pow (by omega) c
  have hOracle : ∀ y, IntegerVectorBound (Dilation.oracle (D : ℝ) o y) c :=
    fun y => ho ((D : ℝ)⁻¹ • y)
  have hs := rrun.stages_general_encoded hc hd hH hHc hstart hOracle
  have hcc : c ≤ c^(d+1) := Nat.le_self_pow (by omega) c
  obtain ⟨a,ha,hax⟩ := Dilation.runScalar_map (D : ℝ) hDr run hx
  have he := rrun.scalar_encoding_of_stages (hc.trans hcc) hd hH
    (hHc.trans (Nat.pow_le_pow_left hcc d)) hstart hOracle hs hax
  have hheight : scalarHeight (c^(d+1)) d = 2^(A*(d+1)*(800*d^2)) := by
    dsimp [scalarHeight,c]
    rw [← pow_mul,← pow_mul,mul_assoc]
  change FractionBound ((D : ℝ)^a*x) (scalarHeight (c^(d+1)) d) at he
  rw [hheight] at he
  have hDa : D^a ≤ 2^(2*A) := by
    calc
      _ ≤ (2^A)^a := Nat.pow_le_pow_left hDb a
      _ = 2^(A*a) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hf : FractionBound ((D : ℝ)^a) (2^(2*A)) := by
    simpa only [Nat.cast_pow] using FractionBound.nat_two_pow (D^a) (2*A) hDa
  have hh := he.div_two_pow hf (pow_ne_zero a hDr)
  simpa only [mul_div_cancel_left₀ x (pow_ne_zero a hDr)] using hh

theorem WolfeRun.rational_binary_encoding {ι : Type} [Fintype ι]
    {o : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {start : EuclideanSpace ℝ ι} {N D A : ℕ}
    (run : WolfeRun o start N) (hd : 1 ≤ Fintype.card ι) (hA : 1 ≤ A)
    (hD : 0 < D) (hDb : D ≤ 2^A)
    (hstart : IntegerVectorBound ((D : ℝ) • start) (2^A))
    (ho : ∀ y, IntegerVectorBound ((D : ℝ) • o y) (2^A)) :
    RunBinaryEncoded run (4*(A*(Fintype.card ι+1)*(800*Fintype.card ι^2)+2*A)+3) :=
  fun _ hx => (run.rational_fraction_encoding hd hA hD hDb hstart ho hx).bits_two_pow

end
end SPLP
