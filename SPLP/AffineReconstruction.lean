/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AffineGramConstruction

namespace SPLP.AffineGramSolver
noncomputable section
open Matrix Encoding

def rationalWeights {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) : Option (Fin n) → ℚ
  | none => 1-∑ j,coordinates P j
  | some j => coordinates P j

theorem rationalWeights_cast {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) (i : Option (Fin n)) :
    (rationalWeights P i : ℝ)=weights P i := by
  cases i <;> simp [rationalWeights,weights]

def rationalPoint {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) (D : ℕ) (r : Fin d) : ℚ :=
  (∑ j,(P r j : ℚ)*rationalWeights P j)/(D : ℚ)

def coordinateExponent (d n L : ℕ) : ℕ := (n+1)*(n+systemExponent d L)
def weightExponent (d n L : ℕ) : ℕ := (n+1)*(coordinateExponent d n L+1)+1
def reconstructionExponent (d n L : ℕ) : ℕ := (n+1)*(L+weightExponent d n L+1)+L+2

theorem coordinates_fraction {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ)
    (hP : AffineIndependent ℝ (intColumns P)) (L : ℕ) (hb : ∀ r j,(P r j).natAbs≤2^L) :
    ∀ j,FractionBound (coordinates P j : ℝ) (2^(coordinateExponent d n L)) :=
  Bareiss.solve_fraction (gramSystem P) (rhsSystem P) (gramSystem_posDef P hP) (systemExponent d L)
    (system_bound P L hb).1 (system_bound P L hb).2

theorem weights_fraction {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ)
    (hP : AffineIndependent ℝ (intColumns P)) (L : ℕ) (hb : ∀ r j,(P r j).natAbs≤2^L) :
    ∀ j,FractionBound (rationalWeights P j : ℝ) (2^(weightExponent d n L)) := by
  have hu := coordinates_fraction P hP L hb
  intro j
  cases j with
  | none =>
    have hs := FractionBound.sum_two_pow Finset.univ (fun j _ => hu j)
    have h1 : FractionBound (1 : ℝ) (2^0) := by simpa using FractionBound.nat_two_pow 1 0 (by norm_num)
    have hn := h1.sub_two_pow hs
    simp only [Finset.card_univ,Fintype.card_fin,Nat.zero_add] at hn
    simpa only [rationalWeights,Rat.cast_sub,Rat.cast_one,Rat.cast_sum] using
      hn.mono_two_pow (by unfold weightExponent;nlinarith)
  | some j => exact (hu j).mono_two_pow (by unfold weightExponent;nlinarith)

/-- Registers used to recover the omitted affine coefficient and form
the output point, including the final division by the input dilation. -/
inductive ReconstructionRegister {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) (D : ℕ) : ℚ → Prop
  | coefficientSum (S : Finset (Fin n)) : ReconstructionRegister P D (∑ j∈S,coordinates P j)
  | coefficient (j : Option (Fin n)) : ReconstructionRegister P D (rationalWeights P j)
  | product (r : Fin d) (j : Option (Fin n)) : ReconstructionRegister P D ((P r j : ℚ)*rationalWeights P j)
  | pointSum (r : Fin d) (S : Finset (Option (Fin n))) :
      ReconstructionRegister P D (∑ j∈S,(P r j : ℚ)*rationalWeights P j)
  | coordinate (r : Fin d) : ReconstructionRegister P D (rationalPoint P D r)

theorem reconstruction_fraction {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ)
    (hP : AffineIndependent ℝ (intColumns P)) (L D : ℕ) (hD : 0<D) (hDb : D≤2^L)
    (hb : ∀ r j,(P r j).natAbs≤2^L) (z : ℚ) (hz : ReconstructionRegister P D z) :
    FractionBound (z : ℝ) (2^(reconstructionExponent d n L)) := by
  have hw := weights_fraction P hP L hb
  have hu := coordinates_fraction P hP L hb
  have hp (r : Fin d) (j : Option (Fin n)) :
      FractionBound (((P r j : ℚ)*rationalWeights P j : ℚ) : ℝ) (2^(L+weightExponent d n L)) := by
    have h := FractionBound.integer (P r j) (by have h:=Nat.two_pow_pos L;omega) (hb r j)
    simpa only [Rat.cast_mul,Rat.cast_intCast] using h.mul_two_pow (hw j)
  have hs (r : Fin d) (S : Finset (Option (Fin n))) :
      FractionBound ((∑ j∈S,(P r j : ℚ)*rationalWeights P j : ℚ) : ℝ)
        (2^((n+1)*(L+weightExponent d n L+1))) := by
    have h := FractionBound.sum_two_pow S (fun j _ => hp r j)
    have hc : S.card≤n+1 := by simpa using S.card_le_univ
    simpa only [Rat.cast_sum] using h.mono_two_pow (Nat.mul_le_mul_right _ hc)
  cases hz with
  | coefficientSum S =>
    have h := FractionBound.sum_two_pow S (fun j _ => hu j)
    have hc : S.card≤n := by simpa using S.card_le_univ
    have he : S.card*(coordinateExponent d n L+1)≤reconstructionExponent d n L := by
      calc
        _ ≤ n*(coordinateExponent d n L+1) := Nat.mul_le_mul_right _ hc
        _ ≤ weightExponent d n L := by unfold weightExponent;nlinarith
        _ ≤ reconstructionExponent d n L := by unfold reconstructionExponent;nlinarith
    simpa only [Rat.cast_sum] using h.mono_two_pow he
  | coefficient j => exact (hw j).mono_two_pow (by unfold reconstructionExponent;nlinarith)
  | product r j => exact (hp r j).mono_two_pow (by unfold reconstructionExponent;nlinarith)
  | pointSum r S => exact (hs r S).mono_two_pow (by unfold reconstructionExponent;omega)
  | coordinate r =>
    have hden := FractionBound.nat_two_pow D L hDb
    have hnz : (D : ℝ)≠0 := by exact_mod_cast hD.ne'
    have h := (hs r Finset.univ).div_two_pow hden hnz
    simpa only [rationalPoint,Rat.cast_div,Rat.cast_natCast] using
      h.mono_two_pow (by unfold reconstructionExponent;omega)

theorem reconstruction_bits {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ)
    (hP : AffineIndependent ℝ (intColumns P)) (L D : ℕ) (hD : 0<D) (hDb : D≤2^L)
    (hb : ∀ r j,(P r j).natAbs≤2^L) (z : ℚ) (hz : ReconstructionRegister P D z) :
    rationalBits z≤4*reconstructionExponent d n L+3 := by
  obtain ⟨q,hq,hb⟩ := (reconstruction_fraction P hP L D hD hDb hb z hz).bits_two_pow
  have he : q=z := by exact_mod_cast hq
  rwa [he] at hb

end
end SPLP.AffineGramSolver
