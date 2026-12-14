/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexRadiusProgram

namespace SPLP.Simplex.Program
noncomputable section
open RationalProgram

theorem work_clearedColumnAbs (k : ℕ) (ij : Option (Coord k) × Coord k) :
    (clearedColumnAbs k ij).work ≤ 1000*(k+1)^3 := by
  have hd := work_denominator k
  have hl := work_lifted k ij.2 ij.1
  simp only [clearedColumnAbs,Expr.work]
  calc
    _ ≤ 100*(k+1)^3+500*(k+1)^2+2 := by omega
    _ ≤ _ := by ring_nf;omega

theorem work_clearedTargetAbs (k : ℕ) (i : Option (Coord k)) :
    (clearedTargetAbs k i).work ≤ 1000*(k+1)^3 := by
  have hd := work_denominator k
  simp only [clearedTargetAbs,Expr.work,work_target]
  calc
    _ ≤ 100*(k+1)^3+2 := by omega
    _ ≤ _ := by ring_nf;omega

theorem work_inputHeight (k : ℕ) : (inputHeight k).work ≤ 20000*(k+1)^5 := by
  have hc := (Expr.work_fin Finset.univ (clearedColumnAbs k) (1000*(k+1)^3)
    (fun i _ => work_clearedColumnAbs k i)).2.2.1
  have ht := (Expr.work_fin Finset.univ (clearedTargetAbs k) (1000*(k+1)^3)
    (fun i _ => work_clearedTargetAbs k i)).2.2.1
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_option,Fintype.card_fin] at hc ht
  simp only [inputHeight,Expr.work]
  calc
    _ ≤ ((3*k+1+1)*(3*k+1)+(3*k+1+1))*(1000*(k+1)^3+1)+2 := by nlinarith
    _ ≤ _ := by ring_nf;omega

theorem work_minWeight (k : ℕ) : (minWeight k).work ≤ 2000*(k+1)^5 := by
  have hh := (Expr.work_fin Finset.univ (weight k) (400*(k+1)^4)
    (fun i _ => work_weight k i)).2.2.2
  simp only [Finset.card_univ,coord_card] at hh
  exact hh.trans (by ring_nf;omega)

theorem work_minorBound (k : ℕ) : (minorBound k).work ≤ 1000000*(k+1)^6 := by
  have hh := work_inputHeight k
  have hf := Expr.work_factorial (3*k+1)
  simp only [minorBound,Expr.work,Expr.work_pow,Expr.work_nat]
  calc
    _ ≤ (3*k+1)*(3*k+1+1)+(3*k+1)*((3*k+2)+2*(20000*(k+1)^5+1)+1+1)+1 := by gcongr
    _ ≤ _ := by ring_nf;omega

theorem work_radius (k : ℕ) : (radius k).work ≤ 10000000*(k+1)^6 := by
  have hb := work_minorBound k
  have hm := work_minWeight k
  simp only [radius,Expr.work,Expr.work_nat]
  calc
    _ ≤ 2+(0+((3*k+1)+(1000000*(k+1)^6+2000*(k+1)^5+1)+1)+1)+1 := by omega
    _ ≤ _ := by ring_nf;omega

end
end SPLP.Simplex.Program
