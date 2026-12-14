/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalProgramLists
import SPLP.SimplexAnchorInput

namespace SPLP.Simplex.Program
noncomputable section
open RationalProgram

def mass (k : ℕ) : Expr := Expr.sumFin (Finset.range (k+1)) (fun j => Expr.pow (Expr.nat 64) j)
def a (k : ℕ) : Expr := .div .one (mass k)
def height (j : ℕ) : Expr := .div .one (Expr.pow (Expr.nat 8) j)
def oscillation (j : ℕ) : Expr := Expr.pow (Expr.nat 2) (3*j^2-j+1)
def eta (j : ℕ) : Expr := .div .one (Expr.pow (Expr.nat 2) (100*j^4))
def weight (k : ℕ) : Coord k → Expr
  | none => .one
  | some (j,t) => if t=0 then eta (j.val+1) else .mul (.div (Expr.nat 2) (Expr.nat 5)) (eta (j.val+1))
def denominator (k : ℕ) : Expr :=
  .mul (.mul (Expr.nat 2) (Expr.pow (Expr.nat 8) k)) (Expr.prodFin (Finset.range k) mass)

@[simp] theorem real_mass (k : ℕ) : (mass k).real=Simplex.mass k := by
  simp [mass,Simplex.mass]
@[simp] theorem real_a (k : ℕ) : (a k).real=Simplex.a k := by simp [a,Simplex.a]
@[simp] theorem real_height (j : ℕ) : (height j).real=Simplex.height j := by simp [height,Simplex.height]
@[simp] theorem real_oscillation (j : ℕ) : (oscillation j).real=Simplex.oscillation j := by
  simp [oscillation,Simplex.oscillation]
@[simp] theorem real_eta (j : ℕ) : (eta j).real=Simplex.eta j := by simp [eta,Simplex.eta]
@[simp] theorem real_weight (k : ℕ) (i : Coord k) : (weight k i).real=nnlsWeight k i := by
  rcases i with _ | ⟨j,t⟩
  · simp [weight,nnlsWeight]
  · by_cases ht : t=0 <;> simp [weight,nnlsWeight,ht]
@[simp] theorem real_denominator (k : ℕ) : (denominator k).real=(inputDenom k : ℝ) := by
  simp [denominator,inputDenom]

theorem valid_mass (k : ℕ) : (mass k).Valid :=
  (Expr.valid_fin _ _ (fun _ _ => Expr.valid_pow (Expr.valid_nat _) _)).1
theorem valid_a (k : ℕ) : (a k).Valid :=
  ⟨trivial,valid_mass k,Expr.value_ne_zero (by rw [real_mass];exact (mass_pos k).ne')⟩
theorem valid_height (j : ℕ) : (height j).Valid :=
  ⟨trivial,Expr.valid_pow (Expr.valid_nat _) _,Expr.value_ne_zero (by simp)⟩
theorem valid_oscillation (j : ℕ) : (oscillation j).Valid := Expr.valid_pow (Expr.valid_nat _) _
theorem valid_eta (j : ℕ) : (eta j).Valid :=
  ⟨trivial,Expr.valid_pow (Expr.valid_nat _) _,Expr.value_ne_zero (by simp)⟩
theorem valid_weight (k : ℕ) (i : Coord k) : (weight k i).Valid := by
  rcases i with _ | ⟨j,t⟩
  · trivial
  · dsimp [weight]
    split_ifs
    · exact valid_eta _
    · exact ⟨⟨Expr.valid_nat _,Expr.valid_nat _,by simp⟩,valid_eta _⟩
theorem valid_denominator (k : ℕ) : (denominator k).Valid :=
  ⟨⟨Expr.valid_nat _,Expr.valid_pow (Expr.valid_nat _) _⟩,
    (Expr.valid_fin _ _ (fun j _ => valid_mass j)).2.1⟩

theorem work_mass (k : ℕ) : (mass k).work ≤ 70*(k+1)^2 := by
  have hh := (Expr.work_fin (Finset.range (k+1)) (fun j => Expr.pow (Expr.nat 64) j) (65*k) (by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [Expr.work_pow,Expr.work_nat]
    omega)).1
  simp only [Finset.card_range] at hh
  exact hh.trans (by nlinarith)

theorem work_a (k : ℕ) : (a k).work ≤ 71*(k+1)^2 := by
  have hh := work_mass k
  simp only [a,Expr.work]
  have hpos : 1 ≤ (k+1)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

theorem work_height (j : ℕ) : (height j).work=9*j+1 := by
  simp only [height,Expr.work,Expr.work_pow,Expr.work_nat]
  omega

theorem work_oscillation (j : ℕ) : (oscillation j).work ≤ 12*(j+1)^2 := by
  simp only [oscillation,Expr.work_pow,Expr.work_nat]
  have hh : 3*j^2-j+1 ≤ 3*j^2+1 := by omega
  calc
    _ ≤ (3*j^2+1)*3 := Nat.mul_le_mul_right 3 hh
    _ ≤ _ := by ring_nf;omega

theorem work_eta (j : ℕ) : (eta j).work=300*j^4+1 := by
  simp only [eta,Expr.work,Expr.work_pow,Expr.work_nat]
  ring

theorem work_weight (k : ℕ) (i : Coord k) : (weight k i).work ≤ 400*(k+1)^4 := by
  rcases i with _ | ⟨j,t⟩
  · simp [weight,Expr.work]
  · have hj : j.val+1 ≤ k+1 := by omega
    have hpow := Nat.pow_le_pow_left hj 4
    have hpos : 1 ≤ (k+1)^4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    dsimp [weight]
    split_ifs <;> simp only [Expr.work,Expr.work_nat,work_eta] <;> omega

theorem work_denominator (k : ℕ) : (denominator k).work ≤ 100*(k+1)^3 := by
  have hp := (Expr.work_fin (Finset.range k) mass (70*(k+1)^2) (by
    intro j hj
    apply (work_mass j).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have h:=Finset.mem_range.mp hj;omega) _))).2.1
  simp only [Finset.card_range] at hp
  simp only [denominator,Expr.work,Expr.work_nat,Expr.work_pow]
  calc
    _ ≤ 2+k*(8+1)+1+k*(70*(k+1)^2+1)+1 := by omega
    _ ≤ _ := by ring_nf;omega

end
end SPLP.Simplex.Program
