/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexParameterProgram

namespace SPLP.Simplex.Program
noncomputable section
open RationalProgram

def single (k : ℕ) (key : Coord k) (v : Expr) (r : Coord k) : Expr := if r=key then v else .zero
def prefixPoint (k l : ℕ) : Coord k → Expr
  | none => a l
  | some (j,t) => if t=0 ∧ j.val < l then .mul (Expr.pow (Expr.nat 8) (j.val+1)) (a l) else .zero
def p (k : ℕ) (j : Fin k) (r : Coord k) : Expr :=
  .add (.add (.add (.mul (.div .one (Expr.nat 2)) (prefixPoint k j.val r))
    (single k (some (j,0)) (height (j.val+1)) r))
    (single k (some (j,1)) (oscillation (j.val+1)) r))
    (single k (some (j,2)) (height (j.val+1)) r)
def r (k : ℕ) (j : Fin k) (i : Coord k) : Expr :=
  .add (single k (some (j,0)) (height (j.val+1)) i)
    (single k (some (j,1)) (.mul (Expr.nat 4) (oscillation (j.val+1))) i)
def s (k : ℕ) (j : Fin k) (i : Coord k) : Expr :=
  .sub (single k (some (j,0)) (height (j.val+1)) i)
    (single k (some (j,1)) (.mul (Expr.nat 4) (oscillation (j.val+1))) i)
def vertex (k : ℕ) : Coord k → Coord k → Expr
  | none, i => single k none .one i
  | some (j,t), i => ![p k j i,r k j i,s k j i] t
def lifted (k : ℕ) (j : Coord k) : Option (Coord k) → Expr
  | none => .one | some i => vertex k j i
def target (k : ℕ) : Option (Coord k) → Expr
  | none => .one | some _ => .zero

@[simp] theorem real_single (k : ℕ) (key : Coord k) (v : Expr) (i : Coord k) :
    (single k key v i).real=EuclideanSpace.single key v.real i := by
  by_cases hi : i=key <;> simp [single,PiLp.single_apply,hi]
@[simp] theorem real_prefix (k l : ℕ) (i : Coord k) : (prefixPoint k l i).real=prefixOptimum k l i := by
  rcases i with _ | ⟨j,t⟩
  · simp [prefixPoint]
  · by_cases h : t=0 ∧ j.val < l <;> simp [prefixPoint,prefixOptimum,h]
@[simp] theorem real_p (k : ℕ) (j : Fin k) (i : Coord k) : (p k j i).real=Simplex.p j i := by
  simp [p,Simplex.p,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
@[simp] theorem real_r (k : ℕ) (j : Fin k) (i : Coord k) : (r k j i).real=Simplex.r j i := by
  simp [r,Simplex.r,PiLp.add_apply]
@[simp] theorem real_s (k : ℕ) (j : Fin k) (i : Coord k) : (s k j i).real=Simplex.s j i := by
  simp [s,Simplex.s,PiLp.sub_apply]
@[simp] theorem real_vertex (k : ℕ) (j i : Coord k) : (vertex k j i).real=vertices k j i := by
  rcases j with _ | ⟨j,t⟩
  · simp [vertex,vertices,base]
  · fin_cases t <;> simp [vertex,vertices]
@[simp] theorem real_lifted (k : ℕ) (j : Coord k) (i : Option (Coord k)) :
    (lifted k j i).real=Lift.column (vertices k j) i := by
  cases i <;> simp [lifted,Lift.column,Lift.attach]
@[simp] theorem real_target (k : ℕ) (i : Option (Coord k)) :
    (target k i).real=(Lift.target (ι := Coord k)) i := by cases i <;> simp [target,Lift.target,Lift.attach]

theorem valid_single (k : ℕ) (key : Coord k) (v : Expr) (hv : v.Valid) (i : Coord k) :
    (single k key v i).Valid := by unfold single;split_ifs;exact hv;trivial
theorem valid_prefix (k l : ℕ) (i : Coord k) : (prefixPoint k l i).Valid := by
  rcases i with _ | ⟨j,t⟩
  · exact valid_a _
  · dsimp only [prefixPoint];split_ifs
    · exact ⟨Expr.valid_pow (Expr.valid_nat _) _,valid_a _⟩
    · trivial
theorem valid_p (k : ℕ) (j : Fin k) (i : Coord k) : (p k j i).Valid :=
  ⟨⟨⟨⟨⟨trivial,Expr.valid_nat _,by simp⟩,valid_prefix _ _ _⟩,
    valid_single _ _ _ (valid_height _) _⟩,valid_single _ _ _ (valid_oscillation _) _⟩,
    valid_single _ _ _ (valid_height _) _⟩
theorem valid_r (k : ℕ) (j : Fin k) (i : Coord k) : (r k j i).Valid :=
  ⟨valid_single _ _ _ (valid_height _) _,valid_single _ _ (.mul (Expr.nat 4) (oscillation (j.val+1))) ⟨Expr.valid_nat _,valid_oscillation _⟩ _⟩
theorem valid_s (k : ℕ) (j : Fin k) (i : Coord k) : (s k j i).Valid :=
  ⟨valid_single _ _ _ (valid_height _) _,valid_single _ _ (.mul (Expr.nat 4) (oscillation (j.val+1))) ⟨Expr.valid_nat _,valid_oscillation _⟩ _⟩
theorem valid_vertex (k : ℕ) (j i : Coord k) : (vertex k j i).Valid := by
  rcases j with _ | ⟨j,t⟩
  · exact valid_single _ _ .one trivial _
  · fin_cases t
    · exact valid_p _ _ _
    · exact valid_r _ _ _
    · exact valid_s _ _ _
theorem valid_lifted (k : ℕ) (j : Coord k) (i : Option (Coord k)) : (lifted k j i).Valid := by
  cases i with
  | none => trivial
  | some i => exact valid_vertex _ _ _
theorem valid_target (k : ℕ) (i : Option (Coord k)) : (target k i).Valid := by cases i <;> trivial

theorem work_single (k : ℕ) (key : Coord k) (v : Expr) (i : Coord k) :
    (single k key v i).work ≤ v.work := by unfold single;split_ifs;exact le_rfl;exact Nat.zero_le _

theorem work_prefix (k l : ℕ) (hl : l ≤ k) (i : Coord k) :
    (prefixPoint k l i).work ≤ 100*(k+1)^2 := by
  have ha := (work_a l).trans (Nat.mul_le_mul_left 71 (Nat.pow_le_pow_left (by omega : l+1 ≤ k+1) 2))
  rcases i with _ | ⟨j,t⟩
  · exact ha.trans (by omega)
  · have hj : j.val+1 ≤ k := by omega
    dsimp only [prefixPoint]
    split_ifs
    · simp only [Expr.work,Expr.work_pow,Expr.work_nat]
      nlinarith
    · exact Nat.zero_le _

theorem work_vertex (k : ℕ) (j i : Coord k) : (vertex k j i).work ≤ 500*(k+1)^2 := by
  rcases j with _ | ⟨j,t⟩
  · exact (work_single _ _ _ _).trans (Nat.zero_le _)
  · have hp := work_prefix k j.val (by omega) i
    have hh : (height (j.val+1)).work ≤ 10*(k+1)^2 := by rw [work_height];have hj:=j.isLt;nlinarith
    have ho : (oscillation (j.val+1)).work ≤ 12*(k+1)^2 :=
      (work_oscillation _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hh0 := (work_single k (some (j,0)) (height (j.val+1)) i).trans hh
    have hh2 := (work_single k (some (j,2)) (height (j.val+1)) i).trans hh
    have ho1 := (work_single k (some (j,1)) (oscillation (j.val+1)) i).trans ho
    have hr1 := work_single k (some (j,1)) (.mul (Expr.nat 4) (oscillation (j.val+1))) i
    simp only [Expr.work,Expr.work_nat] at hr1
    have hpos : 1 ≤ (k+1)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    fin_cases t <;> change _ ≤ 500*(k+1)^2
    · change (p k j i).work ≤ _
      simp only [p,Expr.work,Expr.work_nat]
      omega
    · change (r k j i).work ≤ _
      simp only [r,Expr.work]
      omega
    · change (s k j i).work ≤ _
      simp only [s,Expr.work]
      omega

theorem work_lifted (k : ℕ) (j : Coord k) (i : Option (Coord k)) :
    (lifted k j i).work ≤ 500*(k+1)^2 := by
  cases i with
  | none => exact Nat.zero_le _
  | some i => exact work_vertex _ _ _
theorem work_target (k : ℕ) (i : Option (Coord k)) : (target k i).work=0 := by cases i <;> rfl

end
end SPLP.Simplex.Program
