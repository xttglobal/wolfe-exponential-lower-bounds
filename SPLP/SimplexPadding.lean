/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexTerminalGeometry

namespace SPLP.Simplex
noncomputable section

/-- The actual old coordinate inclusion when one three-coordinate level is appended. -/
def padIndex (k : ℕ) : Coord k → Coord (k+1)
  | none => none
  | some (j,t) => some (j.castSucc,t)

/-- Appending exactly three zero coordinates, in the manuscript's ordering. -/
def pad (k : ℕ) (x : Space k) : Space (k+1) := WithLp.toLp 2 fun i =>
  match i with
  | none => x none
  | some (j,t) => if hj : j.val<k then x (some (⟨j.val,hj⟩,t)) else 0

@[simp] theorem pad_none (k : ℕ) (x : Space k) : pad k x none=x none := rfl

@[simp] theorem pad_castSucc (k : ℕ) (x : Space k) (j : Fin k) (t : Fin 3) :
    pad k x (some (j.castSucc,t))=x (some (j,t)) := by
  simp [pad,j.isLt]

@[simp] theorem pad_last (k : ℕ) (x : Space k) (t : Fin 3) :
    pad k x (some (Fin.last k,t))=0 := by simp [pad]

def padLinear (k : ℕ) : Space k →ₗ[ℝ] Space (k+1) where
  toFun := pad k
  map_add' x y := by
    ext i
    rcases i with _ | ⟨j,t⟩
    · rfl
    · by_cases hj : j.val<k <;> simp [pad,hj]
  map_smul' c x := by
    ext i
    rcases i with _ | ⟨j,t⟩
    · rfl
    · by_cases hj : j.val<k <;> simp [pad,hj]

@[simp] theorem pad_add (k : ℕ) (x y : Space k) : pad k (x+y)=pad k x+pad k y :=
  (padLinear k).map_add x y

@[simp] theorem pad_smul (k : ℕ) (c : ℝ) (x : Space k) : pad k (c • x)=c • pad k x :=
  (padLinear k).map_smul c x

theorem pad_inner (k : ℕ) (x y : Space k) : inner ℝ (pad k x) (pad k y)=inner ℝ x y := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Fintype.sum_option,
    Fintype.sum_prod_type]
  rw [Fin.sum_univ_castSucc]
  simp only [pad_none,pad_castSucc,pad_last,mul_zero,Finset.sum_const_zero,add_zero]

def padIsometry (k : ℕ) : Space k →ₗᵢ[ℝ] Space (k+1) where
  toLinearMap := padLinear k
  norm_map' x := by
    have h := pad_inner k x x
    simp only [real_inner_self_eq_norm_sq] at h
    change ‖pad k x‖=‖x‖
    nlinarith [norm_nonneg (pad k x),norm_nonneg x]

theorem pad_single (k : ℕ) (i : Coord k) (c : ℝ) :
    pad k (EuclideanSpace.single i c)=EuclideanSpace.single (padIndex k i) c := by
  ext z
  rcases i with _ | ⟨j,t⟩ <;> rcases z with _ | ⟨l,s⟩
  · simp [pad,padIndex]
  · simp [pad,padIndex]
  · simp [pad,padIndex]
  · by_cases hl : l.val<k
    · simp [pad,padIndex,hl,Fin.ext_iff]
    · have hne : j.val≠l.val := by omega
      simp [pad,padIndex,hl,Fin.ext_iff,hne]

theorem pad_prefixOptimum (k l : ℕ) (hl : l≤k) :
    pad k (prefixOptimum k l)=prefixOptimum (k+1) l := by
  ext i
  rcases i with _ | ⟨j,t⟩
  · rfl
  · by_cases hj : j.val<k
    · simp [pad,prefixOptimum,hj]
    · have hjl : ¬j.val<l := by omega
      simp [pad,prefixOptimum,hj,hjl]

@[simp] theorem pad_optimum (k : ℕ) : pad k (optimum k)=prefixOptimum (k+1) k :=
  pad_prefixOptimum k k le_rfl

@[simp] theorem pad_base (k : ℕ) : pad k (base k)=base (k+1) := by
  exact pad_single k none 1

@[simp] theorem pad_p {k : ℕ} (j : Fin k) : pad k (p j)=p j.castSucc := by
  simp only [p,pad_add,pad_smul,pad_single,pad_prefixOptimum k j.val j.isLt.le,padIndex,
    Fin.val_castSucc]

@[simp] theorem pad_r {k : ℕ} (j : Fin k) : pad k (r j)=r j.castSucc := by
  simp only [r,pad_add,pad_single,padIndex,Fin.val_castSucc]

@[simp] theorem pad_s {k : ℕ} (j : Fin k) : pad k (s j)=s j.castSucc := by
  change padLinear k (s j)=s j.castSucc
  simp only [s,map_sub]
  change pad k _-pad k _=_
  simp only [pad_single,padIndex,Fin.val_castSucc]

/-- Exact compatibility of every old reference vector with the next level. -/
theorem pad_vertices (k : ℕ) (i : Coord k) :
    pad k (vertices k i)=vertices (k+1) (padIndex k i) := by
  rcases i with _ | ⟨j,t⟩
  · exact pad_base k
  · fin_cases t
    · exact pad_p j
    · exact pad_r j
    · exact pad_s j

/-- Every new axis is orthogonal to the entire padded old space. -/
theorem pad_inner_last (k : ℕ) (x : Space k) (t : Fin 3) (c : ℝ) :
    inner ℝ (pad k x) (EuclideanSpace.single (some (Fin.last k,t)) c)=0 := by
  rw [real_inner_comm]
  simp [EuclideanSpace.inner_single_left]

theorem pad_inner_new_p (k : ℕ) (x : Space k) :
    inner ℝ (pad k x) (p (Fin.last k))=inner ℝ x (optimum k)/2 := by
  simp only [p,Fin.val_last,inner_add_right,inner_smul_right,← pad_optimum,
    pad_inner,pad_inner_last,add_zero]
  ring

theorem pad_inner_new_r (k : ℕ) (x : Space k) :
    inner ℝ (pad k x) (r (Fin.last k))=0 := by
  simp only [r,Fin.val_last,inner_add_right,pad_inner_last,add_zero]

theorem pad_inner_new_s (k : ℕ) (x : Space k) :
    inner ℝ (pad k x) (s (Fin.last k))=0 := by
  simp only [s,Fin.val_last,inner_sub_right,pad_inner_last,sub_self]

theorem new_p_inner_self (k : ℕ) :
    inner ℝ (p (Fin.last k)) (p (Fin.last k))=
      a k/4+2*(height (k+1))^2+(oscillation (k+1))^2 := by
  have ho : inner ℝ (pad k (optimum k)) (pad k (optimum k))=a k := by
    rw [pad_inner,real_inner_self_eq_norm_sq,optimum_norm_sq]
  simp only [p,Fin.val_last,← pad_optimum]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right]
  simp only [ho,pad_inner_last,EuclideanSpace.inner_single_left,pad_last,conj_trivial]
  simp
  ring

theorem new_s_inner_self (k : ℕ) :
    inner ℝ (s (Fin.last k)) (s (Fin.last k))=
      (height (k+1))^2+16*(oscillation (k+1))^2 := by
  exact terminal_inner_same (Fin.last k) true true

theorem new_p_inner_s (k : ℕ) :
    inner ℝ (p (Fin.last k)) (s (Fin.last k))=
      (height (k+1))^2-4*(oscillation (k+1))^2 := by
  simp only [p,Fin.val_last,← pad_optimum,s]
  simp only [inner_add_left,inner_sub_right,inner_smul_left]
  simp only [pad_inner_last,EuclideanSpace.inner_single_left,conj_trivial]
  simp
  ring

end
end SPLP.Simplex
