/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReference
import SPLP.AffineLift

namespace SPLP.Simplex
noncomputable section

def massNat (k : ℕ) : ℕ := ∑ i∈Finset.range (k+1),64^i

@[simp] theorem massNat_cast (k : ℕ) : (massNat k : ℝ)=mass k := by
  simp [massNat,mass]

theorem massNat_pos (k : ℕ) : 0<massNat k := by
  have h : (0:ℝ)<massNat k := by rw [massNat_cast];exact mass_pos k
  exact_mod_cast h

/-- The literal common denominator printed in the separation proof. -/
def inputDenom (k : ℕ) : ℕ := 2*8^k*∏ i∈Finset.range k,massNat i

theorem inputDenom_pos (k : ℕ) : 0 < inputDenom k := by
  unfold inputDenom
  exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun i _ => massNat_pos i))

/-- A real coordinate becomes integral after multiplication by D. -/
def ScaledInteger (D : ℕ) (x : ℝ) : Prop := ∃ z : ℤ,(z : ℝ)=(D : ℝ)*x

theorem ScaledInteger.intCast (D : ℕ) (z : ℤ) : ScaledInteger D (z : ℝ) := by
  exact ⟨(D : ℤ)*z,by push_cast;rfl⟩

theorem ScaledInteger.zero (D : ℕ) : ScaledInteger D 0 := by
  exact ⟨0,by simp⟩

theorem ScaledInteger.add {D : ℕ} {x y : ℝ} (hx : ScaledInteger D x) (hy : ScaledInteger D y) :
    ScaledInteger D (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b,by push_cast;rw [ha,hb];ring⟩

theorem ScaledInteger.sub {D : ℕ} {x y : ℝ} (hx : ScaledInteger D x) (hy : ScaledInteger D y) :
    ScaledInteger D (x-y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a-b,by push_cast;rw [ha,hb];ring⟩

theorem ScaledInteger.int_mul {D : ℕ} {x : ℝ} (hx : ScaledInteger D x) (z : ℤ) :
    ScaledInteger D ((z : ℝ)*x) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨z*a,by push_cast;rw [ha];ring⟩

theorem ScaledInteger.inv_of_dvd {D d : ℕ} (hd : 0<d) (h : d∣D) :
    ScaledInteger D ((d : ℝ)⁻¹) := by
  obtain ⟨q,rfl⟩ := h
  refine ⟨(q : ℤ),?_⟩
  have hd' : (d : ℝ)≠0 := by positivity
  push_cast
  field_simp

theorem height_denominator (k : ℕ) (j : Fin k) : ScaledInteger (inputDenom k) (height (j.val+1)) := by
  have h : 8^(j.val+1)∣inputDenom k := by
    apply dvd_trans (pow_dvd_pow 8 (by omega : j.val+1 ≤ k))
    exact dvd_mul_of_dvd_left (dvd_mul_left (8^k) 2) _
  simpa only [Nat.cast_pow,Nat.cast_ofNat,height] using
    ScaledInteger.inv_of_dvd (by positivity : 0<8^(j.val+1)) h

theorem half_a_denominator (k : ℕ) (j : Fin k) :
    ScaledInteger (inputDenom k) ((1/2:ℝ)*a j.val) := by
  have hm : massNat j.val∣∏ i∈Finset.range k,massNat i :=
    Finset.dvd_prod_of_mem (fun i => massNat i) (Finset.mem_range.mpr j.isLt)
  have h : 2*massNat j.val∣inputDenom k := by
    unfold inputDenom
    rw [mul_assoc]
    exact Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_right hm _)
  have hi := ScaledInteger.inv_of_dvd (Nat.mul_pos (by decide) (massNat_pos j.val)) h
  simpa only [Nat.cast_mul,Nat.cast_ofNat,massNat_cast,mul_inv_rev,a,one_div,mul_comm] using hi

theorem half_prefix_denominator (k : ℕ) (j : Fin k) (i : Coord k) :
    ScaledInteger (inputDenom k) ((1/2:ℝ)*prefixOptimum k j.val i) := by
  rcases i with _ | ⟨l,t⟩
  · exact half_a_denominator k j
  · rw [prefixOptimum_some]
    split_ifs
    · have h := (half_a_denominator k j).int_mul ((8:ℤ)^(l.val+1))
      convert h using 1
      push_cast
      ring
    · simpa using ScaledInteger.zero (inputDenom k)

theorem single_denominator {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} {x : ℝ}
    (hx : ScaledInteger D x) (i j : κ) : ScaledInteger D (EuclideanSpace.single i x j) := by
  by_cases h : j=i
  · subst j;simpa using hx
  · simpa [PiLp.single_apply,h] using ScaledInteger.zero D

/-- Integrality of every actual reference coordinate after scaling by the
printed denominator, including all old optimum components in p_j. -/
theorem vertices_denominator (k : ℕ) (i j : Coord k) :
    ScaledInteger (inputDenom k) (vertices k j i) := by
  rcases j with _ | ⟨j,t⟩
  · simpa only [Int.cast_one,vertices_none,base] using
      single_denominator (ScaledInteger.intCast (inputDenom k) 1) none i
  · have hh := height_denominator k j
    have hM : ScaledInteger (inputDenom k) (oscillation (j.val+1)) := by
      refine ⟨(inputDenom k : ℤ)*(2:ℤ)^(3*(j.val+1)^2-(j.val+1)+1),?_⟩
      push_cast
      rfl
    have h4M : ScaledInteger (inputDenom k) (4*oscillation (j.val+1)) := by
      simpa only [Int.cast_ofNat] using hM.int_mul 4
    fin_cases t
    · exact (((half_prefix_denominator k j i).add (single_denominator hh (some (j,0)) i)).add
        (single_denominator hM (some (j,1)) i)).add (single_denominator hh (some (j,2)) i)
    · exact (single_denominator hh (some (j,0)) i).add (single_denominator h4M (some (j,1)) i)
    · exact (single_denominator hh (some (j,0)) i).sub (single_denominator h4M (some (j,1)) i)

theorem lifted_vertices_denominator (k : ℕ) (i : Option (Coord k)) (j : Coord k) :
    ScaledInteger (inputDenom k) (Lift.column (vertices k j) i) := by
  cases i with
  | none =>
    change ScaledInteger (inputDenom k) 1
    simpa only [Int.cast_one] using ScaledInteger.intCast (inputDenom k) 1
  | some i => exact vertices_denominator k i j

theorem lifted_target_denominator (k : ℕ) (i : Option (Coord k)) :
    ScaledInteger (inputDenom k) (Lift.target (ι := Coord k) i) := by
  cases i with
  | none =>
    change ScaledInteger (inputDenom k) 1
    simpa only [Int.cast_one] using ScaledInteger.intCast (inputDenom k) 1
  | some _ => exact ScaledInteger.zero (inputDenom k)

end
end SPLP.Simplex
