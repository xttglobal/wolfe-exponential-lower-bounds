/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RatioPolynomialCertificate

namespace SPLP.Encoding
noncomputable section

/-- A fixed denominator, without prematurely bounding its numerator. -/
def IntegerScaled (d : ℕ) (x : ℝ) : Prop := ∃ a : ℤ, (a : ℝ) = (d : ℝ)*x

theorem IntegerScaled.integer (d : ℕ) (a : ℤ) : IntegerScaled d (a : ℝ) := by
  exact ⟨d*a, by push_cast; rfl⟩

theorem IntegerScaled.zero (d : ℕ) : IntegerScaled d 0 := by
  simpa using IntegerScaled.integer d 0

theorem IntegerScaled.one (d : ℕ) : IntegerScaled d 1 := by
  simpa using IntegerScaled.integer d 1

theorem IntegerScaled.add {d : ℕ} {x y : ℝ}
    (hx : IntegerScaled d x) (hy : IntegerScaled d y) : IntegerScaled d (x+y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a+b, by push_cast; rw [ha,hb]; ring⟩

theorem IntegerScaled.sub {d : ℕ} {x y : ℝ}
    (hx : IntegerScaled d x) (hy : IntegerScaled d y) : IntegerScaled d (x-y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a-b, by push_cast; rw [ha,hb]; ring⟩

theorem IntegerScaled.mul {d e : ℕ} {x y : ℝ}
    (hx : IntegerScaled d x) (hy : IntegerScaled e y) : IntegerScaled (d*e) (x*y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a*b, by push_cast; rw [ha,hb]; ring⟩

theorem IntegerScaled.mul_int {d : ℕ} {x : ℝ}
    (hx : IntegerScaled d x) (b : ℤ) : IntegerScaled d ((b : ℝ)*x) := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨b*a, by push_cast; rw [ha]; ring⟩

theorem IntegerScaled.enlarge {d : ℕ} {x : ℝ}
    (hx : IntegerScaled d x) (e : ℕ) : IntegerScaled (e*d) x := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨e*a, by push_cast; rw [ha]; ring⟩

theorem IntegerScaled.sum {ι : Type} (S : Finset ι) {d : ℕ} {x : ι → ℝ}
    (hx : ∀ i ∈ S, IntegerScaled d (x i)) : IntegerScaled d (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IntegerScaled.zero d
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hx i (by simp)).add (ih (fun j hj => hx j (by simp [hj])))

theorem IntegerScaled.inv_of_dvd {s d : ℕ} (hs : 0 < s) (hdiv : s ∣ d) :
    IntegerScaled d ((s : ℝ)⁻¹) := by
  obtain ⟨e,rfl⟩ := hdiv
  refine ⟨e, ?_⟩
  have hsR : (s : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Magnitude is bounded only after all additions have shared a denominator. -/
theorem IntegerScaled.fractionBound {d D M : ℕ} {x : ℝ}
    (hx : IntegerScaled d x) (hd : 0 < d) (hdD : d ≤ D) (hM : 1 ≤ M)
    (habs : |x| ≤ (M : ℝ)) : FractionBound x (M*D) := by
  obtain ⟨a,ha⟩ := hx
  have hdR : (0 : ℝ) < d := by positivity
  have haR : (a.natAbs : ℝ) ≤ (M*d : ℕ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, ha, abs_mul, abs_of_pos hdR]
    push_cast
    nlinarith
  have haN : a.natAbs ≤ M*d := by exact_mod_cast haR
  refine ⟨a,d,hd,haN.trans (Nat.mul_le_mul_left M hdD),?_,?_⟩
  · exact hdD.trans (Nat.le_mul_of_pos_left _ (by omega))
  · exact (eq_div_iff hdR.ne').mpr (by simpa only [mul_comm] using ha.symm)

theorem abs_sum_le_card_mul {ι : Type} (S : Finset ι) {x : ι → ℝ} {M : ℝ}
    (h : ∀ i ∈ S, |x i| ≤ M) : |∑ i ∈ S, x i| ≤ S.card*M := by
  calc
    _ ≤ ∑ i ∈ S, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, M := Finset.sum_le_sum h
    _ = _ := by simp

end
end SPLP.Encoding
