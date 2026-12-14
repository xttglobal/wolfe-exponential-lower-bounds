/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalProgram
import SPLP.BinaryFractionBounds

namespace SPLP.RationalProgram.Expr
open Encoding
noncomputable section

/-- Postorder evaluation records one result for each arithmetic or order node. -/
def trace : Expr → List ℚ
  | zero | one => []
  | add a b => trace a ++ trace b ++ [(add a b).value]
  | sub a b => trace a ++ trace b ++ [(sub a b).value]
  | mul a b => trace a ++ trace b ++ [(mul a b).value]
  | div a b => trace a ++ trace b ++ [(div a b).value]
  | min a b => trace a ++ trace b ++ [(min a b).value]
  | max a b => trace a ++ trace b ++ [(max a b).value]
  | neg a => trace a ++ [(neg a).value]
  | abs a => trace a ++ [(abs a).value]

@[simp] theorem trace_length (e : Expr) : e.trace.length=e.work := by
  induction e <;> simp_all [trace,work,Nat.add_assoc]

theorem fraction (e : Expr) (he : e.Valid) : FractionBound e.real (2^e.work) := by
  induction e with
  | zero => simpa [work] using FractionBound.nat_two_pow 0 0 (by decide)
  | one => simpa [work] using FractionBound.nat_two_pow 1 0 (by decide)
  | add a b ia ib => simpa only [real_add,work] using (ia he.1).add_two_pow (ib he.2)
  | sub a b ia ib => simpa only [real_sub,work] using (ia he.1).sub_two_pow (ib he.2)
  | mul a b ia ib =>
    rw [real_mul,work]
    exact ((ia he.1).mul_two_pow (ib he.2)).mono_two_pow (by omega)
  | div a b ia ib =>
    have hb : b.real ≠ 0 := by
      unfold real
      exact_mod_cast he.2.2
    rw [real_div,work]
    exact ((ia he.1).div_two_pow (ib he.2.1) hb).mono_two_pow (by omega)
  | neg a ia =>
    rw [real_neg,work]
    exact (ia he).neg.mono_two_pow (by omega)
  | abs a ia =>
    rw [real_abs]
    rcases le_total 0 a.real with h | h
    · rw [abs_of_nonneg h];exact (ia he).mono_two_pow (by simp only [work];omega)
    · rw [abs_of_nonpos h];exact (ia he).neg.mono_two_pow (by simp only [work];omega)
  | min a b ia ib =>
    rw [real_min]
    rcases le_total a.real b.real with h | h
    · rw [min_eq_left h];exact (ia he.1).mono_two_pow (by simp only [work];omega)
    · rw [min_eq_right h];exact (ib he.2).mono_two_pow (by simp only [work];omega)
  | max a b ia ib =>
    rw [real_max]
    rcases le_total a.real b.real with h | h
    · rw [max_eq_right h];exact (ib he.2).mono_two_pow (by simp only [work];omega)
    · rw [max_eq_left h];exact (ia he.1).mono_two_pow (by simp only [work];omega)

theorem trace_fraction (e : Expr) (he : e.Valid) (q : ℚ) (hq : q ∈ e.trace) :
    FractionBound (q : ℝ) (2^e.work) := by
  induction e with
  | zero => simp [trace] at hq
  | one => simp [trace] at hq
  | neg a ia | abs a ia =>
    simp only [trace,List.mem_append,List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact (ia he hq).mono_two_pow (by simp only [work];omega)
    · exact fraction _ he
  | add a b ia ib | sub a b ia ib | mul a b ia ib | min a b ia ib | max a b ia ib =>
    simp only [trace,List.mem_append,List.mem_singleton] at hq
    rcases hq with (hq | hq) | rfl
    · exact (ia he.1 hq).mono_two_pow (by simp only [work];omega)
    · exact (ib he.2 hq).mono_two_pow (by simp only [work];omega)
    · exact fraction _ he
  | div a b ia ib =>
    simp only [trace,List.mem_append,List.mem_singleton] at hq
    rcases hq with (hq | hq) | rfl
    · exact (ia he.1 hq).mono_two_pow (by simp only [work];omega)
    · exact (ib he.2.1 hq).mono_two_pow (by simp only [work];omega)
    · exact fraction _ he

theorem value_bits (e : Expr) (he : e.Valid) : rationalBits e.value ≤ 4*e.work+3 := by
  obtain ⟨q,hq,hb⟩ := (fraction e he).bits_two_pow
  have h : q=e.value := by
    unfold real at hq
    exact_mod_cast hq
  simpa only [h] using hb

theorem trace_bits (e : Expr) (he : e.Valid) (q : ℚ) (hq : q ∈ e.trace) :
    rationalBits q ≤ 4*e.work+3 := by
  obtain ⟨r,hr,hb⟩ := (trace_fraction e he q hq).bits_two_pow
  have h : r=q := by exact_mod_cast hr
  simpa only [h] using hb

end
end SPLP.RationalProgram.Expr
