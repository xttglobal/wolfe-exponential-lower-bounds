/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteBiasedCoins

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The recursive lower-tail probabilities of independent Bernoulli
trials. A separate law bridge identifies this recurrence with product coins. -/
def bernoulliBelow (p : ℝ) : ℕ → ℕ → ℝ
  | 0, t => if 0 < t then 1 else 0
  | _ + 1, 0 => 0
  | m + 1, t + 1 => (1 - p) * bernoulliBelow p m (t + 1) + p * bernoulliBelow p m t

theorem bernoulliBelow_zero (p : ℝ) (m : ℕ) : bernoulliBelow p m 0 = 0 := by
  cases m <;> rfl

theorem mass_count_fibre (b : ℝ) (E : (ι → Bool) → Prop)
    (S : (ι → Bool) → ℕ) (t : ℕ) :
    mass b (fun w => E w ∧ S w = t) =
      mass b (fun w => E w ∧ S w < t + 1) - mass b (fun w => E w ∧ S w < t) := by
  unfold mass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases he : E w
  · rcases lt_trichotomy (S w) t with hs | hs | hs
    · have hlt : S w < t + 1 := by omega
      simp [he, hs, hlt, hs.ne]
    · simp [he, hs]
    · have hlt : ¬S w < t + 1 := by omega
      have hlt' : ¬S w < t := by omega
      simp [he, hlt, hlt', hs.ne']
  · simp [he]

/-- Exact one-step lower-tail recursion, without any independence assumption. -/
theorem mass_step_below (b : ℝ) (E : (ι → Bool) → Prop)
    (S T : (ι → Bool) → ℕ) (X : (ι → Bool) → Bool)
    (hstep : ∀ w, E w → T w = S w + if X w then 1 else 0) (t : ℕ) :
    mass b (fun w => E w ∧ T w < t + 1) =
      mass b (fun w => E w ∧ S w < t + 1) -
        mass b (fun w => (E w ∧ S w = t) ∧ X w = true) := by
  unfold mass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases he : E w
  · by_cases hx : X w = true
    ·
      rcases lt_trichotomy (S w) t with hs | hs | hs
      · have hlt : S w < t + 1 := by omega
        simp [he, hstep w he, hx, hs, hlt, hs.ne]
      · simp [he, hstep w he, hx, hs]
      · have hlt : ¬S w < t + 1 := by omega
        have hlt' : ¬S w < t := by omega
        simp [he, hstep w he, hx, hlt, hlt', hs.ne']
    · simp [he, hstep w he, hx]
  · simp [he]

/-- A per-fibre success bound gives the Bernoulli lower-tail recursion. -/
theorem mass_step_below_le (b p : ℝ) (E : (ι → Bool) → Prop)
    (S T : (ι → Bool) → ℕ) (X : (ι → Bool) → Bool)
    (hstep : ∀ w, E w → T w = S w + if X w then 1 else 0)
    (hexpose : ∀ t, p * mass b (fun w => E w ∧ S w = t) ≤
      mass b (fun w => (E w ∧ S w = t) ∧ X w = true)) (t : ℕ) :
    mass b (fun w => E w ∧ T w < t + 1) ≤
      (1 - p) * mass b (fun w => E w ∧ S w < t + 1) +
        p * mass b (fun w => E w ∧ S w < t) := by
  rw [mass_step_below b E S T X hstep t]
  have hh := hexpose t
  rw [mass_count_fibre b E S t] at hh
  nlinarith only [hh]

/-- Finite sequential Bernoulli comparison. The conditional lower bound
is required only on fibres of the preceding success count. Zero-mass
events need no special treatment and no auxiliary coupling is assumed. -/
theorem sequential_below_le (b p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (E : (ι → Bool) → Prop) (S : ℕ → (ι → Bool) → ℕ)
    (X : ℕ → (ι → Bool) → Bool)
    (hzero : ∀ w, E w → S 0 w = 0)
    (m : ℕ)
    (hstep : ∀ i, i < m → ∀ w, E w → S (i + 1) w = S i w + if X i w then 1 else 0)
    (hexpose : ∀ i, i < m → ∀ t, p * mass b (fun w => E w ∧ S i w = t) ≤
      mass b (fun w => (E w ∧ S i w = t) ∧ X i w = true)) (t : ℕ) :
    mass b (fun w => E w ∧ S m w < t) ≤ mass b E * bernoulliBelow p m t := by
  have hmain (k : ℕ) : k ≤ m → ∀ u,
      mass b (fun w => E w ∧ S k w < u) ≤ mass b E * bernoulliBelow p k u := by
    induction k with
    | zero =>
      intro _ u
      by_cases ht : 0 < u
      · have hh : mass b (fun w => E w ∧ S 0 w < u) = mass b E := by
          apply mass_congr
          intro w
          constructor
          · exact And.left
          · intro he
            exact ⟨he, by rwa [hzero w he]⟩
        simp only [hh, bernoulliBelow, if_pos ht, mul_one, le_refl]
      · have ht0 : u = 0 := by omega
        subst u
        simp [mass, bernoulliBelow]
    | succ k ih =>
      intro hk u
      have hkm : k < m := by omega
      have hle : k ≤ m := hkm.le
      cases u with
      | zero => simp [mass, bernoulliBelow]
      | succ u =>
        calc
          _ ≤ (1 - p) * mass b (fun w => E w ∧ S k w < u + 1) +
                p * mass b (fun w => E w ∧ S k w < u) :=
            mass_step_below_le b p E (S k) (S (k + 1)) (X k)
              (hstep k hkm) (hexpose k hkm) u
          _ ≤ (1 - p) * (mass b E * bernoulliBelow p k (u + 1)) +
                p * (mass b E * bernoulliBelow p k u) :=
            add_le_add (mul_le_mul_of_nonneg_left (ih hle (u + 1)) (sub_nonneg.mpr hp1))
              (mul_le_mul_of_nonneg_left (ih hle u) hp)
          _ = _ := by rw [bernoulliBelow]; ring
  exact hmain m le_rfl t

end
end SPLP.FiniteCoins
