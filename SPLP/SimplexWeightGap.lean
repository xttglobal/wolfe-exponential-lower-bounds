/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexMinorGap

namespace SPLP.Simplex
noncomputable section

theorem eta_antitone : Antitone eta := by
  intro i j hij
  unfold eta
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hij 4))

/-- This includes level zero: the unique base weight is one. -/
theorem nnlsWeight_lower (k : ℕ) (i : Coord k) : (2/5:ℝ)*eta k ≤ nnlsWeight k i := by
  have heta : eta k ≤ 1 := by simpa [eta] using eta_antitone (Nat.zero_le k)
  have hepos := eta_pos k
  rcases i with _ | ⟨j,t⟩
  · rw [nnlsWeight_base]
    linarith
  · have hle := eta_antitone (show j.val+1 ≤ k by omega)
    change (2/5:ℝ)*eta k ≤ if t=0 then eta (j.val+1) else (2/5:ℝ)*eta (j.val+1)
    split_ifs <;> linarith

/-- Exact strict separation of the printed diagonal scales from the
certified old nonzero-gradient gap, for every level including the base. -/
theorem eta_gradient_separation (k : ℕ) :
    2*eta (k+1)<(2/5:ℝ)*eta k/(2:ℝ)^(64*(k+1)^3) := by
  have he : 100*k^4+64*(k+1)^3+3 ≤ 100*(k+1)^4 := by
    have h : 100*(k+1)^4=100*k^4+64*(k+1)^3+3+
        (336*k^3+408*k^2+208*k+33) := by ring
    rw [h]
    omega
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he
  have hden : 5*((2:ℝ)^(100*k^4)*2^(64*(k+1)^3))<2^(100*(k+1)^4) := by
    rw [pow_add,pow_add] at hpow
    norm_num at hpow
    have hp : 0<(2:ℝ)^(100*k^4)*2^(64*(k+1)^3) := by positivity
    nlinarith
  unfold eta
  have h0 : (0:ℝ)<2^(100*k^4) := by positivity
  have h1 : (0:ℝ)<2^(100*(k+1)^4) := by positivity
  have h2 : (0:ℝ)<2^(64*(k+1)^3) := by positivity
  field_simp
  nlinarith

end
end SPLP.Simplex
