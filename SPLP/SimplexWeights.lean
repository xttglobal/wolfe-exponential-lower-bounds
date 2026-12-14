/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexResetFamily

namespace SPLP.Simplex
noncomputable section

/-- The exact printed scale eta_j=2^(-100j^4). -/
def eta (j : ℕ) : ℝ := ((2:ℝ)^(100*j^4))⁻¹

def nnlsWeight (k : ℕ) : Coord k → ℝ
  | none => 1
  | some (j,t) => if t=0 then eta (j.val+1) else (2/5:ℝ)*eta (j.val+1)

theorem eta_pos (j : ℕ) : 0<eta j := by unfold eta;positivity

theorem nnlsWeight_pos (k : ℕ) (i : Coord k) : 0<nnlsWeight k i := by
  rcases i with _ | ⟨j,t⟩
  · norm_num [nnlsWeight]
  · dsimp [nnlsWeight]
    have h := eta_pos (j.val+1)
    split_ifs <;> positivity

@[simp] theorem nnlsWeight_base (k : ℕ) : nnlsWeight k none=1 := rfl
@[simp] theorem nnlsWeight_p {k : ℕ} (j : Fin k) : nnlsWeight k (some (j,0))=eta (j.val+1) := by
  simp [nnlsWeight]
@[simp] theorem nnlsWeight_r {k : ℕ} (j : Fin k) : nnlsWeight k (some (j,1))=(2/5:ℝ)*eta (j.val+1) := by
  simp [nnlsWeight]
@[simp] theorem nnlsWeight_s {k : ℕ} (j : Fin k) : nnlsWeight k (some (j,2))=(2/5:ℝ)*eta (j.val+1) := by
  simp [nnlsWeight]

theorem nnlsWeight_pad (k : ℕ) (i : Coord k) : nnlsWeight (k+1) (padIndex k i)=nnlsWeight k i := by
  rcases i with _ | ⟨j,t⟩ <;> rfl

/-- Restriction of the printed full NNLS weights to the actual reset corral. -/
def resetNNLSWeight (k : ℕ) : Option (Option (TerminalIndex k)) → ℝ :=
  nnlsWeight (k+1) ∘ resetFamilyIndex k

theorem resetNNLSWeight_pos (k : ℕ) (i : Option (Option (TerminalIndex k))) :
    0<resetNNLSWeight k i := nnlsWeight_pos (k+1) _

end
end SPLP.Simplex
