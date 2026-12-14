/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexParameters

namespace SPLP.Simplex.Reset
noncomputable section

/-- The two-variable objective after restricting to any remaining old subset.
The parameter q is that subset's actual squared affine-minimum norm. -/
def objective (a h M q β γ : ℝ) : ℝ :=
  a*(β+γ/2)^2+h^2*(1-β)^2+M^2*(5*γ+4*β-4)^2+h^2*γ^2+(q-a)*β^2

def L (a h : ℝ) : ℝ := a/4+h^2

def E (a h M : ℝ) : ℝ := 25*M^2+L a h

def cross (a M : ℝ) : ℝ := a/2+20*M^2

def determinant (a h M q : ℝ) : ℝ := E a h M*(q+h^2+16*M^2)-(cross a M)^2

def numerator (a h M : ℝ) : ℝ := M^2*(6*a-41*h^2)-h^2*L a h

def beta (a h M q : ℝ) : ℝ := -(numerator a h M)/determinant a h M q

def gamma (a h M q : ℝ) : ℝ := (20*M^2-cross a M*beta a h M q)/E a h M

def theta (a h M : ℝ) : ℝ := 20*M^2/E a h M

def firstT (a h M : ℝ) : ℝ := a/(2*(M^2+a/4+2*h^2))

theorem E_pos {a h M : ℝ} (ha : 0<a) : 0<E a h M := by
  unfold E L
  nlinarith [sq_nonneg M,sq_nonneg h]

theorem determinant_expansion (a h M q : ℝ) :
    determinant a h M q = (q-a)*E a h M + M^2*(9*a+41*h^2)+5*a*h^2/4+h^4 := by
  unfold determinant E L cross
  ring

theorem determinant_pos {a h M q : ℝ} (ha : 0<a) (hh : 0<h) (hq : a≤q) :
    0<determinant a h M q := by
  rw [determinant_expansion]
  have hqa : 0≤q-a := sub_nonneg.mpr hq
  have hE := E_pos (h := h) (M := M) ha
  positivity

theorem numerator_pos {a h M : ℝ} (ha : 0<a) (ha1 : a≤1)
    (hh : h^2<a/16) (hM : 8≤M) : 0<numerator a h M := by
  have ha2 : a^2≤a := by nlinarith
  have hMsq : 64≤M^2 := by nlinarith
  have hh1 : h^2≤a := by nlinarith [sq_nonneg h]
  have hL : 0≤L a h ∧ L a h≤a := by unfold L;constructor <;> nlinarith [sq_nonneg h]
  have hsmall : h^2*L a h≤a^2 := by
    calc
      _ ≤ a*a := mul_le_mul hh1 hL.2 hL.1 ha.le
      _ = a^2 := by ring
  have hterm : 3*a<6*a-41*h^2 := by nlinarith
  have hlarge := mul_lt_mul_of_pos_left hterm (show 0<M^2 by nlinarith)
  have hbound := mul_le_mul_of_nonneg_left hMsq (show 0≤3*a by positivity)
  unfold numerator
  nlinarith only [hlarge,hsmall,ha2,hbound,ha]

theorem determinant_numerator_identity (a h M q : ℝ) :
    2*determinant a h M q-3*numerator a h M =
      2*(q-a)*E a h M + h^2*(205*M^2+13*a/4+5*h^2) := by
  unfold determinant numerator E L cross
  ring

/-- The old aggregate coefficient stays in (-2/3,0) for every remaining
old subset, however much its squared affine-minimum norm q increases. -/
theorem beta_bounds {a h M q : ℝ} (ha : 0<a) (ha1 : a≤1) (hh0 : 0<h)
    (hh : h^2<a/16) (hM : 8≤M) (hq : a≤q) :
    -(2:ℝ)/3<beta a h M q ∧ beta a h M q<0 := by
  have hD := determinant_pos (M := M) ha hh0 hq
  have hN := numerator_pos ha ha1 hh hM
  constructor
  · unfold beta
    rw [lt_div_iff₀ hD]
    have hqa : 0≤q-a := sub_nonneg.mpr hq
    have hE := E_pos (h := h) (M := M) ha
    have hdiff : 0<2*determinant a h M q-3*numerator a h M := by
      rw [determinant_numerator_identity]
      positivity
    linarith
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos hN) hD

theorem gamma_equation {a h M q : ℝ} (ha : 0<a) :
    E a h M*gamma a h M q + cross a M*beta a h M q=20*M^2 := by
  unfold gamma
  field_simp [(E_pos (h := h) (M := M) ha).ne']
  ring

theorem beta_equation {a h M q : ℝ} (ha : 0<a) (hh : 0<h) (hq : a≤q) :
    (q+h^2+16*M^2)*beta a h M q+cross a M*gamma a h M q=h^2+16*M^2 := by
  have hE := (E_pos (h := h) (M := M) ha).ne'
  have hD := (determinant_pos (M := M) ha hh hq).ne'
  have hbeta : determinant a h M q*beta a h M q = -numerator a h M := by
    unfold beta
    field_simp
  apply mul_left_cancel₀ hE
  calc
    _ = determinant a h M q*beta a h M q+
        cross a M*(E a h M*gamma a h M q+cross a M*beta a h M q) := by
      unfold determinant
      ring
    _ = -numerator a h M+cross a M*(20*M^2) := by
      rw [hbeta,gamma_equation ha]
    _ = _ := by unfold numerator E cross L;ring

/-- Completing squares proves the actual unrestricted two-variable minimum.
No differentiability or presumed stationary minimizer is an input. -/
theorem objective_difference {a h M q : ℝ} (ha : 0<a) (hh : 0<h) (hq : a≤q)
    (β γ : ℝ) :
    objective a h M q β γ-objective a h M q (beta a h M q) (gamma a h M q) =
      E a h M*((γ-gamma a h M q)+(cross a M/E a h M)*(β-beta a h M q))^2+
      (determinant a h M q/E a h M)*(β-beta a h M q)^2 := by
  have h₁ := gamma_equation (q := q) (h := h) (M := M) ha
  have h₂ := beta_equation (M := M) ha hh hq
  have hE := (E_pos (h := h) (M := M) ha).ne'
  have hquad :
      objective a h M q β γ-objective a h M q (beta a h M q) (gamma a h M q) =
      (q+h^2+16*M^2)*(β-beta a h M q)^2+
      2*cross a M*(β-beta a h M q)*(γ-gamma a h M q)+
      E a h M*(γ-gamma a h M q)^2 := by
    dsimp only [objective,E,L,cross] at h₁ h₂ ⊢
    linear_combination 2*(β-beta a h M q)*h₂+2*(γ-gamma a h M q)*h₁
  rw [hquad]
  unfold determinant
  field_simp
  ring

theorem gamma_pos {a h M q : ℝ} (ha : 0<a) (ha1 : a≤1) (hh0 : 0<h)
    (hh : h^2<a/16) (hM : 8≤M) (hq : a≤q) : 0<gamma a h M q := by
  have hb := (beta_bounds ha ha1 hh0 hh hM hq).2
  have hcross : 0<cross a M := by unfold cross; nlinarith [sq_nonneg M]
  have hproduct := mul_neg_of_pos_of_neg hcross hb
  unfold gamma
  exact div_pos (by nlinarith [sq_nonneg M]) (E_pos ha)

theorem remaining_coefficient (a h M q : ℝ) (hE : E a h M≠0) :
    1-beta a h M q-gamma a h M q =
      ((1-beta a h M q)*(5*M^2+L a h)+a*beta a h M q/2)/E a h M := by
  unfold gamma
  field_simp
  unfold cross E L
  ring

theorem remaining_pos {a h M q : ℝ} (ha : 0<a) (ha1 : a≤1) (hh0 : 0<h)
    (hh : h^2<a/16) (hM : 8≤M) (hq : a≤q) :
    0<1-beta a h M q-gamma a h M q := by
  have hb := beta_bounds ha ha1 hh0 hh hM hq
  have hE := E_pos (h := h) (M := M) ha
  rw [remaining_coefficient _ _ _ _ hE.ne']
  apply div_pos _ hE
  have hMsq : 64≤M^2 := by nlinarith
  have hL : 0<L a h := by unfold L;nlinarith [sq_nonneg h]
  have hproduct := mul_pos (show 0< -beta a h M q by linarith) (show 0<5*M^2+L a h by positivity)
  have hβ := mul_lt_mul_of_pos_left hb.1 ha
  nlinarith only [hproduct,hβ,hMsq,hL,ha1]

theorem theta_bounds {a h M : ℝ} (ha : 0<a) (hM : 8≤M) :
    0<theta a h M ∧ theta a h M<1 := by
  have hE := E_pos (h := h) (M := M) ha
  have hMsq : 0<M^2 := by nlinarith
  constructor
  · exact div_pos (by positivity) hE
  · unfold theta
    rw [div_lt_one hE]
    unfold E L
    nlinarith [sq_nonneg h]

/-- Exact minimization over all real aggregate coefficients, including the
infeasible negative old coefficient that triggers the deletion loop. -/
theorem objective_minimum {a h M q : ℝ} (ha : 0<a) (hh : 0<h) (hq : a≤q) :
    (∀ β γ,objective a h M q (beta a h M q) (gamma a h M q)≤objective a h M q β γ) ∧
    (∀ β γ,objective a h M q β γ≤objective a h M q (beta a h M q) (gamma a h M q) →
      β=beta a h M q ∧ γ=gamma a h M q) := by
  have hE := E_pos (h := h) (M := M) ha
  have hD := div_pos (determinant_pos (M := M) ha hh hq) hE
  constructor
  · intro β γ
    have he := objective_difference (M := M) ha hh hq β γ
    have h₁ := mul_nonneg hE.le (sq_nonneg
      ((γ-gamma a h M q)+(cross a M/E a h M)*(β-beta a h M q)))
    have h₂ := mul_nonneg hD.le (sq_nonneg (β-beta a h M q))
    linarith
  · intro β γ hle
    have he := objective_difference (M := M) ha hh hq β γ
    have h₁ := mul_nonneg hE.le (sq_nonneg
      ((γ-gamma a h M q)+(cross a M/E a h M)*(β-beta a h M q)))
    have hβ : β=beta a h M q := by
      have hs : (β-beta a h M q)^2=0 := by nlinarith [sq_nonneg (β-beta a h M q)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
    refine ⟨hβ,?_⟩
    rw [hβ,sub_self,mul_zero,add_zero] at he
    rw [hβ] at hle
    have hs : (γ-gamma a h M q)^2=0 := by nlinarith [sq_nonneg (γ-gamma a h M q)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)

/-- The complete sign conclusion required after every possible old deletion. -/
theorem reset_projection_signs {a h M q : ℝ} (ha : 0<a) (ha1 : a≤1) (hh0 : 0<h)
    (hh : h^2<a/16) (hM : 8≤M) (hq : a≤q) :
    -(2:ℝ)/3<beta a h M q ∧ beta a h M q<0 ∧
      0<gamma a h M q ∧ 0<1-beta a h M q-gamma a h M q :=
  ⟨(beta_bounds ha ha1 hh0 hh hM hq).1,(beta_bounds ha ha1 hh0 hh hM hq).2,
    gamma_pos ha ha1 hh0 hh hM hq,remaining_pos ha ha1 hh0 hh hM hq⟩

/-- The arbitrary-subset sign conclusion with the actual printed parameters. -/
theorem printed_reset_projection_signs (j : ℕ) {q : ℝ} (hq : a j≤q) :
    -(2:ℝ)/3<beta (a j) (height (j+1)) (oscillation (j+1)) q ∧
      beta (a j) (height (j+1)) (oscillation (j+1)) q<0 ∧
      0<gamma (a j) (height (j+1)) (oscillation (j+1)) q ∧
      0<1-beta (a j) (height (j+1)) (oscillation (j+1)) q-
        gamma (a j) (height (j+1)) (oscillation (j+1)) q := by
  obtain ⟨ha,ha1,hh,h63,hM⟩ := parameter_slack j
  have hh' : (height (j+1))^2<a j/16 := by
    have h := (div_lt_iff₀ ha).mp (hh.trans h63)
    linarith
  exact reset_projection_signs ha ha1 (height_pos _) hh' hM hq

theorem firstT_bounds {a h M : ℝ} (ha : 0<a) (ha1 : a≤1) (hM : 8≤M) :
    0<firstT a h M ∧ firstT a h M<1 := by
  have hMsq : 64≤M^2 := by nlinarith
  have hd : 0<2*(M^2+a/4+2*h^2) := by nlinarith [sq_nonneg h]
  constructor
  · exact div_pos ha hd
  · unfold firstT
    rw [div_lt_one hd]
    nlinarith [sq_nonneg h]

theorem firstT_equation {a h M : ℝ} (ha : 0<a) :
    firstT a h M*(M^2+a/4+2*h^2)=a/2 := by
  have hd : 0<M^2+a/4+2*h^2 := by nlinarith [sq_nonneg h,sq_nonneg M]
  unfold firstT
  field_simp

def firstObjective (a h M t : ℝ) : ℝ := a*(1-t/2)^2+(M^2+2*h^2)*t^2

theorem firstObjective_value {a h M : ℝ} (ha : 0<a) :
    firstObjective a h M (firstT a h M)=a-a*firstT a h M/2 := by
  have he := firstT_equation (h := h) (M := M) ha
  unfold firstObjective
  linear_combination (firstT a h M)*he

theorem firstObjective_difference {a h M : ℝ} (ha : 0<a) (t : ℝ) :
    firstObjective a h M t-firstObjective a h M (firstT a h M)=
      (M^2+a/4+2*h^2)*(t-firstT a h M)^2 := by
  have he := firstT_equation (h := h) (M := M) ha
  unfold firstObjective
  linear_combination 2*(t-firstT a h M)*he

theorem first_r_excess {a h M : ℝ} (ha : 0<a) :
    firstT a h M*(h^2+4*M^2)-firstObjective a h M (firstT a h M)=
      firstT a h M*(2*M^2-3*h^2) := by
  rw [firstObjective_value ha]
  linear_combination 2*(firstT_equation (h := h) (M := M) ha)

theorem first_s_excess {a h M : ℝ} (ha : 0<a) :
    firstT a h M*(h^2-4*M^2)-firstObjective a h M (firstT a h M)=
      -firstT a h M*(6*M^2+3*h^2) := by
  rw [firstObjective_value ha]
  linear_combination 2*(firstT_equation (h := h) (M := M) ha)

theorem first_excess_signs {a h M : ℝ} (ha : 0<a) (ha1 : a≤1)
    (hh : h^2<a/16) (hM : 8≤M) :
    0<firstT a h M*(2*M^2-3*h^2) ∧ -firstT a h M*(6*M^2+3*h^2)<0 := by
  have ht := (firstT_bounds (h := h) ha ha1 hM).1
  have hMsq : 64≤M^2 := by nlinarith
  constructor
  · apply mul_pos ht
    nlinarith
  · apply mul_neg_of_neg_of_pos (neg_neg_of_pos ht)
    nlinarith [sq_nonneg h]

theorem theta_equation {a h M : ℝ} (ha : 0<a) :
    E a h M*theta a h M=20*M^2 := by
  unfold theta
  field_simp [(E_pos (h := h) (M := M) ha).ne']

theorem segment_objective_value {a h M q : ℝ} (ha : 0<a) :
    objective a h M q 0 (theta a h M)=h^2+16*M^2*L a h/E a h M := by
  unfold objective theta
  have hE := (E_pos (h := h) (M := M) ha).ne'
  field_simp
  unfold E L
  ring

theorem segment_objective_difference {a h M q : ℝ} (ha : 0<a) (γ : ℝ) :
    objective a h M q 0 γ-objective a h M q 0 (theta a h M)=
      E a h M*(γ-theta a h M)^2 := by
  have he := theta_equation (h := h) (M := M) ha
  dsimp only [objective,E,L] at he ⊢
  linear_combination 2*(γ-theta a h M)*he

theorem segment_old_excess {a h M : ℝ} (ha : 0<a) :
    a*theta a h M/2-(h^2+16*M^2*L a h/E a h M)=numerator a h M/E a h M := by
  unfold theta
  have hE := (E_pos (h := h) (M := M) ha).ne'
  field_simp
  unfold E numerator L
  ring

theorem segment_excess_signs {a h M : ℝ} (ha : 0<a) (ha1 : a≤1)
    (hh : h^2<a/16) (hM : 8≤M) :
    0<a*theta a h M/2-(h^2+16*M^2*L a h/E a h M) ∧
      -32*M^2*L a h/E a h M<0 := by
  have hE := E_pos (h := h) (M := M) ha
  constructor
  · rw [segment_old_excess ha]
    exact div_pos (numerator_pos ha ha1 hh hM) hE
  · apply div_neg_of_neg_of_pos _ hE
    have hMsq : 0<M^2 := by nlinarith
    have hL : 0<L a h := by unfold L;nlinarith [sq_nonneg h]
    nlinarith [mul_pos hMsq hL]

end
end SPLP.Simplex.Reset
