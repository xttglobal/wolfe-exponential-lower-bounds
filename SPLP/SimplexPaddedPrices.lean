/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexWeightedGap
import SPLP.NNLSCanonical

namespace SPLP.Simplex
noncomputable section

theorem padded_norm (k : ℕ) (z : Space k) : ‖pad k z‖=‖z‖ := (padIsometry k).norm_map z

/-- Before a new label is inserted, every old weighted price is literally
unchanged by padding, not just unchanged up to order. -/
theorem padded_old_price (k : ℕ) (z : Space k) (i : Coord k) :
    nnlsPrice (k+1) (pad k z) (padIndex k i)=nnlsPrice k z i := by
  rw [nnlsPrice_eq,nnlsWeight_pad,← pad_vertices,pad_inner,padded_norm,nnlsPrice_eq]

theorem padded_new_p_price (k : ℕ) (z : Space k) :
    nnlsPrice (k+1) (pad k z) (newPIndex k)=
      eta (k+1)/(1+‖z‖^2)*(inner ℝ z (optimum k)/2-‖z‖^2) := by
  have hp : inner ℝ (p (Fin.last k)) (pad k z)=inner ℝ z (optimum k)/2 := by
    rw [real_inner_comm,pad_inner_new_p]
  simp only [nnlsPrice_eq,newPIndex,nnlsWeight_p,vertices_p,Fin.val_last,padded_norm,hp]

theorem padded_new_r_price (k : ℕ) (z : Space k) :
    nnlsPrice (k+1) (pad k z) (newRIndex k)=
      -((2/5:ℝ)*eta (k+1))*‖z‖^2/(1+‖z‖^2) := by
  have hr : inner ℝ (r (Fin.last k)) (pad k z)=0 := by rw [real_inner_comm,pad_inner_new_r]
  simp only [nnlsPrice_eq,newRIndex,nnlsWeight_r,vertices_r,Fin.val_last,padded_norm,hr]
  ring

theorem padded_new_s_price (k : ℕ) (z : Space k) :
    nnlsPrice (k+1) (pad k z) (newSIndex k)=
      -((2/5:ℝ)*eta (k+1))*‖z‖^2/(1+‖z‖^2) := by
  have hs : inner ℝ (s (Fin.last k)) (pad k z)=0 := by rw [real_inner_comm,pad_inner_new_s]
  simp only [nnlsPrice_eq,newSIndex,nnlsWeight_s,vertices_s,Fin.val_last,padded_norm,hs]
  ring

/-- The printed bound 2 eta holds for every padded normalized point,
so no bound on the size of a particular old iterate is assumed. -/
theorem padded_new_p_price_bound (k : ℕ) (z : Space k) :
    |nnlsPrice (k+1) (pad k z) (newPIndex k)| ≤ 2*eta (k+1) := by
  have ho : ‖optimum k‖ ≤ 1 := by
    have h := optimum_norm_sq k
    nlinarith [a_le_one k,norm_nonneg (optimum k)]
  have hi : |inner ℝ z (optimum k)| ≤ ‖z‖ :=
    (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg z])
  have hsub : |inner ℝ z (optimum k)/2-‖z‖^2| ≤ |inner ℝ z (optimum k)/2|+|‖z‖^2| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (inner ℝ z (optimum k)/2) (-(‖z‖^2))
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg ‖z‖)] at hsub
  have hb : |inner ℝ z (optimum k)/2-‖z‖^2| ≤ 2*(1+‖z‖^2) := by
    nlinarith [sq_nonneg (‖z‖-1)]
  rw [padded_new_p_price,abs_mul,abs_of_pos (div_pos (eta_pos _) (by positivity))]
  calc
    _ ≤ eta (k+1)/(1+‖z‖^2)*(2*(1+‖z‖^2)) :=
      mul_le_mul_of_nonneg_left hb (div_pos (eta_pos _) (by positivity)).le
    _ = 2*eta (k+1) := by field_simp

theorem padded_pair_price_bound (k : ℕ) (z : Space k) :
    |(-((2/5:ℝ)*eta (k+1)))*‖z‖^2/(1+‖z‖^2)| ≤ 2*eta (k+1) := by
  have he := eta_pos (k+1)
  rw [abs_div,abs_mul,abs_neg,abs_of_pos (by positivity : (0:ℝ)<(2/5:ℝ)*eta (k+1)),
    abs_of_nonneg (sq_nonneg _),abs_of_pos (by positivity : (0:ℝ)<1+‖z‖^2)]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<1+‖z‖^2)).mpr
  nlinarith [sq_nonneg ‖z‖]

theorem padded_new_price_bound (k : ℕ) (z : Space k) (i : Fin 3) :
    |nnlsPrice (k+1) (pad k z) (some (Fin.last k,i))| ≤ 2*eta (k+1) := by
  fin_cases i
  · exact padded_new_p_price_bound k z
  · change |nnlsPrice (k+1) (pad k z) (newRIndex k)| ≤ 2*eta (k+1)
    rw [padded_new_r_price]
    exact padded_pair_price_bound k z
  · change |nnlsPrice (k+1) (pad k z) (newSIndex k)| ≤ 2*eta (k+1)
    rw [padded_new_s_price]
    exact padded_pair_price_bound k z

end
end SPLP.Simplex
