/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexNNLSPrice

namespace SPLP.Simplex
noncomputable section

theorem padded_optimum_norm_sq (k : ℕ) : ‖pad k (optimum k)‖^2=a k := by
  rw [← real_inner_self_eq_norm_sq,pad_inner,real_inner_self_eq_norm_sq,optimum_norm_sq]

theorem initial_nnls_price_p (k : ℕ) : nnlsPrice (k+1) (pad k (optimum k)) (newPIndex k)=
    -(eta (k+1)/(1+a k)*a k)/2 := by
  have hp : inner ℝ (p (Fin.last k)) (pad k (optimum k))=a k/2 := by
    rw [real_inner_comm,pad_inner_new_p,real_inner_self_eq_norm_sq,optimum_norm_sq]
  simp only [nnlsPrice_eq,newPIndex,nnlsWeight_p,vertices_p,Fin.val_last,padded_optimum_norm_sq,hp]
  ring

theorem initial_nnls_price_r (k : ℕ) : nnlsPrice (k+1) (pad k (optimum k)) (newRIndex k)=
    -(2/5:ℝ)*(eta (k+1)/(1+a k)*a k) := by
  have hr : inner ℝ (r (Fin.last k)) (pad k (optimum k))=0 := by
    rw [real_inner_comm,pad_inner_new_r]
  simp only [nnlsPrice_eq,newRIndex,nnlsWeight_r,vertices_r,Fin.val_last,padded_optimum_norm_sq,hr]
  ring

theorem initial_nnls_price_s (k : ℕ) : nnlsPrice (k+1) (pad k (optimum k)) (newSIndex k)=
    -(2/5:ℝ)*(eta (k+1)/(1+a k)*a k) := by
  have hs : inner ℝ (s (Fin.last k)) (pad k (optimum k))=0 := by
    rw [real_inner_comm,pad_inner_new_s]
  simp only [nnlsPrice_eq,newSIndex,nnlsWeight_s,vertices_s,Fin.val_last,padded_optimum_norm_sq,hs]
  ring

theorem initial_old_nnls_price_nonneg (k : ℕ) (i : Coord k) :
    0≤nnlsPrice (k+1) (pad k (optimum k)) (padIndex k i) := by
  apply nnlsPrice_nonneg
  rw [← pad_vertices,pad_inner,padded_optimum_norm_sq]
  exact sub_nonneg.mpr (vertex_inner_optimum k i)

/-- The printed weights force p to enter first at the old optimum: its
negative gradient is strictly smaller than those of r, s and every old point. -/
theorem initial_unique_nnls_entering (k : ℕ) :
    nnlsPrice (k+1) (pad k (optimum k)) (newPIndex k)<0 ∧
      ∀ i : Coord (k+1),i≠newPIndex k →
        nnlsPrice (k+1) (pad k (optimum k)) (newPIndex k)<
          nnlsPrice (k+1) (pad k (optimum k)) i := by
  have hC : 0<eta (k+1)/(1+a k)*a k :=
    mul_pos (div_pos (eta_pos _) (by linarith [a_pos k])) (a_pos k)
  have hp : nnlsPrice (k+1) (pad k (optimum k)) (newPIndex k)<0 := by
    rw [initial_nnls_price_p]
    linarith
  refine ⟨hp,?_⟩
  intro i hi
  rcases coord_old_or_new k i with ⟨j,rfl⟩ | he | rfl | rfl
  · exact hp.trans_le (initial_old_nnls_price_nonneg k j)
  · exact (hi he).elim
  · rw [initial_nnls_price_p,initial_nnls_price_r]
    linarith
  · rw [initial_nnls_price_p,initial_nnls_price_s]
    linarith

end
end SPLP.Simplex
