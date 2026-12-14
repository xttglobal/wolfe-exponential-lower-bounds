/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexStartGram

namespace SPLP.Simplex
noncomputable section

private theorem scaled_negative {K c B : ℝ} (hK : 0<K) (hc : 0<c) (hB : B<0) :
    K*(c*K*B-1)<0 := by
  have h := mul_neg_of_pos_of_neg (mul_pos hc hK) hB
  exact mul_neg_of_pos_of_neg hK (by linarith)

private theorem scaled_positive {K c B : ℝ} (hK : 2<K) (hc : 1≤c) (hB : 1≤B) :
    0<K*(c*K*B-1) := by
  have hK0 : 0<K := by linarith
  have h1 : K≤c*K := by nlinarith
  have h2 : c*K≤c*K*B := by nlinarith
  exact mul_pos hK0 (by linarith)

/-- All six strict local comparisons needed by the initial insertions. -/
theorem start_price_signs (k : ℕ) (j : Fin k) :
    inner ℝ (startVertex k j 2-wolfeVertices k none) (startVertex k j 0)<0 ∧
    0 < inner ℝ (startVertex k j 1-wolfeVertices k none) (startVertex k j 0) ∧
    inner ℝ (startVertex k j 2-wolfeVertices k none) (startVertex k j 1)<0 ∧
    0 < inner ℝ (startVertex k j 0-wolfeVertices k none) (startVertex k j 1) ∧
    inner ℝ (startVertex k j 1-wolfeVertices k none) (startVertex k j 2)<0 ∧
    inner ℝ (startVertex k j 1-startVertex k j 0) (startVertex k j 2)<0 := by
  rw [start_s_p_price,start_r_p_price,start_s_r_price,start_p_r_price,start_r_s_price,start_r_minus_p_at_s]
  have hK := startScale_gt_two k j
  have hH := start_height_sq_le_one (j.val+1)
  have hM : 8≤oscillation (j.val+1) := (parameter_slack j.val).2.2.2.2
  have hneg4 : 1+(height (j.val+1))^2-4*(oscillation (j.val+1))^2<0 := by nlinarith
  have hneg16 : 1+(height (j.val+1))^2-16*(oscillation (j.val+1))^2<0 := by nlinarith
  have hpos : 1≤1+(height (j.val+1))^2+4*(oscillation (j.val+1))^2 := by nlinarith [sq_nonneg (height (j.val+1))]
  refine ⟨scaled_negative (by linarith) (by norm_num) hneg4,
    scaled_positive hK (by norm_num) hpos,?_,?_,?_,?_⟩
  · simpa only [one_mul] using scaled_negative (c := 1) (by linarith : 0<startScale k j) (by norm_num) hneg16
  · have h := scaled_positive (c := 1) hK (by norm_num) hpos
    simp only [one_mul] at h
    nlinarith
  · simpa only [one_mul] using scaled_negative (c := 1) (by linarith : 0<startScale k j) (by norm_num) hneg16
  · apply mul_neg_of_pos_of_neg (by linarith : 0<startScale k j)
    have hb : -(3/2:ℝ)*(1+(height (j.val+1))^2)-6*(oscillation (j.val+1))^2 ≤ -(3/2:ℝ) := by
      nlinarith [sq_nonneg (height (j.val+1))]
    have hh := mul_le_mul_of_nonneg_left hb (by linarith : 0≤startScale k j)
    linarith

def startPartner (t : Fin 3) : Fin 3 := if t=2 then 1 else 2

/-- Within the starting level, p and r select s, while s selects r. -/
theorem start_local_unique (k : ℕ) (j : Fin k) (t : Fin 3) :
    inner ℝ (startVertex k j (startPartner t)) (startVertex k j t)<
      inner ℝ (wolfeVertices k none) (startVertex k j t) ∧
    ∀ u : Fin 3, u≠startPartner t →
      inner ℝ (startVertex k j (startPartner t)) (startVertex k j t)<
        inner ℝ (startVertex k j u) (startVertex k j t) := by
  obtain ⟨hsp,hrp,hsr,hpr,hrs,hrps⟩ := start_price_signs k j
  simp only [inner_sub_left] at hsp hrp hsr hpr hrs hrps
  have hself (t : Fin 3) : inner ℝ (wolfeVertices k none) (startVertex k j t)<
      inner ℝ (startVertex k j t) (startVertex k j t) := by
    rw [real_inner_self_eq_norm_sq]
    exact preanchor_anchor_improves k (j.val+1) (subset_convexHull ℝ _ (levelInput_mem k (some (j,t))))
  fin_cases t
  all_goals norm_num [startPartner,Fin.ext_iff]
  · refine ⟨sub_neg.mp hsp,?_⟩
    intro u hu
    fin_cases u
    · exact (sub_neg.mp hsp).trans (hself 0)
    · exact (sub_neg.mp hsp).trans (sub_pos.mp hrp)
    · exact (hu rfl).elim
  · refine ⟨sub_neg.mp hsr,?_⟩
    intro u hu
    fin_cases u
    · exact (sub_neg.mp hsr).trans (sub_pos.mp hpr)
    · exact (sub_neg.mp hsr).trans (hself 1)
    · exact (hu rfl).elim
  · refine ⟨sub_neg.mp hrs,?_⟩
    intro u hu
    fin_cases u
    · exact sub_neg.mp hrps
    · exact (hu rfl).elim
    · exact (sub_neg.mp hrs).trans (hself 2)

/-- Strict initial choice against every literal input vertex, not only
within a restricted three-vertex oracle. -/
theorem start_global_unique (k : ℕ) (j : Fin k) (t : Fin 3) :
    ∀ i : Option (Coord k), i≠some (some (j,startPartner t)) →
      inner ℝ (startVertex k j (startPartner t)) (startVertex k j t)<
        inner ℝ (wolfeVertices k i) (startVertex k j t) := by
  intro i hi
  have hlocal := start_local_unique k j t
  cases i with
  | none => exact hlocal.1
  | some i =>
    by_cases hl : vertexLevel i=j.val+1
    · rcases i with _ | ⟨l,u⟩
      · simp [vertexLevel] at hl
      · have he : l=j := Fin.ext (by change l.val+1=j.val+1 at hl; omega)
        subst l
        exact hlocal.2 u (by intro h; exact hi (by rw [h]))
    · exact hlocal.1.trans (preanchor_outside_price k (j.val+1)
        (subset_convexHull ℝ _ (levelInput_mem k (some (j,t)))) i hl)

theorem wolfe_level_start_entering (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    o (startVertex k j t)=startVertex k j (startPartner t) ∧
      inner ℝ (o (startVertex k j t)) (startVertex k j t)<‖startVertex k j t‖^2 := by
  have hchoice : o (startVertex k j t)=startVertex k j (startPartner t) := by
    obtain ⟨i,hi⟩ := (ho (startVertex k j t)).1
    by_cases he : i=some (some (j,startPartner t))
    · subst i; exact hi.symm
    · have hstrict := start_global_unique k j t i he
      have hmin := (ho (startVertex k j t)).2 (some (some (j,startPartner t)))
      rw [hi] at hstrict
      exact (not_lt_of_ge hmin hstrict).elim
  refine ⟨hchoice,?_⟩
  exact lt_of_le_of_lt ((ho _).2 none) (preanchor_anchor_improves k (j.val+1)
    (subset_convexHull ℝ _ (levelInput_mem k (some (j,t)))))

/-- The selected first pair has strictly negative mutual product, as
required for a positive two-vertex segment minimizer. -/
theorem start_partner_inner_negative (k : ℕ) (j : Fin k) (t : Fin 3) :
    inner ℝ (startVertex k j (startPartner t)) (startVertex k j t)<0 := by
  have h := (start_local_unique k j t).1
  have ha := wolfe_anchor_inner_nonanchor k (some (j,t))
  change inner ℝ (wolfeVertices k none) (startVertex k j t)=_ at ha
  have hr := anchorRadius_weight_gt_two k (some (j,t))
  linarith

end
end SPLP.Simplex
