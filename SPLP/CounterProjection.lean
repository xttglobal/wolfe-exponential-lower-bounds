/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterEnlarged

namespace SPLP.Counter
noncomputable section

def projectionScale (c : ℝ) (b m : ℕ) : ℝ :=
  prefixWidth c (prefixLength b m) / prefixWidthSq c (prefixLength b m)

def insertionWeight (c : ℝ) (b m : ℕ) : ℝ :=
  projectionScale c b m - reciprocalSum c (bitSet b m)

def projectedZero (c : ℝ) (b m : ℕ) (r : Fin (b + 1)) : ℝ :=
  (widths c b r)⁻¹ - insertionWeight c b m -
    reciprocalSum c ((bitSet b m).filter (fun β => r.val + 1 < β))

def projectedOne (c : ℝ) (b m : ℕ) (j : Fin (b + 1)) : ℝ :=
  (widths c b j)⁻¹ - ∑ r ∈ zeroBlock b m j, projectedZero c b m r

def projectedCorralCoefficient (c : ℝ) (b m : ℕ) (j : Fin (b + 1)) : ℝ :=
  if j ∈ ones b m then projectedOne c b m j else projectedZero c b m j

def projectedPoint (c : ℝ) (b m : ℕ) : EuclideanSpace ℝ (Fin (b + 1)) :=
  WithLp.toLp 2 (fun r => if r.val < prefixLength b m then 1 - widths c b r * projectionScale c b m else 0)

theorem insertionWeight_pos {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    0 < insertionWeight c b m := by
  have hq := (prefixLength_bounds hm).1
  have htail : reciprocalSum c (bitSet b m) < (width c (prefixLength b m))⁻¹ := by
    apply lt_trans ?_ (tail_bound_lt_inv_width hc hq)
    simpa [reciprocalSum] using reciprocal_width_power_sum_lt_of_gt
      (show 1 < c by linarith) (prefixLength b m) (p := 1) (by decide)
      (bitSet b m) (bitSet_after_prefix hm)
  exact sub_pos.mpr (htail.trans_le (prefix_square_bounds hc hq).2.1)

theorem projectionScale_lt_one {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    projectionScale c b m < 1 := by
  have hq := (prefixLength_bounds hm).1
  have hD := prefixWidth_pos (show 0 ≤ c by linarith) (show 0 < prefixLength b m by omega)
  have hQ := prefixWidthSq_pos (show 0 ≤ c by linarith) (show 0 < prefixLength b m by omega)
  have h := (prefix_square_bounds hc hq).2.2
  apply (div_lt_one hQ).mpr
  linarith [h.1, h.2]

theorem projectedZero_le_inv {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (r : Fin (b + 1)) : projectedZero c b m r ≤ (widths c b r)⁻¹ := by
  have h := insertionWeight_pos hc hm
  have htail := reciprocalSum_nonneg (show 0 ≤ c by linarith)
    ((bitSet b m).filter (fun β => r.val + 1 < β))
  unfold projectedZero
  linarith

theorem projectedOne_pos {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (j : Fin (b + 1)) : 0 < projectedOne c b m j := by
  apply sub_pos.mpr
  calc
    (∑ r ∈ zeroBlock b m j, projectedZero c b m r) ≤
        ∑ r ∈ zeroBlock b m j, (widths c b r)⁻¹ :=
      Finset.sum_le_sum fun r _ => projectedZero_le_inv hc hm r
    _ = ∑ β ∈ (zeroBlock b m j).image (fun r => r.val + 1), (width c β)⁻¹ :=
      sum_oneBased_indices _ (fun β => (width c β)⁻¹)
    _ < (widths c b j)⁻¹ := by
      apply lt_trans ?_ (tail_bound_lt_inv_width hc (show 1 ≤ j.val + 1 by omega))
      simpa using reciprocal_width_power_sum_lt_of_gt (show 1 < c by linarith)
        (j.val + 1) (p := 1) (by decide)
        ((zeroBlock b m j).image (fun r => r.val + 1)) (by
          intro β hβ
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hβ
          exact Nat.add_lt_add_right (zeroBlock_gt hm hr) 1)

theorem projected_fiber_mass (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b)
    {j : Fin (b + 1)} (hj : j ∈ ones b m) :
    (∑ r ∈ (corralIndices b m).filter (fun r => previousOne b m r = j),
      projectedCorralCoefficient c b m r) = (widths c b j)⁻¹ := by
  have hn : j ∉ zeroBlock b m j := by
    intro h
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).2.1).2.2 hj
  have hzero : (∑ r ∈ zeroBlock b m j, projectedCorralCoefficient c b m r) =
      ∑ r ∈ zeroBlock b m j, projectedZero c b m r := by
    apply Finset.sum_congr rfl
    intro r hr
    have hrB := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).2.1).2.2
    exact if_neg hrB
  rw [predecessor_fiber hm hj, Finset.sum_insert hn, hzero]
  simp only [projectedCorralCoefficient, if_pos hj, projectedOne]
  ring

theorem projectedCorralCoefficient_sum (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b) :
    (∑ j ∈ corralIndices b m, projectedCorralCoefficient c b m j) =
      reciprocalSum c (bitSet b m) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun j hj => previousOne_mem hm hj)
    (projectedCorralCoefficient c b m)]
  calc
    _ = ∑ j ∈ ones b m, (widths c b j)⁻¹ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact projected_fiber_mass c hm hj
    _ = _ := sum_one_bits b m (fun j => (width c j)⁻¹)

theorem projected_fiber_sum (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b)
    (S : Finset (Fin (b + 1))) (hS : S ⊆ ones b m) :
    (∑ j ∈ (corralIndices b m).filter (fun j => previousOne b m j ∈ S),
      projectedCorralCoefficient c b m j) = ∑ β ∈ S, (widths c b β)⁻¹ := by
  rw [← Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr rfl
  intro β hβ
  exact projected_fiber_mass c hm (hS hβ)

theorem projected_tail_sum (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b)
    (r : Fin (b + 1)) :
    (∑ j ∈ (corralIndices b m).filter (fun j => r < previousOne b m j),
      projectedCorralCoefficient c b m j) = reciprocalSum c ((bitSet b m).filter (fun β => r.val + 1 < β)) := by
  let S := (ones b m).filter fun β => r < β
  have hS : S ⊆ ones b m := Finset.filter_subset _ _
  have hf := projected_fiber_sum c hm S hS
  have hfilter : (corralIndices b m).filter (fun j => previousOne b m j ∈ S) =
      (corralIndices b m).filter (fun j => r < previousOne b m j) := by
    ext j
    simp only [Finset.mem_filter, S]
    constructor
    · rintro ⟨hj, _, hr⟩
      exact ⟨hj, hr⟩
    · rintro ⟨hj, hr⟩
      exact ⟨hj, previousOne_mem hm hj, hr⟩
  rw [hfilter] at hf
  rw [hf]
  have himage : S.image (fun β => β.val + 1) = (bitSet b m).filter (fun β => r.val + 1 < β) := by
    ext β
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hjB, hrj⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, hjB, rfl⟩,
        Nat.add_lt_add_right hrj 1⟩
    · intro h
      obtain ⟨hβ, hrβ⟩ := Finset.mem_filter.mp h
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hβ
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, by
        change r.val < j.val
        omega⟩, rfl⟩
  rw [show (∑ β ∈ S, (widths c b β)⁻¹) =
      ∑ β ∈ S.image (fun β => β.val + 1), (width c β)⁻¹ from
      sum_oneBased_indices S (fun β => (width c β)⁻¹)]
  rw [himage]
  rfl

theorem projected_lowering_mass (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b) (r : Fin (b + 1)) :
    (∑ j ∈ (corralIndices b m).filter (fun j => r ∈ corralSupport b m j),
      projectedCorralCoefficient c b m j) =
      if r.val < prefixLength b m then reciprocalSum c (bitSet b m)
      else if r ∈ ones b m then (widths c b r)⁻¹
      else (widths c b r)⁻¹ - insertionWeight c b m := by
  by_cases hpre : r.val < prefixLength b m
  · rw [if_pos hpre]
    have hfilter : (corralIndices b m).filter (fun j => r ∈ corralSupport b m j) =
        corralIndices b m := by
      apply Finset.filter_eq_self.mpr
      intro j hj
      exact prefix_mem_corralSupport hm hj hpre
    rw [hfilter]
    exact projectedCorralCoefficient_sum c hm
  · rw [if_neg hpre]
    by_cases hrB : r ∈ ones b m
    · rw [if_pos hrB]
      have hfilter : (corralIndices b m).filter (fun j => r ∈ corralSupport b m j) =
          (corralIndices b m).filter (fun j => previousOne b m j = r) := by
        ext j
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hj, hrj⟩
          exact ⟨hj, ((corralSupport_one_iff hm hj hrB).mp hrj).symm⟩
        · rintro ⟨hj, hrj⟩
          exact ⟨hj, (corralSupport_one_iff hm hj hrB).mpr hrj.symm⟩
      rw [hfilter]
      exact projected_fiber_mass c hm hrB
    · rw [if_neg hrB]
      have hrC : r ∈ corralIndices b m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hrZ : r ∈ zeroBits b m := by
        have hq := (prefixLength_bounds hm).1
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_, hrB⟩
        intro heq
        subst r
        simp at hpre
        omega
      have hfilter : (corralIndices b m).filter (fun j => r ∈ corralSupport b m j) =
          insert r ((corralIndices b m).filter fun j => r < previousOne b m j) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hj, hrj⟩
          rcases (zero_mem_corralSupport_iff hm hj hrZ).mp hrj with hrj | hrj
          · exact Or.inl hrj.symm
          · exact Or.inr ⟨hj, hrj⟩
        · rintro (rfl | ⟨hj, hrj⟩)
          · exact ⟨hrC, (corralSupport_max b m j).1⟩
          · exact ⟨hj, (zero_mem_corralSupport_iff hm hj hrZ).mpr (Or.inr hrj)⟩
      have hn : r ∉ (corralIndices b m).filter (fun j => r < previousOne b m j) := by
        intro h
        exact (not_lt_of_ge (previousOne_le b m r)) (Finset.mem_filter.mp h).2
      rw [hfilter, Finset.sum_insert hn, projected_tail_sum c hm r]
      simp only [projectedCorralCoefficient, if_neg hrB, projectedZero]
      ring


theorem projected_total_mass (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b) (r : Fin (b + 1)) :
    (if r ∈ entering b m then insertionWeight c b m else 0) +
      (∑ j ∈ (corralIndices b m).filter (fun j => r ∈ corralSupport b m j),
        projectedCorralCoefficient c b m j) =
      if r.val < prefixLength b m then projectionScale c b m else (widths c b r)⁻¹ := by
  simp only [projected_lowering_mass c hm r, entering_iff_not_one]
  by_cases hp : r.val < prefixLength b m
  · have hn : r ∉ ones b m := by
      intro hr
      have h := bitSet_after_prefix hm _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
      omega
    simp [hp, hn, insertionWeight]
  · by_cases hb : r ∈ ones b m <;> simp [hp, hb]

theorem projected_combination {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    insertionWeight c b m • vertex (widths c b) (entering b m) +
      (1 - projectionScale c b m) • vertex (widths c b) ∅ +
      (∑ j ∈ corralIndices b m, projectedCorralCoefficient c b m j •
        vertex (widths c b) (corralSupport b m j)) = projectedPoint c b m := by
  ext r
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [vertex, Finset.notMem_empty, if_false, sub_zero]
  change insertionWeight c b m * (1 - if r ∈ entering b m then widths c b r else 0) +
    (1 - projectionScale c b m) * 1 +
    (∑ j ∈ corralIndices b m, projectedCorralCoefficient c b m j *
      (1 - if r ∈ corralSupport b m j then widths c b r else 0)) = projectedPoint c b m r
  have hsum : (∑ j ∈ corralIndices b m, projectedCorralCoefficient c b m j *
      (1 - if r ∈ corralSupport b m j then widths c b r else 0)) =
      reciprocalSum c (bitSet b m) - widths c b r *
        (∑ j ∈ (corralIndices b m).filter (fun j => r ∈ corralSupport b m j),
          projectedCorralCoefficient c b m j) := by
    calc
      _ = ∑ j ∈ corralIndices b m,
          (projectedCorralCoefficient c b m j -
            (if r ∈ corralSupport b m j then widths c b r * projectedCorralCoefficient c b m j else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, projectedCorralCoefficient_sum c hm, ← Finset.sum_filter,
          ← Finset.mul_sum]
  rw [hsum]
  have hmass := congrArg (fun z : ℝ => widths c b r * z) (projected_total_mass c hm r)
  have hi : insertionWeight c b m + (1 - projectionScale c b m) +
      reciprocalSum c (bitSet b m) = 1 := by unfold insertionWeight; ring
  have hd : widths c b r ≠ 0 := (width_pos (show 0 ≤ c by linarith) _).ne'
  change _ = if r.val < prefixLength b m then 1 - widths c b r * projectionScale c b m else 0
  split_ifs at hmass ⊢
  all_goals
    simp only [mul_inv_cancel₀ hd, mul_one, sub_zero, zero_add] at hmass ⊢
    nlinarith only [hmass, hi]

def projectedWeights (c : ℝ) (b m : ℕ) :
    Option (Option {j : Fin (b + 1) // j ∈ corralIndices b m}) → ℝ
  | none => insertionWeight c b m
  | some none => 1 - projectionScale c b m
  | some (some j) => projectedCorralCoefficient c b m j.val

theorem projectedWeights_sum (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b) :
    (∑ i, projectedWeights c b m i) = 1 := by
  simp only [Fintype.sum_option, projectedWeights]
  have hs : (∑ j : {j : Fin (b + 1) // j ∈ corralIndices b m}, projectedCorralCoefficient c b m j.val) =
      ∑ j ∈ corralIndices b m, projectedCorralCoefficient c b m j := by
    simpa only [Finset.attach_eq_univ] using
      (Finset.sum_attach (corralIndices b m) (projectedCorralCoefficient c b m))
  rw [hs, projectedCorralCoefficient_sum c hm]
  unfold insertionWeight
  ring

theorem projectedWeights_combination {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    (∑ i, projectedWeights c b m i • enlargedVertices c b m i) = projectedPoint c b m := by
  simp only [Fintype.sum_option, projectedWeights, enlargedVertices, Option.elim_none, Option.elim_some]
  change insertionWeight c b m • vertex (widths c b) (entering b m) +
    ((1 - projectionScale c b m) • vertex (widths c b) ∅ +
      ∑ j : {j : Fin (b + 1) // j ∈ corralIndices b m}, projectedCorralCoefficient c b m j.val •
        vertex (widths c b) (corralSupport b m j.val)) = _
  have hs : (∑ j : {j : Fin (b + 1) // j ∈ corralIndices b m}, projectedCorralCoefficient c b m j.val •
        vertex (widths c b) (corralSupport b m j.val)) =
      ∑ j ∈ corralIndices b m, projectedCorralCoefficient c b m j •
        vertex (widths c b) (corralSupport b m j) := by
    simpa only [Finset.attach_eq_univ] using (Finset.sum_attach (corralIndices b m)
      (fun j => projectedCorralCoefficient c b m j • vertex (widths c b) (corralSupport b m j)))
  rw [hs, ← add_assoc]
  exact projected_combination hc hm

theorem projected_mem_affineSpan {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    projectedPoint c b m ∈ affineSpan ℝ (Set.range (enlargedVertices c b m)) := by
  have h := affineCombination_mem_affineSpan (projectedWeights_sum c hm) (enlargedVertices c b m)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (projectedWeights_sum c hm),
    projectedWeights_combination hc hm] at h
  exact h

theorem projected_prefix_mass {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin (b + 1) => r.val < prefixLength b m),
      widths c b r * projectedPoint c b m r) = 0 := by
  have hq := (prefixLength_bounds hm).1
  have hQ := prefixWidthSq_pos (show 0 ≤ c by linarith) (show 0 < prefixLength b m by omega)
  calc
    _ = ∑ r ∈ Finset.univ.filter (fun r : Fin (b + 1) => r.val < prefixLength b m),
        (width c (r.val + 1) - (width c (r.val + 1)) ^ 2 * projectionScale c b m) := by
      apply Finset.sum_congr rfl
      intro r hr
      change widths c b r * (if r.val < prefixLength b m then _ else _) = _
      rw [if_pos (Finset.mem_filter.mp hr).2]
      unfold widths
      ring
    _ = prefixWidth c (prefixLength b m) - prefixWidthSq c (prefixLength b m) * projectionScale c b m := by
      rw [sum_fin_prefix (prefixLength_bounds hm).2 (fun j =>
        width c (j + 1) - (width c (j + 1)) ^ 2 * projectionScale c b m),
        Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    _ = 0 := by unfold projectionScale; field_simp; ring

theorem projected_normal {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (S : Finset (Fin (b + 1))) (hS : ∀ r, r.val < prefixLength b m → r ∈ S) :
    (∑ r ∈ S, widths c b r * projectedPoint c b m r) = 0 := by
  calc
    _ = ∑ r : Fin (b + 1), widths c b r * projectedPoint c b m r := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      have hp : ¬r.val < prefixLength b m := fun hp => hr (hS r hp)
      simp [projectedPoint, hp]
    _ = ∑ r ∈ Finset.univ.filter (fun r : Fin (b + 1) => r.val < prefixLength b m),
        widths c b r * projectedPoint c b m r := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hp : r.val < prefixLength b m <;> simp [projectedPoint, hp]
    _ = 0 := projected_prefix_mass hc hm

theorem projected_stationarity {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    inner ℝ (vertex (widths c b) ∅) (projectedPoint c b m) = ‖projectedPoint c b m‖ ^ 2 := by
  let y := projectedPoint c b m
  have hcoord : ∀ r : Fin (b + 1), y r - (y r)^2 = projectionScale c b m * (widths c b r * y r) := by
    intro r
    dsimp [y, projectedPoint]
    split_ifs <;> ring
  have hzero : (∑ r, (y r - (y r)^2)) = 0 := by
    simp_rw [hcoord]
    rw [← Finset.mul_sum, projected_normal hc hm Finset.univ (fun r _ => Finset.mem_univ r), mul_zero]
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vertex,
    Finset.notMem_empty, if_false, sub_zero, mul_one]
  have h := sub_eq_zero.mp (by simpa [Finset.sum_sub_distrib] using hzero)
  simpa [y, pow_two] using h

theorem projected_vertex_inner {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (S : Finset (Fin (b + 1))) (hS : ∀ r, r.val < prefixLength b m → r ∈ S) :
    inner ℝ (vertex (widths c b) S) (projectedPoint c b m) = ‖projectedPoint c b m‖ ^ 2 := by
  have h := vertex_inner_sub (widths c b) S (projectedPoint c b m) (projected_stationarity hc hm)
  rw [projected_normal hc hm S hS, neg_zero] at h
  exact sub_eq_zero.mp h

theorem projected_affine_inner {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    ∀ v ∈ affineSpan ℝ (Set.range (enlargedVertices c b m)),
      inner ℝ v (projectedPoint c b m) = ‖projectedPoint c b m‖ ^ 2 := by
  intro v hv
  apply affineSpan_induction (p := fun v =>
    inner ℝ v (projectedPoint c b m) = ‖projectedPoint c b m‖ ^ 2) hv
  · rintro v ⟨i, rfl⟩
    rcases i with _ | (_ | ⟨j, hj⟩)
    · apply projected_vertex_inner hc hm
      intro r hr
      apply (entering_iff_not_one r).mpr
      intro hB
      have h := bitSet_after_prefix hm _ (Finset.mem_image.mpr ⟨r, hB, rfl⟩)
      omega
    · exact projected_stationarity hc hm
    · exact projected_vertex_inner hc hm _ (fun r hr => prefix_mem_corralSupport hm hj hr)
  · intro a u v w hu hv hw
    simp only [vsub_eq_sub, vadd_eq_add, inner_add_left, real_inner_smul_left, inner_sub_left,
      hu, hv, hw, sub_self, mul_zero, zero_add]

theorem projected_affine_minimum {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    projectedPoint c b m ∈ affineSpan ℝ (Set.range (enlargedVertices c b m)) ∧
    (∀ v ∈ affineSpan ℝ (Set.range (enlargedVertices c b m)), ‖projectedPoint c b m‖ ≤ ‖v‖) ∧
    (∀ v ∈ affineSpan ℝ (Set.range (enlargedVertices c b m)),
      ‖v‖ ≤ ‖projectedPoint c b m‖ → v = projectedPoint c b m) := by
  refine ⟨projected_mem_affineSpan hc hm, ?_, ?_⟩
  · intro v hv
    have h := norm_sq_add_distance_le (projected_affine_inner hc hm v hv).ge
    nlinarith [sq_nonneg ‖v - projectedPoint c b m‖, norm_nonneg v, norm_nonneg (projectedPoint c b m)]
  · intro v hv hnorm
    have h := norm_sq_add_distance_le (projected_affine_inner hc hm v hv).ge
    have heq : ‖v - projectedPoint c b m‖ = 0 := by
      nlinarith [norm_nonneg (v - projectedPoint c b m), norm_nonneg v, norm_nonneg (projectedPoint c b m)]
    exact sub_eq_zero.mp (norm_eq_zero.mp heq)

theorem projectedWeights_unique {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (w : Option (Option {j : Fin (b + 1) // j ∈ corralIndices b m}) → ℝ)
    (hs : ∑ i, w i = 1)
    (hp : ∑ i, w i • enlargedVertices c b m i = projectedPoint c b m) :
    w = projectedWeights c b m := by
  funext i
  exact (enlarged_affineIndependent hc hm).eq_of_sum_eq_sum
    (hs.trans (projectedWeights_sum c hm).symm)
    (hp.trans (projectedWeights_combination hc hm).symm) i (Finset.mem_univ _)

theorem projectedOne_formula (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b)
    {j : Fin (b + 1)} (hj : j ∈ ones b m) :
    projectedCorralCoefficient c b m j = (widths c b j)⁻¹ -
      ∑ r ∈ (zeroBits b m).filter (fun r => j < r ∧ r.val < nextOne b m j),
        projectedCorralCoefficient c b m r := by
  rw [projectedCorralCoefficient, if_pos hj, projectedOne, zeroBlock_interval hm hj]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  have hrB := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2
  simp [projectedCorralCoefficient, hrB]

theorem enlarged_range (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b) :
    Set.range (enlargedVertices c b m) =
      insert (vertex (widths c b) (entering b m)) (corralSet c b m) := by
  rw [corralSet, ← activeCorral_range c hm]
  ext v
  constructor
  · rintro ⟨i | j, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_range_self j)
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some j, rfl⟩

/-- The enlarged projection lemma, with actual affine membership, uniqueness,
explicit coefficients, and every asserted positive coefficient proved. -/
theorem counter_projection {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    AffineIndependent ℝ (enlargedVertices c b m) ∧
    (projectedPoint c b m ∈ affineSpan ℝ (Set.range (enlargedVertices c b m)) ∧
      (∀ v ∈ affineSpan ℝ (Set.range (enlargedVertices c b m)), ‖projectedPoint c b m‖ ≤ ‖v‖) ∧
      (∀ v ∈ affineSpan ℝ (Set.range (enlargedVertices c b m)),
        ‖v‖ ≤ ‖projectedPoint c b m‖ → v = projectedPoint c b m)) ∧
    (∑ i, projectedWeights c b m i = 1) ∧
    (∑ i, projectedWeights c b m i • enlargedVertices c b m i = projectedPoint c b m) ∧
    0 < insertionWeight c b m ∧ 0 < 1 - projectionScale c b m ∧
    (∀ j ∈ ones b m, 0 < projectedCorralCoefficient c b m j) := by
  refine ⟨enlarged_affineIndependent hc hm, projected_affine_minimum hc hm,
    projectedWeights_sum c hm, projectedWeights_combination hc hm,
    insertionWeight_pos hc hm, sub_pos.mpr (projectionScale_lt_one hc hm), ?_⟩
  intro j hj
  simpa only [projectedCorralCoefficient, if_pos hj] using projectedOne_pos hc hm j

/-- The scaled support column `A_S` in the manuscript. -/
def supportColumn (c : ℝ) (b : ℕ) (S : Finset (Fin (b + 1))) : EuclideanSpace ℝ (Fin (b + 1)) :=
  WithLp.toLp 2 (fun r => if r ∈ S then widths c b r else 0)

theorem supportColumn_eq_sub (c : ℝ) (b : ℕ) (S : Finset (Fin (b + 1))) :
    supportColumn c b S = vertex (widths c b) ∅ - vertex (widths c b) S := by
  ext r
  change (if r ∈ S then widths c b r else 0) =
    (1 - if r ∈ (∅ : Finset _) then widths c b r else 0) - (1 - if r ∈ S then widths c b r else 0)
  simp only [Finset.notMem_empty, if_false, sub_zero]
  ring

/-- The entering column is outside the span of all old corral columns,
including the zero column for the empty support. This is the first assertion
of `lem:cpproject` in its literal column formulation. -/
theorem enteringColumn_notMem_span {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    supportColumn c b (entering b m) ∉ Submodule.span ℝ
      (supportColumn c b '' (↑(corralFamily b m) : Set (Finset (Fin (b + 1))))) := by
  intro hspan
  have hzero : inner ℝ (supportColumn c b (entering b m)) (closedPoint c b m) = 0 := by
    apply Submodule.span_induction (p := fun v _ => inner ℝ v (closedPoint c b m) = 0) ?_ ?_ ?_ ?_ hspan
    · rintro v ⟨S, hS, rfl⟩
      have hv : vertex (widths c b) S ∈ affineSpan ℝ (Set.range (activeCorralVertices c b m)) := by
        apply mem_affineSpan ℝ
        rw [activeCorral_range c hm]
        exact ⟨S, hS, rfl⟩
      rw [supportColumn_eq_sub, inner_sub_left, closedPoint_stationarity hc hm,
        closedPoint_affine_inner hc hm _ hv, sub_self]
    · simp
    · intro x z _ _ hx hz
      simp [inner_add_left, hx, hz]
    · intro a x _ hx
      simp [real_inner_smul_left, hx]
  rw [supportColumn_eq_sub, inner_sub_left, closedPoint_stationarity hc hm] at hzero
  have hi := closedPoint_improving hc hm
  rw [closedPoint_oracle hc hm] at hi
  linarith

end
end SPLP.Counter
