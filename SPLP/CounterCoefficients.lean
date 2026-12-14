/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterCorral
import Mathlib.Analysis.Convex.Combination

/-! The explicit nonterminal barycentric coefficient formulas of the counter.
The block following a one bit is represented by `previousOne r = j`, so no
successor-bit choice is hidden in the definitions.
-/

namespace SPLP.Counter

noncomputable section

def coefficientTail (c : ℝ) (b m r : ℕ) : ℝ :=
  reciprocalSum c ((bitSet b m).filter fun β => r < β) +
    kappa c (prefixLength b m) (bitSet b m) *
      reciprocalSqSum c ((bitSet b m).filter fun β => r < β)

def zeroCoefficient (c : ℝ) (b m : ℕ) (r : Fin (b + 1)) : ℝ :=
  (widths c b r)⁻¹ - coefficientTail c b m (r.val + 1)

def zeroBlock (b m : ℕ) (j : Fin (b + 1)) : Finset (Fin (b + 1)) :=
  (corralIndices b m).filter fun r => r ∈ zeroBits b m ∧ previousOne b m r = j

def oneCoefficient (c : ℝ) (b m : ℕ) (j : Fin (b + 1)) : ℝ :=
  (widths c b j)⁻¹ + kappa c (prefixLength b m) (bitSet b m) * ((widths c b j) ^ 2)⁻¹ -
    ∑ r ∈ zeroBlock b m j, zeroCoefficient c b m r

def corralCoefficient (c : ℝ) (b m : ℕ) (j : Fin (b + 1)) : ℝ :=
  if j ∈ ones b m then oneCoefficient c b m j else zeroCoefficient c b m j

theorem coefficientTail_nonneg {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) (r : ℕ) :
    0 ≤ coefficientTail c b m r := by
  have hk := (kappa_bounds hc (prefixLength_bounds hm).1 (bitSet b m) (bitSet_after_prefix hm)).1
  exact add_nonneg (reciprocalSum_nonneg (by linarith) _)
    (mul_nonneg hk.le (reciprocalSqSum_nonneg c _))

theorem coefficientTail_lt_inv {c : ℝ} (hc : 3 ≤ c) {b m r : ℕ} (hm : m < 2 ^ b)
    (hr : prefixLength b m < r) : coefficientTail c b m r < (width c r)⁻¹ := by
  have hq := (prefixLength_bounds hm).1
  have hd := width_pos (show 0 ≤ c by linarith) r
  have hk := (kappa_bounds hc hq (bitSet b m) (bitSet_after_prefix hm)).2
  have hD := prefixWidth_lt_next hc (prefixLength b m)
  have hmono := width_mono (show 1 ≤ c by linarith) (show prefixLength b m + 1 ≤ r by omega)
  have hkd : kappa c (prefixLength b m) (bitSet b m) ≤ width c r := by linarith
  let T := (bitSet b m).filter fun β => r < β
  have hbudget := weighted_tail_lt_one hc (show 1 ≤ r by omega) T
    (fun β hβ => (Finset.mem_filter.mp hβ).2)
  have hE2 := reciprocalSqSum_nonneg c T
  have hmul := mul_le_mul_of_nonneg_right hkd (mul_nonneg hd.le hE2)
  unfold coefficientTail
  rw [inv_eq_one_div, lt_div_iff₀ hd]
  dsimp [T] at *
  nlinarith

theorem zeroCoefficient_bounds {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {r : Fin (b + 1)} (hr : r ∈ corralIndices b m) :
    0 < zeroCoefficient c b m r ∧ zeroCoefficient c b m r ≤ (widths c b r)⁻¹ := by
  have hrq := (Finset.mem_filter.mp hr).2
  have htail := coefficientTail_lt_inv hc hm (r := r.val + 1) (by omega)
  have hnonneg := coefficientTail_nonneg hc hm (r.val + 1)
  unfold zeroCoefficient widths
  constructor <;> linarith

theorem zeroBlock_gt {b m : ℕ} (hm : m < 2 ^ b) {j r : Fin (b + 1)}
    (hr : r ∈ zeroBlock b m j) : j < r := by
  obtain ⟨hrC, hrZ, hp⟩ := Finset.mem_filter.mp hr
  have hrB := (Finset.mem_filter.mp hrZ).2.2
  have hlt := (corralSupport_of_zero hm hrC hrB).1
  rwa [hp] at hlt

theorem sum_oneBased_indices {b : ℕ} (S : Finset (Fin (b + 1))) (f : ℕ → ℝ) :
    (∑ r ∈ S, f (r.val + 1)) = ∑ j ∈ S.image (fun r => r.val + 1), f j := by
  rw [Finset.sum_image]
  intro r _ s _ h
  dsimp at h
  exact Fin.ext (by omega)

/-- Every one-bit coefficient is positive, by the strict tail estimate. -/
theorem oneCoefficient_pos {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (j : Fin (b + 1)) : 0 < oneCoefficient c b m j := by
  have hsum : (∑ r ∈ zeroBlock b m j, zeroCoefficient c b m r) < (widths c b j)⁻¹ := by
    calc
      _ ≤ ∑ r ∈ zeroBlock b m j, (widths c b r)⁻¹ := by
        apply Finset.sum_le_sum
        intro r hr
        exact (zeroCoefficient_bounds hc hm (Finset.mem_filter.mp hr).1).2
      _ = ∑ β ∈ (zeroBlock b m j).image (fun r => r.val + 1), (width c β)⁻¹ :=
        sum_oneBased_indices (zeroBlock b m j) (fun β => (width c β)⁻¹)
      _ < (widths c b j)⁻¹ := by
        apply lt_trans ?_ (tail_bound_lt_inv_width hc (show 1 ≤ j.val + 1 by omega))
        have h := reciprocal_width_power_sum_lt_of_gt (show 1 < c by linarith)
          (j.val + 1) (p := 1) (by decide)
          ((zeroBlock b m j).image fun r => r.val + 1) ?_
        · simpa using h
        · intro β hβ
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hβ
          have hlt := zeroBlock_gt hm hr
          change j.val + 1 < r.val + 1
          exact Nat.add_lt_add_right hlt 1
  have hk := (kappa_bounds hc (prefixLength_bounds hm).1 (bitSet b m) (bitSet_after_prefix hm)).1
  have hpos : 0 < kappa c (prefixLength b m) (bitSet b m) * ((widths c b j) ^ 2)⁻¹ :=
    mul_pos hk (inv_pos.mpr (sq_pos_of_pos (width_pos (show 0 ≤ c by linarith) _)))
  unfold oneCoefficient
  linarith

/-- Positivity of all nonempty active corral coefficients, from the explicit formulas. -/
theorem corralCoefficient_pos {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {j : Fin (b + 1)} (hj : j ∈ corralIndices b m) : 0 < corralCoefficient c b m j := by
  unfold corralCoefficient
  split_ifs
  · exact oneCoefficient_pos hc hm j
  · exact (zeroCoefficient_bounds hc hm hj).1

theorem one_mem_corralIndices {b m : ℕ} (hm : m < 2 ^ b) {j : Fin (b + 1)}
    (hj : j ∈ ones b m) : j ∈ corralIndices b m := by
  have h := bitSet_after_prefix hm _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

/-- A predecessor fiber consists of its one bit and the following zero-bit block. -/
theorem predecessor_fiber {b m : ℕ} (hm : m < 2 ^ b) {j : Fin (b + 1)}
    (hj : j ∈ ones b m) :
    (corralIndices b m).filter (fun r => previousOne b m r = j) = insert j (zeroBlock b m j) := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_insert, zeroBlock]
  constructor
  · rintro ⟨hrC, hp⟩
    by_cases hrB : r ∈ ones b m
    · exact Or.inl ((previousOne_eq hrB).symm.trans hp)
    · right
      refine ⟨hrC, ?_, hp⟩
      have hq := (prefixLength_bounds hm).1
      have hpre := (Finset.mem_filter.mp hrC).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, hrB⟩
      intro heq
      subst r
      simp at hpre
      omega
  · rintro (rfl | ⟨hrC, _, hp⟩)
    · exact ⟨one_mem_corralIndices hm hj, previousOne_eq hj⟩
    · exact ⟨hrC, hp⟩

theorem predecessor_fiber_mass (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b)
    {j : Fin (b + 1)} (hj : j ∈ ones b m) :
    (∑ r ∈ (corralIndices b m).filter (fun r => previousOne b m r = j),
      corralCoefficient c b m r) =
      (widths c b j)⁻¹ + kappa c (prefixLength b m) (bitSet b m) * ((widths c b j) ^ 2)⁻¹ := by
  have hn : j ∉ zeroBlock b m j := by
    intro h
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).2.1).2.2 hj
  have hzero : (∑ r ∈ zeroBlock b m j, corralCoefficient c b m r) =
      ∑ r ∈ zeroBlock b m j, zeroCoefficient c b m r := by
    apply Finset.sum_congr rfl
    intro r hr
    have hrB := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).2.1).2.2
    exact if_neg hrB
  rw [predecessor_fiber hm hj, Finset.sum_insert hn, hzero]
  simp only [corralCoefficient, if_pos hj, oneCoefficient]
  ring

/-- The nonempty corral weights add up to the explicit scalar Λ. -/
theorem corralCoefficient_sum (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b) :
    (∑ j ∈ corralIndices b m, corralCoefficient c b m j) =
      totalWeight c (prefixLength b m) (bitSet b m) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun j hj => previousOne_mem hm hj)
    (corralCoefficient c b m)]
  calc
    _ = ∑ j ∈ ones b m, ((widths c b j)⁻¹ +
        kappa c (prefixLength b m) (bitSet b m) * ((widths c b j) ^ 2)⁻¹) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact predecessor_fiber_mass c hm hj
    _ = _ := by
      change (∑ j ∈ ones b m, ((width c (j.val + 1))⁻¹ +
        kappa c (prefixLength b m) (bitSet b m) * ((width c (j.val + 1)) ^ 2)⁻¹)) = _
      rw [sum_one_bits b m (fun j => (width c j)⁻¹ +
        kappa c (prefixLength b m) (bitSet b m) * ((width c j) ^ 2)⁻¹),
        Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl

theorem corralCoefficient_fiber_sum (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b)
    (S : Finset (Fin (b + 1))) (hS : S ⊆ ones b m) :
    (∑ j ∈ (corralIndices b m).filter (fun j => previousOne b m j ∈ S),
      corralCoefficient c b m j) =
    ∑ β ∈ S, ((widths c b β)⁻¹ +
      kappa c (prefixLength b m) (bitSet b m) * ((widths c b β) ^ 2)⁻¹) := by
  rw [← Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr rfl
  intro β hβ
  exact predecessor_fiber_mass c hm (hS hβ)

/-- Summing coefficients over all later predecessor blocks gives the stated tail. -/
theorem corralCoefficient_tail_sum (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b)
    (r : Fin (b + 1)) :
    (∑ j ∈ (corralIndices b m).filter (fun j => r < previousOne b m j),
      corralCoefficient c b m j) = coefficientTail c b m (r.val + 1) := by
  let S := (ones b m).filter fun β => r < β
  have hS : S ⊆ ones b m := Finset.filter_subset _ _
  have hf := corralCoefficient_fiber_sum c hm S hS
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
  rw [show (∑ β ∈ S, ((widths c b β)⁻¹ +
      kappa c (prefixLength b m) (bitSet b m) * ((widths c b β) ^ 2)⁻¹)) =
      ∑ β ∈ S.image (fun β => β.val + 1), ((width c β)⁻¹ +
        kappa c (prefixLength b m) (bitSet b m) * ((width c β) ^ 2)⁻¹) from
      sum_oneBased_indices S (fun β => (width c β)⁻¹ +
        kappa c (prefixLength b m) (bitSet b m) * ((width c β) ^ 2)⁻¹)]
  rw [himage, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

theorem zero_mem_corralSupport_iff {b m : ℕ} (hm : m < 2 ^ b) {j r : Fin (b + 1)}
    (hj : j ∈ corralIndices b m) (hr : r ∈ zeroBits b m) :
    r ∈ corralSupport b m j ↔ r = j ∨ r < previousOne b m j := by
  obtain ⟨_, hr0, hrB⟩ := Finset.mem_filter.mp hr
  have hne : r ≠ previousOne b m j := by
    intro heq
    apply hrB
    rw [heq]
    exact previousOne_mem hm hj
  simp [corralSupport, hr0, hrB, hne]

/-- The coefficient mass lowering a given coordinate. -/
theorem lowering_mass (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b) (r : Fin (b + 1)) :
    (∑ j ∈ (corralIndices b m).filter (fun j => r ∈ corralSupport b m j),
      corralCoefficient c b m j) =
      if r.val < prefixLength b m then totalWeight c (prefixLength b m) (bitSet b m)
      else if r ∈ ones b m then (widths c b r)⁻¹ +
        kappa c (prefixLength b m) (bitSet b m) * ((widths c b r) ^ 2)⁻¹
      else (widths c b r)⁻¹ := by
  by_cases hpre : r.val < prefixLength b m
  · rw [if_pos hpre]
    have hfilter : (corralIndices b m).filter (fun j => r ∈ corralSupport b m j) =
        corralIndices b m := by
      apply Finset.filter_eq_self.mpr
      intro j hj
      exact prefix_mem_corralSupport hm hj hpre
    rw [hfilter]
    exact corralCoefficient_sum c hm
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
      exact predecessor_fiber_mass c hm hrB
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
      rw [hfilter, Finset.sum_insert hn, corralCoefficient_tail_sum c hm r]
      simp only [corralCoefficient, if_neg hrB, zeroCoefficient]
      ring

/-- The explicit coefficients reproduce every coordinate of the closed point. -/
theorem closedPoint_combination {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    (1 - totalWeight c (prefixLength b m) (bitSet b m)) • vertex (widths c b) ∅ +
      (∑ j ∈ corralIndices b m, corralCoefficient c b m j •
        vertex (widths c b) (corralSupport b m j)) = closedPoint c b m := by
  ext r
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [vertex, Finset.notMem_empty, if_false, sub_zero]
  change (1 - totalWeight c (prefixLength b m) (bitSet b m)) * 1 +
    (∑ j ∈ corralIndices b m, corralCoefficient c b m j *
      (1 - if r ∈ corralSupport b m j then widths c b r else 0)) = closedPoint c b m r
  have hsum : (∑ j ∈ corralIndices b m, corralCoefficient c b m j *
      (1 - if r ∈ corralSupport b m j then widths c b r else 0)) =
      totalWeight c (prefixLength b m) (bitSet b m) - widths c b r *
        (∑ j ∈ (corralIndices b m).filter (fun j => r ∈ corralSupport b m j),
          corralCoefficient c b m j) := by
    calc
      _ = ∑ j ∈ corralIndices b m,
          (corralCoefficient c b m j -
            (if r ∈ corralSupport b m j then widths c b r * corralCoefficient c b m j else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, corralCoefficient_sum c hm, ← Finset.sum_filter,
          ← Finset.mul_sum]
  rw [hsum, lowering_mass c hm r, closedPoint_apply hm]
  have hd : widths c b r ≠ 0 := (width_pos (show 0 ≤ c by linarith) _).ne'
  split_ifs <;> field_simp
  all_goals ring

def activeWeights (c : ℝ) (b m : ℕ) : Option {j : Fin (b + 1) // j ∈ corralIndices b m} → ℝ
  | none => 1 - totalWeight c (prefixLength b m) (bitSet b m)
  | some j => corralCoefficient c b m j.val

theorem activeWeights_pos {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    ∀ i, 0 < activeWeights c b m i := by
  rintro (i | ⟨j, hj⟩)
  · have h := start_weight_pos hc (prefixLength_bounds hm).1 (bitSet b m) (bitSet_after_prefix hm)
    change 0 < 1 - totalWeight c (prefixLength b m) (bitSet b m)
    linarith
  · exact corralCoefficient_pos hc hm hj

theorem activeWeights_sum (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b) :
    (∑ i, activeWeights c b m i) = 1 := by
  rw [Fintype.sum_option]
  have hs : (∑ j : {j : Fin (b + 1) // j ∈ corralIndices b m}, corralCoefficient c b m j.val) =
      ∑ j ∈ corralIndices b m, corralCoefficient c b m j := by
    simpa only [Finset.attach_eq_univ] using
      (Finset.sum_attach (corralIndices b m) (corralCoefficient c b m))
  change (1 - totalWeight c (prefixLength b m) (bitSet b m)) +
    (∑ j : {j : Fin (b + 1) // j ∈ corralIndices b m}, corralCoefficient c b m j.val) = 1
  rw [hs, corralCoefficient_sum c hm]
  ring

theorem activeWeights_combination {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    (∑ i, activeWeights c b m i • activeCorralVertices c b m i) = closedPoint c b m := by
  rw [Fintype.sum_option]
  have hs : (∑ j : {j : Fin (b + 1) // j ∈ corralIndices b m},
      corralCoefficient c b m j.val • vertex (widths c b) (corralSupport b m j.val)) =
      ∑ j ∈ corralIndices b m, corralCoefficient c b m j •
        vertex (widths c b) (corralSupport b m j) := by
    simpa only [Finset.attach_eq_univ] using
      (Finset.sum_attach (corralIndices b m) (fun j => corralCoefficient c b m j •
        vertex (widths c b) (corralSupport b m j)))
  change (1 - totalWeight c (prefixLength b m) (bitSet b m)) • vertex (widths c b) ∅ +
    (∑ j : {j : Fin (b + 1) // j ∈ corralIndices b m},
      corralCoefficient c b m j.val • vertex (widths c b) (corralSupport b m j.val)) = _
  rw [hs]
  exact closedPoint_combination hc hm

/-- Convex feasibility is proved from the explicit positive weights, not assumed. -/
theorem closedPoint_mem_corral {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    closedPoint c b m ∈ convexHull ℝ (Set.range (activeCorralVertices c b m)) := by
  exact mem_convexHull_of_exists_fintype (activeWeights c b m) (activeCorralVertices c b m)
    (fun i => (activeWeights_pos hc hm i).le) (activeWeights_sum c hm)
    (fun i => Set.mem_range_self i) (activeWeights_combination hc hm)

theorem closedPoint_affine_inner {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    ∀ v ∈ affineSpan ℝ (Set.range (activeCorralVertices c b m)),
      inner ℝ v (closedPoint c b m) = ‖closedPoint c b m‖ ^ 2 := by
  intro v hv
  apply affineSpan_induction (p := fun v =>
    inner ℝ v (closedPoint c b m) = ‖closedPoint c b m‖ ^ 2) hv
  · rintro v ⟨i | ⟨j, hj⟩, rfl⟩
    · exact closedPoint_stationarity hc hm
    · exact closedPoint_corral_inner hc hm hj
  · intro a u v w hu hv hw
    simp only [vsub_eq_sub, vadd_eq_add, inner_add_left, real_inner_smul_left, inner_sub_left,
      hu, hv, hw, sub_self, mul_zero, zero_add]

/-- The explicit formula is the unique minimum-norm point of the corral's
affine hull. Both affine membership and optimality are proved, not assumed. -/
theorem closedPoint_affine_minimum {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    closedPoint c b m ∈ affineSpan ℝ (Set.range (activeCorralVertices c b m)) ∧
    (∀ v ∈ affineSpan ℝ (Set.range (activeCorralVertices c b m)),
      ‖closedPoint c b m‖ ≤ ‖v‖) ∧
    (∀ v ∈ affineSpan ℝ (Set.range (activeCorralVertices c b m)),
      ‖v‖ ≤ ‖closedPoint c b m‖ → v = closedPoint c b m) := by
  refine ⟨convexHull_subset_affineSpan _ (closedPoint_mem_corral hc hm), ?_, ?_⟩
  · intro v hv
    have h := norm_sq_add_distance_le (closedPoint_affine_inner hc hm v hv).ge
    nlinarith [sq_nonneg ‖v - closedPoint c b m‖, norm_nonneg v, norm_nonneg (closedPoint c b m)]
  · intro v hv hnorm
    have h := norm_sq_add_distance_le (closedPoint_affine_inner hc hm v hv).ge
    have heq : ‖v - closedPoint c b m‖ = 0 := by
      nlinarith [norm_nonneg (v - closedPoint c b m), norm_nonneg v, norm_nonneg (closedPoint c b m)]
    exact sub_eq_zero.mp (norm_eq_zero.mp heq)

/-- Manuscript Lemma `lem:cpiterate`: the explicit formula, its prefix identity,
and the affine-minimum characterization, uniformly over every nonterminal state.
The start identity is `closedPoint_initial`; the finite-family identification
is `activeCorral_range`. Zero-based coordinate `r` is manuscript coordinate `r+1`. -/
theorem counter_iterate {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    (closedPoint c b m ∈ affineSpan ℝ (Set.range (activeCorralVertices c b m)) ∧
      (∀ v ∈ affineSpan ℝ (Set.range (activeCorralVertices c b m)),
        ‖closedPoint c b m‖ ≤ ‖v‖) ∧
      (∀ v ∈ affineSpan ℝ (Set.range (activeCorralVertices c b m)),
        ‖v‖ ≤ ‖closedPoint c b m‖ → v = closedPoint c b m)) ∧
    (∀ r : Fin (b + 1), widths c b r * closedPoint c b m r =
      if r.val < prefixLength b m then widths c b r *
        (1 - widths c b r * totalWeight c (prefixLength b m) (bitSet b m))
      else if r ∈ ones b m then -kappa c (prefixLength b m) (bitSet b m) else 0) ∧
    (∑ r ∈ Finset.univ.filter (fun r : Fin (b + 1) => r.val < prefixLength b m),
      widths c b r * closedPoint c b m r) = kappa c (prefixLength b m) (bitSet b m) ∧
    kappa c (prefixLength b m) (bitSet b m) = prefixWidth c (prefixLength b m) -
      prefixWidthSq c (prefixLength b m) * totalWeight c (prefixLength b m) (bitSet b m) := by
  refine ⟨closedPoint_affine_minimum hc hm, ?_, closedPoint_prefix_mass hm,
    kappa_eq_prefix_sub c _ _⟩
  intro r
  rw [closedPoint_apply hm]
  have hd : widths c b r ≠ 0 := (width_pos (show 0 ≤ c by linarith) _).ne'
  split_ifs <;> field_simp
  all_goals ring

end
end SPLP.Counter
