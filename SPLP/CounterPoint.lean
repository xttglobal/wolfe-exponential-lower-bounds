/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterHistory
import SPLP.CounterParameters

/-! Explicit counter points from `eq:cpiterate`, with no assumed sign or
history certificate. Connecting these points to Wolfe's corral projections
and correction dynamics is a separate obligation.
-/

namespace SPLP.Counter

noncomputable section

/-- Number of positive-prefix coordinates, `q(m)` in manuscript notation. -/
def prefixLength (b m : ℕ) : ℕ := if m = 0 then b + 1 else b - m.log2

/-- One-bit coordinates in the manuscript's one-based indexing. -/
def bitSet (b m : ℕ) : Finset ℕ := (ones b m).image fun r => r.val + 1

theorem prefixLength_bounds {b m : ℕ} (hm : m < 2 ^ b) :
    1 ≤ prefixLength b m ∧ prefixLength b m ≤ b + 1 := by
  unfold prefixLength
  split_ifs with hz
  · omega
  · have hlog := (Nat.log2_lt hz).mpr hm
    omega

theorem bitSet_after_prefix {b m : ℕ} (_hm : m < 2 ^ b) :
    ∀ j ∈ bitSet b m, prefixLength b m < j := by
  intro j hj
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨_, hr0, hbit⟩ := Finset.mem_filter.mp hr
  have hm0 : m ≠ 0 := by intro hz; simp [hz] at hbit
  have hlog := (Nat.le_log2 hm0).mpr (Nat.ge_two_pow_of_testBit hbit)
  have hrb := r.isLt
  simp only [prefixLength, if_neg hm0]
  omega

theorem entering_iff_not_one {b m : ℕ} (r : Fin (b + 1)) :
    r ∈ entering b m ↔ r ∉ ones b m := by
  cases h : m.testBit (b - r.val) <;> simp [entering, ones, h]

def widths (c : ℝ) (b : ℕ) : Fin (b + 1) → ℝ := fun r => width c (r.val + 1)

/-- The manuscript's explicit nonterminal point; the terminal point is zero. -/
def closedPoint (c : ℝ) (b m : ℕ) : EuclideanSpace ℝ (Fin (b + 1)) :=
  if m = 2 ^ b then 0 else WithLp.toLp 2 fun r =>
    if r.val < prefixLength b m then
      1 - widths c b r * totalWeight c (prefixLength b m) (bitSet b m)
    else if r ∈ ones b m then
      -kappa c (prefixLength b m) (bitSet b m) / widths c b r
    else 0

theorem closedPoint_apply {c : ℝ} {b m : ℕ} (hm : m < 2 ^ b)
    (r : Fin (b + 1)) :
    closedPoint c b m r =
      if r.val < prefixLength b m then
        1 - widths c b r * totalWeight c (prefixLength b m) (bitSet b m)
      else if r ∈ ones b m then
        -kappa c (prefixLength b m) (bitSet b m) / widths c b r else 0 := by
  simp [closedPoint, hm.ne]

/-- All three sign classes in the explicit formula, for every nonterminal state. -/
theorem closedPoint_signs {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    (∀ r : Fin (b + 1), r.val < prefixLength b m → 0 < closedPoint c b m r) ∧
    (∀ r ∈ ones b m, closedPoint c b m r < 0) ∧
    (∀ r : Fin (b + 1), prefixLength b m ≤ r.val → r ∉ ones b m →
      closedPoint c b m r = 0) := by
  have hq := (prefixLength_bounds hm).1
  have hB := bitSet_after_prefix hm
  have hL := (totalWeight_bounds hc hq (bitSet b m) hB).2
  have hκ := (kappa_bounds hc hq (bitSet b m) hB).1
  have hd : ∀ r : Fin (b + 1), 0 < widths c b r :=
    fun r => width_pos (by linarith) _
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rw [closedPoint_apply hm, if_pos hr]
    have hmono : widths c b r ≤ width c (prefixLength b m) :=
      width_mono (by linarith) (by omega)
    have hi := inv_anti₀ (hd r) hmono
    have hlt := hL.trans_le hi
    rw [inv_eq_one_div] at hlt
    have h := (lt_div_iff₀ (hd r)).mp hlt
    linarith
  · intro r hr
    have hb := hB (r.val + 1) (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
    rw [closedPoint_apply hm, if_neg (by omega), if_pos hr]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hκ) (hd r)
  · intro r hr hn
    rw [closedPoint_apply hm, if_neg (by omega), if_neg hn]

/-- The lower-at-zero oracle selects exactly the manuscript's binary entering set. -/
theorem closedPoint_oracle_set {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    Finset.univ.filter (fun r => 0 ≤ closedPoint c b m r) = entering b m := by
  obtain ⟨hp, hn, hz⟩ := closedPoint_signs hc hm
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, entering_iff_not_one]
  constructor
  · intro h hr
    exact (not_lt_of_ge h) (hn r hr)
  · intro hr
    by_cases hpre : r.val < prefixLength b m
    · exact (hp r hpre).le
    · rw [hz r (by omega) hr]

/-- Reindex the finite positive prefix without changing its dimension. -/
theorem sum_fin_prefix {k q : ℕ} (hq : q ≤ k) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < q), f r.val) =
      ∑ j ∈ Finset.range q, f j := by
  apply Finset.sum_bij (fun r _ => r.val)
  · intro r hr
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
  · intro r _ s _ h
    exact Fin.ext h
  · intro j hj
    have hjq := Finset.mem_range.mp hj
    exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjq⟩, rfl⟩
  · intro r _
    rfl

/-- The prefix sum identity in `eq:cpiterate`. -/
theorem closedPoint_prefix_mass {c : ℝ} {b m : ℕ} (hm : m < 2 ^ b) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin (b + 1) => r.val < prefixLength b m),
      widths c b r * closedPoint c b m r) =
        kappa c (prefixLength b m) (bitSet b m) := by
  calc
    _ = ∑ r ∈ Finset.univ.filter (fun r : Fin (b + 1) => r.val < prefixLength b m),
        (width c (r.val + 1) - (width c (r.val + 1)) ^ 2 *
          totalWeight c (prefixLength b m) (bitSet b m)) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [closedPoint_apply hm, if_pos (Finset.mem_filter.mp hr).2]
      unfold widths
      ring
    _ = _ := by
      rw [sum_fin_prefix (prefixLength_bounds hm).2 (fun j =>
        width c (j + 1) - (width c (j + 1)) ^ 2 * totalWeight c (prefixLength b m) (bitSet b m)),
        Finset.sum_sub_distrib, ← Finset.sum_mul, kappa_eq_prefix_sub]
      rfl

/-- The total positive mass of `d_r y_r` is the explicit scalar κ. -/
theorem closedPoint_positive_mass {c : ℝ} (hc : 3 ≤ c) {b m : ℕ}
    (hm : m < 2 ^ b) :
    (∑ r ∈ Finset.univ.filter (fun r => 0 < widths c b r * closedPoint c b m r),
      widths c b r * closedPoint c b m r) =
        kappa c (prefixLength b m) (bitSet b m) := by
  obtain ⟨hp, hn, hz⟩ := closedPoint_signs hc hm
  have hfilter : Finset.univ.filter (fun r => 0 < widths c b r * closedPoint c b m r) =
      Finset.univ.filter (fun r : Fin (b + 1) => r.val < prefixLength b m) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hd : 0 < widths c b r := width_pos (by linarith) _
    rw [mul_pos_iff_of_pos_left hd]
    constructor
    · intro h
      by_contra hpre
      by_cases hbit : r ∈ ones b m
      · exact h.asymm (hn r hbit)
      · rw [hz r (by omega) hbit] at h
        exact lt_irrefl _ h
    · exact hp r
  rw [hfilter]
  exact closedPoint_prefix_mass hm

theorem sum_one_bits (b m : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ ones b m, f (r.val + 1)) = ∑ j ∈ bitSet b m, f j := by
  unfold bitSet
  rw [Finset.sum_image]
  intro r _ s _ h
  dsimp at h
  exact Fin.ext (by omega)

/-- The explicit point satisfies the start-stationarity identity in the residual lemma. -/
theorem closedPoint_stationarity {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    inner ℝ (vertex (widths c b) ∅) (closedPoint c b m) = ‖closedPoint c b m‖ ^ 2 := by
  let y := closedPoint c b m
  let K := kappa c (prefixLength b m) (bitSet b m)
  let L := totalWeight c (prefixLength b m) (bitSet b m)
  have hcoord : ∀ r : Fin (b + 1),
      y r - (y r) ^ 2 =
        (if r.val < prefixLength b m then L * (widths c b r * y r) else 0) -
        (if r ∈ ones b m then K * ((widths c b r)⁻¹ + K * ((widths c b r) ^ 2)⁻¹)
          else 0) := by
    intro r
    have hd : widths c b r ≠ 0 := (width_pos (show 0 ≤ c by linarith) _).ne'
    by_cases hp : r.val < prefixLength b m
    · have hn : r ∉ ones b m := by
        intro hr
        have hb := bitSet_after_prefix hm _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
        omega
      simp only [y, closedPoint_apply hm, if_pos hp, if_neg hn]
      dsimp [L]
      ring
    · by_cases hb : r ∈ ones b m
      · simp only [y, closedPoint_apply hm, if_neg hp, if_pos hb]
        dsimp [K]
        field_simp
        ring
      · simp [y, closedPoint_apply hm, hp, hb]
  have hsum : (∑ r, (y r - (y r) ^ 2)) =
      L * (∑ r ∈ Finset.univ.filter (fun r : Fin (b + 1) => r.val < prefixLength b m),
        widths c b r * y r) -
      K * (∑ r ∈ ones b m, ((widths c b r)⁻¹ + K * ((widths c b r) ^ 2)⁻¹)) := by
    simp_rw [hcoord]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    have hfilter : Finset.univ.filter (fun r => r ∈ ones b m) = ones b m := by
      ext r
      simp
    rw [hfilter]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hbits : (∑ r ∈ ones b m, ((widths c b r)⁻¹ + K * ((widths c b r) ^ 2)⁻¹)) = L := by
    change (∑ r ∈ ones b m, ((width c (r.val + 1))⁻¹ + K * ((width c (r.val + 1)) ^ 2)⁻¹)) = L
    rw [sum_one_bits b m (fun j => (width c j)⁻¹ + K * ((width c j) ^ 2)⁻¹),
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [hbits, show (∑ r ∈ Finset.univ.filter (fun r : Fin (b + 1) => r.val < prefixLength b m),
      widths c b r * y r) = K from closedPoint_prefix_mass hm] at hsum
  have hzero : (∑ r, (y r - (y r) ^ 2)) = 0 := by rw [hsum]; ring
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vertex,
    Finset.notMem_empty, if_false, sub_zero, mul_one]
  have h := sub_eq_zero.mp (by simpa [Finset.sum_sub_distrib] using hzero)
  simpa [y, pow_two] using h

/-- History optimality for the actual closed formula, with no geometric certificate assumed. -/
theorem closedPoint_history_optimal {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    ∀ v ∈ history (widths c b) m,
      ‖closedPoint c b m‖ ^ 2 ≤ inner ℝ v (closedPoint c b m) := by
  apply history_inner_certificate (widths c b) (closedPoint c b m) hm
    (closedPoint_stationarity hc hm) (closedPoint_positive_mass hc hm)
  intro r hr
  have hb := bitSet_after_prefix hm _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
  rw [closedPoint_apply hm, if_neg (by omega), if_pos hr]
  have hd : widths c b r ≠ 0 := (width_pos (show 0 ≤ c by linarith) _).ne'
  field_simp

@[simp] theorem closedPoint_terminal (c : ℝ) (b : ℕ) : closedPoint c b (2 ^ b) = 0 := by
  simp [closedPoint]

@[simp] theorem closedPoint_initial (c : ℝ) (b : ℕ) :
    closedPoint c b 0 = vertex (widths c b) ∅ := by
  have hp : (2 : ℕ) ^ b ≠ 0 := by positivity
  ext r
  have hr : r.val ≤ b := by omega
  simp [closedPoint, Ne.symm hp, prefixLength, bitSet, ones, totalWeight,
    reciprocalSum, reciprocalSqSum, hr, vertex]

/-- The box itself, with all real feasible points included. -/
def box (c : ℝ) (b : ℕ) : Set (EuclideanSpace ℝ (Fin (b + 1))) :=
  {z | ∀ r, 1 - widths c b r ≤ z r ∧ z r ≤ 1}

/-- Linear optimization over the box, choosing the lower endpoint at every zero. -/
def boxOracle (c : ℝ) (b : ℕ) (y : EuclideanSpace ℝ (Fin (b + 1))) :
    EuclideanSpace ℝ (Fin (b + 1)) :=
  vertex (widths c b) (Finset.univ.filter fun r => 0 ≤ y r)

theorem vertex_mem_box {c : ℝ} (hc : 0 ≤ c) (b : ℕ) (S : Finset (Fin (b + 1))) :
    vertex (widths c b) S ∈ box c b := by
  intro r
  have hd : 0 < widths c b r := width_pos hc _
  change 1 - widths c b r ≤ 1 - (if r ∈ S then widths c b r else 0) ∧
    1 - (if r ∈ S then widths c b r else 0) ≤ 1
  split_ifs <;> constructor <;> linarith

/-- This is a linear minimizer over the entire box, not just over its named vertices. -/
theorem boxOracle_minimizes {c : ℝ} (hc : 0 ≤ c) (b : ℕ)
    (y : EuclideanSpace ℝ (Fin (b + 1))) :
    boxOracle c b y ∈ box c b ∧
    ∀ z ∈ box c b, inner ℝ (boxOracle c b y) y ≤ inner ℝ z y := by
  refine ⟨vertex_mem_box hc b _, ?_⟩
  intro z hz
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  apply Finset.sum_le_sum
  intro r _
  change y r * (1 - (if r ∈ Finset.univ.filter (fun j => 0 ≤ y j)
    then widths c b r else 0)) ≤ y r * z r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨hl, hu⟩ := hz r
  split_ifs with hy
  · exact mul_le_mul_of_nonneg_left hl hy
  · have hn : y r ≤ 0 := le_of_lt (lt_of_not_ge hy)
    simpa using mul_le_mul_of_nonpos_left hu hn

/-- The explicit oracle output, in exactly the binary indexing used in the paper. -/
theorem closedPoint_oracle {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    boxOracle c b (closedPoint c b m) = vertex (widths c b) (entering b m) := by
  unfold boxOracle
  rw [closedPoint_oracle_set hc hm]

theorem closedPoint_entering_mass {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    (∑ r ∈ entering b m, widths c b r * closedPoint c b m r) =
      kappa c (prefixLength b m) (bitSet b m) := by
  calc
    _ = ∑ r ∈ Finset.univ.filter (fun r => 0 < widths c b r * closedPoint c b m r),
        widths c b r * closedPoint c b m r := by
      rw [← closedPoint_oracle_set hc hm, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      have hd : 0 < widths c b r := width_pos (show 0 ≤ c by linarith) _
      rcases lt_trichotomy (closedPoint c b m r) 0 with hn | hz | hp
      · have hx := mul_neg_of_pos_of_neg hd hn
        simp [not_le.mpr hn, not_lt.mpr hx.le]
      · simp [hz]
      · have hx := mul_pos hd hp
        simp [hp.le, hx]
    _ = _ := closedPoint_positive_mass hc hm

/-- The improving amount is exactly κ at every nonterminal state. -/
theorem closedPoint_improving_gap {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    ‖closedPoint c b m‖ ^ 2 - inner ℝ (boxOracle c b (closedPoint c b m)) (closedPoint c b m) =
      kappa c (prefixLength b m) (bitSet b m) := by
  rw [closedPoint_oracle hc hm]
  have h := vertex_inner_sub (widths c b) (entering b m) (closedPoint c b m)
    (closedPoint_stationarity hc hm)
  rw [closedPoint_entering_mass hc hm] at h
  linarith

/-- Strict improvement, proved from `c ≥ 3` and the binary counter range alone. -/
theorem closedPoint_improving {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    inner ℝ (boxOracle c b (closedPoint c b m)) (closedPoint c b m) < ‖closedPoint c b m‖ ^ 2 := by
  have hgap := closedPoint_improving_gap hc hm
  have hk := (kappa_bounds hc (prefixLength_bounds hm).1 (bitSet b m)
    (bitSet_after_prefix hm)).1
  linarith

/-- All history inequalities, including the terminal state. -/
theorem closedPoint_history_optimal_le {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m ≤ 2 ^ b) :
    ∀ v ∈ history (widths c b) m,
      ‖closedPoint c b m‖ ^ 2 ≤ inner ℝ v (closedPoint c b m) := by
  rcases lt_or_eq_of_le hm with hlt | rfl
  · exact closedPoint_history_optimal hc hlt
  · simp

end
end SPLP.Counter
