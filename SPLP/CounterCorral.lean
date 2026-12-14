/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterPoint
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-! The actual binary corral sets of equation `eq:cpfamily`.
The coordinates are zero-based, consistently with `CounterPoint.lean`.
-/

namespace SPLP.Counter

/-- The latest one bit at or before `j`, called `ℓ_j` in the manuscript.
Its default value zero is used only outside the active corral index range. -/
def previousOne (b m : ℕ) (j : Fin (b + 1)) : Fin (b + 1) :=
  ((ones b m).filter fun r => r ≤ j).sup id

def corralSupport (b m : ℕ) (j : Fin (b + 1)) : Finset (Fin (b + 1)) :=
  {0, j, previousOne b m j} ∪
    Finset.univ.filter (fun r => r ≠ 0 ∧ r < previousOne b m j ∧ r ∉ ones b m)

def corralIndices (b m : ℕ) : Finset (Fin (b + 1)) :=
  Finset.univ.filter fun j => prefixLength b m ≤ j.val

def corralFamily (b m : ℕ) : Finset (Finset (Fin (b + 1))) :=
  if m = 2 ^ b then insert ∅ (Finset.univ.image fun j => ({0, j} : Finset (Fin (b + 1))))
  else insert ∅ ((corralIndices b m).image (corralSupport b m))

theorem previousOne_le (b m : ℕ) (j : Fin (b + 1)) : previousOne b m j ≤ j := by
  apply Finset.sup_le
  intro r hr
  exact (Finset.mem_filter.mp hr).2

theorem previousOne_eq {b m : ℕ} {j : Fin (b + 1)} (hj : j ∈ ones b m) :
    previousOne b m j = j := by
  apply le_antisymm (previousOne_le b m j)
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hj, le_rfl⟩)

/-- The prefix boundary really is the first one bit, whenever the counter is nonzero. -/
theorem firstOne_mem {b m : ℕ} (hm0 : m ≠ 0) (hm : m < 2 ^ b) :
    ∃ r ∈ ones b m, r.val = prefixLength b m := by
  have hlog := (Nat.log2_lt hm0).mpr hm
  have hq := prefixLength_bounds hm
  have hqdef : prefixLength b m = b - m.log2 := by simp [prefixLength, hm0]
  let r : Fin (b + 1) := ⟨prefixLength b m, by omega⟩
  refine ⟨r, ?_, rfl⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · dsimp [r]
    omega
  · have hi : b - r.val = m.log2 := by dsimp [r]; omega
    rw [hi]
    exact Nat.testBit_log2 hm0

theorem previousOne_mem {b m : ℕ} (hm : m < 2 ^ b) {j : Fin (b + 1)}
    (hj : j ∈ corralIndices b m) : previousOne b m j ∈ ones b m := by
  have hjq := (Finset.mem_filter.mp hj).2
  have hm0 : m ≠ 0 := by
    intro hz
    simp [prefixLength, hz] at hjq
    omega
  obtain ⟨r, hr, hrq⟩ := firstOne_mem hm0 hm
  have hne : ((ones b m).filter fun i => i ≤ j).Nonempty :=
    ⟨r, Finset.mem_filter.mpr ⟨hr, by change r.val ≤ j.val; omega⟩⟩
  have h := Finset.sup_mem_of_nonempty (f := id) hne
  obtain ⟨i, hi, heq⟩ := h
  have hip := (Finset.mem_filter.mp hi).1
  change i = previousOne b m j at heq
  rwa [← heq]

theorem previousOne_ge_prefix {b m : ℕ} (hm : m < 2 ^ b) {j : Fin (b + 1)}
    (hj : j ∈ corralIndices b m) : prefixLength b m ≤ (previousOne b m j).val := by
  have h := bitSet_after_prefix hm _
    (Finset.mem_image.mpr ⟨previousOne b m j, previousOne_mem hm hj, rfl⟩)
  omega

/-- Every support has its stated, distinct maximum. -/
theorem corralSupport_max (b m : ℕ) (j : Fin (b + 1)) :
    j ∈ corralSupport b m j ∧ ∀ r ∈ corralSupport b m j, r ≤ j := by
  refine ⟨by simp [corralSupport], ?_⟩
  intro r hr
  simp only [corralSupport, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and] at hr
  rcases hr with (rfl | rfl | rfl) | ⟨_, hr, _⟩
  · exact Fin.zero_le _
  · exact le_rfl
  · exact previousOne_le b m j
  · exact hr.le.trans (previousOne_le b m j)

theorem corralSupport_injective (b m : ℕ) : Function.Injective (corralSupport b m) := by
  intro i j h
  have hi := (corralSupport_max b m i).1
  have hj := (corralSupport_max b m j).1
  rw [h] at hi
  rw [← h] at hj
  exact le_antisymm ((corralSupport_max b m j).2 i hi) ((corralSupport_max b m i).2 j hj)

/-- All positive-prefix coordinates belong to each active corral support. -/
theorem prefix_mem_corralSupport {b m : ℕ} (hm : m < 2 ^ b) {j r : Fin (b + 1)}
    (hj : j ∈ corralIndices b m) (hr : r.val < prefixLength b m) :
    r ∈ corralSupport b m j := by
  by_cases hr0 : r = 0
  · simp [corralSupport, hr0]
  have hp := previousOne_ge_prefix hm hj
  have hn : r ∉ ones b m := by
    intro h
    have hb := bitSet_after_prefix hm _ (Finset.mem_image.mpr ⟨r, h, rfl⟩)
    omega
  apply Finset.mem_union_right
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0, by change r.val < _; omega, hn⟩

/-- A corral support contains exactly one of the current one-bit coordinates. -/
theorem corralSupport_one_iff {b m : ℕ} (_hm : m < 2 ^ b) {j r : Fin (b + 1)}
    (_hj : j ∈ corralIndices b m) (hr : r ∈ ones b m) :
    r ∈ corralSupport b m j ↔ r = previousOne b m j := by
  have hr0 : r ≠ 0 := by
    have h := (Finset.mem_filter.mp hr).2.1
    intro hz
    apply h
    simp [hz]
  constructor
  · intro h
    simp only [corralSupport, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_univ, true_and] at h
    rcases h with (h | h | h) | ⟨_, _, h⟩
    · exact (hr0 h).elim
    · subst r
      exact (previousOne_eq hr).symm
    · exact h
    · exact (h hr).elim
  · rintro rfl
    simp [corralSupport]

/-- On a one bit, the predecessor is that bit and the support has the stated form. -/
theorem corralSupport_of_one {b m : ℕ} {j : Fin (b + 1)} (hj : j ∈ ones b m) :
    previousOne b m j = j ∧
    corralSupport b m j = {0, j} ∪
      Finset.univ.filter (fun r => r ≠ 0 ∧ r < j ∧ r ∉ ones b m) := by
  refine ⟨previousOne_eq hj, ?_⟩
  simp [corralSupport, previousOne_eq hj]

/-- A zero-bit support is its preceding one-bit support with one coordinate added. -/
theorem corralSupport_of_zero {b m : ℕ} (hm : m < 2 ^ b) {j : Fin (b + 1)}
    (hj : j ∈ corralIndices b m) (hj0 : j ∉ ones b m) :
    previousOne b m j < j ∧
    corralSupport b m j = insert j (corralSupport b m (previousOne b m j)) := by
  have hp := previousOne_mem hm hj
  have hlt : previousOne b m j < j := lt_of_le_of_ne (previousOne_le b m j)
    (by intro heq; apply hj0; rwa [← heq])
  refine ⟨hlt, ?_⟩
  rw [corralSupport, corralSupport, previousOne_eq hp]
  ext r
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- Triangular coordinate families are linearly independent, by the largest
index with a nonzero coefficient. The ambient coordinate type need not equal
the family index type. -/
theorem linearIndependent_of_triangular {ι κ : Type*} [LinearOrder ι]
    (key : ι → κ) (f : ι → κ → ℝ)
    (hdiag : ∀ i, f i (key i) ≠ 0)
    (htri : ∀ i j, i < j → f i (key j) = 0) : LinearIndependent ℝ f := by
  classical
  rw [linearIndependent_iff']
  intro s a hsum i hi
  by_contra hai
  let T := s.filter fun j => a j ≠ 0
  have hT : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hai⟩⟩
  let j := T.max' hT
  have hjT : j ∈ T := Finset.max'_mem T hT
  obtain ⟨hjs, haj⟩ := Finset.mem_filter.mp hjT
  have heval := congrFun hsum (key j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hsingle : (∑ l ∈ s, a l * f l (key j)) = a j * f j (key j) := by
    apply Finset.sum_eq_single j
    · intro l hl hlj
      by_cases hal : a l = 0
      · simp [hal]
      · have hlT : l ∈ T := Finset.mem_filter.mpr ⟨hl, hal⟩
        have hle : l ≤ j := Finset.le_max' T l hlT
        rw [htri l j (lt_of_le_of_ne hle hlj), mul_zero]
    · intro h
      exact (h hjs).elim
  rw [hsingle] at heval
  exact haj ((mul_eq_zero.mp heval).resolve_right (hdiag j))

/-- The coordinate-scaled residual column `A_(S_j)`. -/
def corralColumn (c : ℝ) (b m : ℕ) (j : Fin (b + 1)) : Fin (b + 1) → ℝ :=
  fun r => if r ∈ corralSupport b m j then widths c b r else 0

/-- The residual columns are independent even before restricting to active indices. -/
theorem corralColumns_independent {c : ℝ} (hc : 0 ≤ c) (b m : ℕ) :
    LinearIndependent ℝ (corralColumn c b m) := by
  apply linearIndependent_of_triangular id
  · intro j
    simp only [id_eq, corralColumn, if_pos (corralSupport_max b m j).1]
    exact (width_pos hc _).ne'
  · intro i j hij
    have hn : j ∉ corralSupport b m i := by
      intro h
      exact (not_le_of_gt hij) ((corralSupport_max b m i).2 j h)
    simp [corralColumn, hn]

/-- The start plus the indexed corral vertices, before restricting the indices. -/
def indexedCorralVertices (c : ℝ) (b m : ℕ) :
    Option (Fin (b + 1)) → EuclideanSpace ℝ (Fin (b + 1))
  | none => vertex (widths c b) ∅
  | some j => vertex (widths c b) (corralSupport b m j)

/-- Affine independence in the actual Euclidean ambient space. In particular,
every active corral subfamily is affinely independent. -/
theorem indexedCorral_affineIndependent {c : ℝ} (hc : 0 ≤ c) (b m : ℕ) :
    AffineIndependent ℝ (indexedCorralVertices c b m) := by
  classical
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ none]
  let key : {i : Option (Fin (b + 1)) // i ≠ none} → Fin (b + 1) :=
    fun i => i.val.getD 0
  have hkey : Function.Injective key := by
    rintro ⟨i | i, hi⟩ ⟨j | j, hj⟩ h
    · exact (hi rfl).elim
    · exact (hi rfl).elim
    · exact (hj rfl).elim
    · apply Subtype.ext
      exact congrArg some h
  let e := (WithLp.linearEquiv 2 ℝ (Fin (b + 1) → ℝ)).symm
  have hlin := ((corralColumns_independent hc b m).neg).map' e.toLinearMap
    (LinearMap.ker_eq_bot.mpr e.injective)
  have h := hlin.comp key hkey
  convert h using 1
  funext i
  rcases i with ⟨i | i, hi⟩
  · exact (hi rfl).elim
  · ext r
    simp only [indexedCorralVertices, vsub_eq_sub]
    change (1 - (if r ∈ corralSupport b m i then widths c b r else 0)) -
      (1 - (if r ∈ (∅ : Finset (Fin (b + 1))) then widths c b r else 0)) =
      -(if r ∈ corralSupport b m i then widths c b r else 0)
    simp only [Finset.notMem_empty, if_false]
    ring

def activeCorralVertices (c : ℝ) (b m : ℕ) :
    Option {j : Fin (b + 1) // j ∈ corralIndices b m} → EuclideanSpace ℝ (Fin (b + 1)) :=
  indexedCorralVertices c b m ∘ Option.map Subtype.val

theorem activeCorral_affineIndependent {c : ℝ} (hc : 0 ≤ c) (b m : ℕ) :
    AffineIndependent ℝ (activeCorralVertices c b m) := by
  exact AffineIndependent.comp_embedding
    ⟨Option.map Subtype.val, Option.map_injective Subtype.val_injective⟩
    (indexedCorral_affineIndependent hc b m)

/-- The indexed active family is exactly the manuscript's finite corral family. -/
theorem activeCorral_range (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b) :
    Set.range (activeCorralVertices c b m) =
      vertex (widths c b) '' (↑(corralFamily b m) : Set (Finset (Fin (b + 1)))) := by
  ext v
  constructor
  · rintro ⟨i | ⟨j, hj⟩, rfl⟩
    · exact ⟨∅, by simp [corralFamily, hm.ne], rfl⟩
    · refine ⟨corralSupport b m j, ?_, rfl⟩
      simp only [corralFamily, if_neg hm.ne, Finset.mem_coe, Finset.mem_insert]
      exact Or.inr (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  · rintro ⟨S, hS, rfl⟩
    simp only [corralFamily, if_neg hm.ne, Finset.mem_coe, Finset.mem_insert] at hS
    rcases hS with rfl | hS
    · exact ⟨none, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS
      exact ⟨some ⟨j, hj⟩, rfl⟩

theorem corralIndicators_independent (b m : ℕ) :
    LinearIndependent ℝ (fun j : Fin (b + 1) => fun r : Fin (b + 1) =>
      if r ∈ corralSupport b m j then (1 : ℝ) else 0) := by
  have hf : corralColumn (0 : ℝ) b m = fun j r =>
      if r ∈ corralSupport b m j then (1 : ℝ) else 0 := by
    funext j r
    simp [corralColumn, widths, width]
  rw [← hf]
  exact corralColumns_independent (by norm_num) b m

def zeroBits (b m : ℕ) : Finset (Fin (b + 1)) :=
  Finset.univ.filter fun r => r ≠ 0 ∧ r ∉ ones b m

/-- Shape lemma (4), including every zero-bit coordinate up to the largest one. -/
theorem entering_of_max_zero {b m : ℕ} {ν : Fin (b + 1)} (hν : ν ∈ zeroBits b m)
    (hmax : ∀ r ∈ zeroBits b m, r ≤ ν) :
    entering b m = {0, ν} ∪
      Finset.univ.filter (fun r => r ≠ 0 ∧ r < ν ∧ r ∉ ones b m) := by
  obtain ⟨_, hν0, hνB⟩ := Finset.mem_filter.mp hν
  ext r
  rw [entering_iff_not_one]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hr
    by_cases hr0 : r = 0
    · exact Or.inl (Or.inl hr0)
    by_cases hrν : r = ν
    · exact Or.inl (Or.inr hrν)
    · have hle := hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0, hr⟩)
      exact Or.inr ⟨hr0, lt_of_le_of_ne hle hrν, hr⟩
  · rintro ((rfl | rfl) | ⟨_, _, hr⟩)
    · simp [ones]
    · exact hνB
    · exact hr

/-- All four parts of manuscript Lemma `lem:cpshape`, in zero-based coordinates.
The active vertices are identified with the finite family by `activeCorral_range`.
Independence is proved for the larger indexed family, hence also for its active subfamily. -/
theorem corral_shape {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    (∀ j : Fin (b + 1), j ∈ corralSupport b m j ∧
      ∀ r ∈ corralSupport b m j, r ≤ j) ∧
    LinearIndependent ℝ (fun j : Fin (b + 1) => fun r : Fin (b + 1) =>
      if r ∈ corralSupport b m j then (1 : ℝ) else 0) ∧
    AffineIndependent ℝ (activeCorralVertices c b m) ∧
    (∀ j ∈ ones b m, previousOne b m j = j ∧
      corralSupport b m j = {0, j} ∪
        Finset.univ.filter (fun r => r ≠ 0 ∧ r < j ∧ r ∉ ones b m)) ∧
    (∀ j ∈ zeroBits b m, prefixLength b m < j.val →
      previousOne b m j < j ∧ previousOne b m j ∈ ones b m ∧
      prefixLength b m ≤ (previousOne b m j).val ∧
      corralSupport b m j = insert j (corralSupport b m (previousOne b m j)) ∧
      j ∉ corralSupport b m (previousOne b m j)) ∧
    (∀ ν ∈ zeroBits b m, (∀ r ∈ zeroBits b m, r ≤ ν) →
      entering b m = {0, ν} ∪
        Finset.univ.filter (fun r => r ≠ 0 ∧ r < ν ∧ r ∉ ones b m)) := by
  refine ⟨corralSupport_max b m, corralIndicators_independent b m,
    activeCorral_affineIndependent (by linarith) b m, ?_, ?_, ?_⟩
  · intro j hj
    exact corralSupport_of_one hj
  · intro j hj hq
    have hjB := (Finset.mem_filter.mp hj).2.2
    have hjC : j ∈ corralIndices b m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.le⟩
    obtain ⟨hlt, hS⟩ := corralSupport_of_zero hm hjC hjB
    refine ⟨hlt, previousOne_mem hm hjC, previousOne_ge_prefix hm hjC, hS, ?_⟩
    intro hmem
    exact (not_le_of_gt hlt) ((corralSupport_max b m (previousOne b m j)).2 j hmem)
  · intro ν hν hmax
    exact entering_of_max_zero hν hmax

/-- The explicit point solves every active corral normal equation. -/
theorem closedPoint_corral_normal {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {j : Fin (b + 1)} (hj : j ∈ corralIndices b m) :
    (∑ r ∈ corralSupport b m j, widths c b r * closedPoint c b m r) = 0 := by
  let K := kappa c (prefixLength b m) (bitSet b m)
  have hp := previousOne_mem hm hj
  have hq := previousOne_ge_prefix hm hj
  have hcoord : ∀ r : Fin (b + 1),
      (if r ∈ corralSupport b m j then widths c b r * closedPoint c b m r else 0) =
      (if r.val < prefixLength b m then widths c b r * closedPoint c b m r else 0) +
      (if r = previousOne b m j then -K else 0) := by
    intro r
    by_cases hpre : r.val < prefixLength b m
    · have hmem := prefix_mem_corralSupport hm hj hpre
      have hne : r ≠ previousOne b m j := by intro heq; subst r; omega
      simp [hmem, hpre, hne]
    · by_cases hr : r ∈ ones b m
      · by_cases heq : r = previousOne b m j
        · have hmem := (corralSupport_one_iff hm hj hr).mpr heq
          simp only [if_pos hmem, if_neg hpre, if_pos heq, zero_add]
          rw [closedPoint_apply hm, if_neg hpre, if_pos hr]
          have hd : widths c b r ≠ 0 := (width_pos (show 0 ≤ c by linarith) _).ne'
          dsimp [K]
          field_simp
        · have hn : r ∉ corralSupport b m j := by
            intro h
            exact heq ((corralSupport_one_iff hm hj hr).mp h)
          simp [hn, hpre, heq]
      · have hz := (closedPoint_signs hc hm).2.2 r (by omega) hr
        have hne : r ≠ previousOne b m j := by intro heq; subst r; exact hr hp
        simp [hz, hpre, hne]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun r _ => hcoord r)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
  have hfilter : Finset.univ.filter (fun r => r ∈ corralSupport b m j) = corralSupport b m j := by
    ext r
    simp
  rw [hfilter, ← Finset.sum_filter, closedPoint_prefix_mass hm] at hsum
  simpa [K] using hsum

/-- The corral vertices lie on the explicit point's supporting hyperplane. -/
theorem closedPoint_corral_inner {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {j : Fin (b + 1)} (hj : j ∈ corralIndices b m) :
    inner ℝ (vertex (widths c b) (corralSupport b m j)) (closedPoint c b m) =
      ‖closedPoint c b m‖ ^ 2 := by
  have h := vertex_inner_sub (widths c b) (corralSupport b m j) (closedPoint c b m)
    (closedPoint_stationarity hc hm)
  rw [closedPoint_corral_normal hc hm hj] at h
  linarith

end SPLP.Counter
