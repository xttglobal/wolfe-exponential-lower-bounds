/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BlockBase

/-! Literal base polytopes for arbitrary finite disjoint blocks. The sigma
ground set permits unequal block sizes, including empty blocks. -/
namespace SPLP.DirectSum
noncomputable section
open scoped Classical
variable {ι : Type} {α : ι → Type} [Fintype ι] [∀ t, Fintype (α t)]

def slice (t : ι) (S : Finset (Sigma α)) : Finset (α t) :=
  Finset.univ.filter (fun i => Sigma.mk t i ∈ S)

def includeSet (t : ι) (S : Finset (α t)) : Finset (Sigma α) := S.image (Sigma.mk t)

def setFunction (f : ∀ t, Finset (α t) → ℝ) (S : Finset (Sigma α)) : ℝ :=
  ∑ t, f t (slice t S)

def restrict (x : EuclideanSpace ℝ (Sigma α)) (t : ι) : EuclideanSpace ℝ (α t) :=
  WithLp.toLp 2 (fun i => x ⟨t, i⟩)

def join (x : ∀ t, EuclideanSpace ℝ (α t)) : EuclideanSpace ℝ (Sigma α) :=
  WithLp.toLp 2 (fun i => x i.1 i.2)

omit [Fintype ι] [∀ t, Fintype (α t)] in
@[simp] theorem restrict_apply (x : EuclideanSpace ℝ (Sigma α)) (t : ι) (i : α t) :
    restrict x t i = x ⟨t, i⟩ := rfl

omit [Fintype ι] [∀ t, Fintype (α t)] in
@[simp] theorem restrict_join (x : ∀ t, EuclideanSpace ℝ (α t)) (t : ι) :
    restrict (join x) t = x t := by ext i; rfl

omit [Fintype ι] [∀ t, Fintype (α t)] in
@[simp] theorem join_restrict (x : EuclideanSpace ℝ (Sigma α)) : join (restrict x) = x := by
  ext i; rfl

omit [Fintype ι] in
@[simp] theorem slice_empty (t : ι) : slice (α := α) t ∅ = ∅ := by ext i; simp [slice]
@[simp] theorem slice_univ (t : ι) : slice (α := α) t Finset.univ = Finset.univ := by
  ext i; simp [slice]

omit [Fintype ι] in
@[simp] theorem slice_include_same (t : ι) (S : Finset (α t)) : slice t (includeSet t S) = S := by
  ext i; simp [slice, includeSet]

omit [Fintype ι] in
theorem slice_include_ne {t s : ι} (h : s ≠ t) (S : Finset (α t)) :
    slice s (includeSet t S) = ∅ := by
  ext i
  simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and, includeSet,
    Finset.mem_image, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro j _ he
  exact h (congrArg Sigma.fst he).symm

theorem function_include (f : ∀ t, Finset (α t) → ℝ) (h0 : ∀ t, f t ∅ = 0)
    (t : ι) (S : Finset (α t)) : setFunction f (includeSet t S) = f t S := by
  unfold setFunction
  rw [Finset.sum_eq_single t]
  · rw [slice_include_same]
  · intro s _ hst; rw [slice_include_ne hst, h0]
  · simp

omit [Fintype ι] [∀ t, Fintype (α t)] in
theorem sum_include (x : EuclideanSpace ℝ (Sigma α)) (t : ι) (S : Finset (α t)) :
    (∑ i ∈ includeSet t S, x i) = ∑ i ∈ S, restrict x t i := by
  unfold includeSet
  rw [Finset.sum_image]
  · rfl
  · intro i _ j _ h; exact sigma_mk_injective h

theorem sum_slices (x : EuclideanSpace ℝ (Sigma α)) (S : Finset (Sigma α)) :
    (∑ i ∈ S, x i) = ∑ t, ∑ i ∈ slice t S, restrict x t i := by
  simp only [slice, Finset.sum_filter, restrict_apply]
  rw [← Fintype.sum_sigma (fun i : Sigma α => if i ∈ S then x i else 0)]
  simp

/-- Each individual block total is forced by the global total and all
block inequalities; no block equalities are added to the definition. -/
theorem base_iff (f : ∀ t, Finset (α t) → ℝ) (h0 : ∀ t, f t ∅ = 0)
    (x : EuclideanSpace ℝ (Sigma α)) :
    x ∈ basePolytope (setFunction f) ↔ ∀ t, restrict x t ∈ basePolytope (f t) := by
  constructor
  · rintro ⟨hfull, hsub⟩
    have hblock (t : ι) (S : Finset (α t)) : (∑ i ∈ S, restrict x t i) ≤ f t S := by
      have h := hsub (includeSet t S)
      rwa [sum_include, function_include f h0] at h
    have hsum : (∑ t, ∑ i, restrict x t i) = ∑ t, f t Finset.univ := by
      rw [sum_slices] at hfull
      simpa only [setFunction, slice_univ] using hfull
    intro t
    refine ⟨?_, hblock t⟩
    apply le_antisymm (hblock t Finset.univ)
    by_contra hn
    have hlt : (∑ i, restrict x t i) < f t Finset.univ := lt_of_not_ge hn
    have hsumlt := Finset.sum_lt_sum (fun s (_ : s ∈ Finset.univ) => hblock s Finset.univ)
      ⟨t, Finset.mem_univ t, hlt⟩
    exact hsumlt.ne hsum
  · intro h
    constructor
    · rw [sum_slices]
      simp only [slice_univ, setFunction]
      exact Finset.sum_congr rfl (fun t _ => (h t).1)
    · intro S
      rw [sum_slices]
      exact Finset.sum_le_sum (fun t _ => (h t).2 (slice t S))

theorem submodular (f : ∀ t, Finset (α t) → ℝ)
    (hf : ∀ t S T, f t (S ∪ T) + f t (S ∩ T) ≤ f t S + f t T) :
    ∀ S T, setFunction f (S ∪ T) + setFunction f (S ∩ T) ≤ setFunction f S + setFunction f T := by
  intro S T
  have hu (t : ι) : slice t (S ∪ T) = slice t S ∪ slice t T := by ext; simp [slice]
  have hi (t : ι) : slice t (S ∩ T) = slice t S ∩ slice t T := by ext; simp [slice]
  simp only [setFunction, ← Finset.sum_add_distrib, hu, hi]
  exact Finset.sum_le_sum (fun t _ => hf t _ _)

theorem inner_blocks (x y : EuclideanSpace ℝ (Sigma α)) :
    inner ℝ x y = ∑ t, inner ℝ (restrict x t) (restrict y t) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, restrict_apply]
  exact Fintype.sum_sigma _

theorem inner_difference (x z y : EuclideanSpace ℝ (Sigma α)) (t : ι)
    (h : ∀ s, s ≠ t → restrict x s = restrict z s) :
    inner ℝ (x - z) y = inner ℝ (restrict x t - restrict z t) (restrict y t) := by
  have hr (s : ι) : restrict (x - z) s = restrict x s - restrict z s := by ext i; rfl
  rw [inner_blocks, Finset.sum_eq_single t]
  · rw [hr]
  · intro s _ hst; rw [hr, h s hst, sub_self, inner_zero_left]
  · simp

def replace (x : EuclideanSpace ℝ (Sigma α)) (t : ι) (v : EuclideanSpace ℝ (α t)) :
    EuclideanSpace ℝ (Sigma α) := join (Function.update (restrict x) t v)

omit [Fintype ι] [∀ t, Fintype (α t)] in
@[simp] theorem restrict_replace_same (x : EuclideanSpace ℝ (Sigma α)) (t : ι)
    (v : EuclideanSpace ℝ (α t)) : restrict (replace x t v) t = v := by simp [replace]

omit [Fintype ι] [∀ t, Fintype (α t)] in
theorem restrict_replace_ne (x : EuclideanSpace ℝ (Sigma α)) (t : ι)
    (v : EuclideanSpace ℝ (α t)) {s : ι} (hst : s ≠ t) :
    restrict (replace x t v) s = restrict x s := by simp [replace, hst]

theorem replace_mem (f : ∀ t, Finset (α t) → ℝ) (h0 : ∀ t, f t ∅ = 0)
    {x : EuclideanSpace ℝ (Sigma α)} (hx : x ∈ basePolytope (setFunction f))
    (t : ι) {v : EuclideanSpace ℝ (α t)} (hv : v ∈ basePolytope (f t)) :
    replace x t v ∈ basePolytope (setFunction f) := by
  rw [base_iff f h0]
  intro s
  by_cases hst : s = t
  · subst s; simpa using hv
  · rw [restrict_replace_ne _ _ _ hst]
    exact (base_iff f h0 x).mp hx s

end
end SPLP.DirectSum
