/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.GreedyOrder

/-! Greedy feasibility and linear optimality for arbitrary normalized
submodular functions. Rank cuts avoid any dependence on a list implementation
or consecutive integer ranks. -/
namespace SPLP
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

def IsSubmodular (f : Finset α → ℝ) : Prop :=
  ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T

namespace Submodular

def cut (rank : α → ℕ) (n : ℕ) : Finset α :=
  Finset.univ.filter (fun i => rank i < n)

omit [DecidableEq α] in
@[simp] theorem mem_cut (rank : α → ℕ) (n : ℕ) (i : α) :
    i ∈ cut rank n ↔ rank i < n := by simp [cut]

@[simp] theorem cut_zero (rank : α → ℕ) : cut rank 0 = ∅ := by
  ext i; simp

theorem cut_succ {rank : α → ℕ} (hrank : Function.Injective rank)
    {n : ℕ} {i : α} (hi : rank i = n) : cut rank (n + 1) = insert i (cut rank n) := by
  ext j
  simp only [mem_cut, Finset.mem_insert]
  constructor
  · intro hj
    by_cases hn : rank j = n
    · exact Or.inl (hrank (hn.trans hi.symm))
    · exact Or.inr (by omega)
  · rintro (rfl | hj) <;> omega

theorem cut_succ_of_missing {rank : α → ℕ} {n : ℕ}
    (hn : ¬∃ i, rank i = n) : cut rank (n + 1) = cut rank n := by
  ext i
  simp only [mem_cut]
  have hi : rank i ≠ n := fun h => hn ⟨i, h⟩
  omega

theorem cut_all (rank : α → ℕ) : cut rank (Finset.univ.sup rank + 1) = Finset.univ := by
  ext i
  simp only [mem_cut, Finset.mem_univ, iff_true]
  have := Finset.le_sup (f := rank) (Finset.mem_univ i)
  omega

omit [Fintype α] in
theorem diminishing {f : Finset α → ℝ} (hf : IsSubmodular f)
    {S T : Finset α} (hST : S ⊆ T) {i : α} (hi : i ∉ T) :
    f (insert i T) - f T ≤ f (insert i S) - f S := by
  have hu : insert i S ∪ T = insert i T := by ext j; simp; aesop
  have hn : insert i S ∩ T = S := by ext j; simp; aesop
  have h := hf (insert i S) T
  rw [hu, hn] at h
  linarith

theorem greedy_at_rank (f : Finset α → ℝ) (rank : α → ℕ) (i : α) :
    greedyVertex f rank i = f (insert i (cut rank (rank i))) - f (cut rank (rank i)) := rfl

/-- Every cut is saturated by the actual marginal vector, for any function. -/
theorem greedy_cut_sum (f : Finset α → ℝ) {rank : α → ℕ}
    (hrank : Function.Injective rank) (n : ℕ) :
    (∑ i ∈ cut rank n, greedyVertex f rank i) = f (cut rank n) - f ∅ := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : ∃ i, rank i = n
    · obtain ⟨i, hi⟩ := hn
      have hnot : i ∉ cut rank n := by simp [hi]
      rw [cut_succ hrank hi, Finset.sum_insert hnot, greedy_at_rank, hi, ih]
      ring
    · rw [cut_succ_of_missing hn, ih]

theorem greedy_subset_sum {f : Finset α → ℝ} (hf : IsSubmodular f)
    {rank : α → ℕ} (hrank : Function.Injective rank) (S : Finset α) :
    (∑ i ∈ S, greedyVertex f rank i) ≤ f S - f ∅ := by
  have hcut : ∀ n, (∑ i ∈ S ∩ cut rank n, greedyVertex f rank i) ≤ f (S ∩ cut rank n) - f ∅ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hn : ∃ i, rank i = n
      · obtain ⟨i, hi⟩ := hn
        rw [cut_succ hrank hi]
        by_cases hiS : i ∈ S
        · have hinter : S ∩ insert i (cut rank n) = insert i (S ∩ cut rank n) := by
            ext j; simp; aesop
          have hnot : i ∉ S ∩ cut rank n := by simp [hi]
          rw [hinter, Finset.sum_insert hnot, greedy_at_rank, hi]
          have h := diminishing hf (Finset.inter_subset_right : S ∩ cut rank n ⊆ cut rank n)
            (i := i) (by simp [hi])
          linarith
        · have hinter : S ∩ insert i (cut rank n) = S ∩ cut rank n := by
            ext j; simp; aesop
          rwa [hinter]
      · rw [cut_succ_of_missing hn]
        exact ih
  simpa only [cut_all, Finset.inter_univ] using hcut (Finset.univ.sup rank + 1)

theorem greedy_mem_base {f : Finset α → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0)
    {rank : α → ℕ} (hrank : Function.Injective rank) :
    greedyVertex f rank ∈ basePolytope f := by
  constructor
  · simpa only [cut_all, h0, sub_zero] using greedy_cut_sum f hrank (Finset.univ.sup rank + 1)
  · intro S
    simpa only [h0, sub_zero] using greedy_subset_sum hf hrank S

/-- Discrete summation by parts as an inequality on rank cuts. -/
theorem weighted_cut_bound {rank : α → ℕ} (hrank : Function.Injective rank)
    (price a : α → ℝ) (hsort : ∀ i j, rank i < rank j → price i ≤ price j)
    (hcut : ∀ n, (∑ i ∈ cut rank n, a i) ≤ 0) (n : ℕ) (t : ℝ)
    (ht : ∀ i ∈ cut rank n, price i ≤ t) :
    t * (∑ i ∈ cut rank n, a i) ≤ ∑ i ∈ cut rank n, price i * a i := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    by_cases hn : ∃ i, rank i = n
    · obtain ⟨i, hi⟩ := hn
      have hnot : i ∉ cut rank n := by simp [hi]
      have hbase := ih (price i) (fun j hj => hsort j i (by have := (mem_cut rank n j).mp hj; omega))
      have hit : price i ≤ t := ht i (by simp [hi])
      have hs := hcut (n + 1)
      simp only [cut_succ hrank hi, Finset.sum_insert hnot] at hs ⊢
      have hmul := mul_nonneg (sub_nonneg.mpr hit) (show 0 ≤ -(a i + ∑ j ∈ cut rank n, a j) by linarith)
      nlinarith
    · rw [cut_succ_of_missing hn] at ht ⊢
      exact ih t ht

/-- A sorted marginal vector minimizes over every point of the literal base
polytope. The sort hypothesis allows arbitrary equal-price tie resolutions. -/
theorem greedy_minimizes {f : Finset α → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0)
    {rank : α → ℕ} (hrank : Function.Injective rank) (y : EuclideanSpace ℝ α)
    (hsort : ∀ i j, rank i < rank j → y i ≤ y j) :
    greedyVertex f rank ∈ basePolytope f ∧
      ∀ x ∈ basePolytope f, inner ℝ (greedyVertex f rank) y ≤ inner ℝ x y := by
  refine ⟨greedy_mem_base hf h0 hrank, ?_⟩
  intro x hx
  let a : α → ℝ := fun i => x i - greedyVertex f rank i
  have hcut : ∀ n, (∑ i ∈ cut rank n, a i) ≤ 0 := by
    intro n
    change (∑ i ∈ cut rank n, (x i - greedyVertex f rank i)) ≤ 0
    rw [Finset.sum_sub_distrib, greedy_cut_sum f hrank, h0, sub_zero]
    exact sub_nonpos.mpr (hx.2 _)
  have htotal : ∑ i, a i = 0 := by
    change (∑ i, (x i - greedyVertex f rank i)) = 0
    rw [Finset.sum_sub_distrib, hx.1, (greedy_mem_base hf h0 hrank).1, sub_self]
  have h := weighted_cut_bound hrank y a hsort hcut (Finset.univ.sup rank + 1)
    (∑ i, |y i|) (fun i _ => (le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)))
  rw [cut_all, htotal, mul_zero] at h
  simp only [a, mul_sub, Finset.sum_sub_distrib] at h
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  linarith

end Submodular
end
end SPLP
