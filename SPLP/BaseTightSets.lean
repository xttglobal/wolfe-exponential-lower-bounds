/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SubmodularDirection

/-! Tight subset inequalities supply an exchange pair without importing
polyhedral face theory or enumerating a base's vertices. -/
namespace SPLP.Submodular
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

def Tight (f : Finset α → ℝ) (x : EuclideanSpace ℝ α) (S : Finset α) : Prop :=
  subsetSum S x = f S

theorem tight_union_inter {f : Finset α → ℝ} (hf : IsSubmodular f)
    {x : EuclideanSpace ℝ α} (hx : x ∈ basePolytope f)
    {S T : Finset α} (hS : Tight f x S) (hT : Tight f x T) :
    Tight f x (S ∪ T) ∧ Tight f x (S ∩ T) := by
  have hu := hx.2 (S ∪ T)
  have hi := hx.2 (S ∩ T)
  have hm := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := fun i => x i)
  have hs := hf S T
  change (∑ i ∈ S, x i) = f S at hS
  change (∑ i ∈ T, x i) = f T at hT
  change (∑ i ∈ S ∪ T, x i) = f (S ∪ T) ∧ (∑ i ∈ S ∩ T, x i) = f (S ∩ T)
  constructor <;> linarith

theorem exists_least_tight {f : Finset α → ℝ} (hf : IsSubmodular f)
    {x : EuclideanSpace ℝ α} (hx : x ∈ basePolytope f) (i : α) :
    ∃ C : Finset α, Tight f x C ∧ i ∈ C ∧
      ∀ S, Tight f x S → i ∈ S → C ⊆ S := by
  let F := Finset.univ.filter (fun S : Finset α => Tight f x S ∧ i ∈ S)
  have hF : F.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨hx.1, Finset.mem_univ i⟩
  obtain ⟨C, hCF, hmin⟩ := F.exists_min_image Finset.card hF
  obtain ⟨hC, hiC⟩ := (Finset.mem_filter.mp hCF).2
  refine ⟨C, hC, hiC, ?_⟩
  intro S hS hiS
  have hI : C ∩ S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (tight_union_inter hf hx hC hS).2, Finset.mem_inter.mpr ⟨hiC, hiS⟩⟩
  have he : C ∩ S = C := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hmin _ hI)
  rw [← he]
  exact Finset.inter_subset_right

theorem exists_positive_coordinate {d : EuclideanSpace ℝ α}
    (hs : ∑ i, d i = 0) (hd : d ≠ 0) : ∃ i, 0 < d i := by
  by_contra h
  have hn (i : α) : d i ≤ 0 := le_of_not_gt (fun hi => h ⟨i, hi⟩)
  have he := (Finset.sum_eq_zero_iff_of_nonpos (s := Finset.univ) (fun i _ => hn i)).mp hs
  apply hd
  ext i
  exact he i (Finset.mem_univ i)

/-- Any nonzero direction annihilating all tight subsets contains two
oppositely signed coordinates indistinguishable by those subsets. -/
theorem tight_exchange_pair {f : Finset α → ℝ} (hf : IsSubmodular f)
    {x : EuclideanSpace ℝ α} (hx : x ∈ basePolytope f)
    {d : EuclideanSpace ℝ α} (hd : d ≠ 0)
    (ht : ∀ S, Tight f x S → subsetSum S d = 0) :
    ∃ i j, 0 < d i ∧ d j < 0 ∧ ∀ S, Tight f x S → (i ∈ S ↔ j ∈ S) := by
  choose C hC hiC hleast using (fun i => exists_least_tight hf hx i)
  have hs : ∑ i, d i = 0 := ht Finset.univ hx.1
  obtain ⟨i₀, hi₀⟩ := exists_positive_coordinate hs hd
  let P := Finset.univ.filter (fun i => 0 < d i)
  have hP : P.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  obtain ⟨i, hiP, hmin⟩ := P.exists_min_image (fun i => (C i).card) hP
  have hdi : 0 < d i := (Finset.mem_filter.mp hiP).2
  have hsumC : ∑ j ∈ C i, d j = 0 := ht (C i) (hC i)
  have hneg : ∃ j ∈ C i, d j < 0 := by
    by_contra h
    have hn : ∀ j ∈ C i, 0 ≤ d j := fun j hj => le_of_not_gt (fun hneg => h ⟨j, hj, hneg⟩)
    have he := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hsumC i (hiC i)
    linarith
  obtain ⟨j, hjC, hdj⟩ := hneg
  have hjsub : C j ⊆ C i := hleast j (C i) (hC i) hjC
  have hsumJ : ∑ h ∈ C j, d h = 0 := ht (C j) (hC j)
  have hpos : ∃ h ∈ C j, 0 < d h := by
    by_contra h
    have hn : ∀ h' ∈ C j, d h' ≤ 0 := fun h' hh => le_of_not_gt (fun hp => h ⟨h', hh, hp⟩)
    have he := (Finset.sum_eq_zero_iff_of_nonpos hn).mp hsumJ j (hiC j)
    linarith
  obtain ⟨h, hhJ, hdh⟩ := hpos
  have hhsub : C h ⊆ C j := hleast h (C j) (hC j) hhJ
  have hcard := hmin h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdh⟩)
  have he : C j = C i := Finset.eq_of_subset_of_card_le hjsub
    (hcard.trans (Finset.card_le_card hhsub))
  refine ⟨i, j, hdi, hdj, ?_⟩
  intro S hS
  constructor
  · intro hiS
    exact hleast i S hS hiS hjC
  · intro hjS
    apply hleast j S hS hjS
    rw [he]
    exact hiC i

end
end SPLP.Submodular
