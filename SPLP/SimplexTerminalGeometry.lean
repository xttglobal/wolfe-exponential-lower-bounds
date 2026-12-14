/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexOptimum
import SPLP.PairedCorral

namespace SPLP.Simplex
noncomputable section

abbrev TerminalIndex (k : ℕ) := Option (Fin k × Bool)

def terminalMap (k : ℕ) : TerminalIndex k → Coord k
  | none => none
  | some (j,b) => some (j,if b then 2 else 1)

def terminalVertex (k : ℕ) (i : TerminalIndex k) : Space k := vertices k (terminalMap k i)

def terminalSet (k : ℕ) : Set (Space k) := vertices k '' (↑(terminalIndices k) : Set _)

theorem terminalMap_injective (k : ℕ) : Function.Injective (terminalMap k) := by
  rintro (_ | ⟨i,b⟩) (_ | ⟨j,c⟩) h
  · rfl
  · cases c <;> simp [terminalMap] at h
  · cases b <;> simp [terminalMap] at h
  · cases b <;> cases c <;> simp_all [terminalMap]

theorem terminalVertex_affineIndependent (k : ℕ) : AffineIndependent ℝ (terminalVertex k) :=
  ((vertices_linearIndependent k).comp (terminalMap k) (terminalMap_injective k)).affineIndependent

theorem terminalVertex_range (k : ℕ) : Set.range (terminalVertex k)=terminalSet k := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨terminalMap k i,?_,rfl⟩
    rcases i with _ | ⟨j,b⟩
    · simp [terminalMap,terminalIndices]
    · cases b <;> simp [terminalMap,terminalIndices]
  · rintro ⟨i,hi,rfl⟩
    rcases i with _ | ⟨j,t⟩
    · exact ⟨none,rfl⟩
    · fin_cases t
      · simp [terminalIndices] at hi
      · exact ⟨some (j,false),rfl⟩
      · exact ⟨some (j,true),rfl⟩

theorem terminal_inner_base (k : ℕ) (i : TerminalIndex k) :
    inner ℝ (terminalVertex k i) (base k) = if i=none then 1 else 0 := by
  rcases i with _ | ⟨j,b⟩
  · simp [terminalVertex,terminalMap,base]
  · cases b <;> simp [terminalVertex,terminalMap,r,s,base,inner_add_left,
      inner_sub_left,EuclideanSpace.inner_single_left]

theorem terminal_inner_same {k : ℕ} (j : Fin k) (b c : Bool) :
    inner ℝ (terminalVertex k (some (j,b))) (terminalVertex k (some (j,c))) =
      (height (j.val+1))^2 + if b=c then 16*(oscillation (j.val+1))^2
        else -16*(oscillation (j.val+1))^2 := by
  cases b <;> cases c <;>
    dsimp [terminalVertex,terminalMap,vertices] <;>
    simp only [r,s,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right] <;>
    simp [EuclideanSpace.inner_single_left,mul_pow,sq_abs] <;> ring_nf <;> simp

theorem terminal_inner_different {k : ℕ} {i j : Fin k} (hij : i≠j) (b c : Bool) :
    inner ℝ (terminalVertex k (some (i,b))) (terminalVertex k (some (j,c))) = 0 := by
  cases b <;> cases c <;>
    simp [terminalVertex,terminalMap,r,s,inner_add_left,inner_sub_left,
      EuclideanSpace.inner_single_left,hij]

def terminalMate {k : ℕ} : TerminalIndex k → TerminalIndex k
  | none => none
  | some (j,b) => some (j,!b)

theorem terminalMate_involutive (k : ℕ) : Function.Involutive (terminalMate (k := k)) := by
  rintro (_ | ⟨j,b⟩)
  · rfl
  · simp [terminalMate]

theorem terminal_diag_mate (k : ℕ) (i : TerminalIndex k) :
    inner ℝ (terminalVertex k (terminalMate i)) (terminalVertex k (terminalMate i)) =
      inner ℝ (terminalVertex k i) (terminalVertex k i) := by
  rcases i with _ | ⟨j,b⟩
  · rfl
  · simp only [terminalMate,terminal_inner_same]

theorem terminal_diag_pos (k : ℕ) (i : TerminalIndex k) :
    0 < inner ℝ (terminalVertex k i) (terminalVertex k i) := by
  rcases i with _ | ⟨j,b⟩
  · change 0 < inner ℝ (terminalVertex k none) (base k)
    rw [terminal_inner_base,if_pos rfl]
    norm_num
  · rw [terminal_inner_same,if_pos rfl]
    have hh := height_pos (j.val+1)
    positivity

theorem terminal_pair_pos (k : ℕ) (i : TerminalIndex k) (hi : terminalMate i≠i) :
    0 < inner ℝ (terminalVertex k i) (terminalVertex k i)+
      inner ℝ (terminalVertex k i) (terminalVertex k (terminalMate i)) := by
  rcases i with _ | ⟨j,b⟩
  · exact (hi rfl).elim
  · simp only [terminalMate,terminal_inner_same,if_true]
    have hb : b≠!b := by cases b <;> decide
    rw [if_neg hb]
    have hh := height_pos (j.val+1)
    nlinarith [sq_pos_of_pos hh]

theorem terminal_orthogonal (k : ℕ) (i j : TerminalIndex k)
    (hji : j≠i) (hjm : j≠terminalMate i) :
    inner ℝ (terminalVertex k i) (terminalVertex k j)=0 := by
  rcases i with _ | ⟨l,b⟩
  · rw [real_inner_comm]
    simpa only [terminalVertex,terminalMap,vertices_none,if_neg hji] using terminal_inner_base k j
  · rcases j with _ | ⟨m,c⟩
    · exact terminal_inner_base k (some (l,b))
    · have hlm : l≠m := by
        intro he
        subst m
        cases b <;> cases c <;> simp_all [terminalMate]
      exact terminal_inner_different hlm b c

/-- Every nonempty subset of the actual printed terminal support is a corral,
 even when a subset contains only one vertex from any of its pairs. -/
theorem terminal_subset_corral (k : ℕ) {U : Set (Space k)}
    (hU : U.Nonempty) (hsub : U⊆terminalSet k) : ∃ z, IsCorralAt U z := by
  classical
  let I : Finset (TerminalIndex k) := Finset.univ.filter (fun i => terminalVertex k i∈U)
  have hr : terminalVertex k '' (↑I : Set (TerminalIndex k))=U := by
    ext v
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (Finset.mem_filter.mp hi).2
    · intro hv
      have h := hsub hv
      rw [← terminalVertex_range] at h
      obtain ⟨i,rfl⟩ := h
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
  have hI : I.Nonempty := by
    obtain ⟨v,hv⟩ := hU
    rw [← hr] at hv
    obtain ⟨i,hi,_⟩ := hv
    exact ⟨i,hi⟩
  have h := paired_subset_corral (terminalVertex k) (terminalVertex_affineIndependent k)
    terminalMate (terminalMate_involutive k) (terminal_diag_mate k) (terminal_diag_pos k)
    (terminal_pair_pos k) (terminal_orthogonal k) I hI
  rwa [hr] at h

theorem terminal_inner_optimum (k : ℕ) {v : Space k} (hv : v∈terminalSet k) :
    inner ℝ v (optimum k)=a k := by
  rw [← terminalVertex_range] at hv
  obtain ⟨i,rfl⟩ := hv
  rcases i with _ | ⟨j,b⟩
  · exact base_inner_optimum k
  · cases b
    · exact r_inner_optimum j
    · exact s_inner_optimum j

/-- The two exact subset identities, for the actual affine minimizer. -/
theorem terminal_subset_geometry (k : ℕ) {U : Set (Space k)}
    (hU : U.Nonempty) (hsub : U⊆terminalSet k) :
    ∃ z, IsCorralAt U z ∧ inner ℝ (optimum k) z=a k ∧ a k≤‖z‖^2 := by
  obtain ⟨z,hz⟩ := terminal_subset_corral k hU hsub
  refine ⟨z,hz,?_,?_⟩
  · obtain ⟨ι,hι,p,w,hr,_,_,hs,he,_⟩ := hz
    letI := hι
    rw [← he,inner_sum]
    have hi (i : ι) : inner ℝ (optimum k) (p i)=a k := by
      rw [real_inner_comm]
      apply terminal_inner_optimum k
      apply hsub
      rw [← hr]
      exact Set.mem_range_self i
    simp only [inner_smul_right,hi,← Finset.sum_mul,hs,one_mul]
  · obtain ⟨ι,hι,p,w,hr,_,hw,hs,he,_⟩ := hz
    letI := hι
    have hv : z∈convexHull ℝ (Set.range (vertices k)) := by
      apply mem_convexHull_of_exists_fintype w p (fun i => (hw i).le) hs ?_ he
      intro i
      have hpi : p i∈U := by rw [← hr];exact Set.mem_range_self i
      obtain ⟨j,_,hj⟩ := hsub hpi
      exact ⟨j,hj⟩
    have hn := (optimum_minimum k).1 z hv
    rw [← optimum_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn

/-- Every clause of the manuscript's Independence and terminal geometry
 lemma, for the actual printed family in dimension 3k+1. All coefficients,
 norm minima, and subset corrals are conclusions of this theorem. -/
theorem geometry (k : ℕ) :
    Fintype.card (Coord k)=3*k+1 ∧
    LinearIndependent ℝ (vertices k) ∧
    optimum k∈convexHull ℝ (Set.range (vertices k)) ∧
    ‖optimum k‖^2=a k ∧
    (∀ v∈convexHull ℝ (Set.range (vertices k)), ‖optimum k‖≤‖v‖) ∧
    (∀ v∈convexHull ℝ (Set.range (vertices k)), ‖v‖≤‖optimum k‖ → v=optimum k) ∧
    (∀ i,0≤terminalWeight k i) ∧
    (∑ i,terminalWeight k i=1) ∧
    (∑ i,terminalWeight k i • vertices k i=optimum k) ∧
    (∀ i,0<terminalWeight k i ↔ i∈terminalIndices k) ∧
    (∀ w : Coord k → ℝ, (∑ i,w i=1) →
      (∑ i,w i • vertices k i=optimum k) → w=terminalWeight k) ∧
    (∀ U : Set (Space k), U.Nonempty → U⊆terminalSet k →
      ∃ z,IsCorralAt U z ∧ inner ℝ (optimum k) z=a k ∧ a k≤‖z‖^2) :=
  ⟨coord_card k,vertices_linearIndependent k,optimum_mem_convexHull k,
    optimum_norm_sq k,(optimum_minimum k).1,(optimum_minimum k).2,
    terminalWeight_nonneg k,terminalWeight_sum k,terminalWeight_combination k,
    terminalWeight_pos_iff k,fun _ => terminalWeight_unique k,
    fun _ => terminal_subset_geometry k⟩

end
end SPLP.Simplex
