/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexBaseComplete

/-! The simplex assertion in the permutohedra remark includes dimensions
zero and one. These cases do not require the three-vertex classification. -/
namespace SPLP
noncomputable section
open scoped Classical

theorem singleton_oracle_runs {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} {o : E → E} (ho : o x = x) :
    Nonempty (WolfeRun o x 0) ∧ ∀ N, WolfePrefix o x N → N = 0 := by
  constructor
  · exact ⟨⟨fun _ => x, fun _ => {x}, fun _ => 0, rfl, rfl,
      fun m hm => (Nat.not_lt_zero m hm).elim,
      by rw [ho, real_inner_self_eq_norm_sq]⟩⟩
  · intro N run
    by_contra hn
    have h := (run.step 0 (Nat.pos_of_ne_zero hn)).1
    rw [run.initial, ho, real_inner_self_eq_norm_sq] at h
    exact (lt_irrefl _ h)

namespace Submodular
variable {α κ : Type} [Fintype α] [DecidableEq α] [Fintype κ]

/-- Transfer the literal translated-coordinate theorem to the original
vertex labels and oracle. -/
theorem represented_simplex_runs {p : κ → EuclideanSpace ℝ α}
    {q : EuclideanSpace ℝ α} {w : ℝ} (hw : w ≠ 0)
    {φ : κ → α} (hφ : Function.Injective φ)
    (he : ∀ i, p i = RegularSimplex.translatedVertex q w (φ i))
    {o : EuclideanSpace ℝ α → EuclideanSpace ℝ α}
    (ho : IsVertexLinopt p o) (i₀ : κ) :
    (∃ N ≤ Fintype.card κ - 1, Nonempty (WolfeRun o (p i₀) N)) ∧
    ∀ N, WolfePrefix o (p i₀) N → N ≤ Fintype.card κ - 1 := by
  let Q := Finset.univ.image φ
  have hcard : Q.card = Fintype.card κ := by simp [Q, Finset.card_image_of_injective _ hφ]
  have hi₀ : φ i₀ ∈ Q := Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩
  have ho' (y : EuclideanSpace ℝ α) : ∃ e ∈ Q, o y = RegularSimplex.vertex (w⁻¹ • q) w e := by
    obtain ⟨i, hi⟩ := (ho y).1
    refine ⟨φ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [he i, RegularSimplex.translated_eq q hw] at hi
    exact hi.symm
  have hstart : RegularSimplex.vertex (w⁻¹ • q) w (φ i₀) = p i₀ := by
    rw [← RegularSimplex.translated_eq q hw]
    exact (he i₀).symm
  have ht := RegularSimplex.termination hw hi₀ ho'
  rw [hcard, hstart] at ht
  refine ⟨ht, ?_⟩
  intro N run
  rw [← hstart] at run
  simpa only [hcard] using RegularSimplex.prefix_bound hw hi₀ ho' run

theorem base_segment_representation {f : Finset α → ℝ} (hf : IsSubmodular f)
    {p : Fin 2 → EuclideanSpace ℝ α} (hp : AffineIndependent ℝ p)
    (hbase : basePolytope f = convexHull ℝ (Set.range p)) :
    ∃ q : EuclideanSpace ℝ α, ∃ w : ℝ, ∃ φ : Fin 2 → α,
      w ≠ 0 ∧ Function.Injective φ ∧
      ∀ a, p a = RegularSimplex.translatedVertex q w (φ a) := by
  obtain ⟨i, j, w, hij, hw, hd⟩ := base_simplex_edge_root hf hp hbase
    (show (0 : Fin 2) ≠ 1 by decide)
  let q := p 1 - RegularSimplex.translatedVertex 0 w j
  let φ : Fin 2 → α := ![i, j]
  have h1 : RegularSimplex.translatedVertex q w j = p 1 := by
    simp only [RegularSimplex.translatedVertex, q, zero_add]
    abel
  have h0 : RegularSimplex.translatedVertex q w i = p 0 := by
    have he := translated_difference q w i j
    rw [h1, ← hd] at he
    have h := congrArg (fun z => z + p 1) he
    simpa only [sub_add_cancel] using h
  refine ⟨q, w, φ, hw.ne', ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [φ]
  · intro a
    fin_cases a
    · exact h0.symm
    · exact h1.symm

/-- Equal edge lengths for every simplex base, including points and
segments; the original false simplicial-polytope claim is not used. -/
theorem base_simplex_regular {d : ℕ} {f : Finset α → ℝ} (hf : IsSubmodular f)
    {p : Fin (d + 1) → EuclideanSpace ℝ α} (hp : AffineIndependent ℝ p)
    (hbase : basePolytope f = convexHull ℝ (Set.range p)) :
    ∀ i j k l, i ≠ j → k ≠ l → dist (p i) (p j) = dist (p k) (p l) := by
  by_cases hd : 2 ≤ d
  · let r : Fin (d + 1) := ⟨0, by omega⟩
    let a : Fin (d + 1) := ⟨1, by omega⟩
    let b : Fin (d + 1) := ⟨2, by omega⟩
    obtain ⟨q, w, φ, hw, hφ, he⟩ := base_simplex_representation hf hp hbase r a b
      (by simp [a, r]) (by simp [b, r]) (by simp [a, b])
    intro i j k l hij hkl
    simp only [he]
    exact translated_regular q w (fun h => hij (hφ h)) (fun h => hkl (hφ h))
  · have hd' : d = 0 ∨ d = 1 := by omega
    rcases hd' with rfl | rfl
    · intro i j k l hij hkl
      exact (hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim
    · intro i j k l hij hkl
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp_all [dist_comm]

/-- Actual run existence and a bound on every legal prefix in every
dimension, on the input's original vertex listing. -/
theorem base_simplex_runs_all_dimensions {d : ℕ}
    {f : Finset α → ℝ} (hf : IsSubmodular f)
    {p : Fin (d + 1) → EuclideanSpace ℝ α} (hp : AffineIndependent ℝ p)
    (hbase : basePolytope f = convexHull ℝ (Set.range p))
    {o : EuclideanSpace ℝ α → EuclideanSpace ℝ α}
    (ho : IsVertexLinopt p o) (i₀ : Fin (d + 1)) :
    (∃ N ≤ d, Nonempty (WolfeRun o (p i₀) N)) ∧
    ∀ N, WolfePrefix o (p i₀) N → N ≤ d := by
  by_cases hd : 2 ≤ d
  · exact (simplex_base_complete hd hf hp hbase).2 o ho i₀
  · have hd' : d = 0 ∨ d = 1 := by omega
    rcases hd' with rfl | rfl
    · have hor : o (p i₀) = p i₀ := by
        obtain ⟨i, hi⟩ := (ho (p i₀)).1
        have he : i = i₀ := Fin.ext (by have := i.isLt; have := i₀.isLt; omega)
        simpa only [he] using hi.symm
      obtain ⟨hzero, hbound⟩ := singleton_oracle_runs hor
      exact ⟨⟨0, le_rfl, hzero⟩, fun N run => (hbound N run).le⟩
    · obtain ⟨q, w, φ, hw, hφ, he⟩ := base_segment_representation hf hp hbase
      simpa using represented_simplex_runs hw hφ he ho i₀

end Submodular
end
end SPLP
