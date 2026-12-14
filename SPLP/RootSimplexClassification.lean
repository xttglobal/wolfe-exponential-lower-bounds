/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RootTriangle
import SPLP.RegularSimplexTheorem

namespace SPLP.Submodular
noncomputable section
open scoped Classical
variable {α κ : Type} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

def unitVector (i : α) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (fun j => if j = i then 1 else 0)

theorem affine_difference_not_parallel {p : κ → EuclideanSpace ℝ α}
    (hp : AffineIndependent ℝ p) {a b c : κ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬∃ t : ℝ, p a - p c = t • (p b - p c) := by
  rintro ⟨t, ht⟩
  let Z : κ → ℝ := fun i => (if i = a then 1 else 0) +
    (if i = b then -t else 0) + if i = c then t - 1 else 0
  have hs : ∑ i, Z i = 0 := by simp [Z, Finset.sum_add_distrib]; ring
  have hz : (∑ i, Z i • p i) = 0 := by
    simp only [Z, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, one_smul]
    rw [eq_add_of_sub_eq ht]
    module
  have ha := hp.eq_zero_of_sum_eq_zero hs hz a (Finset.mem_univ a)
  simp [Z, hab, hac] at ha

/-- The classification concerns the literal base simplex. Its root
directions are derived by `base_simplex_edge_root`, not assumed. -/
theorem base_simplex_representation {f : Finset α → ℝ} (hf : IsSubmodular f)
    {p : κ → EuclideanSpace ℝ α} (hp : AffineIndependent ℝ p)
    (hbase : basePolytope f = convexHull ℝ (Set.range p))
    (r a₀ b₀ : κ) (ha₀ : a₀ ≠ r) (hb₀ : b₀ ≠ r) (hab₀ : a₀ ≠ b₀) :
    ∃ q : EuclideanSpace ℝ α, ∃ w : ℝ, ∃ φ : κ → α,
      w ≠ 0 ∧ Function.Injective φ ∧ ∀ i, p i = RegularSimplex.translatedVertex q w (φ i) := by
  let i₀ : {i : κ // i ≠ r} := ⟨a₀, ha₀⟩
  let j₀ : {i : κ // i ≠ r} := ⟨b₀, hb₀⟩
  letI : Nontrivial {i : κ // i ≠ r} := ⟨⟨i₀, j₀, fun h => hab₀ (congrArg Subtype.val h)⟩⟩
  choose A B T hAB hT hroot using (fun i : {i : κ // i ≠ r} => base_simplex_edge_root hf hp hbase i.property)
  have hpair (i j : {i : κ // i ≠ r}) (hij : i ≠ j) :
      T i = T j ∧ ((A i = A j ∧ B i ≠ B j) ∨ (B i = B j ∧ A i ≠ A j)) := by
    have hval : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    obtain ⟨a, b, t, _, ht, he⟩ := base_simplex_edge_root hf hp hbase hval
    have hdiff : T i • rootVector (A i) (B i) - T j • rootVector (A j) (B j) =
        t • rootVector a b := by
      rw [← hroot i, ← hroot j]
      calc
        _ = p i.val - p j.val := by abel
        _ = _ := he
    apply root_triangle (hAB i) (hAB j) (hT i) (hT j) ht ?_ hdiff
    rintro ⟨s, hs⟩
    apply affine_difference_not_parallel hp hval i.property j.property
    refine ⟨T i * s / T j, ?_⟩
    rw [hroot i, hroot j, hs, smul_smul, smul_smul]
    congr 1
    field_simp [(hT j).ne']
  have hscale (i : {i : κ // i ≠ r}) : T i = T i₀ := by
    by_cases hi : i = i₀
    · rw [hi]
    · exact (hpair i i₀ hi).1
  have hex : ∃ q : EuclideanSpace ℝ α, ∃ w : ℝ, ∃ φ : κ → α,
      w ≠ 0 ∧ ∀ i, p i = RegularSimplex.translatedVertex q w (φ i) := by
    rcases common_root_endpoint A B (fun i j h => (hpair i j h).2) with ⟨a, hA⟩ | ⟨b, hB⟩
    · let q := p r + T i₀ • unitVector a
      let φ : κ → α := fun i => if hi : i = r then a else B ⟨i, hi⟩
      refine ⟨q, -T i₀, φ, neg_ne_zero.mpr (hT i₀).ne', ?_⟩
      intro i
      by_cases hi : i = r
      · subst i
        ext k
        simp [q, φ, RegularSimplex.translatedVertex, unitVector]
      · have hr := hroot ⟨i, hi⟩
        rw [hscale, hA] at hr
        rw [eq_add_of_sub_eq hr]
        ext k
        simp [q, φ, hi, RegularSimplex.translatedVertex, unitVector, rootVector]
        split_ifs <;> ring
    · let q := p r - T i₀ • unitVector b
      let φ : κ → α := fun i => if hi : i = r then b else A ⟨i, hi⟩
      refine ⟨q, T i₀, φ, (hT i₀).ne', ?_⟩
      intro i
      by_cases hi : i = r
      · subst i
        ext k
        simp [q, φ, RegularSimplex.translatedVertex, unitVector]
      · have hr := hroot ⟨i, hi⟩
        rw [hscale, hB] at hr
        rw [eq_add_of_sub_eq hr]
        ext k
        simp [q, φ, hi, RegularSimplex.translatedVertex, unitVector, rootVector]
        split_ifs <;> ring
  obtain ⟨q, w, φ, hw, he⟩ := hex
  refine ⟨q, w, φ, hw, ?_, he⟩
  intro i j hij
  apply hp.injective
  rw [he i, he j, hij]

/-- A simplex of dimension d>=2 is exactly a translated, nonzero scaled
coordinate simplex on d+1 coordinates. -/
theorem base_simplex_classification {d : ℕ} (hd : 2 ≤ d)
    {f : Finset α → ℝ} (hf : IsSubmodular f)
    {p : Fin (d + 1) → EuclideanSpace ℝ α} (hp : AffineIndependent ℝ p)
    (hbase : basePolytope f = convexHull ℝ (Set.range p)) :
    ∃ q : EuclideanSpace ℝ α, ∃ w : ℝ, ∃ Q : Finset α,
      w ≠ 0 ∧ Q.card = d + 1 ∧
      basePolytope f = convexHull ℝ (Set.range (fun i : Q => RegularSimplex.translatedVertex q w i)) := by
  let r : Fin (d + 1) := ⟨0, by omega⟩
  let a : Fin (d + 1) := ⟨1, by omega⟩
  let b : Fin (d + 1) := ⟨2, by omega⟩
  have har : a ≠ r := by intro h; have := congrArg Fin.val h; simp [a, r] at this
  have hbr : b ≠ r := by intro h; have := congrArg Fin.val h; simp [b, r] at this
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
  obtain ⟨q, w, φ, hw, hφ, he⟩ := base_simplex_representation hf hp hbase r a b har hbr hab
  let Q := Finset.univ.image φ
  have hcard : Q.card = d + 1 := by simp [Q, Finset.card_image_of_injective _ hφ]
  refine ⟨q, w, Q, hw, hcard, ?_⟩
  rw [hbase]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨φ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩, (he i).symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
    exact ⟨j, (he j).trans (congrArg (RegularSimplex.translatedVertex q w) hj)⟩

end
end SPLP.Submodular
