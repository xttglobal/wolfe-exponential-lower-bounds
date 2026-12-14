/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteProjectionCertificate
import SPLP.CorrectionPathCongruence

namespace SPLP
noncomputable section
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]

/-- Arithmetic trace of the correction loop with a unique zero at every
deletion. It records finite identities, not a solver or semantic run premise. -/
inductive StrictCorrectionCertificate (p : ι → E) :
    Finset ι → (ι → ℝ) → Finset ι → (ι → ℝ) → ℕ → Prop
  | accept {A w z} (projection : FiniteProjectionCertificate p A z)
      (positive : ∀ i ∈ A, 0 < z i) : StrictCorrectionCertificate p A w A z 1
  | delete {A w z θ a B u n} (projection : FiniteProjectionCertificate p A z)
      (mem : a ∈ A) (nonpositive : z a ≤ 0) (descending : z a < w a)
      (lower : 0 ≤ θ) (upper : θ ≤ 1) (zero : mixWeights w z θ a = 0)
      (positive : ∀ i ∈ A, i ≠ a → 0 < mixWeights w z θ i)
      (next : StrictCorrectionCertificate p (A \ {a}) (mixWeights w z θ) B u n) :
      StrictCorrectionCertificate p A w B u (n + 1)

private theorem unique_boundary {A : Finset ι} {w : ι → ℝ} {a : ι}
    (ha : a ∈ A) (hz : w a = 0) (hp : ∀ i ∈ A, i ≠ a → 0 < w i) :
    AllowedDeletion A w {a} ∧ (∀ i ∈ A, w i = 0 ↔ i = a) ∧ (∀ i ∈ A, 0 ≤ w i) := by
  refine ⟨⟨Finset.singleton_nonempty _, ?_, Or.inl (Finset.card_singleton _)⟩, ?_, ?_⟩
  · intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact Finset.mem_filter.mpr ⟨ha, hz⟩
  · intro i hi
    constructor
    · intro he
      by_contra hne
      exact (hp i hi hne).ne' he
    · rintro rfl
      exact hz
  · intro i hi
    by_cases he : i = a
    · simpa only [he, hz] using (le_refl (0 : ℝ))
    · exact (hp i hi he).le

theorem StrictCorrectionCertificate.to_minor {p : ι → E} {A B : Finset ι}
    {w u : ι → ℝ} {n : ℕ} (h : StrictCorrectionCertificate p A w B u n) :
    MinorCorrection p A w B u n := by
  induction h with
  | accept hz hp => exact .accept hz.projection hp
  | delete hz ha hbad hd ht0 ht1 hzero hpos next ih =>
    have hb := unique_boundary ha hzero hpos
    exact .delete hz.projection ⟨_, ha, hbad⟩
      (maximalFeasibleStep_of_boundary ha hd hzero ht0 ht1 hb.2.2) hb.1 ih

/-- A unique-zero arithmetic trace forces every legal semantic execution,
including either deletion convention and arbitrary affine-projection choices. -/
theorem StrictCorrectionCertificate.forces {p : ι → E} (hp : AffineIndependent ℝ p)
    {A B : Finset ι} {w u : ι → ℝ} {n : ℕ}
    (h : StrictCorrectionCertificate p A w B u n) :
    ∀ B' u' n', MinorCorrection p A w B' u' n' →
      B' = B ∧ n' = n ∧ ∀ i ∈ B, u' i = u i := by
  induction h with
  | accept hz hpos =>
    intro B' u' n' run
    exact minorCorrection_forced_accept hp hz.sum_one hpos
      (fun _ hv hn => hz.unique_point hv hn) run
  | @delete A w z θ a B u n hz ha hbad hd ht0 ht1 hzero hpos next ih =>
    intro B' u' n' run
    have hb := unique_boundary ha hzero hpos
    have hs := maximalFeasibleStep_of_boundary ha hd hzero ht0 ht1 hb.2.2
    cases run with
    | accept hZ hpositive =>
      have he := hz.coefficients hp hZ a ha
      have hh := hpositive a ha
      rw [he] at hh
      exact (not_lt_of_ge hbad hh).elim
    | @delete _ _ Z t D _ _ r hZ _ ht hD tail =>
      have he := hz.coefficients hp hZ
      have ht' : MaximalFeasibleStep A w z t :=
        ht.congr (fun _ _ => rfl) (fun i hi => (he i hi).symm)
      have hte : t = θ := ht'.unique hs (fun _ _ => rfl)
      subst t
      have hmix : ∀ i ∈ A, mixWeights w z θ i = mixWeights w Z θ i := by
        intro i hi
        simp only [mixWeights, he i hi]
      have hDeq := (hD.congr hmix).unique_zero hb.2.1
      subst D
      obtain ⟨path, hlen, hpath⟩ := tail.exists_path
      have ht' : MinorCorrection p (A \ {a}) (mixWeights w z θ) B' u' r := by
        rw [← hlen]
        exact (hpath.warm_congr _ (fun i hi => hmix i (Finset.sdiff_subset hi))).to_minor
      obtain ⟨hB, hn, hu⟩ := ih B' u' r ht'
      exact ⟨hB, by omega, hu⟩

end
end SPLP
