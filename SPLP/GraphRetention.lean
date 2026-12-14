/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingRetention
import SPLP.StarTheorem
import SPLP.RetentionStopping

namespace SPLP
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Full-memory correction exists and every completed execution has the same
duration, iterates and oracle outputs as every completed Wolfe execution. -/
def FullCorrectionAgreement (oracle : E → E) (start : E) (T : ℕ) : Prop :=
  (∃ run : CompletedRetentionRun oracle start T, ∀ m ≤ T, run.retained m = run.history m) ∧
  ∀ N (wolfe : WolfeRun oracle start N) M (run : CompletedRetentionRun oracle start M),
    (∀ m ≤ M, run.retained m = run.history m) →
    N = T ∧ M = T ∧
      ∀ m ≤ T, run.point m = wolfe.point m ∧ oracle (run.point m) = oracle (wolfe.point m)

/-- The policy can depend on its entire past. Its only extra restriction is
that it retain Wolfe's corral whenever both executions have reached a state. -/
def RetentionPolicyAgreement (oracle : E → E) (start : E) (T : ℕ) : Prop :=
  ∀ N (wolfe : WolfeRun oracle start N) M (run : CompletedRetentionRun oracle start M),
    (∀ m ≤ M, m ≤ N → wolfe.corral m ⊆ run.retained m) →
    N = T ∧ M = T ∧
      ∀ m ≤ T, run.point m = wolfe.point m ∧ oracle (run.point m) = oracle (wolfe.point m)

theorem fullCorrection_of_certified {oracle : E → E} {start : E} {T : ℕ}
    (ref : CertifiedTrajectory oracle start T) (hCH : ∀ m ≤ T, ref.corral m ⊆ ref.history m)
    (hw : ∀ N (wolfe : WolfeRun oracle start N), N = T ∧ ∀ m ≤ T, wolfe.point m = ref.point m) :
    FullCorrectionAgreement oracle start T := by
  refine ⟨⟨ref.completedPermanentMemoryRun hCH, fun _ _ => rfl⟩, ?_⟩
  intro N wolfe M run hfull
  obtain ⟨hN, hp⟩ := hw N wolfe
  obtain ⟨hM, ha, _⟩ := completedPermanentMemory_agreement ref hCH run hfull
  refine ⟨hN, hM, ?_⟩
  intro m hm
  have heq := (ha m (by omega)).1.trans (hp m hm).symm
  exact ⟨heq, congrArg oracle heq⟩

theorem retentionPolicy_of_certified {oracle : E → E} {start : E} {T : ℕ}
    (ref : CertifiedTrajectory oracle start T)
    (hw : ∀ N (wolfe : WolfeRun oracle start N), N = T ∧
      ∀ m ≤ T, wolfe.point m = ref.point m ∧ wolfe.corral m = ref.corral m) :
    RetentionPolicyAgreement oracle start T := by
  intro N wolfe M run hcorral
  obtain ⟨hN, hp⟩ := hw N wolfe
  have hc : ∀ m ≤ M, m ≤ T → ref.corral m ⊆ run.retained m := by
    intro m hmM hmT
    rw [← (hp m hmT).2]
    exact hcorral m hmM (by omega)
  obtain ⟨hM, ha, _⟩ := completedRetention_agreement ref run hc
  refine ⟨hN, hM, ?_⟩
  intro m hm
  have heq := (ha m (by omega)).1.trans (hp m hm).1.symm
  exact ⟨heq, congrArg oracle heq⟩

namespace Matching
open Counter

/-- The matching half of the retention theorem, with both execution durations
free and with the actual sorted marginal-chain oracle. -/
theorem fullCorrection {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (tie : (Fin (b + 1) ⊕ Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (.inr j) < tie (.inl j)) :
    FullCorrectionAgreement (orderOracle c b tie) (pointMap b (vertex (widths c b) ∅)) (2 ^ b) := by
  rw [orderOracle_eq c b tie hinj htie]
  apply fullCorrection_of_certified (certifiedTrajectory hc b) (corral_subset_history hc b)
  intro N wolfe
  obtain ⟨hN, hp, _, _⟩ := (wolfe_exact hc b).2 N wolfe
  exact ⟨hN, fun m hm => (hp m (by omega)).1⟩

/-- The matching half of retention-policy universality, stated directly
against the corrals of arbitrary actual Wolfe executions. -/
theorem retentionPolicy {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (tie : (Fin (b + 1) ⊕ Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (.inr j) < tie (.inl j)) :
    RetentionPolicyAgreement (orderOracle c b tie) (pointMap b (vertex (widths c b) ∅)) (2 ^ b) := by
  rw [orderOracle_eq c b tie hinj htie]
  apply retentionPolicy_of_certified (certifiedTrajectory hc b)
  intro N wolfe
  obtain ⟨hN, hp, _, _⟩ := (wolfe_exact hc b).2 N wolfe
  exact ⟨hN, fun m hm => hp m (by omega)⟩

end Matching

namespace Star
open Counter

/-- The star half of the retention theorem, including arbitrary prescribed
center-last tie orders and arbitrary center-first greedy starting orders. -/
theorem fullCorrection {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (tie rank : Option (Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (some j) < tie none)
    (hrank : Function.Injective rank) (hfirst : ∀ j, rank none < rank (some j)) :
    FullCorrectionAgreement (orderOracle c b tie) (greedyVertex (setFunction c b) rank) (2 ^ b) := by
  rw [orderOracle_eq c b tie hinj htie, greedy_start c b rank hrank hfirst]
  apply fullCorrection_of_certified (certifiedTrajectory hc b) (corral_subset_history hc b)
  intro N wolfe
  obtain ⟨hN, hp, _, _⟩ := (wolfe_star_exact hc b).2 N wolfe
  exact ⟨hN, fun m hm => (hp m (by omega)).1⟩

theorem retentionPolicy {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (tie rank : Option (Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (some j) < tie none)
    (hrank : Function.Injective rank) (hfirst : ∀ j, rank none < rank (some j)) :
    RetentionPolicyAgreement (orderOracle c b tie) (greedyVertex (setFunction c b) rank) (2 ^ b) := by
  rw [orderOracle_eq c b tie hinj htie, greedy_start c b rank hrank hfirst]
  apply retentionPolicy_of_certified (certifiedTrajectory hc b)
  intro N wolfe
  obtain ⟨hN, hp, _, _⟩ := (wolfe_star_exact hc b).2 N wolfe
  exact ⟨hN, fun m hm => hp m (by omega)⟩

end Star
end
end SPLP
