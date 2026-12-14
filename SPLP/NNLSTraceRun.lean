/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NNLSRunTrace

namespace SPLP
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]

/-- Convert an inductive actual execution to time-indexed states, retaining
its exact completed-support and minor-path lists. -/
theorem NNLSTrace.indexed {p : κ → E} {b : E} {A B : Finset κ} {w u : κ → ℝ}
    {supports : List (Finset κ)} {paths : List (List (Finset κ))}
    (run : NNLSTrace p b A w B u supports paths) :
    ∃ (S : ℕ → Finset κ) (W : ℕ → κ → ℝ) (P : ℕ → List (Finset κ)),
      S 0=A ∧ W 0=w ∧ S supports.length=B ∧ W supports.length=u ∧
      (∀ m<supports.length,NNLSMajorStep p b (S m) (W m) (S (m+1)) (W (m+1)) (P m)) ∧
      nnlsSlice S 1 supports.length=supports ∧ nnlsSlice P 0 supports.length=paths := by
  induction run with
  | @nil A w => exact ⟨fun _ => A,fun _ => w,fun _ => [],rfl,rfl,rfl,rfl,
      fun m hm => (Nat.not_lt_zero m hm).elim,rfl,rfl⟩
  | @step A w B u C v path supports paths major tail ih =>
    obtain ⟨S,W,P,hS,hW,hEndS,hEndW,hstep,hSupports,hPaths⟩ := ih
    let S' : ℕ → Finset κ | 0 => A | m+1 => S m
    let W' : ℕ → κ → ℝ | 0 => w | m+1 => W m
    let P' : ℕ → List (Finset κ) | 0 => path | m+1 => P m
    have slice {α : Type} (f g : ℕ → α) (h : ∀ m,f (m+1)=g m) (s n : ℕ) :
        nnlsSlice f (s+1) n=nnlsSlice g s n := by
      induction n generalizing s with
      | zero => rfl
      | succ n ih => simp only [nnlsSlice,h,ih]
    refine ⟨S',W',P',rfl,rfl,hEndS,hEndW,?_,?_,?_⟩
    · intro m hm
      cases m with
      | zero => simpa only [S',W',P',hS,hW] using major
      | succ m => exact hstep m (by simpa using hm)
    · change S 0::nnlsSlice S' 2 supports.length=B::supports
      rw [hS,slice S' S (fun _ => rfl) 1 _,hSupports]
    · change path::nnlsSlice P' 1 supports.length=path::paths
      rw [slice P' P (fun _ => rfl) 0 _,hPaths]

/-- The trace and NNLSRun presentations have identical execution semantics;
this theorem adds no assumption about the number or contents of updates. -/
theorem NNLSTrace.exists_run {p : κ → E} {b : E} {B : Finset κ} {u : κ → ℝ}
    {supports : List (Finset κ)} {paths : List (List (Finset κ))}
    (run : NNLSTrace p b ∅ 0 B u supports paths)
    (stop : ∀ i,0 ≤ nnlsGradient p b B u i) :
    ∃ r : NNLSRun p b supports.length,r.support supports.length=B ∧ r.weights supports.length=u ∧
      nnlsSlice r.support 1 supports.length=supports ∧ nnlsSlice r.minorPath 0 supports.length=paths := by
  obtain ⟨S,W,P,hS,hW,hEndS,hEndW,hstep,hs,hps⟩ := run.indexed
  let r : NNLSRun p b supports.length := {
    support := S,weights := W,minorPath := P,initial_support := hS,initial_weights := hW,
    step := hstep,terminal := by rw [hEndS,hEndW];exact stop }
  exact ⟨r,hEndS,hEndW,hs,hps⟩

end
end SPLP
