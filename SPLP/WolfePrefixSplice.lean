/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeFixedLabels

namespace SPLP
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Attach any actual execution suffix to another prefix reaching the
same completed point and corral. No deterministic minor-cycle premise is
needed: each suffix cycle is retained as the exact executed relation. -/
theorem WolfePrefix.splice_after {o : E → E} {x z : E} {M N a : ℕ}
    (left : WolfePrefix o x M) (right : WolfePrefix o z N) (hM : 0<M) (ha : a≤N)
    (hpoint : left.point M=right.point a) (hcorral : left.corral M=right.corral a) :
    ∃ joined : WolfePrefix o x (M+(N-a)),
      (∀ m,a≤m → m≤N → joined.point (M+(m-a))=right.point m ∧ joined.corral (M+(m-a))=right.corral m) ∧
      (∀ m,a≤m → m<N → joined.minorCount (M+(m-a))=right.minorCount m) := by
  let P : ℕ → E := fun n => if n<M then left.point n else right.point (a+(n-M))
  let C : ℕ → Set E := fun n => if n<M then left.corral n else right.corral (a+(n-M))
  let K : ℕ → ℕ := fun n => if n<M then left.minorCount n else right.minorCount (a+(n-M))
  have hstep (n : ℕ) (hn : n<M+(N-a)) : WolfeMajorCycle o (C n) (P n) (C (n+1)) (P (n+1)) (K n) := by
    by_cases hnM : n<M
    · have hs := left.step n hnM
      by_cases hnnext : n+1<M
      · simpa only [C,P,K,if_pos hnM,if_pos hnnext] using hs
      · have he : n+1=M := by omega
        simp only [C,P,K,if_pos hnM,he,Nat.lt_irrefl,ite_false,Nat.sub_self,Nat.add_zero]
        rw [← hcorral,← hpoint]
        simpa only [he] using hs
    · have hnext : ¬n+1<M := by omega
      have hi : a+(n-M)<N := by omega
      have he : a+(n+1-M)=a+(n-M)+1 := by omega
      simpa only [C,P,K,if_neg hnM,if_neg hnext,he] using right.step (a+(n-M)) hi
  let joined : WolfePrefix o x (M+(N-a)) := {
    point := P,corral := C,minorCount := K
    initial := by simpa only [P,if_pos hM] using left.initial
    initial_corral := by simpa only [C,if_pos hM] using left.initial_corral
    step := hstep }
  refine ⟨joined,?_,?_⟩
  · intro m ham _
    have hn : ¬M+(m-a)<M := by omega
    have hi : a+(M+(m-a)-M)=m := by omega
    simp only [joined,P,C,if_neg hn,hi,and_self]
  · intro m ham _
    have hn : ¬M+(m-a)<M := by omega
    have hi : a+(M+(m-a)-M)=m := by omega
    simp only [joined,K,if_neg hn,hi]

end
end SPLP
