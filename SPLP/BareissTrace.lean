/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BareissSolveBounds

namespace SPLP.Bareiss
noncomputable section

/-- Arithmetic results recorded by the materialized-table implementation
at a pivot. Reads use the old table throughout; each active cell executes
exactly the four operations in updateRegisters. -/
def stepTrace (n k : ℕ) (s : State n) : List ℤ :=
  if hk : k< n then
    (activeCells n k).toList.flatMap (fun ij =>
      updateRegisters s.previous (s.table ⟨k,hk⟩ ⟨k,by omega⟩)
        (s.table ⟨k,hk⟩ ij.2) (s.table ij.1 ⟨k,by omega⟩) (s.table ij.1 ij.2))
  else []

theorem flatMap_length_constant {α β : Type} (l : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ x∈l,(f x).length=c) : (l.flatMap f).length=l.length*c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    rw [hf a (by simp),ih (fun x hx => hf x (by simp [hx]))]
    ring

theorem stepTrace_length (n k : ℕ) (s : State n) (hk : k< n) :
    (stepTrace n k s).length=stepOperations n k := by
  simp only [stepTrace,dif_pos hk]
  rw [flatMap_length_constant _ _ 4 (fun ij _ => updateRegisters_length _ _ _ _ _),Finset.length_toList]
  exact Nat.mul_comm _ _

/-- The value written to the new table is exactly the last arithmetic
register in the corresponding cell's trace. -/
theorem step_written_value (n k : ℕ) (s : State n) (hk : k< n)
    (i : Fin n) (j : Fin (n+1)) (hi : k< i.val) (hj : k< j.val) :
    (step n k s).table i j=
      (updateRegisters s.previous (s.table ⟨k,hk⟩ ⟨k,by omega⟩)
        (s.table ⟨k,hk⟩ j) (s.table i ⟨k,by omega⟩) (s.table i j)).getLast
          (by simp [updateRegisters]) := by
  simp only [step,dif_pos hk,if_pos (And.intro hi hj),updateRegisters_last]

def trace (n : ℕ) (A : ℕ → ℕ → ℤ) : List ℤ :=
  (List.range n).flatMap (fun k => stepTrace n k (execute n A k))

theorem trace_length (n : ℕ) (A : ℕ → ℕ → ℤ) : (trace n A).length=eliminationOperations n := by
  unfold trace eliminationOperations
  rw [List.length_flatMap]
  have he : (List.range n).map (fun k => (stepTrace n k (execute n A k)).length)=
      (List.range n).map (stepOperations n) := by
    apply List.map_congr_left
    intro k hk
    exact stepTrace_length n k _ (List.mem_range.mp hk)
  rw [he]
  have hs (f : ℕ → ℕ) (m : ℕ) : ((List.range m).map f).sum=∑ k∈Finset.range m,f k := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ,Finset.sum_range_succ,ih]
  exact hs _ _

/-- The cubic bound is the length of an actual arithmetic trace, not a
count stipulated independently of the register computation. -/
theorem trace_length_le (n : ℕ) (A : ℕ → ℕ → ℤ) : (trace n A).length≤4*n^2*(n+1) := by
  rw [trace_length]
  exact eliminationOperations_le n

theorem trace_register_bits (n : ℕ) (A : ℕ → ℕ → ℤ) (L : ℕ)
    (hA : ∀ i j,(A i j).natAbs≤2^L) (hp : ∀ k< n,(leading A k).det≠0)
    (x : ℤ) (hx : x∈trace n A) : Encoding.rationalBits (x : ℚ)≤2*(n+1)*(n+L)+4 := by
  obtain ⟨k,hk,hx⟩ := List.mem_flatMap.mp hx
  have hkn : k< n := List.mem_range.mp hk
  simp only [stepTrace,dif_pos hkn] at hx
  obtain ⟨⟨i,j⟩,hij,hx⟩ := List.mem_flatMap.mp hx
  have hc := Finset.mem_filter.mp (Finset.mem_toList.mp hij)
  exact execute_register_bits n A L hA hp ⟨k,hkn⟩ i j hc.2.1 hc.2.2 x hx

end
end SPLP.Bareiss
