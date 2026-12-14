/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BareissLeadingMinors

namespace SPLP.Bareiss
noncomputable section

/-- The finite augmented matrix retained by an elimination implementation.
Entries in completed pivot rows are retained for rational back substitution. -/
structure State (n : ℕ) where
  previous : ℤ
  table : Matrix (Fin n) (Fin (n+1)) ℤ

def input (n : ℕ) (A : ℕ → ℕ → ℤ) : State n :=
  ⟨1,fun i j => A i.val j.val⟩

/-- One actual fraction-free update of the active rectangular table.
All right-hand sides read the old table, as in an out-of-place array loop. -/
def step (n k : ℕ) (s : State n) : State n :=
  if hk : k< n then
    ⟨s.table ⟨k,hk⟩ ⟨k,by omega⟩,
      fun i j => if k< i.val ∧ k< j.val then
        update s.previous (s.table ⟨k,hk⟩ ⟨k,by omega⟩)
          (s.table ⟨k,hk⟩ j) (s.table i ⟨k,by omega⟩) (s.table i j)
      else s.table i j⟩
  else s

def execute (n : ℕ) (A : ℕ → ℕ → ℤ) : ℕ → State n
  | 0 => input n A
  | k+1 => step n k (execute n A k)

/-- The loop invariant is proved from the arithmetic recurrence. In
particular the algorithm never evaluates any determinant as an operation. -/
theorem execute_invariant (n : ℕ) (A : ℕ → ℕ → ℤ)
    (hp : ∀ k< n,(leading A k).det≠0) (k : ℕ) (hk : k≤ n) :
    (execute n A k).previous=(leading A k).det ∧
      ∀ (i : Fin n) (j : Fin (n+1)),
        (execute n A k).table i j=entry A (min k (min i.val j.val)) i.val j.val := by
  induction k with
  | zero =>
    constructor
    · exact (leading_zero A).symm
    · intro i j
      exact (entry_zero A i.val j.val).symm
  | succ k ih =>
    have hkn : k< n := by omega
    obtain ⟨hprev,ht⟩ := ih (by omega)
    have hpivot : min k (min k k)=k := by omega
    constructor
    · simp only [execute,step,dif_pos hkn]
      rw [ht,hpivot,← leading_succ]
    · intro i j
      simp only [execute,step,dif_pos hkn]
      by_cases hij : k< i.val ∧ k< j.val
      · rw [if_pos hij,hprev,ht,ht,ht,ht]
        have h₁ : min k (min k k)=k := by omega
        have h₂ : min k (min k j.val)=k := by omega
        have h₃ : min k (min i.val k)=k := by omega
        have h₄ : min k (min i.val j.val)=k := by omega
        have h₅ : min (k+1) (min i.val j.val)=k+1 := by omega
        simp only [h₁,h₂,h₃,h₄,h₅]
        exact entry_update A k i.val j.val (hp k hkn)
      · rw [if_neg hij,ht]
        congr 1
        omega

theorem execute_active (n : ℕ) (A : ℕ → ℕ → ℤ)
    (hp : ∀ k< n,(leading A k).det≠0) (k : ℕ) (hk : k≤ n)
    (i : Fin n) (j : Fin (n+1)) (hi : k≤ i.val) (hj : k≤ j.val) :
    (execute n A k).table i j=entry A k i.val j.val := by
  rw [(execute_invariant n A hp k hk).2]
  congr 1
  omega

/-- Every divisor encountered by the actual finite loop is nonzero. -/
theorem execute_divisor_ne_zero (n : ℕ) (A : ℕ → ℕ → ℤ)
    (hp : ∀ k< n,(leading A k).det≠0) (k : ℕ) (hk : k< n) :
    (execute n A k).previous≠0 := by
  rw [(execute_invariant n A hp k hk.le).1]
  exact hp k hk

/-- The retained upper triangle consists of the correct bordered minors. -/
theorem execute_upper (n : ℕ) (A : ℕ → ℕ → ℤ)
    (hp : ∀ k< n,(leading A k).det≠0) (i : Fin n) (j : Fin (n+1)) (hij : i.val≤ j.val) :
    (execute n A n).table i j=entry A i.val i.val j.val := by
  rw [(execute_invariant n A hp n le_rfl).2]
  congr 1
  omega

theorem execute_diagonal (n : ℕ) (A : ℕ → ℕ → ℤ)
    (hp : ∀ k< n,(leading A k).det≠0) (i : Fin n) :
    (execute n A n).table i ⟨i.val,by omega⟩=(leading A (i.val+1)).det := by
  rw [execute_upper n A hp i _ le_rfl,leading_succ]

/-- No truncating integer division occurs in any active update. -/
theorem execute_exact_division (n : ℕ) (A : ℕ → ℕ → ℤ)
    (hp : ∀ k<n,(leading A k).det≠0) (k : Fin n) (i : Fin n) (j : Fin (n+1))
    (hi : k.val< i.val) (hj : k.val< j.val) :
    (execute n A k.val).previous ∣
      (execute n A k.val).table k ⟨k.val,by omega⟩*(execute n A k.val).table i j-
        (execute n A k.val).table k j*(execute n A k.val).table i ⟨k.val,by omega⟩ := by
  rw [(execute_invariant n A hp k.val k.isLt.le).1,
    execute_active n A hp k.val k.isLt.le k ⟨k.val,by omega⟩ le_rfl le_rfl,
    execute_active n A hp k.val k.isLt.le i j hi.le hj.le,
    execute_active n A hp k.val k.isLt.le k j le_rfl hj.le,
    execute_active n A hp k.val k.isLt.le i ⟨k.val,by omega⟩ hi.le le_rfl]
  exact (update_eq_of_condensation (hp k.val k.isLt) (entry_recurrence A k.val i.val j.val (hp k.val k.isLt))).1

end
end SPLP.Bareiss
