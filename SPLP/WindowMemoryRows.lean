/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowWordDuration

/-! A ten-call fixed-order witness, certified using only small incidence rows.
No rational projection table or large execution certificate is needed. -/
namespace SPLP.Window.MemoryWitness
noncomputable section
open scoped Classical

def word (j : ℕ) : Bool := decide (j = 2 ∨ j = 4)

private theorem rows_ext {n : ℕ} (F G : Rows (Fin n))
    (h : ∀ j, F.row j = G.row j) : F = G := by
  cases F with
  | mk f hd hl =>
    cases G with
    | mk g hd' hl' =>
      have he : f = g := funext h
      subst g
      rfl

def rows0 : Rows (Fin 0) := Rows.empty

theorem support0 : fixedSupport rows0 (fun i => word (6 + i.val)) = ∅ := by
  ext i
  exact Fin.elim0 i

def rows1 : Rows (Fin 1) where
  row := ![{(⟨0, by decide⟩ : Fin 1)}]
  diagonal := by intro j; fin_cases j; decide
  lower := by intro j r hr; fin_cases j; fin_cases r; simp_all

theorem gamma1 : rows1.gamma = ![1] := by
  symm
  apply Rows.gamma_unique
  intro j
  fin_cases j
  norm_num [rows1]

theorem support1 : fixedSupport rows1 (fun i => word (5 + i.val)) = ∅ := by
  ext i
  fin_cases i
  norm_num [mem_fixedSupport, gamma1, word] <;> decide

theorem transition1 : rows0.grow = rows1 := by
  apply rows_ext
  intro j
  fin_cases j
  decide

def rows2 : Rows (Fin 2) where
  row := ![{(⟨0, by decide⟩ : Fin 2)}, {(⟨0, by decide⟩ : Fin 2), (⟨1, by decide⟩ : Fin 2)}]
  diagonal := by intro j; fin_cases j <;> decide
  lower := by intro j r hr; fin_cases j <;> fin_cases r <;> simp_all

theorem gamma2 : rows2.gamma = ![1, 0] := by
  symm
  apply Rows.gamma_unique
  intro j
  fin_cases j <;> norm_num [rows2]

theorem support2 : fixedSupport rows2 (fun i => word (4 + i.val)) = ∅ := by
  ext i
  fin_cases i <;> norm_num [mem_fixedSupport, gamma2, word] <;> decide

theorem transition2 : rows1.grow = rows2 := by
  apply rows_ext
  intro j
  fin_cases j <;> decide

def rows3 : Rows (Fin 3) where
  row := ![{(⟨0, by decide⟩ : Fin 3)}, {(⟨0, by decide⟩ : Fin 3), (⟨1, by decide⟩ : Fin 3)}, {(⟨0, by decide⟩ : Fin 3), (⟨1, by decide⟩ : Fin 3), (⟨2, by decide⟩ : Fin 3)}]
  diagonal := by intro j; fin_cases j <;> decide
  lower := by intro j r hr; fin_cases j <;> fin_cases r <;> simp_all

theorem gamma3 : rows3.gamma = ![1, 0, 0] := by
  symm
  apply Rows.gamma_unique
  intro j
  fin_cases j <;> norm_num [rows3]

theorem support3 : fixedSupport rows3 (fun i => word (3 + i.val)) = {1} := by
  ext i
  fin_cases i <;> norm_num [mem_fixedSupport, gamma3, word] <;> decide

theorem transition3 : rows2.grow = rows3 := by
  apply rows_ext
  intro j
  fin_cases j <;> decide

def rows4 : Rows (Fin 3) where
  row := ![{(⟨0, by decide⟩ : Fin 3)}, {(⟨1, by decide⟩ : Fin 3)}, {(⟨0, by decide⟩ : Fin 3), (⟨1, by decide⟩ : Fin 3), (⟨2, by decide⟩ : Fin 3)}]
  diagonal := by intro j; fin_cases j <;> decide
  lower := by intro j r hr; fin_cases j <;> fin_cases r <;> simp_all

theorem gamma4 : rows4.gamma = ![1, 1, -1] := by
  symm
  apply Rows.gamma_unique
  intro j
  fin_cases j <;> norm_num [rows4]

theorem support4 : fixedSupport rows4 (fun i => word (3 + i.val)) = {2} := by
  ext i
  fin_cases i <;> norm_num [mem_fixedSupport, gamma4, word] <;> decide

theorem transition4 (ha : (1 : Fin 3) ∈ ({1} : Finset (Fin 3)))
    (hb : ∀ j ∈ ({1} : Finset (Fin 3)), j ≤ (1 : Fin 3)) :
    rows3.replace {1} 1 ha hb = rows4 := by
  apply rows_ext
  intro j
  fin_cases j <;> simp [Rows.replace, rows3, rows4, Fin.ext_iff]

def rows5 : Rows (Fin 3) where
  row := ![{(⟨0, by decide⟩ : Fin 3)}, {(⟨1, by decide⟩ : Fin 3)}, {(⟨2, by decide⟩ : Fin 3)}]
  diagonal := by intro j; fin_cases j <;> decide
  lower := by intro j r hr; fin_cases j <;> fin_cases r <;> simp_all

theorem gamma5 : rows5.gamma = ![1, 1, 1] := by
  symm
  apply Rows.gamma_unique
  intro j
  fin_cases j <;> norm_num [rows5]

theorem support5 : fixedSupport rows5 (fun i => word (3 + i.val)) = ∅ := by
  ext i
  fin_cases i <;> norm_num [mem_fixedSupport, gamma5, word] <;> decide

theorem transition5 (ha : (2 : Fin 3) ∈ ({2} : Finset (Fin 3)))
    (hb : ∀ j ∈ ({2} : Finset (Fin 3)), j ≤ (2 : Fin 3)) :
    rows4.replace {2} 2 ha hb = rows5 := by
  apply rows_ext
  intro j
  fin_cases j <;> simp [Rows.replace, rows4, rows5, Fin.ext_iff]

def rows6 : Rows (Fin 4) where
  row := ![{(⟨0, by decide⟩ : Fin 4)}, {(⟨0, by decide⟩ : Fin 4), (⟨1, by decide⟩ : Fin 4)}, {(⟨0, by decide⟩ : Fin 4), (⟨2, by decide⟩ : Fin 4)}, {(⟨0, by decide⟩ : Fin 4), (⟨3, by decide⟩ : Fin 4)}]
  diagonal := by intro j; fin_cases j <;> decide
  lower := by intro j r hr; fin_cases j <;> fin_cases r <;> simp_all

theorem gamma6 : rows6.gamma = ![1, 0, 0, 0] := by
  symm
  apply Rows.gamma_unique
  intro j
  fin_cases j <;> norm_num [rows6]

theorem support6 : fixedSupport rows6 (fun i => word (2 + i.val)) = {2} := by
  ext i
  fin_cases i <;> norm_num [mem_fixedSupport, gamma6, word] <;> decide

theorem transition6 : rows5.grow = rows6 := by
  apply rows_ext
  intro j
  fin_cases j <;> decide

def rows7 : Rows (Fin 4) where
  row := ![{(⟨0, by decide⟩ : Fin 4)}, {(⟨0, by decide⟩ : Fin 4), (⟨1, by decide⟩ : Fin 4)}, {(⟨2, by decide⟩ : Fin 4)}, {(⟨0, by decide⟩ : Fin 4), (⟨3, by decide⟩ : Fin 4)}]
  diagonal := by intro j; fin_cases j <;> decide
  lower := by intro j r hr; fin_cases j <;> fin_cases r <;> simp_all

theorem gamma7 : rows7.gamma = ![1, 0, 1, 0] := by
  symm
  apply Rows.gamma_unique
  intro j
  fin_cases j <;> norm_num [rows7]

theorem support7 : fixedSupport rows7 (fun i => word (2 + i.val)) = ∅ := by
  ext i
  fin_cases i <;> norm_num [mem_fixedSupport, gamma7, word] <;> decide

theorem transition7 (ha : (2 : Fin 4) ∈ ({2} : Finset (Fin 4)))
    (hb : ∀ j ∈ ({2} : Finset (Fin 4)), j ≤ (2 : Fin 4)) :
    rows6.replace {2} 2 ha hb = rows7 := by
  apply rows_ext
  intro j
  fin_cases j <;> simp [Rows.replace, rows6, rows7, Fin.ext_iff]

def rows8 : Rows (Fin 5) where
  row := ![{(⟨0, by decide⟩ : Fin 5)}, {(⟨0, by decide⟩ : Fin 5), (⟨1, by decide⟩ : Fin 5)}, {(⟨0, by decide⟩ : Fin 5), (⟨1, by decide⟩ : Fin 5), (⟨2, by decide⟩ : Fin 5)}, {(⟨0, by decide⟩ : Fin 5), (⟨3, by decide⟩ : Fin 5)}, {(⟨0, by decide⟩ : Fin 5), (⟨1, by decide⟩ : Fin 5), (⟨4, by decide⟩ : Fin 5)}]
  diagonal := by intro j; fin_cases j <;> decide
  lower := by intro j r hr; fin_cases j <;> fin_cases r <;> simp_all

theorem gamma8 : rows8.gamma = ![1, 0, 0, 0, 0] := by
  symm
  apply Rows.gamma_unique
  intro j
  fin_cases j <;> norm_num [rows8]

theorem support8 : fixedSupport rows8 (fun i => word (1 + i.val)) = {1, 3} := by
  ext i
  fin_cases i <;> norm_num [mem_fixedSupport, gamma8, word] <;> decide

theorem transition8 : rows7.grow = rows8 := by
  apply rows_ext
  intro j
  fin_cases j <;> decide

def rows9 : Rows (Fin 5) where
  row := ![{(⟨0, by decide⟩ : Fin 5)}, {(⟨0, by decide⟩ : Fin 5), (⟨1, by decide⟩ : Fin 5)}, {(⟨0, by decide⟩ : Fin 5), (⟨1, by decide⟩ : Fin 5), (⟨2, by decide⟩ : Fin 5)}, {(⟨1, by decide⟩ : Fin 5), (⟨3, by decide⟩ : Fin 5)}, {(⟨0, by decide⟩ : Fin 5), (⟨1, by decide⟩ : Fin 5), (⟨4, by decide⟩ : Fin 5)}]
  diagonal := by intro j; fin_cases j <;> decide
  lower := by intro j r hr; fin_cases j <;> fin_cases r <;> simp_all

theorem gamma9 : rows9.gamma = ![1, 0, 0, 1, 0] := by
  symm
  apply Rows.gamma_unique
  intro j
  fin_cases j <;> norm_num [rows9]

theorem support9 : fixedSupport rows9 (fun i => word (1 + i.val)) = {1} := by
  ext i
  fin_cases i <;> norm_num [mem_fixedSupport, gamma9, word] <;> decide

theorem transition9 (ha : (3 : Fin 5) ∈ ({1, 3} : Finset (Fin 5)))
    (hb : ∀ j ∈ ({1, 3} : Finset (Fin 5)), j ≤ (3 : Fin 5)) :
    rows8.replace {1, 3} 3 ha hb = rows9 := by
  apply rows_ext
  intro j
  fin_cases j <;> simp [Rows.replace, rows8, rows9, Fin.ext_iff]

def rows10 : Rows (Fin 5) where
  row := ![{(⟨0, by decide⟩ : Fin 5)}, {(⟨1, by decide⟩ : Fin 5)}, {(⟨0, by decide⟩ : Fin 5), (⟨1, by decide⟩ : Fin 5), (⟨2, by decide⟩ : Fin 5)}, {(⟨1, by decide⟩ : Fin 5), (⟨3, by decide⟩ : Fin 5)}, {(⟨0, by decide⟩ : Fin 5), (⟨1, by decide⟩ : Fin 5), (⟨4, by decide⟩ : Fin 5)}]
  diagonal := by intro j; fin_cases j <;> decide
  lower := by intro j r hr; fin_cases j <;> fin_cases r <;> simp_all

theorem gamma10 : rows10.gamma = ![1, 1, -1, 0, -1] := by
  symm
  apply Rows.gamma_unique
  intro j
  fin_cases j <;> norm_num [rows10]

theorem support10 : fixedSupport rows10 (fun i => word (1 + i.val)) = {2, 3, 4} := by
  ext i
  fin_cases i <;> norm_num [mem_fixedSupport, gamma10, word] <;> decide

theorem transition10 (ha : (1 : Fin 5) ∈ ({1} : Finset (Fin 5)))
    (hb : ∀ j ∈ ({1} : Finset (Fin 5)), j ≤ (1 : Fin 5)) :
    rows9.replace {1} 1 ha hb = rows10 := by
  apply rows_ext
  intro j
  fin_cases j <;> simp [Rows.replace, rows9, rows10, Fin.ext_iff]

end
end SPLP.Window.MemoryWitness
