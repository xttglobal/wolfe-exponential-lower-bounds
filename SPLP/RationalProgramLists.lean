/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalProgram

namespace SPLP.RationalProgram.Expr
noncomputable section

def sumFin {κ : Type} (S : Finset κ) (f : κ → Expr) : Expr := sum (S.toList.map f)
def prodFin {κ : Type} (S : Finset κ) (f : κ → Expr) : Expr := prod (S.toList.map f)
def maxFin {κ : Type} (S : Finset κ) (f : κ → Expr) : Expr := maxs (S.toList.map f)
def minFin {κ : Type} (S : Finset κ) (f : κ → Expr) : Expr := mins (S.toList.map f)

@[simp] theorem real_sumFin {κ : Type} (S : Finset κ) (f : κ → Expr) :
    (sumFin S f).real=∑ i ∈ S, (f i).real := by simp [sumFin,List.map_map]

@[simp] theorem real_prodFin {κ : Type} (S : Finset κ) (f : κ → Expr) :
    (prodFin S f).real=∏ i ∈ S, (f i).real := by simp [prodFin,List.map_map]

theorem valid_fin {κ : Type} (S : Finset κ) (f : κ → Expr) (hf : ∀ i ∈ S, (f i).Valid) :
    (sumFin S f).Valid ∧ (prodFin S f).Valid ∧ (maxFin S f).Valid ∧ (minFin S f).Valid := by
  apply valid_list
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  exact hf i (Finset.mem_toList.mp hi)

theorem work_fin {κ : Type} (S : Finset κ) (f : κ → Expr) (B : ℕ)
    (hf : ∀ i ∈ S, (f i).work ≤ B) :
    (sumFin S f).work ≤ S.card*(B+1) ∧ (prodFin S f).work ≤ S.card*(B+1) ∧
    (maxFin S f).work ≤ S.card*(B+1) ∧ (minFin S f).work ≤ S.card*(B+1) := by
  have hh := work_list (S.toList.map f) B (by
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact hf i (Finset.mem_toList.mp hi))
  simpa only [sumFin,prodFin,maxFin,minFin,List.length_map,Finset.length_toList] using hh

theorem real_maxs_map_nat {κ : Type} (l : List κ) (f : κ → Expr) (v : κ → ℕ)
    (hf : ∀ i ∈ l, (f i).real=(v i : ℝ)) :
    (maxs (l.map f)).real=(((l.map v).foldr Max.max 0 : ℕ) : ℝ) := by
  induction l with
  | nil => simp [maxs]
  | cons i l ih =>
    have hh := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,maxs,real_max,List.foldr_cons,Nat.cast_max,hf i (by simp),hh]

theorem real_maxFin_nat {κ : Type} (S : Finset κ) (f : κ → Expr) (v : κ → ℕ)
    (hf : ∀ i ∈ S, (f i).real=(v i : ℝ)) :
    (maxFin S f).real=((S.sup v : ℕ) : ℝ) := by
  classical
  rw [maxFin,real_maxs_map_nat S.toList f v (fun i hi => hf i (Finset.mem_toList.mp hi))]
  have hh := List.foldr_sup_eq_sup_toFinset (S.toList.map v)
  change (S.toList.map v).foldr Max.max 0=(S.toList.map v).toFinset.sup id at hh
  rw [hh]
  have he : (S.toList.map v).toFinset=S.image v := by ext i;simp
  rw [he,Finset.sup_image]
  rfl

theorem le_real_mins (l : List Expr) (x : ℝ) :
    x ≤ (mins l).real ↔ x ≤ 1 ∧ ∀ e ∈ l, x ≤ e.real := by
  induction l with
  | nil => simp [mins]
  | cons a l ih =>
    simp only [mins,real_min,le_min_iff,ih,List.mem_cons,forall_eq_or_imp]
    tauto

theorem real_minFin_inf' {κ : Type} (S : Finset κ) (hS : S.Nonempty) (f : κ → Expr)
    (h1 : S.inf' hS (fun i => (f i).real) ≤ 1) :
    (minFin S f).real=S.inf' hS (fun i => (f i).real) := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro i hi
    exact ((le_real_mins (S.toList.map f) (minFin S f).real).mp le_rfl).2 (f i)
      (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩)
  · apply (le_real_mins _ _).mpr
    refine ⟨h1,?_⟩
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact Finset.inf'_le _ (Finset.mem_toList.mp hi)

def factorial (n : ℕ) : Expr := prodFin (Finset.range n) (fun j => nat (j+1))

@[simp] theorem real_factorial (n : ℕ) : (factorial n).real=(n.factorial : ℝ) := by
  simp only [factorial,real_prodFin,real_nat,Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]

theorem valid_factorial (n : ℕ) : (factorial n).Valid :=
  (valid_fin _ _ (fun _ _ => valid_nat _)).2.1

theorem work_factorial (n : ℕ) : (factorial n).work ≤ n*(n+1) := by
  have h := (work_fin (Finset.range n) (fun j => nat (j+1)) n (by
    intro j hj
    rw [work_nat]
    have hh := Finset.mem_range.mp hj
    omega)).2.1
  simpa only [factorial,Finset.card_range] using h

end
end SPLP.RationalProgram.Expr
