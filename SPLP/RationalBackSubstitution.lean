/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BareissEquations

namespace SPLP.BackSubstitution
noncomputable section
open Matrix

def rowValue {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (b x : Fin n → ℚ) (i : Fin n) : ℚ :=
  (b i-∑ j∈Finset.univ.filter (fun j : Fin n => i.val< j.val),U i j*x j)/U i i

def step {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (b x : Fin n → ℚ) (t : ℕ) : Fin n → ℚ :=
  if ht : t< n then
    let i : Fin n := ⟨n-(t+1),by omega⟩
    Function.update x i (rowValue U b x i)
  else x

def execute {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) : ℕ → Fin n → ℚ
  | 0 => 0
  | t+1 => step U b (execute U b t) t

theorem rowValue_solution {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (b x : Fin n → ℚ)
    (hU : ∀ i j,j.val< i.val → U i j=0) (hdiag : ∀ i,U i i≠0)
    (hx : U *ᵥ x=b) (i : Fin n) : rowValue U b x i=x i := by
  have hrow := congrFun hx i
  change (∑ j,U i j*x j)=b i at hrow
  have hs : (∑ j,U i j*x j)=U i i*x i+
      ∑ j∈Finset.univ.filter (fun j : Fin n => i.val< j.val),U i j*x j := by
    calc
      _ = (∑ j : Fin n,if j=i then U i i*x i else 0)+
          ∑ j : Fin n,if i.val< j.val then U i j*x j else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j=i
        · subst j;simp
        · have hv : j.val≠i.val := fun h => hji (Fin.ext h)
          by_cases hij : i.val< j.val
          · simp [hji,hij]
          · simp [hji,hij,hU i j (by omega)]
      _ = _ := by rw [Finset.sum_filter];simp
  unfold rowValue
  apply (div_eq_iff (hdiag i)).mpr
  rw [hs] at hrow
  linarith

/-- After t descending rows, every computed suffix coordinate is the
unique original solution coordinate. The implementation starts from zero. -/
theorem execute_suffix {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (b x : Fin n → ℚ)
    (hU : ∀ i j,j.val< i.val → U i j=0) (hdiag : ∀ i,U i i≠0)
    (hx : U *ᵥ x=b) (t : ℕ) (ht : t≤ n) :
    ∀ i : Fin n,n-t≤ i.val → execute U b t i=x i := by
  induction t with
  | zero => intro i hi;omega
  | succ t ih =>
    have htn : t< n := by omega
    let q : Fin n := ⟨n-(t+1),by omega⟩
    have hq : rowValue U b (execute U b t) q=x q := by
      rw [← rowValue_solution U b x hU hdiag hx q]
      unfold rowValue
      congr 2
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : q.val< j.val := (Finset.mem_filter.mp hj).2
      rw [ih (by omega) j (by dsimp [q] at hj';omega)]
    intro i hi
    change (step U b (execute U b t) t) i=x i
    simp only [step,dif_pos htn]
    change Function.update (execute U b t) q (rowValue U b (execute U b t) q) i=x i
    by_cases he : i=q
    · subst i;rw [Function.update_self,hq]
    · rw [Function.update_of_ne he]
      apply ih (by omega) i
      have hneq : i.val≠q.val := fun h => he (Fin.ext h)
      dsimp [q] at hneq
      omega

theorem execute_eq_solution {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (b x : Fin n → ℚ)
    (hU : ∀ i j,j.val< i.val → U i j=0) (hdiag : ∀ i,U i i≠0)
    (hx : U *ᵥ x=b) : execute U b n=x := by
  funext i
  exact execute_suffix U b x hU hdiag hx n le_rfl i (by omega)

/-- Cost of the specified dot-product loop: one product and one sum per
upper entry, followed by a subtraction and a division. -/
def rowOperations {n : ℕ} (i : Fin n) : ℕ :=
  2*(Finset.univ.filter (fun j : Fin n => i.val< j.val)).card+2

def operations (n : ℕ) : ℕ := ∑ i : Fin n,rowOperations i

theorem operations_le (n : ℕ) : operations n≤2*n*(n+1) := by
  have hr (i : Fin n) : rowOperations i≤2*n+2 := by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j => i.val< j.val)
    simp only [Finset.card_univ,Fintype.card_fin] at h
    unfold rowOperations
    omega
  calc
    _ ≤ ∑ _i : Fin n,(2*n+2) := Finset.sum_le_sum (fun i _ => hr i)
    _ = _ := by simp;ring

end
end SPLP.BackSubstitution
