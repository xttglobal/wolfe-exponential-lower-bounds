/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingFixedWord
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SPLP.MatchingRandom
noncomputable section
open scoped Classical

/-- A permutation of the labelled ground set encodes a unique total
order through its distinct canonical ranks. -/
abbrev Orders (k : ℕ) := Equiv.Perm (Fin k ⊕ Fin k)

def rank {k : ℕ} (σ : Orders k) (i : Fin k ⊕ Fin k) : ℕ := (finSumFinEquiv (σ i)).val

theorem rank_injective {k : ℕ} (σ : Orders k) : Function.Injective (rank σ) := by
  intro i j h
  exact σ.injective (finSumFinEquiv.injective (Fin.ext h))

def orientation {k : ℕ} (σ : Orders k) (j : Fin k) : Bool :=
  decide (rank σ (.inr j) < rank σ (.inl j))

theorem orientation_orderWord {k : ℕ} (σ : Orders k) (j : Fin k) :
    MatchingWindow.orderWord (rank σ) j.val = orientation σ j := by
  simp [orientation]

def pairFlip {k : ℕ} (w : Fin k → Bool) : Equiv.Perm (Fin k ⊕ Fin k) where
  toFun := fun i => match i with
    | .inl j => if w j then .inr j else .inl j
    | .inr j => if w j then .inl j else .inr j
  invFun := fun i => match i with
    | .inl j => if w j then .inr j else .inl j
    | .inr j => if w j then .inl j else .inr j
  left_inv i := by cases i with
    | inl j => cases h : w j <;> simp [h]
    | inr j => cases h : w j <;> simp [h]
  right_inv i := by cases i with
    | inl j => cases h : w j <;> simp [h]
    | inr j => cases h : w j <;> simp [h]

@[simp] theorem pairFlip_twice {k : ℕ} (w : Fin k → Bool) (i : Fin k ⊕ Fin k) :
    pairFlip w (pairFlip w i) = i := (pairFlip w).left_inv i

def flipOrder {k : ℕ} (w : Fin k → Bool) (σ : Orders k) : Orders k := (pairFlip w).trans σ

@[simp] theorem flipOrder_twice {k : ℕ} (w : Fin k → Bool) (σ : Orders k) :
    flipOrder w (flipOrder w σ) = σ := by
  ext i
  simp [flipOrder, Equiv.trans_apply]

def flipOrderEquiv {k : ℕ} (w : Fin k → Bool) : Orders k ≃ Orders k where
  toFun := flipOrder w
  invFun := flipOrder w
  left_inv := flipOrder_twice w
  right_inv := flipOrder_twice w

theorem orientation_flip {k : ℕ} (w : Fin k → Bool) (σ : Orders k) (j : Fin k) :
    orientation (flipOrder w σ) j = Bool.xor (orientation σ j) (w j) := by
  have hne : rank σ (.inr j) ≠ rank σ (.inl j) := by
    intro h
    have hh := rank_injective σ h
    contradiction
  cases hw : w j with
  | false => simp [orientation, rank, flipOrder, pairFlip, hw]
  | true =>
    have hflip : orientation (flipOrder w σ) j = decide (rank σ (.inl j) < rank σ (.inr j)) := by
      simp [orientation, rank, flipOrder, pairFlip, hw]
    rw [hflip]
    by_cases h : rank σ (.inr j) < rank σ (.inl j)
    · have hn : ¬rank σ (.inl j) < rank σ (.inr j) := by omega
      simp [orientation, hw, h, hn]
    · have hp : rank σ (.inl j) < rank σ (.inr j) := by omega
      simp [orientation, hw, h, hp]

def xorEquiv {k : ℕ} (a : Fin k → Bool) : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun w j := Bool.xor (a j) (w j)
  invFun w j := Bool.xor (a j) (w j)
  left_inv w := by
    funext j
    change Bool.xor (a j) (Bool.xor (a j) (w j)) = w j
    cases a j <;> cases w j <;> rfl
  right_inv w := by
    funext j
    change Bool.xor (a j) (Bool.xor (a j) (w j)) = w j
    cases a j <;> cases w j <;> rfl

theorem sum_orientation_flips {k : ℕ} (σ : Orders k) (g : (Fin k → Bool) → ℝ) :
    ∑ w, g (orientation (flipOrder w σ)) = ∑ w, g w := by
  have he (w : Fin k → Bool) : orientation (flipOrder w σ) = xorEquiv (orientation σ) w := by
    funext j
    exact orientation_flip w σ j
  simp_rw [he]
  exact (xorEquiv (orientation σ)).sum_comp g

theorem sum_orders_flip {k : ℕ} (w : Fin k → Bool) (g : (Fin k → Bool) → ℝ) :
    ∑ σ : Orders k, g (orientation (flipOrder w σ)) = ∑ σ : Orders k, g (orientation σ) :=
  (flipOrderEquiv w).sum_comp (fun σ => g (orientation σ))

end
end SPLP.MatchingRandom
