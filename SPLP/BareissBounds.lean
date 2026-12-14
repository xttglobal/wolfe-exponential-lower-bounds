/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BareissExecution
import SPLP.BinaryFractionBounds

namespace SPLP.Bareiss
noncomputable section
open Matrix

def minorHeight (n H : ℕ) : ℕ := (n+1).factorial*H^(n+1)

theorem minorHeight_pos (n H : ℕ) (hH : 1≤ H) : 0< minorHeight n H := by
  unfold minorHeight
  exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos (by omega) _)

theorem leading_bound (A : ℕ → ℕ → ℤ) (H : ℕ) (hA : ∀ i j,(A i j).natAbs≤ H) (k : ℕ) :
    (leading A k).det.natAbs≤ k.factorial*H^k := by
  simpa only [Fintype.card_fin] using Encoding.det_natAbs_le (leading A k) H (fun i j => hA i.val j.val)

theorem entry_bound (A : ℕ → ℕ → ℤ) (H : ℕ) (hA : ∀ i j,(A i j).natAbs≤ H) (k i j : ℕ) :
    (entry A k i j).natAbs≤(k+1).factorial*H^(k+1) := by
  have hb : ∀ r c,(border (leading A k) (fun r => A r.val j) (fun c => A i c.val) (A i j) r c).natAbs≤ H := by
    intro r c
    rcases r with r | r <;> rcases c with c | c
    · exact hA r.val c.val
    · exact hA r.val j
    · exact hA i c.val
    · exact hA i j
  simpa only [entry,Fintype.card_sum,Fintype.card_fin] using Encoding.det_natAbs_le _ H hb

/-- A uniform minor bound controls every stored entry at every loop
iteration; there is no repeated-exponential height recurrence. -/
theorem execute_bound (n : ℕ) (A : ℕ → ℕ → ℤ) (H : ℕ) (hH : 1≤ H)
    (hA : ∀ i j,(A i j).natAbs≤ H) (hp : ∀ k< n,(leading A k).det≠0)
    (k : ℕ) (hk : k≤ n) :
    (execute n A k).previous.natAbs≤ minorHeight n H ∧
      ∀ i j,((execute n A k).table i j).natAbs≤ minorHeight n H := by
  obtain ⟨hprev,ht⟩ := execute_invariant n A hp k hk
  constructor
  · rw [hprev]
    exact (leading_bound A H hA k).trans (Encoding.minor_bound_mono (by omega) hH)
  · intro i j
    rw [ht]
    exact (entry_bound A H hA _ _ _).trans (Encoding.minor_bound_mono (by omega) hH)

/-- Four arithmetic registers evaluated by one scalar update, in order.
The input table is read without arithmetic and division is the last operation. -/
def updateRegisters (previous pivot left right current : ℤ) : List ℤ :=
  let p := pivot*current
  let q := left*right
  let r := p-q
  [p,q,r,r/previous]

theorem updateRegisters_length (previous pivot left right current : ℤ) :
    (updateRegisters previous pivot left right current).length=4 := rfl

theorem updateRegisters_last (previous pivot left right current : ℤ) :
    (updateRegisters previous pivot left right current).getLast (by simp [updateRegisters])=
      update previous pivot left right current := rfl

theorem updateRegisters_bound {previous pivot left right current next : ℤ} {M : ℕ}
    (hM : 1≤ M) (hp : pivot.natAbs≤ M) (hl : left.natAbs≤ M)
    (hr : right.natAbs≤ M) (hc : current.natAbs≤ M)
    (hn : update previous pivot left right current=next) (hnext : next.natAbs≤ M) :
    ∀ x∈updateRegisters previous pivot left right current,x.natAbs≤2*M^2 := by
  have h₁ : (pivot*current).natAbs≤ M^2 := by rw [Int.natAbs_mul,pow_two];exact Nat.mul_le_mul hp hc
  have h₂ : (left*right).natAbs≤ M^2 := by rw [Int.natAbs_mul,pow_two];exact Nat.mul_le_mul hl hr
  have h₃ : (pivot*current-left*right).natAbs≤2*M^2 :=
    (Int.natAbs_sub_le _ _).trans (by omega)
  intro x hx
  simp only [updateRegisters,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | hx
  · omega
  · omega
  · exact h₃
  · change x=update previous pivot left right current at hx
    rw [hx,hn]
    exact hnext.trans (by nlinarith)

/-- Every temporary arithmetic value in an active elimination cell has
the uniform bound; this includes the products before exact cancellation. -/
theorem execute_register_bound (n : ℕ) (A : ℕ → ℕ → ℤ) (H : ℕ) (hH : 1≤ H)
    (hA : ∀ i j,(A i j).natAbs≤ H) (hp : ∀ k< n,(leading A k).det≠0)
    (k : Fin n) (i : Fin n) (j : Fin (n+1)) (hi : k.val< i.val) (hj : k.val< j.val) :
    ∀ x∈updateRegisters (execute n A k.val).previous
      ((execute n A k.val).table k ⟨k.val,by omega⟩)
      ((execute n A k.val).table k j)
      ((execute n A k.val).table i ⟨k.val,by omega⟩)
      ((execute n A k.val).table i j),x.natAbs≤2*(minorHeight n H)^2 := by
  have hb := execute_bound n A H hH hA hp k.val k.isLt.le
  apply updateRegisters_bound (by have h:=minorHeight_pos n H hH;omega)
    (hb.2 _ _) (hb.2 _ _) (hb.2 _ _ ) (hb.2 _ _)
    (next := entry A (k.val+1) i.val j.val)
  · rw [(execute_invariant n A hp k.val k.isLt.le).1,
      execute_active n A hp k.val k.isLt.le k _ le_rfl le_rfl,
      execute_active n A hp k.val k.isLt.le k j le_rfl hj.le,
      execute_active n A hp k.val k.isLt.le i _ hi.le le_rfl,
      execute_active n A hp k.val k.isLt.le i j hi.le hj.le]
    exact entry_update A k.val i.val j.val (hp k.val k.isLt)
  · exact (entry_bound A H hA _ _ _).trans (Encoding.minor_bound_mono (by omega) hH)

theorem minorHeight_two_pow (n L : ℕ) :
    minorHeight n (2^L)≤2^((n+1)*(n+L)) := by
  have hn : n+1≤2^n := by have h:=Nat.lt_two_pow_self (n:=n);omega
  calc
    _ ≤ (n+1)^(n+1)*(2^L)^(n+1) := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
    _ ≤ (2^n)^(n+1)*(2^L)^(n+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add];congr 1;ring

theorem registerHeight_two_pow (n L : ℕ) :
    2*(minorHeight n (2^L))^2≤2^(2*(n+1)*(n+L)+1) := by
  calc
    _ ≤ 2*(2^((n+1)*(n+L)))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (minorHeight_two_pow n L) _)
    _ = _ := by
      rw [← pow_mul,pow_succ]
      rw [show (n+1)*(n+L)*2=2*(n+1)*(n+L) by ring,Nat.mul_comm]

/-- A concrete polynomial bit bound on every integer temporary of the
elimination loop, in dimension n and input-entry bit exponent L. -/
theorem execute_register_bits (n : ℕ) (A : ℕ → ℕ → ℤ) (L : ℕ)
    (hA : ∀ i j,(A i j).natAbs≤2^L) (hp : ∀ k< n,(leading A k).det≠0)
    (k : Fin n) (i : Fin n) (j : Fin (n+1)) (hi : k.val< i.val) (hj : k.val< j.val)
    (x : ℤ) (hx : x∈updateRegisters (execute n A k.val).previous
      ((execute n A k.val).table k ⟨k.val,by omega⟩)
      ((execute n A k.val).table k j)
      ((execute n A k.val).table i ⟨k.val,by omega⟩)
      ((execute n A k.val).table i j)) :
    Encoding.rationalBits (x : ℚ)≤2*(n+1)*(n+L)+4 := by
  have hb := (execute_register_bound n A (2^L) (by have h:=Nat.two_pow_pos L;omega) hA hp k i j hi hj x hx).trans
    (registerHeight_two_pow n L)
  have hl := Encoding.log2_le_of_le_two_pow hb
  simpa only [Encoding.rationalBits,Rat.num_intCast,Rat.den_intCast,show Nat.log2 1=0 from rfl,Nat.add_zero] using
    (show x.natAbs.log2+3≤2*(n+1)*(n+L)+4 by omega)

end
end SPLP.Bareiss
