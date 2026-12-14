/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterRun

/-! Exact replay between consecutive counter dimensions. `WolfeRun.point t`
is the completed state after t insertions; the paper numbers its cycles from
zero, so its cycles 2i+1 and i correspond to states 2(i+1) and i+1. -/
namespace SPLP.Counter
noncomputable section

theorem testBit_double_succ (m j : ℕ) : (2*m).testBit (j+1) = m.testBit j := by
  simpa only [Nat.bit_false] using Nat.testBit_bit_succ j false m

theorem testBit_double_zero (m : ℕ) : (2*m).testBit 0 = false := by
  simpa only [Nat.bit_false] using Nat.testBit_bit_zero false m

theorem prefixLength_double {b m : ℕ} (hm : 0 < m) :
    prefixLength (b+1) (2*m) = prefixLength b m := by
  simp only [prefixLength,if_neg hm.ne',if_neg (by omega : 2*m ≠ 0),Nat.log2_two_mul hm.ne']
  omega

theorem mem_ones_double_castSucc (b m : ℕ) (r : Fin (b+1)) :
    r.castSucc ∈ ones (b+1) (2*m) ↔ r ∈ ones b m := by
  have he : b+1-r.val = (b-r.val)+1 := by omega
  simp only [ones,Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_castSucc,he,
    testBit_double_succ]

theorem last_not_mem_ones_double (b m : ℕ) :
    Fin.last (b+1) ∉ ones (b+1) (2*m) := by
  simp [ones]

theorem bitSet_double (b m : ℕ) : bitSet (b+1) (2*m) = bitSet b m := by
  ext j
  constructor
  · intro hj
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hj
    cases r using Fin.lastCases with
    | last => exact (last_not_mem_ones_double b m hr).elim
    | cast r =>
      exact Finset.mem_image.mpr ⟨r,(mem_ones_double_castSucc b m r).mp hr,he⟩
  · intro hj
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hj
    exact Finset.mem_image.mpr ⟨r.castSucc,(mem_ones_double_castSucc b m r).mpr hr,he⟩

/-- The formula itself replays for all real c, including the separate terminal case. -/
theorem closedPoint_double {c : ℝ} {b m : ℕ} (hm0 : 0 < m) (hm : m ≤ 2^b) :
    closedPoint c (b+1) (2*m) =
      WithLp.toLp 2 (Fin.snoc (⇑(closedPoint c b m)) 0) := by
  by_cases ht : m = 2^b
  · subst m
    have he : 2*2^b = 2^(b+1) := by rw [pow_succ];omega
    rw [he,closedPoint_terminal,closedPoint_terminal]
    apply PiLp.ext
    intro i
    cases i using Fin.lastCases <;> simp
  · have hm' : m < 2^b := by omega
    have hdouble : 2*m < 2^(b+1) := by rw [pow_succ];omega
    apply PiLp.ext
    intro r
    cases r using Fin.lastCases with
    | last =>
      rw [closedPoint_apply hdouble]
      have hq := (prefixLength_bounds hm').2
      simp only [prefixLength_double hm0,Fin.val_last,
        if_neg (by omega : ¬ b+1 < prefixLength b m),
        if_neg (last_not_mem_ones_double b m),Fin.snoc_last]
    | cast r =>
      rw [closedPoint_apply hdouble]
      simp only [Fin.snoc_castSucc,closedPoint_apply hm',
        prefixLength_double hm0,bitSet_double,Fin.val_castSucc,
        mem_ones_double_castSucc,widths]

/-- Replay for every pair of actual completed Wolfe executions, with either
 allowed deletion convention, at every noninitial even completed state. -/
theorem wolfeRun_replay {c : ℝ} (hc : 3 ≤ c) {b N K : ℕ}
    (large : WolfeRun (boxOracle c (b+1)) (vertex (widths c (b+1)) ∅) N)
    (small : WolfeRun (boxOracle c b) (vertex (widths c b) ∅) K)
    {m : ℕ} (hm0 : 0 < m) (hm : m ≤ 2^b) :
    large.point (2*m) = WithLp.toLp 2 (Fin.snoc (⇑(small.point m)) 0) := by
  have hN := wolfeRun_length hc large
  have hK := wolfeRun_length hc small
  have hd : 2*m ≤ 2^(b+1) := by rw [pow_succ];omega
  rw [(wolfeRun_prefix hc large (2*m) (by omega) hd).1,
    (wolfeRun_prefix hc small m (by omega) hm).1]
  exact closedPoint_double hm0 hm

/-- The printed zero-based cycle indices: in dimensions k=b+2 and k-1,
 cycle 2i+1 replays cycle i and adds a zero coordinate, including the last cycle. -/
theorem replay_corollary {c : ℝ} (hc : 3 ≤ c) {b N K : ℕ}
    (large : WolfeRun (boxOracle c (b+1)) (vertex (widths c (b+1)) ∅) N)
    (small : WolfeRun (boxOracle c b) (vertex (widths c b) ∅) K)
    {i : ℕ} (hi : i < 2^b) :
    large.point (2*i+2) = WithLp.toLp 2 (Fin.snoc (⇑(small.point (i+1))) 0) := by
  convert wolfeRun_replay hc large small (m := i+1) (by omega) (by omega) using 1
  congr 1

end
end SPLP.Counter
