/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MinorStage
import SPLP.BinaryFractionBounds

namespace SPLP.Encoding
noncomputable section

/-- A signed common denominator can be made positive simultaneously. -/
theorem CommonFractionBound.of_int_den {κ : Type} (a : κ → ℤ) (d : ℤ) (hd : d ≠ 0)
    {H : ℕ} (ha : ∀ i, (a i).natAbs ≤ H) (hdH : d.natAbs ≤ H) :
    CommonFractionBound (fun i => (a i : ℝ)/d) H := by
  refine ⟨fun i => a i*d.sign,d.natAbs,Int.natAbs_pos.mpr hd,hdH,?_⟩
  intro i
  constructor
  · simpa only [Int.natAbs_mul,Int.natAbs_sign_of_ne_zero hd,mul_one] using ha i
  · have hs : (d.sign : ℝ)*(d : ℝ) = (d.natAbs : ℝ) := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.sign_mul_self d)
      simpa only [Int.cast_mul,Int.cast_natCast] using h
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    have hda : (d.natAbs : ℝ) ≠ 0 := by exact_mod_cast (Int.natAbs_pos.mpr hd).ne'
    push_cast
    apply (div_eq_div_iff hd0 hda).mpr
    rw [← hs]
    ring

/-- At a ratio step the common denominators cancel before heights grow.
Both the ratio and every mixed coefficient have height at most twice
warm height times projection height, including zero-length steps. -/
theorem CommonFractionBound.ratio_and_mix {κ : Type} {w z : κ → ℝ} {H K : ℕ}
    (hw : CommonFractionBound w H) (hz : CommonFractionBound z K)
    (i : κ) (hi : w i-z i ≠ 0) :
    FractionBound (w i/(w i-z i)) (2*H*K) ∧
    CommonFractionBound (fun j => (1-w i/(w i-z i))*w j+(w i/(w i-z i))*z j) (2*H*K) := by
  obtain ⟨a,d,hd,hdH,ha⟩ := hw
  obtain ⟨b,e,he,heK,hb⟩ := hz
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have heR : (e : ℝ) ≠ 0 := by positivity
  let D : ℤ := a i*e-b i*d
  have hD : D ≠ 0 := by
    intro h
    apply hi
    rw [(ha i).2,(hb i).2]
    have hr : (a i : ℝ)*e-(b i : ℝ)*d = 0 := by exact_mod_cast h
    field_simp
    simpa only [mul_comm (d : ℝ),mul_zero] using hr
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have hDb : D.natAbs ≤ 2*H*K := by
    have h := Int.natAbs_sub_le (a i*e) (b i*d)
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
    change (a i*↑e-b i*↑d).natAbs ≤ _
    nlinarith [Nat.mul_le_mul (ha i).1 heK,Nat.mul_le_mul (hb i).1 hdH]
  have hθ : w i/(w i-z i) = ((a i*e : ℤ) : ℝ)/D := by
    rw [(ha i).2,(hb i).2]
    dsimp [D]
    push_cast
    field_simp
  refine ⟨?_,?_⟩
  · rw [hθ]
    apply fractionBound_of_int_den _ _ hD _ hDb
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    nlinarith [Nat.mul_le_mul (ha i).1 heK]
  · have hn : ∀ j, (a i*b j-b i*a j).natAbs ≤ 2*H*K := by
      intro j
      have h := Int.natAbs_sub_le (a i*b j) (b i*a j)
      simp only [Int.natAbs_mul] at h
      nlinarith [Nat.mul_le_mul (ha i).1 (hb j).1,Nat.mul_le_mul (hb i).1 (ha j).1]
    have h := CommonFractionBound.of_int_den (fun j => a i*b j-b i*a j) D hD hn hDb
    convert h using 1
    funext j
    rw [hθ,(ha j).2,(hb j).2]
    push_cast
    field_simp
    dsimp [D]
    push_cast
    ring

/-- A maximal feasible correction, without a restriction on the number
of deletions in the enclosing major cycle. -/
theorem maximal_step_homogeneous_encoding {κ : Type} [DecidableEq κ]
    {A : Finset κ} {w z : κ → ℝ} {θ : ℝ} {H K : ℕ}
    (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hw : CommonFractionBoundOn A w H) (hz : CommonFractionBoundOn A z K)
    (hw0 : ∀ i ∈ A, 0 ≤ w i) (hθ : MaximalFeasibleStep A w z θ) :
    FractionBound θ (2*H*K) ∧ CommonFractionBoundOn A (mixWeights w z θ) (2*H*K) := by
  rcases hθ.eq_one_or_ratio hw0 with rfl | ⟨i,hi,hiz,rfl⟩
  · have hbound : K ≤ 2*H*K := by nlinarith
    refine ⟨?_,?_⟩
    · simpa using FractionBound.integer (1 : ℤ) (H := 2*H*K) (by omega) (by simpa using hK.trans hbound)
    · simpa only [CommonFractionBoundOn,mixWeights,sub_self,zero_mul,one_mul,zero_add] using hz.mono hbound
  · exact hw.ratio_and_mix hz ⟨i,hi⟩ (sub_pos.mpr hiz).ne'

/-- Iterating the cancelled update grows the bit length additively in the
number of deletions. The strict support decrease bounds that number.
No hypothesis restricts the enclosing major cycle to one deletion. -/
theorem minor_stage_homogeneous_warm {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {p : κ → EuclideanSpace ℝ ι} {A B C : Finset κ} {w u v : κ → ℝ} {n R H : ℕ}
    (hR : 1 ≤ R) (hH : 1 ≤ H)
    (hproj : ∀ D ⊆ A, ∀ z, AffineProjectionOn p D z → CommonFractionBoundOn D z R)
    (hw : CommonFractionBoundOn A w H) (hw0 : ∀ i ∈ A, 0 ≤ w i)
    (h : MinorStage p A w B u n C v) :
    CommonFractionBoundOn C v ((2*R)^A.card*H) := by
  induction h generalizing H with
  | @first A w B u n run =>
    exact hw.mono (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  | @after A w z θ D B u n C v hz hbad hθ hD hnext hvisit ih =>
    have hzR := hproj A (Finset.Subset.refl _) z hz
    have hm := (maximal_step_homogeneous_encoding hH hR hw hzR hw0 hθ).2
    have hh : 1 ≤ 2*H*R := by nlinarith
    have hin := ih hh (fun E hE z hz => hproj E (hE.trans Finset.sdiff_subset) z hz)
      (hm.mono_set Finset.sdiff_subset)
      (fun i hi => hθ.2.2.1 i (Finset.mem_sdiff.mp hi).1)
    apply hin.mono
    calc
      (2*R)^(A \ D).card*(2*H*R) = (2*R)^((A \ D).card+1)*H := by rw [pow_succ]; ring
      _ ≤ (2*R)^A.card*H := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by omega) (by have hd := hD.card_drop; omega))

end
end SPLP.Encoding
