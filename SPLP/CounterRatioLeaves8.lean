/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterRatioLeafCertificate

/- Generated certificate leaves.
   Every displayed identity and bound is checked by Lean.
   Actual-run coverage is not asserted by this file. -/
namespace SPLP.RatioCertificate
open Counter Encoding
noncomputable section

namespace K8Q1R3L0
/- Fixed bits: {2: 1}. Candidate index 3 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 1
def b (w : ℕ → ℤ) : ℤ := 1
def t (w : ℕ → ℤ) : ℤ := 79918302710 * w 4 + 26857790255 * w 5 + 8977124414 * w 6 + 2995110065 * w 7 + 998674310 * w 8
def u (w : ℕ → ℤ) : ℤ := 6386935108047193344100 * w 4 + 721340897381572965025 * w 5 + 80588762744434843396 * w 6 + 8970684301464304225 * w 7 + 997350377453976100 * w 8
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (15567834979109631416576545) [(-5418037052156434113800030, [4]), (-1798014320813308772621315, [5]), (-598411857758800929636998, [6]), (-199366282052602989957245, [7]), (-66443781351097123974830, [8])] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (65384906912260451949621489) [(-5315846090427679020294430, [4]), (-1786472866455203605180915, [5]), (-597122437554889972142662, [6]), (-199222751103779561089645, [7]), (-66427823745057860357230, [8])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralNumerator 4 16 28 10 6553300822220 (a w) (b w) (t w) (u w) = 51200 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralDenominator 4 16 28 10 6553300822220 (a w) (b w) (t w) = 51200 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 65384906912260451949621489 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 4 - 16 * ((a w : ℝ)/10 + (t w : ℝ)/6553300822220))
    (hK : 0 < 1 + 16 * ((b w : ℝ)/10^2))
    (hx0 : 0 ≤ splitCorrectionRatio 4 16 28 ((a w : ℝ)/10) ((b w : ℝ)/10^2) ((t w : ℝ)/6553300822220) ((u w : ℝ)/6553300822220^2))
    (hx1 : splitCorrectionRatio 4 16 28 ((a w : ℝ)/10) ((b w : ℝ)/10^2) ((t w : ℝ)/6553300822220) ((u w : ℝ)/6553300822220^2) ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 4 16 28 ((a w : ℝ)/10) ((b w : ℝ)/10^2) ((t w : ℝ)/6553300822220) ((u w : ℝ)/6553300822220^2) ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 4 16 28 ((a w : ℝ)/10) ((b w : ℝ)/10^2) ((t w : ℝ)/6553300822220) ((u w : ℝ)/6553300822220^2)) 65384906912260451949621489 := by
    apply cleared_leaf_bound 4 16 28 10 6553300822220 (a w) (b w) (t w) (u w)
      (numerator w) (denominator w) 51200
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q1R3L0

namespace K8Q1R4L0
/- Fixed bits: {2: 1}. Candidate index 4 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 14 + 5 * w 3
def b (w : ℕ → ℤ) : ℤ := 196 + 25 * w 3
def t (w : ℕ → ℤ) : ℤ := 655068055 * w 5 + 218954254 * w 6 + 73051465 * w 7 + 24357910 * w 8
def u (w : ℕ → ℤ) : ℤ := 429114156681483025 * w 5 + 47940965344696516 * w 6 + 5336516538646225 * w 7 + 593307779568100 * w 8
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (6353084351974543219376270) [(111771364390825883521750, [3]), (-33252056001248119607250, [3, 5]), (-12073572564821732330730, [3, 6]), (-4135266665796959752500, [3, 7]), (-1390756450121645087250, [3, 8]), (-2151684973557475567733410, [5]), (-715492276563346522385362, [6]), (-238302321070989644971180, [7]), (-79412346345687674073370, [8])] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (78142937529286881598328121) [(-17558003958777136862598105, [3]), (-37562507705113616593375, [3, 5]), (-12555139561709208833950, [3, 6]), (-4188871974427661082625, [3, 7]), (-1396716226767406651750, [3, 8]), (-2135052937958657967167435, [5]), (-713634132687551430121718, [6]), (-238095483026468255936405, [7]), (-79389350329459394085470, [8])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralNumerator 4 16 82 140 159836605420 (a w) (b w) (t w) (u w) = 204800 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralDenominator 4 16 82 140 159836605420 (a w) (b w) (t w) = 204800 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 78142937529286881598328121 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 4 - 16 * ((a w : ℝ)/140 + (t w : ℝ)/159836605420))
    (hK : 0 < 1 + 16 * ((b w : ℝ)/140^2))
    (hx0 : 0 ≤ splitCorrectionRatio 4 16 82 ((a w : ℝ)/140) ((b w : ℝ)/140^2) ((t w : ℝ)/159836605420) ((u w : ℝ)/159836605420^2))
    (hx1 : splitCorrectionRatio 4 16 82 ((a w : ℝ)/140) ((b w : ℝ)/140^2) ((t w : ℝ)/159836605420) ((u w : ℝ)/159836605420^2) ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 4 16 82 ((a w : ℝ)/140) ((b w : ℝ)/140^2) ((t w : ℝ)/159836605420) ((u w : ℝ)/159836605420^2) ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 4 16 82 ((a w : ℝ)/140) ((b w : ℝ)/140^2) ((t w : ℝ)/159836605420) ((u w : ℝ)/159836605420^2)) 78142937529286881598328121 := by
    apply cleared_leaf_bound 4 16 82 140 159836605420 (a w) (b w) (t w) (u w)
      (numerator w) (denominator w) 204800
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q1R4L0

namespace K8Q1R5L0
/- Fixed bits: {2: 1}. Candidate index 5 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 574 + 205 * w 3 + 70 * w 4
def b (w : ℕ → ℤ) : ℤ := 329476 + 42025 * w 3 + 4900 * w 4
def t (w : ℕ → ℤ) : ℤ := 3589414 * w 6 + 1197565 * w 7 + 399310 * w 8
def u (w : ℕ → ℤ) : ℤ := 12883892863396 * w 6 + 1434161929225 * w 7 + 159448476100 * w 8
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (58836458831286951521450135) [(1035124187742557204810875, [3]), (-332715991499431672917330, [3, 6]), (-113957102708273595802500, [3, 7]), (-38325599879581727732250, [3, 8]), (120692647708233915611500, [4]), (-35809637670190056042720, [4, 6]), (-12954909177603262437750, [4, 7]), (-4431728994290894520000, [4, 8]), (-19720099037640085707655942, [6]), (-6567321813370085218707655, [7]), (-2188433204396894331160270, [8])] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (2153414393225102425685074941) [(-483852535323022410918482205, [3]), (-4131875847562497825271250, [3, 4]), (-345986714807101312292950, [3, 6]), (-115434324410047512785125, [3, 7]), (-38489835691737878386750, [3, 8]), (-171016124226498458769631770, [4]), (-40341104165491884122200, [4, 6]), (-13459326344062648724500, [4, 7]), (-4487809515514945963000, [4, 8]), (-19665884869635638590731278, [6]), (-6561286999467100626706505, [7]), (-2187762260718381007502870, [8])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralNumerator 4 16 244 5740 2620272220 (a w) (b w) (t w) (u w) = 409600 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralDenominator 4 16 244 5740 2620272220 (a w) (b w) (t w) = 409600 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 2153414393225102425685074941 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 4 - 16 * ((a w : ℝ)/5740 + (t w : ℝ)/2620272220))
    (hK : 0 < 1 + 16 * ((b w : ℝ)/5740^2))
    (hx0 : 0 ≤ splitCorrectionRatio 4 16 244 ((a w : ℝ)/5740) ((b w : ℝ)/5740^2) ((t w : ℝ)/2620272220) ((u w : ℝ)/2620272220^2))
    (hx1 : splitCorrectionRatio 4 16 244 ((a w : ℝ)/5740) ((b w : ℝ)/5740^2) ((t w : ℝ)/2620272220) ((u w : ℝ)/2620272220^2) ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 4 16 244 ((a w : ℝ)/5740) ((b w : ℝ)/5740^2) ((t w : ℝ)/2620272220) ((u w : ℝ)/2620272220^2) ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 4 16 244 ((a w : ℝ)/5740) ((b w : ℝ)/5740^2) ((t w : ℝ)/2620272220) ((u w : ℝ)/2620272220^2)) 2153414393225102425685074941 := by
    apply cleared_leaf_bound 4 16 244 5740 2620272220 (a w) (b w) (t w) (u w)
      (numerator w) (denominator w) 409600
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q1R5L0

namespace K8Q1R6L0
/- Fixed bits: {2: 1}. Candidate index 6 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 35014 + 12505 * w 3 + 4270 * w 4 + 1435 * w 5
def b (w : ℕ → ℤ) : ℤ := 1225980196 + 156375025 * w 3 + 18232900 * w 4 + 2059225 * w 5
def t (w : ℕ → ℤ) : ℤ := 3281 * w 7 + 1094 * w 8
def u (w : ℕ → ℤ) : ℤ := 10764961 * w 7 + 1196836 * w 8
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (1002421336985126180768645006) [(17635843367085260041672150, [3]), (-5808690125718986986042500, [3, 7]), (-1953555577423611080708250, [3, 8]), (2056291076709524668749400, [4]), (-660345439039201911381750, [4, 7]), (-225896761476115322040000, [4, 8]), (232237657884218689073350, [5]), (-68842578485409117464250, [5, 7]), (-24874976124718900157250, [5, 8]), (-334759238455874631430516660, [7]), (-111550775917500961667417890, [8])] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (109765136399871316794166628157) [(-24663223067629676589420168285, [3]), (-210612466147671978189511250, [3, 4]), (-58817741517207223089801500, [3, 5]), (-5883987960682010891417125, [3, 7]), (-1961927104232282814754750, [3, 8]), (-8717136962284941987421915290, [4]), (-8219499973718971389898250, [4, 5]), (-686056894880234464436500, [4, 7]), (-228755331605905670251000, [4, 8]), (-2974312228467405887989641945, [5]), (-77483313645100385294125, [5, 7]), (-25835643135550082752750, [5, 8]), (-334445875685165499068149385, [7]), (-111515936604562955190659990, [8])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralNumerator 4 16 730 350140 7178828 (a w) (b w) (t w) (u w) = 40960 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralDenominator 4 16 730 350140 7178828 (a w) (b w) (t w) = 40960 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 109765136399871316794166628157 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 4 - 16 * ((a w : ℝ)/350140 + (t w : ℝ)/7178828))
    (hK : 0 < 1 + 16 * ((b w : ℝ)/350140^2))
    (hx0 : 0 ≤ splitCorrectionRatio 4 16 730 ((a w : ℝ)/350140) ((b w : ℝ)/350140^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2))
    (hx1 : splitCorrectionRatio 4 16 730 ((a w : ℝ)/350140) ((b w : ℝ)/350140^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2) ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 4 16 730 ((a w : ℝ)/350140) ((b w : ℝ)/350140^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2) ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 4 16 730 ((a w : ℝ)/350140) ((b w : ℝ)/350140^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2)) 109765136399871316794166628157 := by
    apply cleared_leaf_bound 4 16 730 350140 7178828 (a w) (b w) (t w) (u w)
      (numerator w) (denominator w) 40960
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q1R6L0

namespace K8Q1R7L0
/- Fixed bits: {2: 1}. Candidate index 7 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 2556022 + 912865 * w 3 + 311710 * w 4 + 104755 * w 5 + 35014 * w 6
def b (w : ℕ → ℤ) : ℤ := 6533248464484 + 833322508225 * w 3 + 97163124100 * w 4 + 10973610025 * w 5 + 1225980196 * w 6
def t (w : ℕ → ℤ) : ℤ := 1 * w 8
def u (w : ℕ → ℤ) : ℤ := 1 * w 8
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (3258248759645789660939978195) [(57323166073993484534482375, [3]), (-19031988431609549267082750, [3, 8]), (6683724301310364645305500, [4]), (-2200738285020509234280000, [4, 8]), (754860289606471578121375, [5]), (-242337747291822703725750, [5, 8]), (84333575158586774019580, [6]), (-24991532755920648681120, [6, 8]), (-1086755438945236953574526530, [8])] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (1069357242915748166720500843599) [(-240274800232904107029287160495, [3]), (-2051835159233901228102203750, [3, 4]), (-573015986371475853465360500, [3, 5]), (-178402514967878570227767230, [3, 6]), (-19113545774138638244658250, [3, 8]), (-84924356255971582908540012030, [4]), (-80076262084000728586412750, [4, 5]), (-22283127945710015404897520, [4, 6]), (-2228587133688978641257000, [4, 8]), (-28976434854666921347526146115, [5]), (-3018749899613111011059110, [5, 6]), (-251696786598439471644250, [5, 8]), (-9738394060314369308435578134, [6]), (-28119759592652828642920, [6, 8]), (-1086413941802040197826374930, [8])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralNumerator 4 16 2188 25560220 6562 (a w) (b w) (t w) (u w) = 4096 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralDenominator 4 16 2188 25560220 6562 (a w) (b w) (t w) = 4096 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 1069357242915748166720500843599 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 4 - 16 * ((a w : ℝ)/25560220 + (t w : ℝ)/6562))
    (hK : 0 < 1 + 16 * ((b w : ℝ)/25560220^2))
    (hx0 : 0 ≤ splitCorrectionRatio 4 16 2188 ((a w : ℝ)/25560220) ((b w : ℝ)/25560220^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2))
    (hx1 : splitCorrectionRatio 4 16 2188 ((a w : ℝ)/25560220) ((b w : ℝ)/25560220^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 4 16 2188 ((a w : ℝ)/25560220) ((b w : ℝ)/25560220^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 4 16 2188 ((a w : ℝ)/25560220) ((b w : ℝ)/25560220^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2)) 1069357242915748166720500843599 := by
    apply cleared_leaf_bound 4 16 2188 25560220 6562 (a w) (b w) (t w) (u w)
      (numerator w) (denominator w) 4096
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q1R7L0

namespace K8Q1R8L0
/- Fixed bits: {2: 1}. Candidate index 8 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 1398144034 + 499337155 * w 3 + 170505370 * w 4 + 57300985 * w 5 + 19152658 * w 6 + 6390055 * w 7
def b (w : ℕ → ℤ) : ℤ := 1954806739809793156 + 249337594363494025 * w 3 + 29072081198836900 * w 4 + 3283402881970225 * w 5 + 366824308464964 * w 6 + 40832802903025 * w 7
def t (w : ℕ → ℤ) : ℤ := 0
def u (w : ℕ → ℤ) : ℤ := 0
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (6990720170) [] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (6880965863331) [(-1638325205555, [3]), (-559428118970, [4]), (-188004531785, [5]), (-62839870898, [6]), (-20965770455, [7])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    16 * 13981440340 = 32 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    6562 * (4 * 13981440340 - 16 * a w) = 32 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 6880965863331 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 4 - 16 * ((a w : ℝ)/13981440340))
    (hK : 0 < 1 + 16 * ((b w : ℝ)/13981440340^2))
    (hx0 : 0 ≤ splitCorrectionRatio 4 16 6562 ((a w : ℝ)/13981440340) ((b w : ℝ)/13981440340^2) 0 0)
    (hx1 : splitCorrectionRatio 4 16 6562 ((a w : ℝ)/13981440340) ((b w : ℝ)/13981440340^2) 0 0 ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 4 16 6562 ((a w : ℝ)/13981440340) ((b w : ℝ)/13981440340^2) 0 0 ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 4 16 6562 ((a w : ℝ)/13981440340) ((b w : ℝ)/13981440340^2) 0 0) 6880965863331 := by
    apply empty_leaf_bound 4 16 6562 13981440340 (a w) (b w)
      (numerator w) (denominator w) 32
      (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q1R8L0

namespace K8Q2R4L0
/- Fixed bits: {3: 1}. Candidate index 4 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 1
def b (w : ℕ → ℤ) : ℤ := 1
def t (w : ℕ → ℤ) : ℤ := 655068055 * w 5 + 218954254 * w 6 + 73051465 * w 7 + 24357910 * w 8
def u (w : ℕ → ℤ) : ℤ := 429114156681483025 * w 5 + 47940965344696516 * w 6 + 5336516538646225 * w 7 + 593307779568100 * w 8
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (145861630530027777995883750) [(-50496548213102620272520450, [5]), (-16549521850812431242703578, [6]), (-5484851996001529373137300, [7]), (-1824757483861064352986050, [8])] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (1016360967412434935838313125) [(-49019072555173269654354375, [5]), (-16384457128030517528304750, [6]), (-5466477926628097712825625, [7]), (-1822714675931465680533750, [8])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralNumerator 14 116 82 28 159836605420 (a w) (b w) (t w) (u w) = 512 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralDenominator 14 116 82 28 159836605420 (a w) (b w) (t w) = 512 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 1016360967412434935838313125 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 14 - 116 * ((a w : ℝ)/28 + (t w : ℝ)/159836605420))
    (hK : 0 < 1 + 116 * ((b w : ℝ)/28^2))
    (hx0 : 0 ≤ splitCorrectionRatio 14 116 82 ((a w : ℝ)/28) ((b w : ℝ)/28^2) ((t w : ℝ)/159836605420) ((u w : ℝ)/159836605420^2))
    (hx1 : splitCorrectionRatio 14 116 82 ((a w : ℝ)/28) ((b w : ℝ)/28^2) ((t w : ℝ)/159836605420) ((u w : ℝ)/159836605420^2) ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 14 116 82 ((a w : ℝ)/28) ((b w : ℝ)/28^2) ((t w : ℝ)/159836605420) ((u w : ℝ)/159836605420^2) ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 14 116 82 ((a w : ℝ)/28) ((b w : ℝ)/28^2) ((t w : ℝ)/159836605420) ((u w : ℝ)/159836605420^2)) 1016360967412434935838313125 := by
    apply cleared_leaf_bound 14 116 82 28 159836605420 (a w) (b w) (t w) (u w)
      (numerator w) (denominator w) 512
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q2R4L0

namespace K8Q2R5L0
/- Fixed bits: {3: 1}. Candidate index 5 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 41 + 14 * w 4
def b (w : ℕ → ℤ) : ℤ := 1681 + 196 * w 4
def t (w : ℕ → ℤ) : ℤ := 3589414 * w 6 + 1197565 * w 7 + 399310 * w 8
def u (w : ℕ → ℤ) : ℤ := 12883892863396 * w 6 + 1434161929225 * w 7 + 159448476100 * w 8
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (1350837065004037152278191875) [(20300503344524944605854300, [4]), (-6023181056125967426385504, [4, 6]), (-2179015723672868742029550, [4, 7]), (-745416816839728458264000, [4, 8]), (-456567459575874467246638366, [6]), (-151204464679642768222422475, [7]), (-50291792729329172757449350, [8])] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (28008242397054149625314825625) [(-3659059888989446560824536450, [4]), (-6785373720635734909354040, [4, 6]), (-2263858691071337515460900, [4, 7]), (-754849560509613910976600, [4, 8]), (-451512662823267212542299750, [6]), (-150641793355112004184588125, [7]), (-50229235577717931294708750, [8])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralNumerator 14 116 244 1148 2620272220 (a w) (b w) (t w) (u w) = 1024 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralDenominator 14 116 244 1148 2620272220 (a w) (b w) (t w) = 1024 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 28008242397054149625314825625 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 14 - 116 * ((a w : ℝ)/1148 + (t w : ℝ)/2620272220))
    (hK : 0 < 1 + 116 * ((b w : ℝ)/1148^2))
    (hx0 : 0 ≤ splitCorrectionRatio 14 116 244 ((a w : ℝ)/1148) ((b w : ℝ)/1148^2) ((t w : ℝ)/2620272220) ((u w : ℝ)/2620272220^2))
    (hx1 : splitCorrectionRatio 14 116 244 ((a w : ℝ)/1148) ((b w : ℝ)/1148^2) ((t w : ℝ)/2620272220) ((u w : ℝ)/2620272220^2) ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 14 116 244 ((a w : ℝ)/1148) ((b w : ℝ)/1148^2) ((t w : ℝ)/2620272220) ((u w : ℝ)/2620272220^2) ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 14 116 244 ((a w : ℝ)/1148) ((b w : ℝ)/1148^2) ((t w : ℝ)/2620272220) ((u w : ℝ)/2620272220^2)) 28008242397054149625314825625 := by
    apply cleared_leaf_bound 14 116 244 1148 2620272220 (a w) (b w) (t w) (u w)
      (numerator w) (denominator w) 1024
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q2R5L0

namespace K8Q2R6L0
/- Fixed bits: {3: 1}. Candidate index 6 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 2501 + 854 * w 4 + 287 * w 5
def b (w : ℕ → ℤ) : ℤ := 6255001 + 729316 * w 4 + 82369 * w 5
def t (w : ℕ → ℤ) : ℤ := 3281 * w 7 + 1094 * w 8
def u (w : ℕ → ℤ) : ℤ := 10764961 * w 7 + 1196836 * w 8
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (4602955118809252870876431150) [(69173631820508409856729816, [4]), (-22214020569278752298882070, [4, 7]), (-7599167056056519433425600, [4, 8]), (7812474811225116700427494, [5]), (-2315864340249162711497370, [5, 7]), (-836794196835543801289890, [5, 8]), (-1541650539548844767173519724, [7]), (-512722229417882826162245474, [8])] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (285530602628598604810401277125) [(-37302361224465015487200274330, [4]), (-276503979115906197556177130, [4, 5]), (-23078953943771087383643860, [4, 7]), (-7695329355222666747243640, [4, 8]), (-13309886012434237990769243665, [5]), (-2606538671021176961294365, [5, 7]), (-869111035079904783802510, [5, 8]), (-1535720857738004842659869625, [7]), (-512062974204625814650989750, [8])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralNumerator 14 116 730 70028 7178828 (a w) (b w) (t w) (u w) = 512 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralDenominator 14 116 730 70028 7178828 (a w) (b w) (t w) = 512 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 285530602628598604810401277125 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 14 - 116 * ((a w : ℝ)/70028 + (t w : ℝ)/7178828))
    (hK : 0 < 1 + 116 * ((b w : ℝ)/70028^2))
    (hx0 : 0 ≤ splitCorrectionRatio 14 116 730 ((a w : ℝ)/70028) ((b w : ℝ)/70028^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2))
    (hx1 : splitCorrectionRatio 14 116 730 ((a w : ℝ)/70028) ((b w : ℝ)/70028^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2) ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 14 116 730 ((a w : ℝ)/70028) ((b w : ℝ)/70028^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2) ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 14 116 730 ((a w : ℝ)/70028) ((b w : ℝ)/70028^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2)) 285530602628598604810401277125 := by
    apply cleared_leaf_bound 14 116 730 70028 7178828 (a w) (b w) (t w) (u w)
      (numerator w) (denominator w) 512
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q2R6L0

namespace K8Q2R7L0
/- Fixed bits: {3: 1, 5: 0}. Candidate index 7 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 14965 + 5110 * w 4 + 574 * w 6
def b (w : ℕ → ℤ) : ℤ := 223951225 + 26112100 * w 4 + 329476 * w 6
def t (w : ℕ → ℤ) : ℤ := 1 * w 8
def u (w : ℕ → ℤ) : ℤ := 1 * w 8
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (1647863295310213130559375) [(24764240784039266135500, [4]), (-8154078525084691080000, [4, 8]), (312469046785288094380, [6]), (-92597525994375148320, [6, 8]), (-550170299147516951146250, [8])] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (306380809630016621609371875) [(-40026279242399616228637750, [4]), (-82562463828876086348720, [4, 6]), (-8257262852099651677000, [4, 8]), (-4881915589175419001175598, [6]), (-104188094234411818120, [6, 8]), (-549455179844368535456250, [8])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralNumerator 14 116 2188 419020 6562 (a w) (b w) (t w) (u w) = 256 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralDenominator 14 116 2188 419020 6562 (a w) (b w) (t w) = 256 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 306380809630016621609371875 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 14 - 116 * ((a w : ℝ)/419020 + (t w : ℝ)/6562))
    (hK : 0 < 1 + 116 * ((b w : ℝ)/419020^2))
    (hx0 : 0 ≤ splitCorrectionRatio 14 116 2188 ((a w : ℝ)/419020) ((b w : ℝ)/419020^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2))
    (hx1 : splitCorrectionRatio 14 116 2188 ((a w : ℝ)/419020) ((b w : ℝ)/419020^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 14 116 2188 ((a w : ℝ)/419020) ((b w : ℝ)/419020^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 14 116 2188 ((a w : ℝ)/419020) ((b w : ℝ)/419020^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2)) 306380809630016621609371875 := by
    apply cleared_leaf_bound 14 116 2188 419020 6562 (a w) (b w) (t w) (u w)
      (numerator w) (denominator w) 256
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q2R7L0

namespace K8Q2R7L1
/- Fixed bits: {3: 1, 5: 1}. Candidate index 7 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 912865 + 311710 * w 4 + 104755 + 35014 * w 6
def b (w : ℕ → ℤ) : ℤ := 833322508225 + 97163124100 * w 4 + 10973610025 + 1225980196 * w 6
def t (w : ℕ → ℤ) : ℤ := 1 * w 8
def u (w : ℕ → ℤ) : ℤ := 1 * w 8
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (187334248068183264592348786625) [(2810506068701008333350962750, [4]), (-925410448851124133014740000, [4, 8]), (35462268354185738475233390, [6]), (-10508939523864632770410960, [6, 8]), (-62541005358137483990980163500, [8])] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (33150461582439211855160400052750) [(-4576274512565875951966799127750, [4]), (-9370055301171061477759407160, [4, 6]), (-937120889716215518648568500, [4, 8]), (-555320425506100203333069560574, [6]), (-11824358908710514444347860, [6, 8]), (-62463781586891951071023947750, [8])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralNumerator 14 116 2188 25560220 6562 (a w) (b w) (t w) (u w) = 512 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralDenominator 14 116 2188 25560220 6562 (a w) (b w) (t w) = 512 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 33150461582439211855160400052750 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 14 - 116 * ((a w : ℝ)/25560220 + (t w : ℝ)/6562))
    (hK : 0 < 1 + 116 * ((b w : ℝ)/25560220^2))
    (hx0 : 0 ≤ splitCorrectionRatio 14 116 2188 ((a w : ℝ)/25560220) ((b w : ℝ)/25560220^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2))
    (hx1 : splitCorrectionRatio 14 116 2188 ((a w : ℝ)/25560220) ((b w : ℝ)/25560220^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 14 116 2188 ((a w : ℝ)/25560220) ((b w : ℝ)/25560220^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 14 116 2188 ((a w : ℝ)/25560220) ((b w : ℝ)/25560220^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2)) 33150461582439211855160400052750 := by
    apply cleared_leaf_bound 14 116 2188 25560220 6562 (a w) (b w) (t w) (u w)
      (numerator w) (denominator w) 512
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q2R7L1

namespace K8Q2R8L0
/- Fixed bits: {3: 1}. Candidate index 8 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 499337155 + 170505370 * w 4 + 57300985 * w 5 + 19152658 * w 6 + 6390055 * w 7
def b (w : ℕ → ℤ) : ℤ := 249337594363494025 + 29072081198836900 * w 4 + 3283402881970225 * w 5 + 366824308464964 * w 6 + 40832802903025 * w 7
def t (w : ℕ → ℤ) : ℤ := 0
def u (w : ℕ → ℤ) : ℤ := 0
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (202730884930) [] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (113044439183295) [(-16223415450130, [4]), (-5452131421765, [5]), (-1822356256042, [6]), (-608007343195, [7])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    116 * 13981440340 = 8 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    6562 * (14 * 13981440340 - 116 * a w) = 8 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 113044439183295 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 14 - 116 * ((a w : ℝ)/13981440340))
    (hK : 0 < 1 + 116 * ((b w : ℝ)/13981440340^2))
    (hx0 : 0 ≤ splitCorrectionRatio 14 116 6562 ((a w : ℝ)/13981440340) ((b w : ℝ)/13981440340^2) 0 0)
    (hx1 : splitCorrectionRatio 14 116 6562 ((a w : ℝ)/13981440340) ((b w : ℝ)/13981440340^2) 0 0 ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 14 116 6562 ((a w : ℝ)/13981440340) ((b w : ℝ)/13981440340^2) 0 0 ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 14 116 6562 ((a w : ℝ)/13981440340) ((b w : ℝ)/13981440340^2) 0 0) 113044439183295 := by
    apply empty_leaf_bound 14 116 6562 13981440340 (a w) (b w)
      (numerator w) (denominator w) 8
      (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q2R8L0

namespace K8Q3R5L0
/- Fixed bits: {4: 1}. Candidate index 5 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 1
def b (w : ℕ → ℤ) : ℤ := 1
def t (w : ℕ → ℤ) : ℤ := 3589414 * w 6 + 1197565 * w 7 + 399310 * w 8
def u (w : ℕ → ℤ) : ℤ := 12883892863396 * w 6 + 1434161929225 * w 7 + 159448476100 * w 8
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (402402658656374069659800) [(-138943751905001083195716, [6]), (-45369348016874798482125, [7]), (-15017827929879742001700, [8])] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (3384631662923076077294656) [(-134501710564596264379440, [6]), (-44874885151807711607400, [7]), (-14962854116451580767600, [8])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralNumerator 42 900 244 82 2620272220 (a w) (b w) (t w) (u w) = 9600 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralDenominator 42 900 244 82 2620272220 (a w) (b w) (t w) = 9600 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 3384631662923076077294656 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 42 - 900 * ((a w : ℝ)/82 + (t w : ℝ)/2620272220))
    (hK : 0 < 1 + 900 * ((b w : ℝ)/82^2))
    (hx0 : 0 ≤ splitCorrectionRatio 42 900 244 ((a w : ℝ)/82) ((b w : ℝ)/82^2) ((t w : ℝ)/2620272220) ((u w : ℝ)/2620272220^2))
    (hx1 : splitCorrectionRatio 42 900 244 ((a w : ℝ)/82) ((b w : ℝ)/82^2) ((t w : ℝ)/2620272220) ((u w : ℝ)/2620272220^2) ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 42 900 244 ((a w : ℝ)/82) ((b w : ℝ)/82^2) ((t w : ℝ)/2620272220) ((u w : ℝ)/2620272220^2) ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 42 900 244 ((a w : ℝ)/82) ((b w : ℝ)/82^2) ((t w : ℝ)/2620272220) ((u w : ℝ)/2620272220^2)) 3384631662923076077294656 := by
    apply cleared_leaf_bound 42 900 244 82 2620272220 (a w) (b w) (t w) (u w)
      (numerator w) (denominator w) 9600
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q3R5L0

namespace K8Q3R6L0
/- Fixed bits: {4: 1}. Candidate index 6 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 122 + 41 * w 5
def b (w : ℕ → ℤ) : ℤ := 14884 + 1681 * w 5
def t (w : ℕ → ℤ) : ℤ := 3281 * w 7 + 1094 * w 8
def u (w : ℕ → ℤ) : ℤ := 10764961 * w 7 + 1196836 * w 8
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (6855902260422776708984880) [(91405492170173536515750, [5]), (-27095475497172684716250, [5, 7]), (-9790442498067205601250, [5, 8]), (-2314857895497587377106250, [7]), (-765749501843019599225400, [8])] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (172523485174476247720731712) [(-18484829499541231732938675, [5]), (-30496347936118227448125, [5, 7]), (-10168547589793764348750, [5, 8]), (-2287389693833924587549800, [7]), (-762695618730360712825200, [8])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralNumerator 42 900 730 10004 7178828 (a w) (b w) (t w) (u w) = 7680 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralDenominator 42 900 730 10004 7178828 (a w) (b w) (t w) = 7680 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 172523485174476247720731712 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 42 - 900 * ((a w : ℝ)/10004 + (t w : ℝ)/7178828))
    (hK : 0 < 1 + 900 * ((b w : ℝ)/10004^2))
    (hx0 : 0 ≤ splitCorrectionRatio 42 900 730 ((a w : ℝ)/10004) ((b w : ℝ)/10004^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2))
    (hx1 : splitCorrectionRatio 42 900 730 ((a w : ℝ)/10004) ((b w : ℝ)/10004^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2) ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 42 900 730 ((a w : ℝ)/10004) ((b w : ℝ)/10004^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2) ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 42 900 730 ((a w : ℝ)/10004) ((b w : ℝ)/10004^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2)) 172523485174476247720731712 := by
    apply cleared_leaf_bound 42 900 730 10004 7178828 (a w) (b w) (t w) (u w)
      (numerator w) (denominator w) 7680
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q3R6L0

namespace K8Q3R7L0
/- Fixed bits: {4: 1}. Candidate index 7 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 44530 + 14965 * w 5 + 5002 * w 6
def b (w : ℕ → ℤ) : ℤ := 1982920900 + 223951225 * w 5 + 25020004 * w 6
def t (w : ℕ → ℤ) : ℤ := 1 * w 8
def u (w : ℕ → ℤ) : ℤ := 1 * w 8
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (22284277291482603522948600) [(297102446346570446199375, [5]), (-95380746018647419833750, [5, 8]), (33192515004108497063100, [6]), (-9836317556995007498400, [6, 8]), (-7460928477714788558481300, [8])] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (1680763532897228380445665984) [(-180083466916005893793108225, [5]), (-1188137715591166141378950, [5, 6]), (-99064332917753144816250, [5, 8]), (-64387762050346830614473656, [6]), (-11067543862997468999400, [6, 8]), (-7430356402585177767176400, [8])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralNumerator 42 900 2188 3651460 6562 (a w) (b w) (t w) (u w) = 96000 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralDenominator 42 900 2188 3651460 6562 (a w) (b w) (t w) = 96000 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 1680763532897228380445665984 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 42 - 900 * ((a w : ℝ)/3651460 + (t w : ℝ)/6562))
    (hK : 0 < 1 + 900 * ((b w : ℝ)/3651460^2))
    (hx0 : 0 ≤ splitCorrectionRatio 42 900 2188 ((a w : ℝ)/3651460) ((b w : ℝ)/3651460^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2))
    (hx1 : splitCorrectionRatio 42 900 2188 ((a w : ℝ)/3651460) ((b w : ℝ)/3651460^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 42 900 2188 ((a w : ℝ)/3651460) ((b w : ℝ)/3651460^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 42 900 2188 ((a w : ℝ)/3651460) ((b w : ℝ)/3651460^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2)) 1680763532897228380445665984 := by
    apply cleared_leaf_bound 42 900 2188 3651460 6562 (a w) (b w) (t w) (u w)
      (numerator w) (denominator w) 96000
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q3R7L0

namespace K8Q3R8L0
/- Fixed bits: {4: 1}. Candidate index 8 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 24357910 + 8185855 * w 5 + 2736094 * w 6 + 912865 * w 7
def b (w : ℕ → ℤ) : ℤ := 593307779568100 + 67008222081025 * w 5 + 7486210376836 * w 6 + 833322508225 * w 7
def t (w : ℕ → ℤ) : ℤ := 0
def u (w : ℕ → ℤ) : ℤ := 0
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (14980114650) [] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (3388536034904) [(-402866853825, [5]), (-134656866210, [6]), (-44926650975, [7])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    900 * 1997348620 = 120 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    6562 * (42 * 1997348620 - 900 * a w) = 120 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 3388536034904 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 42 - 900 * ((a w : ℝ)/1997348620))
    (hK : 0 < 1 + 900 * ((b w : ℝ)/1997348620^2))
    (hx0 : 0 ≤ splitCorrectionRatio 42 900 6562 ((a w : ℝ)/1997348620) ((b w : ℝ)/1997348620^2) 0 0)
    (hx1 : splitCorrectionRatio 42 900 6562 ((a w : ℝ)/1997348620) ((b w : ℝ)/1997348620^2) 0 0 ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 42 900 6562 ((a w : ℝ)/1997348620) ((b w : ℝ)/1997348620^2) 0 0 ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 42 900 6562 ((a w : ℝ)/1997348620) ((b w : ℝ)/1997348620^2) 0 0) 3388536034904 := by
    apply empty_leaf_bound 42 900 6562 1997348620 (a w) (b w)
      (numerator w) (denominator w) 120
      (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q3R8L0

namespace K8Q4R6L0
/- Fixed bits: {5: 1}. Candidate index 6 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 1
def b (w : ℕ → ℤ) : ℤ := 1
def t (w : ℕ → ℤ) : ℤ := 3281 * w 7 + 1094 * w 8
def u (w : ℕ → ℤ) : ℤ := 10764961 * w 7 + 1196836 * w 8
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (3143840795717189106430) [(-1083884184919742104592, [7]), (-353630472672202830242, [8])] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (27921170832794055987675) [(-1048904835865424153425, [7]), (-349741508819498330950, [8])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralNumerator 124 7624 730 244 7178828 (a w) (b w) (t w) (u w) = 2048 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralDenominator 124 7624 730 244 7178828 (a w) (b w) (t w) = 2048 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 27921170832794055987675 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 124 - 7624 * ((a w : ℝ)/244 + (t w : ℝ)/7178828))
    (hK : 0 < 1 + 7624 * ((b w : ℝ)/244^2))
    (hx0 : 0 ≤ splitCorrectionRatio 124 7624 730 ((a w : ℝ)/244) ((b w : ℝ)/244^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2))
    (hx1 : splitCorrectionRatio 124 7624 730 ((a w : ℝ)/244) ((b w : ℝ)/244^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2) ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 124 7624 730 ((a w : ℝ)/244) ((b w : ℝ)/244^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2) ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 124 7624 730 ((a w : ℝ)/244) ((b w : ℝ)/244^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2)) 27921170832794055987675 := by
    apply cleared_leaf_bound 124 7624 730 244 7178828 (a w) (b w) (t w) (u w)
      (numerator w) (denominator w) 2048
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q4R6L0

namespace K8Q4R7L0
/- Fixed bits: {5: 1}. Candidate index 7 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 365 + 122 * w 6
def b (w : ℕ → ℤ) : ℤ := 133225 + 14884 * w 6
def t (w : ℕ → ℤ) : ℤ := 1 * w 8
def u (w : ℕ → ℤ) : ℤ := 1 * w 8
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (255466813086236074661875) [(3239967268952200668740, [6]), (-960136552705903083360, [6, 8]), (-86208822581300601256250, [8])] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (6800361945519173873780625) [(-689165714450911954846854, [6]), (-1080318254262026068760, [6, 8]), (-85181558523725164791250, [8])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralNumerator 124 7624 2188 89060 6562 (a w) (b w) (t w) (u w) = 1024 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralDenominator 124 7624 2188 89060 6562 (a w) (b w) (t w) = 1024 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 6800361945519173873780625 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 124 - 7624 * ((a w : ℝ)/89060 + (t w : ℝ)/6562))
    (hK : 0 < 1 + 7624 * ((b w : ℝ)/89060^2))
    (hx0 : 0 ≤ splitCorrectionRatio 124 7624 2188 ((a w : ℝ)/89060) ((b w : ℝ)/89060^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2))
    (hx1 : splitCorrectionRatio 124 7624 2188 ((a w : ℝ)/89060) ((b w : ℝ)/89060^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 124 7624 2188 ((a w : ℝ)/89060) ((b w : ℝ)/89060^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 124 7624 2188 ((a w : ℝ)/89060) ((b w : ℝ)/89060^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2)) 6800361945519173873780625 := by
    apply cleared_leaf_bound 124 7624 2188 89060 6562 (a w) (b w) (t w) (u w)
      (numerator w) (denominator w) 1024
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q4R7L0

namespace K8Q4R8L0
/- Fixed bits: {5: 1}. Candidate index 8 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 199655 + 66734 * w 6 + 22265 * w 7
def b (w : ℕ → ℤ) : ℤ := 39862119025 + 4453426756 * w 6 + 495730225 * w 7
def t (w : ℕ → ℤ) : ℤ := 0
def u (w : ℕ → ℤ) : ℤ := 0
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (23213088230) [] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (1853187527595) [(-208663404062, [6]), (-69618046145, [7])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    7624 * 48715820 = 16 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    6562 * (124 * 48715820 - 7624 * a w) = 16 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 1853187527595 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 124 - 7624 * ((a w : ℝ)/48715820))
    (hK : 0 < 1 + 7624 * ((b w : ℝ)/48715820^2))
    (hx0 : 0 ≤ splitCorrectionRatio 124 7624 6562 ((a w : ℝ)/48715820) ((b w : ℝ)/48715820^2) 0 0)
    (hx1 : splitCorrectionRatio 124 7624 6562 ((a w : ℝ)/48715820) ((b w : ℝ)/48715820^2) 0 0 ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 124 7624 6562 ((a w : ℝ)/48715820) ((b w : ℝ)/48715820^2) 0 0 ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 124 7624 6562 ((a w : ℝ)/48715820) ((b w : ℝ)/48715820^2) 0 0) 1853187527595 := by
    apply empty_leaf_bound 124 7624 6562 48715820 (a w) (b w)
      (numerator w) (denominator w) 16
      (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q4R8L0

namespace K8Q5R7L0
/- Fixed bits: {6: 1}. Candidate index 7 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 1
def b (w : ℕ → ℤ) : ℤ := 1
def t (w : ℕ → ℤ) : ℤ := 1 * w 8
def u (w : ℕ → ℤ) : ℤ := 1 * w 8
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (1614905624415) [(-556342338160, [8])] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (14520877422822) [(-538465941210, [8])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralNumerator 368 67160 2188 730 6562 (a w) (b w) (t w) (u w) = 784428800 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    integralDenominator 368 67160 2188 730 6562 (a w) (b w) (t w) = 784428800 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 14520877422822 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 368 - 67160 * ((a w : ℝ)/730 + (t w : ℝ)/6562))
    (hK : 0 < 1 + 67160 * ((b w : ℝ)/730^2))
    (hx0 : 0 ≤ splitCorrectionRatio 368 67160 2188 ((a w : ℝ)/730) ((b w : ℝ)/730^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2))
    (hx1 : splitCorrectionRatio 368 67160 2188 ((a w : ℝ)/730) ((b w : ℝ)/730^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 368 67160 2188 ((a w : ℝ)/730) ((b w : ℝ)/730^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 368 67160 2188 ((a w : ℝ)/730) ((b w : ℝ)/730^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2)) 14520877422822 := by
    apply cleared_leaf_bound 368 67160 2188 730 6562 (a w) (b w) (t w) (u w)
      (numerator w) (denominator w) 784428800
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q5R7L0

namespace K8Q5R8L0
/- Fixed bits: {6: 1}. Candidate index 8 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 1094 + 365 * w 7
def b (w : ℕ → ℤ) : ℤ := 1196836 + 133225 * w 7
def t (w : ℕ → ℤ) : ℤ := 0
def u (w : ℕ → ℤ) : ℤ := 0
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (399310) [] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (10768242) [(-1197565, [7])] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    67160 * 798620 = 134320 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    6562 * (368 * 798620 - 67160 * a w) = 134320 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 10768242 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 368 - 67160 * ((a w : ℝ)/798620))
    (hK : 0 < 1 + 67160 * ((b w : ℝ)/798620^2))
    (hx0 : 0 ≤ splitCorrectionRatio 368 67160 6562 ((a w : ℝ)/798620) ((b w : ℝ)/798620^2) 0 0)
    (hx1 : splitCorrectionRatio 368 67160 6562 ((a w : ℝ)/798620) ((b w : ℝ)/798620^2) 0 0 ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 368 67160 6562 ((a w : ℝ)/798620) ((b w : ℝ)/798620^2) 0 0 ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 368 67160 6562 ((a w : ℝ)/798620) ((b w : ℝ)/798620^2) 0 0) 10768242 := by
    apply empty_leaf_bound 368 67160 6562 798620 (a w) (b w)
      (numerator w) (denominator w) 134320
      (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q5R8L0

namespace K8Q6R8L0
/- Fixed bits: {7: 1}. Candidate index 8 is absent. -/
def a (w : ℕ → ℤ) : ℤ := 1
def b (w : ℕ → ℤ) : ℤ := 1
def t (w : ℕ → ℤ) : ℤ := 0
def u (w : ℕ → ℤ) : ℤ := 0
def numerator (w : ℕ → ℤ) : ℤ := evalPolynomial (54705470) [] w
def denominator (w : ℕ → ℤ) : ℤ := evalPolynomial (492796357) [] w
theorem numerator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    600060 * 2188 = 24 * numerator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    numerator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_identity (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    6562 * (1098 * 2188 - 600060 * a w) = 24 * denominator w := by
  simp only [integralNumerator, integralDenominator, a, b, t, u,
    denominator, evalPolynomial, evalTerms, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  ring_nf
  all_goals simp only [binary_sq hw]
  all_goals ring
theorem denominator_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    denominator w ≤ 492796357 := by
  unfold denominator
  apply evalPolynomial_le_constant
  · intro i; rcases hw i with h | h <;> omega
  · norm_num
theorem component_bound (w : ℕ → ℤ)
    (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hJ : 0 < 1098 - 600060 * ((a w : ℝ)/2188))
    (hK : 0 < 1 + 600060 * ((b w : ℝ)/2188^2))
    (hx0 : 0 ≤ splitCorrectionRatio 1098 600060 6562 ((a w : ℝ)/2188) ((b w : ℝ)/2188^2) 0 0)
    (hx1 : splitCorrectionRatio 1098 600060 6562 ((a w : ℝ)/2188) ((b w : ℝ)/2188^2) 0 0 ≤ 1) :
    ∃ z : ℚ, (z : ℝ) = splitCorrectionRatio 1098 600060 6562 ((a w : ℝ)/2188) ((b w : ℝ)/2188^2) 0 0 ∧ componentBits z ≤ 105 := by
  have hbound : FractionBound (splitCorrectionRatio 1098 600060 6562 ((a w : ℝ)/2188) ((b w : ℝ)/2188^2) 0 0) 492796357 := by
    apply empty_leaf_bound 1098 600060 6562 2188 (a w) (b w)
      (numerator w) (denominator w) 24
      (by norm_num) (by norm_num) (by norm_num) hJ hK
      (numerator_identity w hw) (denominator_identity w hw)
      (denominator_bound w hw) hx0 hx1
  exact componentBits_of_fractionBound hbound (by norm_num)
end K8Q6R8L0

end
end SPLP.RatioCertificate
