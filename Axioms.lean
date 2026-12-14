/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP

/-! Kernel axioms of the declarations that carry the paper's results.
Run with `lake env lean Axioms.lean` after `lake build`. -/

#print axioms SPLP.Star.star_lower_bound
#print axioms SPLP.Simplex.wolfe_main_complete
#print axioms SPLP.Matching.matching_lower_bound
#print axioms SPLP.Matching.fullCorrection
#print axioms SPLP.Star.fullCorrection
#print axioms SPLP.Matching.retentionPolicy
#print axioms SPLP.Star.retentionPolicy
#print axioms SPLP.Kelley.exponential_separation
#print axioms SPLP.MatchingRandom.random_fixed
#print axioms SPLP.Simplex.wolfe_allstarts_complete
#print axioms SPLP.Window.Fresh.original_layer_conditional_binomial
#print axioms SPLP.MatchingWindow.cubiccoins
