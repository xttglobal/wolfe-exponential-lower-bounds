# Exponential lower bounds for Wolfe's method and exact full correction

Paper: *Exponential lower bounds for Wolfe's method and exact full correction* ([doi:10.5281/zenodo.25175872](https://doi.org/10.5281/zenodo.25175872)).

Julius Chandler, XTT. The results, proofs and Lean formalisation in the paper and in this repository were produced by AI systems in research directed by the author at XTT.

Lean 4 proofs of the main results of the paper: exactly 2^(n−2) major cycles of Wolfe's method with the linear-optimization insertion rule on the star base polytope and 2^(k−1) on the matching family, the same trajectories under exact full correction and under every retention policy between Wolfe's corral and the generated history, the exponential separation of global and component cutting-plane models, the bounds for a uniformly random fixed order, the rational simplices with exponential cost from every vertex start, and the cubic lower bound under fresh independent ties.

## Build

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

`Axioms.lean` is not part of the default target; it prints the axioms used by each theorem in the table below. The exhaustive axiom audit in `AxiomAudit.lean` checks every declaration in the `SPLP` namespace and fails unless each uses only `propext`, `Classical.choice` and `Quot.sound`; run it with `lake env lean -j1 -DElab.async=false AxiomAudit.lean`. To replay the proofs in the Lean kernel after the build, run `lake env leanchecker -v SPLP`. `VERIFY.md` records the verification of this repository: build, axioms and kernel replay.

## Results

Theorem and lemma numbers refer to the paper. Its Table 3 lists the theorems below, and the proof of Lemma 51 names its declaration. All declarations in the table are in the namespace `SPLP`, and their files are in `SPLP/`.

| Result in the paper | Lean declaration | File |
|---|---|---|
| Theorem 1: the star function f_{n,c} (c ≥ 3, n ≥ 3), with exactly 2^(n−2) major cycles for the prescribed greedy order and start | `Star.star_lower_bound` | `GraphRunEncoding.lean` |
| Theorem 2: the rational simplex Q_k with 3k + 2 affinely independent vertices, exactly 4·2^k − 3 major cycles from the minimum-norm vertex, and polynomial encodings | `Simplex.wolfe_main_complete` | `SimplexMainComplete.lean` |
| Theorem 6: the matching family f_{k,c} on 2k elements, with exactly 2^(k−1) major cycles | `Matching.matching_lower_bound` | `MatchingLowerBound.lean` |
| Theorem 21: exact full correction over all generated vertices has the same trajectory (matching and star families) | `Matching.fullCorrection`, `Star.fullCorrection` | `GraphRetention.lean` |
| Theorem 22: every retention policy between Wolfe's corral and its generated history has the same trajectory (matching and star families) | `Matching.retentionPolicy`, `Star.retentionPolicy` | `GraphRetention.lean` |
| Theorem 29: exponential separation of the global and component cutting-plane models | `Kelley.exponential_separation` | `KelleyTheorem.lean` |
| Theorem 30: a uniformly random fixed order gives E[T_k] ≥ 2(3/2)^(k−1) − 1 and exponential cost with high probability (c ≥ 10) | `MatchingRandom.random_fixed` | `MatchingRandomTail.lean` |
| Theorem 44: exact counts from every vertex start of Q_k | `Simplex.wolfe_allstarts_complete` | `SimplexAllStartsComplete.lean` |
| Lemma 51: the conditional comparison for one layer under fresh ties | `Window.Fresh.original_layer_conditional_binomial` | `WindowOriginalLayerComparison.lean` |
| Theorem 52: a cubic lower bound under fresh independent ties | `MatchingWindow.cubiccoins` | `MatchingCubicTheorem.lean` |

## Computational checks

`experiments/` holds the exact rational implementations described in the paper's "Computational checks" paragraph: the counter, full correction, cutting-plane masters, simplex trajectories and finite-distribution checks for random ties. They compare oracle choices, projection coefficients, boundary deletions and optimality inequalities with the paper's formulas. Run them from the repository root with Python 3. Most use only the standard library; the symbolic programs and the counter's symbolic checks also need SymPy.

```sh
python3 -B experiments/flagship_independent.py --max-k 4
python3 -B experiments/full_correction.py --max-k 8
python3 -B experiments/kelley_separation.py --max-k 8
python3 -B experiments/base_polytope_counter.py
python3 -B experiments/fixed_order_lower_bound.py
python3 -B experiments/random_ties_cubic.py --max-window 6 --max-lower-trace 4
python3 -B experiments/random_ties_exposure.py --max-n 6
python3 -B experiments/linopt_simplex.py --max-stage 4
python3 -B experiments/linopt_all_starts.py --max-stage 3 --tie-stage 2
python3 -B experiments/linopt_all_starts_symbolic.py
```

`flagship_independent.py` computes the full-memory trajectory by enumerating candidate supports and checking the optimality conditions, independently of the Wolfe correction engine. The other files in `experiments/` are modules these programs import. `random_ties_cubic.py` reads the saved distributions in `experiments/random-ties-tail-output.json`; `python3 -B experiments/random_ties_tail.py --output experiments/random-ties-tail-output.json` regenerates that file. The finite checks supplement the proofs in the paper; they are not part of the Lean verification.

## Versions

- Lean toolchain: `leanprover/lean4:v4.32.0`
- mathlib: commit `81a5d257c8e410db227a6665ed08f64fea08e997`

## Licence

Apache 2.0; see `LICENSE`.
