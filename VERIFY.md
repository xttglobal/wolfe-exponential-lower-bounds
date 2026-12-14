# Verification record

Checked on 10-11 December 2026 from a clean copy (no build cache), with Lean 4.32.0 and mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.

## Sources

SHA-256 of the sorted list of SHA-256 sums of every `.lean` file, the lakefile, `lake-manifest.json` and `lean-toolchain`: `2b6db0261e3346c07e601df3801cbc6e14d0e1a32dfdf294055204894fdc06f5`. To reproduce, run this at the repository root:

```sh
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The checks below were run on the complete `SPLP` development: 704 modules, source digest `15eb815c67c34f7090387960107645774b5170a0e81bd4443f110003cf5442da`. This repository keeps the 666 modules that the paper's results import, closed under imports, and its root file `SPLP.lean` imports the 186 modules that contain those results. Apart from that root file, every `.lean` file has the same code as in the checked development; only comments and the copyright header differ, which a comparison of the two trees with comments blanked out confirms.

## Build

`lake build` succeeded (4026 jobs, including the dependencies).

## Axioms

`lake env lean Axioms.lean` reports that all 12 declarations listed there depend only on `propext`, `Classical.choice` and `Quot.sound`:

```
'SPLP.Star.star_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SPLP.Simplex.wolfe_main_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'SPLP.Matching.matching_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SPLP.Matching.fullCorrection' depends on axioms: [propext, Classical.choice, Quot.sound]
'SPLP.Star.fullCorrection' depends on axioms: [propext, Classical.choice, Quot.sound]
'SPLP.Matching.retentionPolicy' depends on axioms: [propext, Classical.choice, Quot.sound]
'SPLP.Star.retentionPolicy' depends on axioms: [propext, Classical.choice, Quot.sound]
'SPLP.Kelley.exponential_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'SPLP.MatchingRandom.random_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'SPLP.Simplex.wolfe_allstarts_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'SPLP.Window.Fresh.original_layer_conditional_binomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'SPLP.MatchingWindow.cubiccoins' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The exhaustive audit, `lake env lean -j1 -DElab.async=false AxiomAudit.lean`, checked every declaration of the development, including all those of this repository:

```
AXIOM AUDIT PASS: 14512 project declarations, 10930 theorem declarations; allowed axioms only: [propext, Classical.choice, Quot.sound]
```

## Kernel replay

`lake env leanchecker -v SPLP` replayed all 704 modules of the development in the Lean kernel, exit code 0.

## Source scan

Outside comments and string literals, the `.lean` sources contain no `sorry`, `admit`, `axiom` declaration, `native_decide`, `implemented_by`, `@[extern]`, `unsafe` or `opaque`.

## Computational checks

The ten commands in `README.md` were run from a clean copy of this repository with Python 3.14.10 and SymPy 1.14.0, on a shared machine under load. Each exited with status 0:

| Command | Time |
|---|---|
| `flagship_independent.py --max-k 4` | 1 s |
| `full_correction.py --max-k 8` | 4 s |
| `kelley_separation.py --max-k 8` | 4 s |
| `base_polytope_counter.py` | 5 s |
| `fixed_order_lower_bound.py` | 4 s |
| `random_ties_cubic.py --max-window 6 --max-lower-trace 4` | 35 s |
| `random_ties_exposure.py --max-n 6` | 6 s |
| `linopt_simplex.py --max-stage 4` | 176 s |
| `linopt_all_starts.py --max-stage 3 --tie-stage 2` | 23 s |
| `linopt_all_starts_symbolic.py` | 1 s |

`random_ties_tail.py --output` regenerates `experiments/random-ties-tail-output.json` byte for byte.

## Notes

`experiments/` holds the exact rational checks cited in the paper's "Computational checks" paragraph; they are not part of the Lean build or of the digest above.
