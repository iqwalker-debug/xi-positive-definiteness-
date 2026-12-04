# Lean verification of Theorem 5.1

Run `bash verify.sh` with Git, Bash and elan installed. The script checks the proof file identity, resolves Mathlib v4.35.0, downloads its cache and compiles PaperIX.lean. It requires the exact standard axiom report for `PaperIX.Theorem51.theorem_5_1`. The final print commands show the definitions for comparison with the manuscript. The script creates lean.log locally.
