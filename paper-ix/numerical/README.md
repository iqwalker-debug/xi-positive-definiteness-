# Paper IX numerical supplement

Run `python3 -I replay.py` in this directory with Python 3.9 or later. The offline replay uses the standard library. It verifies the SHA-256 manifest, reconstructs all numerical records in a fresh temporary directory, compares parsed JSON, and compares the decompressed Walsh scan byte for byte. The output files in this directory remain available for inspection. All sign decisions use exact rational arithmetic or rigorous enclosures. Decimal approximations help read the tables.

| Files | Mathematical responsibility |
|---|---|
| `hierarchy_check`, `hierarchy_protocol.md` | Ten lower-bound witnesses across six- and eight-moment matching. Checks the radial mixing constraints, density and curvature floors, and nonzero OU-smoothed characteristic gap at two truncations. |
| `dimension_check`, `capacity_check` | Variance-one fourth-moment controls for spherical Gaussian perturbations. The JSON identifies each distinct shell model, smoothing parameter, perturbation weight and tested dimensions. |
| `check_uniform_star.py`, `uniform_star_results.json` | A signed compressed star quadratic form for a two-component uniform marginal, with Gaussian controls. |
| `star_fixed_check` | Two finite witness constructions for the exact-TV family. The Gaussian in this example has variance one half. The proof of the TV selection uses continuity as described in the companion Paper IX witness article. |
| `cube_check`, `cube_protocol.md`, `cube_scan.jsonl.gz` | Walsh eigenvalue bounds for the same fixed-TV family. The compressed scan records each tested dimension, mode, scale and rational enclosure through the first successful dimension. |
| `star_oracle.py`, its input/results JSON, `star_oracle_controls.py` | Given rigorous input intervals for the indicated radial kernel values, the oracle can certify a negative quadratic form. Replay compares its interval enclosure to eight explicit 56-point Gram quadratic forms. |

To use the oracle on your own kernel, run `python3 star_oracle.py star_oracle_inputs.json` first, then replace the example samples with enclosures of your own observations using the same schema. The geometry and coefficient conventions are documented in the oracle source. An unresolved result covers both ambiguous signs and positive values for the tested forms.

For an additional Arb check, use `python3 hierarchy_arb.py` in an environment with python-flint installed. At each of 192 and 256 bits it reconstructs the transform separately for the radial atom and translated uniform mixing intervals. The calculation uses factorial spherical-coordinate moments, centered binomial quadrature and a degree-56 series with an explicit analytic tail. It verifies a strict positive signal in each example and consistency with the rational reference enclosures. This optional step requires no access to a remote data source.

The data address the stated finite obligations. The asymptotic rates, compactness results and universal dimension claims have analytic proofs in the manuscript. The large configurations are evaluated through their symmetry formulas.
