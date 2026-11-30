# Sextic correlation compatibility and radial positivity endpoints

Ian Walker · November 29, 2026 · Research findings and reproducibility data

For the marginal law with density proportional to exp(−x⁶−3x²/2), every finite Pearson correlation matrix of rank at most five can be realized by random variables with this marginal. At rank six there is an explicit incompatible matrix. The maximum spherical extension dimension is five.

| Finding | Paper and reproducibility materials |
| --- | --- |
| First obstructed rank is six | [Proof](Rank-Six-Certificate.pdf) · [Certificate and data](Rank-Six-Compatibility-Certificate.zip). The package gives exact entry access to a matrix of order 9,711,475,142, the 65 coefficients of a polynomial witness, two exact-arithmetic replays and independent Arb quadrature. The order is an upper bound on witness size. |
| Smaller explicit obstruction at rank seven | [Proof](Sextic-Rank-Seven-Certificate.pdf) · [Matrix, directions and verification](Rank-Seven-Lean-Arb-Verification.zip). The order is 337. The CSV stores the signed square of each matrix entry as a rational. |
| Sextic positivity boundary and contact | [Supplement](Sextic-Contact.pdf) · [Source, computations and supporting logs](Sextic-Endpoint-Verification.zip). The supplement gives the dimension-seven phase transition. Its historical statement leaving dimension six undetermined is resolved by the rank-six paper above for the specified marginal. |
| Structural endpoint theorems | [Lean sources, dependencies, replay script and Arb logs](Dimension-Endpoints-Verified-Proofs.zip). Covers all odd-dimensional sextic saturation and semialgebraicity, even-dimensional quartic endpoints, and the flat-mode spherical-extension theorem. |

The rank-six and rank-seven notes give written proofs. Their packages distinguish executable data checks and individual Lean kernel theorems from the complete probabilistic arguments. The 39-module endpoint proof replay is documented separately in the structural endpoint package. See the individual READMEs for pinned toolchains, reproduction instructions and upstream credits.

The [companion paper](https://doi.org/10.5281/zenodo.24641717) is an earlier record. The [checksums](SHA256SUMS.txt) identify the seven research artifacts in this supplement.
