# Even-dimensional positive-definiteness endpoints for the Xi heat kernel

For even d from 10 to 42, let B_d(λ) be the spectral density at zero multiplied by the positive factor π^(d/2) Z_λ. Each open bracket below contains exactly one root E_d. The admissible set of heat parameters is (−∞, E_d]. The first five even cases were established in earlier research branches. The extension begins at D20.

## Why the certificate gives an endpoint

Use the Fourier convention, odd-dimensional density formula, codimension-one projection lemma, heat derivative identity and parameter downward closure of [Paper II](Paper-II.tex). Fix a bracket and write d=2m, x=r² and h(x)=f_(d+1)(√x). Uniformly over the closed bracket the checker proves h(0)<0, h′>0 up to a chosen split in x, and h>0 from that split to infinity. The projection lemma implies that f_d is nonnegative everywhere precisely when B_d≥0.

There is a local way to prove uniqueness without a separate odd-dimensional endpoint classification. Write k(x)=f_(d−1)(√x). The radial dimension walk gives k′=−πh. The sign pattern just verified makes k strictly increasing to the single zero of h and strictly decreasing thereafter. The verifier checks k(0)>0 directly by the signed derivative of order m−1, uniformly in λ. As k tends to zero at infinity, k is strictly positive everywhere. Consequently f_(d−2)(0)=2∫₀^∞k(t²)dt>0. The heat identity B′_d=−(d−1)B_(d−2)/2 now gives strict decrease on the bracket. Two integral representations verify opposite strict signs at its ends. Continuity admits the unique root, and downward closure extends the local classification to the full parameter line.

## Computing the signs

The Taylor coefficients at a single central parameter μ enclose g_μ(x)=exp(μx)Φ(√x). For derivative order j the positive factor exp((λ−μ)x) can be removed from g_λ^(j), leaving the Leibniz sum of derivatives of g_μ. Each derivative of the degree-120 Taylor polynomial is re-expanded at the midpoint of the cell before multiplying by the interval bounds on powers of λ−μ. A Cauchy remainder is included for each order in the sum. The small-radius derivative check and intermediate positivity check meet at 1/16 for d≤20, 1/32 for 22≤d≤34 and 1/40 for d≥36. The tail r≥1/2 uses the exact theta polynomial recurrence. The two origin checks are real-axis subtraction and shifted-contour integration. Both use the same underlying kernel. Different precisions replay the same proof.

Run `python d10_spectral_global.py` from `paper-ii` with the pinned requirements and assertions enabled. Each PASS line reports the precision, dimension, derivative cells, positivity cells and positive tail coefficients. The existing PDF predates this supplement. These are computer-assisted results dependent on the cited analytic lemmas; specialist review and end-to-end formal verification remain outstanding.

## Strict enclosures for the new endpoints

| Dimension | Lower bound | Upper bound |
|---:|---:|---:|
| 20 | -12.17139547 | -12.17139546 |
| 22 | -14.57875357 | -14.57875356 |
| 24 | -16.99905563 | -16.99905562 |
| 26 | -19.42952809 | -19.42952808 |
| 28 | -21.86793755 | -21.86793754 |
| 30 | -24.31252762 | -24.31252761 |
| 32 | -26.76192988 | -26.76192987 |
| 34 | -29.21508055 | -29.21508054 |
| 36 | -31.67115139 | -31.67115138 |
| 38 | -34.12949537 | -34.12949536 |
| 40 | -36.58960483 | -36.58960482 |
| 42 | -39.05107955 | -39.05107954 |
