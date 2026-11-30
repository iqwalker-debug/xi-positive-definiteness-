# Fixed-dimensional scale differences of generalized Cauchy covariances

Research note, 28 November 2026. Analytic derivation; priority and independent review pending.

## Question and relation to the literature

Faouzi, Porcu, Bevilacqua and Kondrashuk, *Zastavnyi operators and positive definite radial functions*, Statistics & Probability Letters 157 (2020), 108620, pose a scale-difference admissibility problem. Their Theorem 3.3(2) gives an all-dimensional result for the generalized Cauchy family under its stated parameter restrictions. The question here fixes a dimension and allows every positive tail exponent. With scale ratio b>1 and negative exponent epsilon, the paper's normalized difference is a positive multiple of the difference below with a=b^epsilon. See [published text](https://iris.unive.it/retrieve/bf5d69ef-b667-435b-910c-01b46cfb9a4d/faouzi2019%20%281%29.pdf). Lim and Teo studied the spectral densities of this covariance family ([paper](https://arxiv.org/abs/0807.0022)). An absence of an identical statement in the sources inspected does not establish priority.

## Claim

Let d be a positive integer, 0<delta<=2, lambda>0, b>1, and a>=0. Put C(r)=(1+r^delta)^(-lambda/delta). The translation-invariant radial kernel with profile C(r)-a C(r/b) is positive semidefinite on R^d exactly when

    a <= b^(-min(d,lambda)).

## Sufficiency in dimension d

The function u -> (1+u^(delta/2))^(-lambda/delta) is completely monotone: compose the completely monotone outer function with the Bernstein function u^(delta/2). Bernstein's theorem gives a positive Gaussian scale mixture for C; the mixing measure has no atom at zero since C tends to zero. For a component exp(-t r^2), t>0, its d-dimensional spectral density is a positive multiple of exp(-v), where v=|omega|^2/(4t). The difference has density proportional to exp(-v)-a b^d exp(-b^2 v), nonnegative for a<=b^(-d). Mixing preserves this conclusion.

For a proof via the Paper II lemma, lift each Gaussian component to dimension d+1. Its difference density is proportional to exp(-v)[1-a b^(d+1)exp(-(b^2-1)v)]. If the bracket starts negative, it increases to one, crosses once, and the product is increasing while negative. Otherwise the density is everywhere nonnegative. Integrating along one coordinate at projected radius zero gives a positive multiple of 1-a b^d. The projection criterion therefore applies component by component. No sign assumption on the mixed higher-dimensional spectrum is required.

## Sufficiency in every dimension for a<=b^(-lambda)

Write q=lambda/delta. The gamma integral expresses the difference as a mixture of exp(-t r^delta), with mixing density

    t^(q-1) [exp(-t)-a b^lambda exp(-b^delta t)] / Gamma(q).

This is nonnegative for a<=b^(-lambda). Each integrand is positive definite for 0<delta<=2, by the same Gaussian-mixture argument. Taking the union of the two sufficient ranges yields the claimed bound including equality.

## Necessity

For lambda>d, C is integrable with strictly positive integral. The zero-frequency transform of the difference is proportional to 1-a b^d, which must be nonnegative.

For 0<lambda<=d, suppose a>b^(-lambda). The difference is asymptotic to (1-a b^lambda)r^(-lambda), with strictly negative coefficient. Its integral against exp(-|x|^2/R^2) becomes negative as R grows: the bounded contribution from a fixed ball remains bounded, while the negative tail diverges in magnitude by radial integration (logarithmically at lambda=d). A bounded continuous positive-definite function has a nonnegative integral against each such Gaussian by Bochner's theorem and the positive Gaussian Fourier transform. This contradiction proves necessity also at the borderline.

## Exact check and limits

For delta=lambda=2 and d=1 the Fourier density is proportional to exp(-|omega|)-ab exp(-b|omega|). Its sharp boundary is a=1/b. At b=2 and a=3/8 it is positive on the line, while the same kernel in dimension two fails the logarithmic tail test above. In all dimensions simultaneously the formula gives a<=b^(-lambda). The gamma-mixture and direct Gaussian spectral proofs are elementary, so this result alone does not establish originality of the projection method.