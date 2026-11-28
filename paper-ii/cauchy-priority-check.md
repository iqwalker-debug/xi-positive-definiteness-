# Literature check and exact counterexample (28 November 2026)

Companion to [the fixed-dimensional scale-difference note](cauchy-scale-difference.md). This is a source comparison and exact calculation. Specialist review and priority for the full formula remain pending.

## Source and conventions

Faouzi, Porcu, Bevilacqua and Kondrashuk, *Zastavnyi operators and positive definite radial functions*, Statistics & Probability Letters 157 (2020), article 108620. [Published-version PDF](https://iris.unive.it/retrieve/bf5d69ef-b667-435b-910c-01b46cfb9a4d/faouzi2019%20%281%29.pdf); [DOI](https://doi.org/10.1016/j.spl.2019.108620).

With scales 1 and b>1 and exponent ε<0, Eq. (1.1) gives K(r)=[C(r)−b^ε C(r/b)]/(1−b^ε). Eq. (1.5) at δ=2 gives C(r)=(1+r²)^(−λ/2). Theorem 3.3(2) concerns all-dimensional validity for 0<δ<2 in the stated regime. Theorem 3.4 specifically claims fixed-dimensional sufficiency at δ=2 if λ<2d−4 and 2ε<−λ.

## Check of Theorem 3.4 as printed

Take d=7, λ=8, δ=2, ε=−5, b=2. Both printed inequalities hold (8<10 and −10<−8), as does λ>d. Here C(r)=(1+r²)^−4. Its integral I on R⁷ is positive and finite; polar coordinates give I=π⁴/6. Dilation by two multiplies this integral by 128. Therefore

    ∫ K = I(1−128/32)/(1−1/32) = −96 I/31 = −16π⁴/31.

The value of the continuous Fourier transform at zero has this sign in any of the conventional positive normalizations. A continuous integrable positive-semidefinite kernel must have nonnegative Fourier transform. Thus this example violates the sufficient condition as printed. This calculation needs neither the companion note's general theorem nor a numerical approximation. For these scales the corrected sharp upper weight in the companion note is 1/128; the published hypotheses admit 1/32. No author response, formal erratum or independent referee review was obtained in this check.

## Priority conclusion

The research problem and spectral comparison method predate the note. Posa (2021), [Models for the difference of continuous covariance functions](https://doi.org/10.1007/s00477-020-01947-1), gives general spectral criteria. Lim and Teo (2009), [Gaussian fields and Gaussian sheets with generalized Cauchy covariance structure](https://arxiv.org/abs/0807.0022), treat the underlying spectra. Posa (2025), [Further advances on isotropic correlation models with negative values](https://doi.org/10.1007/s00477-025-03057-2), also treats a generalized Cauchy model; sharing the family name does not establish identity with the two-scale difference. The targeted search found no prior statement of the complete fixed-dimension boundary a ≤ b^(−min(d,λ)) for all parameters in the companion note, or erratum addressing this example. An equivalent theorem under different notation or an earlier correction could exist. Treat the explicit contradiction as the most directly checkable contribution. No change of assessment for the Xi paper follows from this audit.