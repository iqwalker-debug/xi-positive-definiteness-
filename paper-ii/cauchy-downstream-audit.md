# Downstream reliance on the generalized Cauchy claim

Audit date: 2026-11-28. Target: Theorem 3.4 of [Faouzi et al., Zastavnyi operators and positive definite radial functions](https://doi.org/10.1016/j.spl.2019.108620). A downstream failure requires identifying a result or implementation that needs positivity for a parameter choice where it fails. Citing the article is insufficient.

## Search and results

The [OpenAlex citing-work query](https://api.openalex.org/works?filter=cites:W2901734913) and [Semantic Scholar citing-paper query](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/j.spl.2019.108620/citations?fields=title,contexts) each returned 12 records, with 13 distinct works in the union. OpenAlex resolves the arXiv and journal identifiers to the same record. Public versions can differ from indexed versions.

| Citing record | What the accessible evidence supports |
|---|---|
| [Estimation and prediction using generalized Cauchy covariance](https://doi.org/10.1214/19-ejs1597) | Lemma 1 invokes Theorem 3.3. Its justification does not invoke the challenged Theorem 3.4. |
| [Versatile parametric classes](https://doi.org/10.5705/ss.202023.0184) | Equation (3.9) gives the isotropic scale-ratio bound. The authors connect it to Ma (2005), Theorem 1(ii), and Faouzi et al., Theorem 3.1. The bound recovers the integrable branch of the proposed correction for the decreasing Cauchy spectrum. |
| [Matérn model survey](https://doi.org/10.1214/24-sts923) | Citation concerns compactly supported models. |
| [Convergence arguments](https://doi.org/10.1007/s00362-023-01400-9) | Spectral transform formula. |
| [Dagum family](https://doi.org/10.1017/jpr.2021.103) | Spectral transform formula. |
| [Spectral mixture representation](https://arxiv.org/abs/2411.02770) | Explicit use of Theorem 2.1. |
| [Isotropic covariance models with negative values](https://doi.org/10.1016/j.spasta.2025.100905) | Background citation in the inspected text. |
| [Space-time covariance functions](https://doi.org/10.1007/s00477-023-02547-5) | Background on covariance operators. |
| [Inverse Laplace and Mellin integral transforms](https://doi.org/10.3390/math14203820) | Introductory applications citation. |
| [Clayton-like spatial copula](https://doi.org/10.1016/j.jmva.2023.105277) | Indexed citation unresolved in the preprint inspected. |
| [Parsimonious compactly supported covariance models](https://arxiv.org/abs/2506.13646) | Indexed citation unresolved in the preprint inspected. |
| [Matrix-valued isotropic covariance functions](https://doi.org/10.1016/j.jmva.2023.105250) | Full citation context not checked. |
| [Multiply monotone functions](https://doi.org/10.1016/j.jat.2020.105434) | Full citation context not checked. |

Software check: [GeoModels, inspected source](https://github.com/cran/GeoModels/tree/62c2afe2217de2315217133b15efdd322a249422). The GenCauchy model dispatches to the single-scale covariance. This path does not implement the disputed signed two-scale construction.

Outcome: no later theorem, fitted covariance, dataset analysis, or inspected software path was verified to depend on the failing range. The prior-work overlap concerns the integrable branch. Priority for the full sharp boundary is a separate question. Retrieval was limited to indexed citations and accessible versions; uncredited reuse and the unresolved texts remain outside the conclusion.
