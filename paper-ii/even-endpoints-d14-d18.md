# Heat endpoints in dimensions 14, 16 and 18

Research supplement. For each dimension below, the admissible parameters form the closed half-line ending at the unique zero of the scaled origin spectrum B_d in the stated open bracket.

| d | Lower | Upper | Derivative cells | Value cells | Positive tail coefficients |
|---|---:|---:|---:|---:|---:|
| 14 | -5.05860523 | -5.05860522 | 4 | 258 | 170 |
| 16 | -7.40862649 | -7.40862648 | 9 | 744 | 209 |
| 18 | -9.78024127 | -9.78024126 | 14 | 2166 | 252 |

Use the projection lemma, normalization and all-dimensional downward closure from Section 6 and the preceding lemmas of [Paper II](Paper-II.tex). On each closed bracket the next odd-dimensional spectral density starts strictly negative, is strictly increasing as a function of squared radius up to 1/16, and is strictly positive from 1/16 onwards. The verifier checks the two Taylor regions and then checks the theta recurrence for the infinite tail. Thus the projected kernel is admissible exactly when its origin density is nonnegative. The brackets lie strictly below the respective previously certified D13, D15 and D17 endpoints. Hence the density in dimension d−1 is nonnegative with total mass one and its one-coordinate marginal at zero in dimension d−2 is strictly positive. The identity B'_d=−(d−1)B_(d−2)/2 implies strict decrease throughout each bracket. Both origin integral representations certify a positive sign on the left and a negative sign on the right. Continuity, the projection criterion and downward closure prove the assertion, including attainment.

Run python d10_spectral_global.py from paper-ii after installing requirements.txt. The verifier checks the three new dimensions and the two earlier ones. Its exact polynomial recurrence uses u=X−c(1+2z+2z²), z=r−1/2 and c=8539/1000, so the derivative along a theta term is ∂z + [2X−c(2+4z)]∂u. Real-axis and shifted-contour origin checks share the theta density but evaluate different integrals. The global sign certificate is shared across precisions. These results rely on Paper II's analytic lemmas. They have not received independent referee review or end-to-end Lean verification.
