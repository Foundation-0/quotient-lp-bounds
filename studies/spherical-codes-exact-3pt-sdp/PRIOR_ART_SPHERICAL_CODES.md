# Prior art for the spherical code bounds

Search date 2026-12-30. Dimension means ambient real dimension. Here a second argument of A is a cosine, even when the cited source uses an angle. Larger cosines permit larger codes. Thus an upper bound at a larger cosine also applies at a smaller one. For fixed cardinality, a lower bound for the optimal cosine is an upper bound for the optimal angle.

## How to read the claims

N0 includes controls and weaker results. N1 would require a previously numerical-only bound and evidence for priority of an exact proof. I found no case meeting that standard.

N2 here means strict improvement over all **located** applicable public bounds, counting numerical upper estimates too. Because this is search-relative, the eleven such rows are tagged `N2_provisional`. It is a search-dependent classification, subject to revision.

The proofs of the new inequalities do not use this classification. The strongest independent comparison is mathematical. Eleven explicit distributions obstruct every degree of the ordinary Delsarte LP at the indicated integer thresholds.

I searched the exact fractions, decimals, arccosine and fixed-size formulations, the neighboring solved cases, dimension-specific minimum-distance tables, spherical-cap and projective results, arXiv and public preprints including 2020-26, the live tables, recent certificate repositories and their references.

A search cannot exclude unpublished work, unindexed computations, or an overlooked specialization of a general theorem. I did not reproduce external SDPs or compile the external Lean projects. The angles quoted below retain the precision of the indicated sources.

## Benchmarks for unrestricted codes

[Boyvalenkov and Kazakov, Serdica Math. J. 21 (1995), 231-238](https://www.math.bas.bg/serdica/1995/1995-231-238.pdf), p. 234, Tables 1 and 2, give the following decimal LP results. The columns correspond to their bound (1) and their improved polynomial bound.

These printed decimals are historical comparisons. The paper gives polynomial methods and numerical parameters, without accompanying exact JSON witnesses. The last column below is our own independent all-degree LP obstruction, **a lower bound on the LP optimum**, never a lower bound on code size.

|d|s|Bound (1)|New bound in paper|This work, integer|LP optimum at least|
|--:|--:|--:|--:|--:|--:|
|4|0.48|24.3733|24.15|22|24|
|5|0.45|38.5009|38.0423|35|38|
|5|0.48|43.6207|42.447|40|42|
|6|0.45|63.7149|62.004|59|62|
|6|0.48|75.7119|72.6399|70|72|
|7|0.45|103.2661|99.4735|97|99|
|7|0.48|124.944|124.0729|118|123|

In particular the last historical floor 124 need not be the optimum LP floor. An exploratory discretization here gave about 123.37. The certified gap from ordinary LP is at least five integers even without knowing that optimum.

At d=4, s=0.48 the optimal-angle result for 24 points gives the stronger prior 23 because 0.48 is strictly below 1/2. Our bound improves it by one.

For the four fixed-size tests on the three-sphere I located no prior table of three- or four-point upper bounds at the precise cutoffs. The following are **recalculations**, for a reproducible prior-method comparison at exactly these cosines.

Use the classical Delsarte polynomial family described in the same paper, pp. 232-234. Put f=(t-s)(1+t)^e q(t)^2 and scale by its constant Gegenbauer coefficient. The list gives q in ascending powers, ignoring a common scalar.

In d=4 the zeroth, second and fourth spherical moments are 1, 1/4, 1/8, and odd moments vanish. These give the quotients below. The recurrence in the report checks coefficient nonnegativity.

|N|s|e|q|f(1)/f₀|Classical floor|All-degree LP ≥|Our floor|
|--:|--:|--:|---|--:|--:|--:|--:|
|13|27/100|0|127,208|24455/1771|13|13|12|
|16|9/25|1|25,54|10112/589|17|16|15|
|19|81/200|1|100,243|326536/16517|19|19|18|
|21|89/200|0|12079,51442,43126|23675634/1075031|22|21|20|

The 1/3 bound of 14 below also applies to 27/100. It cannot give 12. The nearest exact prior for s13 is at the smaller cosine 1/4: Boyvalenkov-Kazakov (1995, Example 2b) prove A(4,1/4)≤12, and Cohn-de Laat-Leijenhorst v2, Table 1, list (4,12,1/4) as optimal via four-point bounds.

Neither transfers upward to 27/100. For s21 the nearest located printed value is the second-level LP bound A(4,0.44767)≤22 of Boyvalenkov-Dragnev-Hardin-Saff-Stoyanova (Math. Comp. 2021, arXiv 1906.03062); it is LP-type and therefore also covered by the s21 obstruction.

Bounds at 1/3 cannot be transferred upwards to 9/25. The exact 19-point exclusion applies also at 2/5. The one-sided and line-packing variants require extra hypotheses. The all-degree comparison concerns ordinary positive-type pair polynomials. It does not exclude stronger combinatorial deductions from near equality.

## Historical three- and four-point results

* [Bachoc and Vallentin, JAMS 21 (2008), 909-924, preprint v4, 3 October 2007](https://arxiv.org/pdf/math/0608426), Theorem 4.2 and §5. Their pair condition contains 2b₁₂+b₂₂ and three times the **entire** harmonic sum.

  Table 5.1 for dimensions 3-8 gives LP floors 13,25,46,82,140,240 and SDP floors 12,24,45,78,135,240. The text reports 12.8721 at degree 5 and 24.5797 at degree 7, describes CSDP followed by independent checking and explicitly calls the bounds rigorous.

  Table 5.2 at cosine 1/3 has 9,15,23,35,56,74,99,135 for dimensions 3-10. Table 5.3 for N=13 through 17 has prior angle upper bounds 58.87,58.00,55.84,53.92,52.11 degrees and SDP 58.50,56.58,55.03,53.27,51.69. The numerical example for N=13 uses cosine 0.5225 and value 12.99.

* Two other Bachoc-Vallentin works can cause confusion. [The cap paper, preprint v2, 18 October 2007](https://arxiv.org/pdf/math/0610856), p. 6 Table 1, concerns **one-sided** kissing numbers. Its SDP column for 3-10 is 9,18,33,61,105,183,297,472.

  [The 2009 Petersen code paper](https://arxiv.org/pdf/0708.3947), Theorem 1.1, proves optimality and uniqueness at (4,10,1/6). The unrestricted Tammes table is 5.3 in the first reference.

* [Barg and Musin, Adv. Math. Commun. 1 (2007), 131-149](https://arxiv.org/pdf/math/0606734) give cap projection and LP bounds, with applications to one-sided and ordinary kissing numbers.

  [Cohn, Jiao, Kumar and Torquato, Geom. Topol. 15 (2011), 2235-2273](https://arxiv.org/pdf/1102.5060), Table 1, is a **lower** bound table, with 12,24,40,72,126,240 in dimensions 3-8. Rigidity alone does not prove a global upper bound.

* [Mittelmann and Vallentin, Exp. Math. 19 (2010), preprint v3, 26 June 2009](https://arxiv.org/pdf/0902.1105), Table 1, degree 14 for d=3,4,5,6,7 gives 12.38180947, 24.06628391, 44.99899685, 78.24061272, 134.4488169 followed by ellipses. They describe high precision SDPA-GMP and quadruple precision. I count these as numerical comparisons.

* [Machado and de Oliveira Filho, Math. Comp. 87 (2018), preprint 16 September 2016](https://arxiv.org/pdf/1609.05167), Table 1, degree 16 gives 12.368591, 24.056903, 44.981067, 78.187761, 134.270201.

  The caption and §6 describe rigorous verification via a positive definiteness margin, residual correction and interval arithmetic. Thus 44,78,134 are unsuitable for first-proof claims.

* [Musin, Ann. Math. 168 (2008), 1-32](https://arxiv.org/pdf/math/0309430), Main Theorem, gives 24 in four dimensions by a geometric extension of LP.

  [De Laat, Leijenhorst and de Muinck Keizer, v2, 27 May 2024](https://arxiv.org/pdf/2404.18794), §§5.1-5.2, use the second Lasserre level, involving up to four points. They attain 24 exactly, prove uniqueness and exclude a strictly larger angle for 24 points. The dimension-six feasibility objective 77.85 gives 77.

  [Cohn, de Laat and Leijenhorst, v2, 4 December 2026](https://arxiv.org/pdf/2403.16874), §§1.3,3 and Tables 1-5, develop exact three-point rounding and include the sharp nine-point result on the two-sphere. Conjectural entries are distinguished from proved ones.

* [Tomar, 2026, v2](https://aixiv.online/pdf/2611.00695v2), Table 2, §§5-7 and [data DOI](https://doi.org/10.5281/zenodo.23638108). The four-point certificates have targets 4399/100,7699/100,13299/100, giving 43,76,132.

  These are also the entries in [Cohn's kissing table](https://cohn.mit.edu/kissing-numbers/) at inspection. At cosine 1/3 the paper gives 14,22,34 in dimensions 4-6. Remark 6.1 also reports numerical three-point values 14.9903 and 14.9825 at degrees 12 and 14.

  The paper describes the assumptions of its Lean checks, including kernel positivity. I have not independently verified those files.

* For comparison, [Sardari and Zargar, 2020 preprint](https://arxiv.org/abs/2001.00185) address a sufficiently high dimensional regime. It supplies no small-dimensional record here. A spherical code consisting of antipodal pairs, a projective line code, and a general spherical code do not have interchangeable upper bounds.

## Fixed cardinality on the two-sphere

[Musin and Tarasov, 2012, Theorem 1](https://arxiv.org/pdf/1002.1439) give approximately 57.1367° for 13. [Musin and Tarasov, 2015, Theorem 1](https://arxiv.org/pdf/1410.2536) give approximately 55.67057° for 14. Both use contact graphs. For 12 the classical Fejes Tóth result is also proved directly by the LP argument in this report.

I inspected [Cohn's live table and linked coordinates](https://spherical-codes.org/). Its [archival citation is the MIT data set](https://dspace.mit.edu/handle/1721.1/153543). The cosine column bounds the achieved cosine **from above**. A star indicates the table's optimality classification. A missing star is insufficient evidence of an open problem.

The following table records the actual live rows and the reported angles from the repositories of Cohn, Gómez-Serrano, Kryvonos, Liehr and Taylor. Repository links pin the inspected December 2026 revisions. The 15-23 rows use the same [summary table, December 26](https://github.com/lkryvono/Tammes-15-to-23-Points/tree/510335497711796b2d610eb5f9f680da3a6c30a5).

|N|Live cosine|Star|Reported optimal degrees, truncated|Revision day|
|--:|--:|:--:|--:|--:|
|15|0.592605902926|yes|53.6578501299|26|
|16|0.612294616483|yes|52.2443957527|26|
|17|0.628094415071|yes|51.0903285516|26|
|18|0.648695832224|yes|49.5566547684|26|
|19|0.673116887561|yes|47.6919141087|26|
|20|0.676477138130|yes|47.4310362267|26|
|21|0.699498431067|yes|45.6132231057|26|
|22|0.710306258580|yes|44.7401611671|26|
|23|0.722846984869|yes|43.7099642052|26|
|[25](https://github.com/lkryvono/Tammes-25-Points/tree/1fa7b447f66b588ea9667fb4f401ca88ae95fae0)|0.747398628578|yes|41.634461259|27|
|[26](https://github.com/lkryvono/Tammes-26-Points/tree/c6e5df90c9affa2334b752a5ec970dcdf03f865f)|0.754278177121|yes|41.0376616067|27|
|[27](https://github.com/lkryvono/Tammes-27-Points/tree/3b2f66ec9038aa7f9743019652396dcb71039bb3)|0.758389210777|yes|40.6776006851|26|
|[28](https://github.com/lkryvono/Tammes-28-Points/tree/79eb88c2cadd07db2006552a3c3b3053a2c89a66)|0.773230262338|no|39.3551435688|30|
|[29](https://github.com/lkryvono/Tammes-29-Points/tree/df7d661892996f505991e90479eb4bf80b5f3140)|0.780281415949|yes|38.7136511938|28|
|[30](https://github.com/lkryvono/Tammes-30-Points/tree/de7c13c13bf171b5c8a67d04039638223d64c4fc)|0.781551875095|yes|38.5971159538|26|
|[31](https://github.com/lkryvono/Tammes-31-Points/tree/9067085f99ce6a746b5e85c10e4294c00ffb3ced)|0.791118613299|yes|37.7098291437|27|
|[32](https://github.com/lkryvono/Tammes-32-Points/tree/479f428072ec14d536b4a64c6eacb631631c12f6)|0.793616614872|yes|37.4752139748|26|

For 28, [Leaps in Bounds](https://leapsinbounds.org/constants/tammes-28/) still displayed the Robinson comparison of approximately 40.43039°. The December 30 repository describes a proof of optimality with one movable point and 52 contacts. Its README distinguishes the standalone statement from the theorem with proofs.

The authors estimate 1,825 CPU hours for a build. This record alone warrants excluding N2 here, even before considering the earlier geometric bound.

Other independent 2026 reports linked from the live table include [15](https://doi.org/10.5281/zenodo.23450670), [16](https://doi.org/10.5281/zenodo.23312436), and [17](https://doi.org/10.5281/zenodo.25292169). These are provenance leads, not assumptions in any certificate.

The S³ rows 13,16,21 in the live table have cosines 0.307295653982, 0.387628177123, 0.471380858508. The 20-point cosine 0.434258545911 also serves for 19 by deletion. The lower witnesses supplied here are exact rational reconstructions. They are checked from their own integer data, independently of the displayed decimals.
