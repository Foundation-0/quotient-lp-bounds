# How the stabilizer witnesses were obtained

[The independent verifier](../verify_quantum_codes.py) reads the explicit matrices and minimum logical words in [codes.json](codes.json). All 136 witnesses stand on their own. The [provenance table](provenance.csv) records the construction or data input per row. The [prior-art audit](../prior_art/FINDINGS.md) compares the parameters with earlier results, regardless of which matrix supplies them here.

| Method | Witnesses | Strict improvements over the pinned table |
|---|---:|---:|
| Published matrices from Zenodo | 94 | 94 |
| Published matrices from Omar's repository | 15 | 15 |
| Published finite geometry parameters converted to Pauli generators | 2 | 2 |
| Additive cyclic orbit searches | 6 | 3 |
| Hermitian quasi-twisted search | 1 | 1 |
| Restrictions of a 65-site seed | 4 | 4 |
| Projection of a 17-site seed | 1 | 0 |
| Adding checks or fixed qubits | 13 | 13 |
| **Total** | **136** | **132** |

All 132 strict results have precedents in the audit. The four table ties at (14,3), (17,6), (25,13) and (26,14) are included for comparison with the exclusion certificates. Of the strict results, 78 have length at most 100. There are 74 strict results at distance four, 12 at five, 36 at six and 10 at seven. Of the full 136, 122 are pure and 14 have a nonidentity stabilizer below the distance.

## Search details

All searches here are single-threaded. The retained stabilizer groups have phase-free rows written in the Pauli alphabet. A column of X bits and a column of Z bits at a site are denoted by \(x,z\) respectively. The three single-error syndromes are \(z,x,z+x\). The commutation matrix is the sum of the site matrices \(xz^T+zx^T\).

**Cyclic orbits.** [orbits.c](orbits.c) uses a direct sum of companion matrices over the binary field. The first list in each orbit recipe in the CSV gives the defining polynomials in decimal with the constant term in bit zero. The numbers following that list are orbit lengths. Take seed 1 and the indicated number of draws from the deterministic generator. For each block choose two columns, then advance them together by the companion map. A singleton uses only the fixed subspace. Tests include closure, zero total commutation matrix, full rank, distinct nonzero single-error syndromes and no pair from different sites with a single-error syndrome. The last two conditions rule out all nonidentity normalizer elements of weights 1 to 3. The searches at lengths 19, 20 and 43 give strict improvements. [Dzoba](https://arxiv.org/abs/2610.24025) describes related cyclic methods for 20 and 43. Earlier matrices are credited in the parameter audit.

**Quasi-cyclic and quasi-twisted Hermitian codes.** [hermitian.c](hermitian.c) tests the row space of \([I\mid A\mid B]\) over \(\mathbb F_4=\mathbb F_2[\omega]/(\omega^2+\omega+1)\). Each next row in A or B is a right shift with wrap multiplier 1 or \(\omega\). This shift preserves the Hermitian dot product since both scalars have norm one. Checking row zero against each row therefore checks all rows. Expand the generators using both scalar multipliers 1 and \(\omega\), with \(1,\omega,1+\omega\) represented by X, Z, Y. Hermitian orthogonality implies symplectic commutation by taking the trace. A column dependency of weight at most six splits into two supports of weight at most three. The search tests syndrome collisions and the output matrices are subsequently checked in full.

[Six runs](hermitian.csv) tested 99,851,907 generator pairs, including repetitions. Of these 354,783 passed the Hermitian test. For the selected pure \([[33,11,7]]\), set the block size to 11, the wrap scalar to \(\omega\), and the packed first rows of A and B to 4181119 and 3281127. Bits 0 through 10 encode the coefficients of 1 in coordinate order and bits 11 through 21 those of \(\omega\). The construction reaches the previously published parameter set of [de Messieres](https://doi.org/10.5281/zenodo.23303035). No equivalence test or first-construction claim is implied. Empty seed fields in the run ledger indicate that no matrix was retained from the run.

**Generalized bicycle codes.** [bicycle.c](bicycle.c) searches commuting pairs \([A\ B]\), \([B^T\ A^T]\) of binary circulant blocks. Commutation follows from \(AB=BA\). Swapping and reversing the blocks exchanges the X and Z problems. A mixed logical must have at least one component that is itself a nontrivial logical, so it suffices to search a single binary component in increasing weight, checking membership in the opposite row space. The program considers nonzero circulants up to independent rotations and block exchange, which give equivalent codes by qubit permutations and row rotations. [The 13 runs](bicycle.csv) tested 144,494 pairs of the specified ranks. Each was resolved by weight seven or earlier and none exceeded its table lower endpoint.

**Puncture codes and projections.** A coordinate mask preserves commutation precisely when its weighted sum of site matrices is zero over the binary field. For the 65-site seed from Farhan this equation has nullity 27. [masks.c](masks.c) scans all nonzero combinations in Gray order. The AVX-512 implementation computes eight weights per iteration and is cross-checked against the scalar scan. The retained masks are in the CSV, low bit first. The output rank has to be checked again. When rows are restricted without losing rank, a short nonzero dual word would extend by zeros to one in the original dual, preserving any pure lower bound. The length-37 and length-39 matrices obtained here are pure. The distances themselves also follow by adding a fixed qubit to the published length-36 and length-38 codes.

At length 17 we delete a syndrome direction that no error on at most three sites attains. Take the hyperplane of row combinations annihilating direction 3194, with row zero in the least significant bit. A nonzero error of weight at most three had a nonzero syndrome in the original pure distance-five code. Its syndrome cannot vanish under the projection since it is different from the omitted vector.

**Propagation.** Promoting a logical operator to an independent stabilizer check reduces the logical dimension by one. An operator still logical after promotion must also have been logical before. A direct sum with fixed qubits, each stabilized by a single Z, preserves the distance because every normalizer action on those sites can be removed by stabilizers. Each row marked `chain` lists the parent, the number of promoted logicals and the number of frozen qubits. Every output includes a separate exact logical witness.

**Exact distance.** [build.py](build.py) uses a meet-in-the-middle check. For \(a=\lfloor(d-1)/2\rfloor\), store a representative word for every syndrome through weight a. Check that every collision there, and every match against errors of weight \(d-1-a\) when that is larger, differs by a stabilizer. This covers every nonzero error of weight below d by splitting its support into two parts. The same search one level higher supplies a weight-d word in the normalizer outside the stabilizer. The main verifier reconstructs its own check using syndromes and quotient classes.

## Data sources, rights and changes

The numeric Zenodo data are credited below under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). The CSV gives the archive identifier and member name, or identifies the parent of a derived witness. We converted binary matrices to Pauli strings, applied the stated restrictions and propagation where indicated, recomputed minimum logical words and changed formatting. The original authors give no warranty and no endorsement is implied.

- Copyright © 2026 Mohamed Farhan S., [New optimal pure stabilizer codes of minimum distance 4](https://doi.org/10.5281/zenodo.23295497). This also supplies the 28- and 65-site inputs used in several of Johnson's constructions.
- Copyright © 2026 Michel de Messieres, [Qubit stabilizer codes improving lower bounds in M. Grassl's code table, version 1](https://doi.org/10.5281/zenodo.23303035) and [version 2](https://doi.org/10.5281/zenodo.23481970).
- Copyright © 2026 Steven Joseph Johnson, [22 qubit stabilizer codes](https://doi.org/10.5281/zenodo.25748558) and [52 binary stabilizer codes of distance four from line replacements](https://doi.org/10.5281/zenodo.25751214). The latter includes transformations of Farhan's matrices by selection, replacement and affine lifts.
- Omar's [stabilizer code records](https://github.com/omar7550/stabilizer-codetables-records/tree/38d6e9a304241244423bc8a62b02c0ba02d8cec0/q2/data) are separately covered by [the included MIT license](LICENSE-Omar). The CSV keys `omar.txt`, `omar9.txt`, `omar10.txt` refer to the three `records.json` files for phases 7, 9 and 10. Each GF(4) basis is expanded over the binary field as above.
- [cap36.txt](cap36.txt) and [cap38.txt](cap38.txt) are finite-field coordinate data from Daniele Bartoli, Stefano Marcugini and Fernanda Pambianco, [New quantum caps in PG(4,4)](https://arxiv.org/abs/0905.1059), sections 4.3.9 (cap 1) and 4.3.10. We expand the five quaternary rows to ten binary generators.

## Optional producer replay

From the project root, with Python 3 and a C11 compiler supporting GCC builtins, use the following commands. Only the first Python command requires network access. The downloaded archives remain in a temporary directory outside the project, and only matrix members are read. [Source URLs and fetch hashes](../prior_art/receipts.csv) are included. All eight input files are checked against the producer's own SHA-256 pins.

```sh
inputs=$(mktemp -d)
python -B construction/get_inputs.py "$inputs"
python -I -B construction/build.py "$inputs"
```

The independent offline checker needs neither these inputs nor a compiler.
