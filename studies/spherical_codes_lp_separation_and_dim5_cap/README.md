# Strict LP separation for spherical codes

This bundle verifies eleven cases where certified three-point bounds are smaller than every ordinary two-point linear programming bound. It also proves that at most 15 neighbors of any point in a code on $S^4$ with maximum inner product $12/25$ can have inner product at least $\sqrt{3}/4$ with that point.

The [manuscript](MANUSCRIPT.md) gives the proofs, exact margins, and replay commands. The [certificates](CERTIFICATES.json) contain the positive masses for the LP obstructions and the matrices for the three-point bounds. Both verifiers reconstruct the inequalities using integers and rational numbers. The scripts require Python 3.10 or later on a POSIX system.

The [receipt](BUNDLE_RECEIPT.json) records the two verifiers' common results, the mutation checks, and the read-only replay. The [manifest](SHA256SUMS.txt) covers the other eight files.
