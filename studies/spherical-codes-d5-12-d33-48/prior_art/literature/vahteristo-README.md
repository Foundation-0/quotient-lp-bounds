# Three tables of spherical codes

Data for the paper *New spherical codes by tuning an annealing solver* (Ilmari Vahteristo, 2026).

A spherical code is a set of N points on the unit sphere in R^D. Each table holds one code for each of the 29,670 instances with 3 <= D <= 32 and 2D < N <= 1024.

| table | codes |
|---|---|
| `global` | the global table of the paper: one parameter set for all instances, followed by the paper's post-optimization |
| `per_instance` | the per-instance table of the paper: parameters fitted separately for each instance, followed by the same post-optimization |
| `combined` | for each instance, the best code found by any of our runs |

The results of the paper use the global and the per-instance table. The combined table also contains codes from runs that the paper does not describe. The solver and the fitted parameters are at https://github.com/ilmari99/Spherical-code-solver (archived at https://doi.org/10.5281/zenodo.23270597).

## Files

`<table>.zip` contains the folder `<table>/` with one text file per instance, `<N>x<D>.txt`. A file has one point per line and D coordinates per line, separated by commas, as in the coordinate files of Henry Cohn's Table of Spherical Codes (https://spherical-codes.org, https://hdl.handle.net/1721.1/153543), called the public table below. Each coordinate is the shortest decimal that reads back as the same double-precision number.

    import numpy as np
    points = np.loadtxt("per_instance/143x17.txt", delimiter=",")    # shape (143, 17)

`<table>.json` is a list with one object per instance, ordered by D and then by N:

| field | content |
|---|---|
| `N`, `D` | number of points and dimension |
| `file` | the coordinate file inside the zip |
| `cos` | the largest inner product of two different points of the file, computed in double precision |
| `public_cos_2026-08-02` | the cosine of the public table's row for this instance on 2 August 2026, or `null` |
| `public_cos_2026-09-23` | the same on 23 September 2026 |
| `public_attribution_2026-09-23` | the attribution the public table gave for that row on 23 September 2026, or `null` |

The public table does not have a row for every instance, and a field is `null` where it has none. The paper compares such an instance with the table's row of the next larger N in the same D, since removing points from that code gives a code of N points with the same or a smaller largest cosine. It counts a code as an improvement when `cos` is smaller than the table's cosine by more than 10^-12. The values of 2 August 2026 are from the table's plain-text export, which leaves out a row whose cosine equals that of the next larger N; the values of 23 September 2026 are from the table's web page, which lists those rows. The snapshot of 23 September 2026 already contains eight codes that we had submitted to the public table; their attribution names us.

## License

The coordinates and the `cos` values are under the Creative Commons Attribution 4.0 International license. The three `public_` fields are taken from Henry Cohn's Table of Spherical Codes and are not covered by that license.

## Citing

Ilmari Vahteristo, *New spherical codes by tuning an annealing solver*, 2026, and this record (https://doi.org/10.5281/zenodo.23270586).
