# CPU search and exact replay

The frozen direction files are inputs to [build.py](../build.py). The independent [verifier](../verify_spherical.py) reads the exported integers. Changing compiler, BLAS or optimizer versions can change a numerical trajectory. The [offline rebuild](../replay.sh) uses saved decimal directions as exact rationals and does not depend on that trajectory. No GPU was used.

## Low dimensions

[fetch.py](../prior_art/fetch.py), [refine.py](refine.py) and [contact.c](contact.c) adapt the earlier low-dimensional search. The table scope, specialization, seed order and worker distribution were changed. The numerical sweep uses a normalized starting matrix and a scaled displacement for every row. At each stage the C11 routine preselects pairs near the current cap and accumulates a squared loss on positive violations of

$$
(x_i+h z_i)\cdot(x_j+h z_j)\le t\,\|x_i+h z_i\|\,\|x_j+h z_j\|.
$$

The loss scales residuals by $1/h$. Candidate scoring uses the entire numerical Gram matrix. Sparse selection can miss a contact. Only the independent exact comparison after stereographic rounding is evidence.

The [trial ledger](trials.csv) records 2,830 numerical optimization stages in the initial sweep and four retry groups. The [seed inventory](../prior_art/seeds/sources.tsv) gives UTC, HTTP response date, SHA-256, filename and URL. The sweep includes 1,558 non-polynomial files from the first snapshot, prioritizing Crawford through 460 points and other credits through 180. Five extra files in dimension 11 were fetched for deletion comparisons. The [credit list](../prior_art/credits.csv) maps successful searches to public starting files. The [rejection log](rejected.csv) lists the hashes of 24 superseded directions and four unsuccessful high-dimensional projections. These are excluded from the results.

For numerical exploration use a **separate copy** of the search inputs because the driver writes to its working directory. The original run used Python 3.14.8, NumPy 2.6.0 and SciPy 1.18.1. From the copy's study root, the following commands illustrate the first sweep. The three numeric parameters give iteration limit, initial target decrease and maximum number of stages.

```bash
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
sh search/compile.sh
python3 -B search/refine.py 1800 1.15e-12 6 all 0 1
```

The original search split the inventory over six workers, replacing the final two arguments with the zero-based worker number and 6. Eight final files in [tail](keys/tail) were processed separately with the same parameters. The last five comparison seeds were collected for the deletion branch. Retries used the fixed key lists below in place of `all 0 1`. Multiple workers processed disjoint parts of each list.

| List in keys | Iterations | Initial decrease | Stages |
|---|---:|---:|---:|
| deep0, deep1, deep2 | 17000 | 1.006e-12 | 5 |
| second | 10500 | 1.004e-12 | 2 |
| third | 12800 | 1.004e-12 | 2 |
| fourth | 11600 | 1.002e-12 | 2 |

[polish.py](polish.py) takes space-separated keys from [the polishing list](keys/polish). It adapts the decrease to the achieved improvement. [delete.py](delete.py) removes a point with large total near-contact weight, then optimizes the remaining directions. Its successive starting and stopping size pairs in dimension 11 were 321 to 317, 326 to 324 and 317 to 310. The two branches stopped when 324 and 315 failed to clear the incumbent. For 325 the incumbent is the value at 326.

A final check found that five of the initial dimension-7 gains had been superseded. Further trials from the returned coordinates at 388, 395, 398, 399 and 404 points, including a contact band of 0.0025, did not clear the new ceilings. They are excluded.

## Higher dimensions

[extend.py](extend.py) takes one of 80, 98, 128 and 160 as its argument. Each step begins at a signed pole extension with perturbed heights and applies an all-pairs hinge loss. At dimension 33 the extension from 98 did not improve its starting value. The algorithm used the unchanged pole extension as the next start.

[geometry.py](geometry.py) constructs the controls and recovers a 48-coordinate integer configuration from the graph of signs of the 52-dimensional seed. The [projection driver](project.py) takes a list of target dimensions. It truncates the integer directions and adds a small perturbation before normalizing, avoiding zero rows. It then optimizes all pairs. The archived results cover 37 through 47. The [orbit search](../lifts/README.md) is separate and replays from exact inputs.
