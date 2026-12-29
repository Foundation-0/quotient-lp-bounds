# Public-coordinate searches

All numerical scores here are heuristic. The [verified ledger](../comparisons.csv) uses exact unit vectors reconstructed from saved decimal directions. The independent verifier needs neither NumPy nor the C library.

## Search objective

For a public unit row $x_i$ and scale $h$, write $y_i=x_i+h z_i$ and let $a$ be the target cosine. [contact.c](contact.c) computes the loss and gradient for [L-BFGS-B](refine.py) on pairs with initial excess greater than $-\max(2\cdot10^{-7},5\cdot10^4h)$. The loss on a pair is

$$
\frac12\left(\frac{[y_i\cdot y_j-a\|y_i\|\|y_j\|]_+}{h}\right)^2.
$$

Following the Wave 1 contact calculation, the C11 implementation accumulates initial residuals in extended precision. Changes in the dot product are evaluated by expansion. The change from a unit norm, divided by $h$, is computed using $(2x_i\cdot z_i+h\|z_i\|^2)/(1+\|y_i\|)$ to limit cancellation. The initial unit normalization is numerical. The fast objective can miss pairs outside its band and can be misleading at large steps. A trial must pass a dense numerical maximum check to be saved. Its exact certificate then checks every pair from scratch.

* The initial pass tried each of the [1,191 pinned seeds](../prior_art/coordinate_credits.csv) once. The [sweep](sweep.log) began as the downloads arrived. The [remaining 236](final.log) ran separately with the same settings. The first target was the public ceiling less $1.45\cdot 10^{-12}$, with up to five stages and a factor of eight between stages.
* [Deep 1](deep1.log), [2](deep2.log), [3](deep3.log) and [4](deep4.log) revisited promising residuals with 5,600 to 15,100 iterations. The recorded key lists define the samples. These first and deeper logs give dimension-size, zero-based stage, target drop, measured drop, final objective, iteration count, contact count and elapsed seconds.
* [Continuation](advance.log) and [further deletions](deletions.log) used the best saved rows. At a gap in the public table, remove the point with largest sum of $[1+(g_{ij}-g_{\max})/10^{-8}]_+$ over neighbors and optimize again. The logs list one-based row numbers for each deletion. These stages give step size, cumulative drop, objective, iterations and contact count after the stage index.
* At 32 dimensions and 178 points the reduced problem allowed much larger motions. [Dense refinement](dense.py) used normalized rows $u_i=y_i/\|y_i\|$ and loss $\sum_{i<j}[u_i\cdot u_j-a]_+^2/(2h^2)$. The [log](dense.log) gives candidate drops from the 179-point benchmark, including rejected trials. [Another deletion](descend.py) used bandwidth $10^{-6}$ to weight neighbors. It [improved 177 points](descend.log) against that explicit row. The 176-point attempt failed, so the separate same-size refinement remains in the ledger.

## Optional replay

Run [replay_highlights.sh](replay_highlights.sh) from the study root with a Python environment containing NumPy and SciPy. It uses a temporary directory, checks all eight algebraic direction files, and checks the complete 179 → 178 → 177 sequence in dimension 32. See the [recorded output](../receipts/highlights.txt).

The original environment used Python 3.14.8, NumPy 2.6.0, SciPy 1.18.1 and a C11 compiler on an Intel Core i9-11900H. Numerical trajectories can differ with compiler, hardware or libraries. To run the full search, use a scratch copy with empty `search/out/` and `search/from179/` directories. From its root run the following commands sequentially. The supplied key lists capture the actual selection even where early stages overlapped in time.

```bash
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
bash search/compile.sh
python -B search/refine.py 1300 1.45e-12 5 search/sweep.keys
python -B search/refine.py 1300 1.45e-12 5 search/final.keys
python -B search/refine.py 5600 1.06e-12 2 search/deep1.keys
python -B search/refine.py 6600 1.08e-12 1 search/deep2.keys
python -B search/refine.py 5500 1.1e-12 1 search/deep3.keys
python -B search/refine.py 15100 1.035e-12 1 search/deep4.keys
python -B search/advance.py search/advance.keys
python -B search/advance.py search/deletions.keys
python -B search/dense.py
python -B search/descend.py
```

The shared library uses one global contact buffer. Use one solve at a time within a process. The [builder](../build_codes.py) and [offline replay](../replay.sh) use only the archived output, bypassing all numerical dependencies.
