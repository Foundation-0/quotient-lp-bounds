/* Weighted partial Johnson graph coloring. Usage:
 * cw_colors input iterations frozen_colors seed
 * input = no. colors, no. vertices, color scores, (word,color) pairs.
 * Color -1 means unassigned. The objective is the size of a product
 * with the indicated fixed color classes on the other block.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum { M = 4096, C = 24 };
static int v[M], c[M], start[M], bestc[M], n, k, val[C], deg[M], nbr[M][96];
static int mark[M][C], cnt[M][C], openlist[M], opos[M], size, score, best;
static uint64_t s;
static unsigned rnd(void) {
    s ^= s << 13;
    s ^= s >> 7;
    s ^= s << 17;
    return (unsigned)(s >> 16);
}
static void drop(int x) {
    int y = c[x];
    if (!y)
        return;
    for (int i = 0; i < deg[x]; ++i)
        --cnt[nbr[x][i]][y];
    c[x] = 0;
    opos[x] = size;
    openlist[size++] = x;
    score -= val[y];
}
static void put(int x, int y) {
    if (c[x] || cnt[x][y] || !y)
        exit(4);
    for (int i = 0; i < deg[x]; ++i)
        ++cnt[nbr[x][i]][y];
    int z = openlist[--size];
    opos[z] = opos[x];
    openlist[opos[x]] = z;
    c[x] = y;
    score += val[y];
}
static void reset(const int *q) {
    memset(cnt, 0, sizeof cnt);
    memset(mark, 0, sizeof mark);
    size = n;
    score = 0;
    for (int i = 0; i < n; ++i) {
        openlist[i] = opos[i] = i;
        c[i] = 0;
    }
    for (int i = 0; i < n; ++i)
        if (q[i])
            put(i, q[i]);
}
static void run(int steps, int freeze) {
    reset(start);
    best = score;
    memcpy(bestc, c, sizeof c);
    int round = 0;
    for (int t = 1; t <= steps; ++t) {
        if (t % 30000 == 0) {
            ++round;
            reset((round % 3) ? bestc : start);
        }
        int x = -1, y = -1, top = -99999;
        unsigned ties = 0;
        if (rnd() % 100 < 13 || !size) {
            for (int j = 0; j < 16; ++j) {
                int a = (int)(rnd() % (unsigned)n);
                if (c[a] <= freeze)
                    continue;
                for (int b = freeze + 1; b <= k; ++b)
                    if (b != c[a] && !cnt[a][b] && mark[a][b] <= t) {
                        int delta = val[b] - val[c[a]];
                        if (delta > top || (delta == top && rnd() % ++ties == 0)) {
                            if (delta > top)
                                ties = 1;
                            top = delta;
                            x = a;
                            y = b;
                        }
                    }
            }
        }
        if (x < 0) {
            for (int h = 0; h < size; ++h) {
                int a = openlist[h];
                for (int b = freeze + 1; b <= k; ++b) {
                    int delta = val[b] * (1 - cnt[a][b]);
                    if (mark[a][b] > t && score + delta <= best)
                        continue;
                    if (delta > top || (delta == top && rnd() % ++ties == 0)) {
                        if (delta > top)
                            ties = 1;
                        top = delta;
                        x = a;
                        y = b;
                    }
                }
            }
        }
        if (x < 0 || (top <= 0 && rnd() % 1000 < 12)) {
            x = (int)(rnd() % (unsigned)n);
            if (c[x] && c[x] <= freeze)
                continue;
            y = freeze + 1 + (int)(rnd() % (unsigned)(k - freeze));
        }
        if (c[x]) {
            mark[x][c[x]] = t + 3 + (int)(rnd() % 10);
            drop(x);
        }
        if (cnt[x][y])
            for (int j = 0; j < deg[x]; ++j) {
                int z = nbr[x][j];
                if (c[z] == y) {
                    mark[z][y] = t + 4 + (int)(rnd() % 25);
                    drop(z);
                }
            }
        put(x, y);
        if (score > best) {
            best = score;
            memcpy(bestc, c, sizeof c);
            fprintf(stderr, "score %d step %d\n", score, t);
            printf("%d", score);
            for (int i = 0; i < n; ++i)
                printf(" %d:%d", v[i], c[i] - 1);
            putchar('\n');
            fflush(stdout);
        }
    }
}
int main(int argc, char **argv) {
    if (argc != 5)
        return 1;
    FILE *f = fopen(argv[1], "r");
    if (!f || fscanf(f, "%d%d", &k, &n) != 2 || k < 1 || k >= C || n < 1 || n > M)
        return 2;
    for (int i = 1; i <= k; ++i)
        if (fscanf(f, "%d", &val[i]) != 1)
            return 2;
    for (int i = 0; i < n; ++i) {
        int a;
        if (fscanf(f, "%d%d", &v[i], &a) != 2 || a >= k || a < -1)
            return 2;
        start[i] = a + 1;
        for (int j = 0; j < i; ++j)
            if (__builtin_popcount((unsigned)(v[i] ^ v[j])) == 2) {
                if (deg[i] >= 96 || deg[j] >= 96)
                    return 3;
                nbr[i][deg[i]++] = j;
                nbr[j][deg[j]++] = i;
            }
    }
    fclose(f);
    s = strtoull(argv[4], NULL, 10);
    int freeze = atoi(argv[3]);
    if (freeze < 0 || freeze >= k)
        return 4;
    run(atoi(argv[2]), freeze);
    return 0;
}
