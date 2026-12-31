/* Enumerate the sparse local exchange neighborhood of a constant-weight packing.
 * Input on stdin: n,d,w,m and m decimal masks (space separated).
 * First argument gives maximum number of blockers.
 * Each output row lists the mask and indices of conflicting seed words. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { N = 36, W = 18, L = 300, Q = 12 };
static int n, d, w, m, limit, stride, t;
static uint64_t coord[N][L], seed[L * 64], layers[W + 1][W + 2][L];
static unsigned long hist[Q + 1];

static void visit(int left, int first, uint64_t mask) {
    /* layers[left][j] is the set of words meeting the chosen prefix
       in at least j points. Only layers that can reach t are needed. */
    for (int x = first; x <= n - left; ++x) {
        int a = t - left + 1, b = w - left + 1;
        if (a < 1)
            a = 1;
        if (b > t)
            b = t;
        if (b == t) {
            int cnt = 0;
            for (int z = 0; z < stride; ++z) {
                uint64_t f = layers[left][t][z] | (layers[left][t - 1][z] & coord[x][z]);
                layers[left - 1][t][z] = f;
                cnt += __builtin_popcountll(f);
                if (cnt > limit)
                    break;
            }
            if (cnt > limit)
                continue;
            if (left == 1) {
                uint64_t word = mask | (UINT64_C(1) << x);
                int ids[Q], k = 0;
                for (int z = 0; z < stride; ++z) {
                    uint64_t f = layers[0][t][z];
                    while (f) {
                        ids[k++] = 64 * z + __builtin_ctzll(f);
                        f &= f - 1;
                    }
                }
                if (k == 1 && word == seed[ids[0]])
                    continue;
                ++hist[k];
                printf("%" PRIu64, word);
                for (int i = 0; i < k; ++i)
                    printf(" %d", ids[i]);
                putchar('\n');
                continue;
            }
            --b;
        }
        for (int j = a; j <= b; ++j) {
            for (int z = 0; z < stride; ++z) {
                layers[left - 1][j][z] =
                    layers[left][j][z] | (layers[left][j - 1][z] & coord[x][z]);
            }
        }
        visit(left - 1, x + 1, mask | (UINT64_C(1) << x));
    }
}

int main(int argc, char **argv) {
    if (argc != 2 || sscanf(argv[1], "%d", &limit) != 1 || limit < 0 || limit > Q)
        return 1;
    if (scanf("%d%d%d%d", &n, &d, &w, &m) != 4 || n < 1 || n > N || w < 1 || 2 * w > n || d < 4 ||
        d > 2 * w || d % 2 || m < 1 || m > 64 * L)
        return 2;
    stride = (m + 63) / 64;
    t = w - d / 2 + 1;
    for (int i = 0; i < m; ++i) {
        if (scanf("%" SCNu64, &seed[i]) != 1 || seed[i] >> n || __builtin_popcountll(seed[i]) != w)
            return 3;
        for (int j = 0; j < i; ++j)
            if (__builtin_popcountll(seed[i] ^ seed[j]) < d)
                return 4;
        for (int x = 0; x < n; ++x)
            if (seed[i] >> x & 1)
                coord[x][i / 64] |= UINT64_C(1) << (i % 64);
    }
    for (int l = 0; l <= w; ++l)
        memset(layers[l][0], 255, sizeof layers[l][0]);
    visit(w, 0, 0);
    fprintf(stderr, "A(%d,%d,%d) m=%d:", n, d, w, m);
    for (int i = 0; i <= limit; ++i)
        fprintf(stderr, " %lu", hist[i]);
    fputc('\n', stderr);
    return 0;
}
