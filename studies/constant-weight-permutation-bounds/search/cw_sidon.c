/* Bose-Chowla classes at n=29. A[i] = log_{4+u}(i+u)
 * in F_29[u]/(u^2-2). Check Sidon sums directly and enumerate
 * candidate extensions conflicting with at most k seed words.
 * Usage: cw_sidon w residue k. Rows: k word blocker_masks...
 * The seed words are marked with k = -1.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int a[29] = {615, 546, 321, 800, 1,   148, 34,  367, 698, 25,  829, 597, 583, 618, 704,
                          676, 702, 527, 93,  101, 305, 502, 143, 566, 512, 449, 100, 489, 294};
static uint32_t sums[1680], diffs[840][2], add[840][29][29];
static int wh[65536];
int main(int argc, char **argv) {
    if (argc != 4)
        return 1;
    int w = atoi(argv[1]), goal = atoi(argv[2]), k = atoi(argv[3]);
    if (w < 3 || w > 14 || goal < 0 || goal >= 840 || k < 0 || k > 8)
        return 2;
    for (int i = 0; i < 29; ++i)
        for (int j = 0; j < 29; ++j)
            if (i != j) {
                int h = (a[j] - a[i] + 840) % 840;
                if (diffs[h][0] || !h)
                    return 3;
                diffs[h][0] = 1u << i;
                diffs[h][1] = 1u << j;
                if (i < j) {
                    int s = (a[i] + a[j]) % 840;
                    if (sums[s])
                        return 3;
                    sums[s] = sums[s + 840] = (1u << i) | (1u << j);
                }
            }
    for (int r = 0; r < 840; ++r)
        for (int i = 0; i < 29; ++i)
            for (int j = i + 1; j < 29; ++j)
                add[r][i][j] = sums[r + (a[i] + a[j]) % 840];
    for (int i = 1; i < 32768; ++i) {
        int p = __builtin_ctz((unsigned)i);
        wh[i] = wh[i & (i - 1)] + a[p];
        if (i < 16384)
            wh[i + 32768] = wh[(i & (i - 1)) + 32768] + a[15 + p];
    }
    int hist[10] = {0};
    for (uint32_t x = (1u << w) - 1; x < (1u << 29);) {
        int r = (goal + 24360 - wh[x & 32767] - wh[32768 + (x >> 15)]) % 840;
        int cnt = 0;
        uint32_t ids[9];
        if (r == 0)
            cnt = -1;
        else {
            if ((x & diffs[r][0]) && !(x & diffs[r][1]))
                ids[cnt++] = x ^ diffs[r][0] ^ diffs[r][1];
            for (uint32_t left = x; left && cnt <= k; left &= left - 1) {
                int i = __builtin_ctz(left);
                const uint32_t *v = add[r][i];
                for (uint32_t right = left & (left - 1); right; right &= right - 1) {
                    int j = __builtin_ctz(right);
                    if (v[j] && !(x & v[j])) {
                        ids[cnt++] = x ^ (1u << i) ^ (1u << j) ^ v[j];
                        if (cnt > k)
                            break;
                    }
                }
            }
        }
        if (cnt <= k) {
            ++hist[cnt + 1];
            printf("%d %" PRIu32, cnt, x);
            for (int j = 0; j < cnt; ++j)
                printf(" %" PRIu32, ids[j]);
            putchar('\n');
        }
        uint32_t b = x & -x, y = x + b;
        x = y | (((y ^ x) >> 2) / b);
    }
    fprintf(stderr, "(%d,%d)", w, goal);
    for (int i = 0; i <= k + 1; ++i)
        fprintf(stderr, " %d", hist[i]);
    fputc('\n', stderr);
    return 0;
}
