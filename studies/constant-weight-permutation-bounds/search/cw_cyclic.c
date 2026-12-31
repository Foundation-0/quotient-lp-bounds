/* Find a full-length cyclic orbit with a bounded intersection.
 * The ordered differences with residue r count |B intersect (B+r)|.
 * Input: command line n d w. Output: n d w m and m decimal words.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int n, w, d, points[36], freq[36];

static int extend(int depth, int start, uint64_t mask) {
    if (depth == w) {
        uint64_t limit = (UINT64_C(1) << n) - 1;
        printf("%d %d %d %d", n, d, w, n);
        for (int i = 0; i < n; ++i) {
            printf(" %" PRIu64, mask);
            mask = ((mask << 1) & limit) | (mask >> (n - 1));
        }
        putchar('\n');
        return 1;
    }
    for (int i = start; i <= n - w + depth; ++i) {
        int ok = 1;
        for (int j = 0; j < depth; ++j) {
            int r = i - points[j];
            ++freq[r];
            ++freq[n - r];
            if (freq[r] > w - d / 2)
                ok = 0;
        }
        points[depth] = i;
        if (ok && extend(depth + 1, i + 1, mask | (UINT64_C(1) << i)))
            return 1;
        for (int j = 0; j < depth; ++j) {
            int r = i - points[j];
            --freq[r];
            --freq[n - r];
        }
    }
    return 0;
}
int main(int argc, char **argv) {
    if (argc != 4)
        return 1;
    n = atoi(argv[1]);
    d = atoi(argv[2]);
    w = atoi(argv[3]);
    if (n < 2 || n > 36 || w < 1 || 2 * w > n || d < 2 || d % 2 || d > 2 * w)
        return 1;
    return extend(1, 1, 1) ? 0 : 2;
}
