/* Cyclic pair packing by developing prescribed block types.
   Each row gives point multiplicities on the cyclic tracks of odd length m.
   Pair slots correspond to differences on unordered pairs of tracks.
   Build with cc -O3 -std=c11 -march=native -o orbit orbit.c
   Example: ./orbit 21 14 41 23 32 */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum { MAX_ROWS = 12, MAX_GROUPS = 8, MAX_CANDS = 60000 };
typedef struct {
    uint64_t lo, hi;
    unsigned char x[5];
} Candidate;
static Candidate choices[MAX_ROWS][MAX_CANDS];
static int count[MAX_ROWS], g[MAX_ROWS][5], n, m, r;
static int start[MAX_GROUPS][MAX_GROUPS];
static int fixed_before[MAX_ROWS], ans[MAX_ROWS];
static long long budget = 100000000;
static int slot(int i, int j, int a, int b) {
    int d = (b - a + m) % m;
    if (i == j)
        d = (d < m - d ? d : m - d) - 1;
    return start[i][j] + d;
}
static void fill(int row, int idx, Candidate candidate, int seen) {
    if (idx == 5) {
        if (count[row] >= MAX_CANDS)
            exit(3);
        choices[row][count[row]++] = candidate;
        return;
    }
    int group = g[row][idx];
    int low = idx && g[row][idx - 1] == group ? candidate.x[idx - 1] + 1 : 0;
    bool held = seen & (1 << group);
    /* A fresh track can be translated and each row developed globally. */
    bool anchored = false;
    for (int j = 0; j < idx; j++)
        if (fixed_before[row] & (1 << g[row][j]))
            anchored = true;
    bool free_shift = !held || (!anchored && (fixed_before[row] & (1 << group)));
    int high = free_shift ? 1 : m;
    for (int x = low; x < high; x++) {
        Candidate c = candidate;
        c.x[idx] = x;
        bool ok = true;
        for (int j = 0; j < idx; j++) {
            int k = slot(g[row][j], group, c.x[j], x);
            uint64_t *mask = k < 64 ? &c.lo : &c.hi;
            uint64_t bit = (uint64_t)1 << (k % 64);
            if ((*mask) & bit) {
                ok = false;
                break;
            }
            *mask |= bit;
        }
        if (ok)
            fill(row, idx + 1, c, seen | (1 << group));
    }
}
static bool find(int row, uint64_t lo, uint64_t hi) {
    if (row == r)
        return true;
    int a = 0;
    if (row && memcmp(g[row], g[row - 1], sizeof(g[row])) == 0 &&
        fixed_before[row] == fixed_before[row - 1])
        a = ans[row - 1] + 1;
    for (; a < count[row]; a++) {
        Candidate *p = choices[row] + a;
        if ((p->lo & lo) || (p->hi & hi))
            continue;
        ans[row] = a;
        if (--budget < 0)
            exit(4);
        if (find(row + 1, p->lo | lo, p->hi | hi))
            return true;
    }
    return false;
}
int main(int argc, char **argv) {
    if (argc < 3 || argc > MAX_ROWS + 2)
        return 2;
    n = strlen(argv[2]);
    m = atoi(argv[1]);
    r = argc - 2;
    if (n < 1 || n > MAX_GROUPS || m <= 1 || m % 2 == 0 || m > 63)
        return 2;
    int size = 0;
    for (int i = 0; i < n; i++)
        for (int j = i; j < n; j++) {
            start[i][j] = size;
            size += i == j ? m / 2 : m;
        }
    if (size > 128)
        return 2;
    int seen = 0;
    for (int i = 0; i < r; i++) {
        const char *p = argv[i + 2];
        if (strlen(p) != (size_t)n)
            return 2;
        fixed_before[i] = seen;
        int s = 0;
        for (int j = 0; j < n; j++) {
            if (p[j] < '0' || p[j] > '5')
                return 2;
            for (int h = 0; h < p[j] - '0'; h++) {
                if (s >= 5)
                    return 2;
                g[i][s++] = j;
                seen |= 1 << j;
            }
        }
        if (s != 5)
            return 2;
        fill(i, 0, (Candidate){0}, fixed_before[i]);
    }
    if (!find(0, 0, 0))
        return 1;
    for (int i = 0; i < r; i++) {
        for (int j = 0; j < 5; j++)
            printf("%s%d", j ? " " : "", m * g[i][j] + choices[i][ans[i]].x[j]);
        puts("");
    }
    return 0;
}
