/* Exact branch-and-bound search over unions of cosets of a binary kernel.
 * All cosets have even representatives. Translation permits fixing the
 * zero coset. Exit 1 rules out the target in this even coset family only.
 * Exit 2 signals invalid input, a capacity limit, or an allocation failure. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MAX_K = 10, MAX_T = 64, MAX_C = 65000 };
static unsigned reps[MAX_C], kernel[1 << MAX_K], pivot_mask;
static int n, d, nk = 1, count, chunks, t, best = 1, chosen[MAX_T];
static uint64_t *edges, *stack;
static unsigned long long nodes;

static int clique(int depth, int remain) {
    nodes++;
    if (depth > best)
        best = depth;
    if (depth == t)
        return 1;
    uint64_t *set = stack + (size_t)depth * chunks, *next = set + chunks;
    for (int b = 0; b < chunks; b++) {
        while (set[b]) {
            if (depth + remain < t)
                return 0;
            int i = 64 * b + __builtin_ctzll(set[b]);
            chosen[depth] = i;
            set[b] &= set[b] - 1;
            remain--;
            uint64_t *row = edges + (size_t)i * chunks;
            int nnext = 0;
            for (int j = 0; j < chunks; j++) {
                next[j] = set[j] & row[j];
                nnext += __builtin_popcountll(next[j]);
            }
            if (clique(depth + 1, nnext))
                return 1;
        }
    }
    return 0;
}
static int admissible(unsigned x) {
    for (int i = 0; i < nk; i++)
        if (__builtin_popcount(x ^ kernel[i]) < d)
            return 0;
    return 1;
}
int main(int argc, char **argv) {
    if (argc < 5 || argc > MAX_K + 4) {
        fprintf(stderr, "usage: bin_cosets n d number-of-cosets generator-rows...\n");
        return 2;
    }
    n = atoi(argv[1]);
    d = atoi(argv[2]);
    t = atoi(argv[3]);
    if (n < 4 || n > 28 || d < 2 || d > n || (d & 1) || t < 2 || t > MAX_T)
        return 2;
    for (int i = 4; i < argc; i++) {
        unsigned x = (unsigned)strtoul(argv[i], NULL, 10);
        if (x >= (1u << n) || __builtin_parity(x) || !admissible(x))
            return 2;
        unsigned y = x;
        for (int j = 0; j < nk; j++) {
            kernel[nk + j] = x ^ kernel[j];
            if (kernel[nk + j] < y)
                y = kernel[nk + j];
        }
        pivot_mask |= 1u << (31 - __builtin_clz(y));
        nk *= 2;
    }
    unsigned char *valid = calloc((size_t)1 << n, 1);
    if (!valid)
        return 2;
    unsigned mask = ((1u << n) - 1) ^ pivot_mask;
    for (unsigned x = mask; x; x = (x - 1) & mask) {
        if (__builtin_parity(x) || !admissible(x))
            continue;
        valid[x] = 1;
        if (count >= MAX_C) {
            free(valid);
            return 2;
        }
        reps[count++] = x;
    }
    chunks = (count + 63) / 64;
    if (!chunks) {
        free(valid);
        return 1;
    }
    edges = calloc((size_t)count * chunks, sizeof(uint64_t));
    stack = calloc((size_t)(t + 1) * chunks, sizeof(uint64_t));
    if (!edges || !stack)
        return 2;
    for (int i = 0; i < count; i++) {
        stack[chunks + i / 64] |= UINT64_C(1) << (i % 64);
        uint64_t *row = edges + (size_t)i * chunks;
        for (int j = i + 1; j < count; j++) {
            if (valid[reps[i] ^ reps[j]])
                row[j / 64] |= UINT64_C(1) << (j % 64);
        }
    }
    int ok = clique(1, count);
    fprintf(stderr, "cosets=%d nodes=%llu reached=%d target=%d\n", count, nodes, best, t);
    if (ok) {
        printf("{\"family\":\"bin\",\"n\":%d,\"d\":%d,\"size\":%d,\"words\":[", n, d, t * nk);
        for (int i = 0; i < t; i++) {
            unsigned x = i ? reps[chosen[i]] : 0;
            for (int j = 0; j < nk; j++)
                printf("%s%u", (i | j) ? "," : "", x ^ kernel[j]);
        }
        puts("]}");
    }
    free(valid);
    free(edges);
    free(stack);
    return ok ? 0 : 1;
}
