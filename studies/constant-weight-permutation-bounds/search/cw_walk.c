/* Deterministic tabu/plateau search on the induced edit graph. The seed
 * and the masks from cw_exchange.c are recomputed as a distance graph.
 * Usage: cw_walk seed.inp candidate.cand max_blockers steps seed_number.
 */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { CAP = 40000, K = 3 };
typedef struct {
    uint64_t word;
    int *neighbors, deg, alloc, count, sum, slot;
    unsigned avoid;
    bool chosen;
} vertex;
static vertex graph[CAP];
static int bag[K + 1][CAP], card[K + 1], m, total, count, best, n, d, w;
static uint64_t rng;

static uint32_t rnd(void) {
    rng ^= rng << 13;
    rng ^= rng >> 7;
    rng ^= rng << 17;
    return (uint32_t)(rng >> 16);
}

static void add_edge(int i, int j) {
    vertex *v = graph + i;
    if (v->deg == v->alloc) {
        v->alloc = 2 * v->alloc + 8;
        int *p = realloc(v->neighbors, sizeof *p * v->alloc);
        if (!p)
            exit(5);
        v->neighbors = p;
    }
    v->neighbors[v->deg++] = j;
}

static void enqueue(int i) {
    vertex *v = graph + i;
    if (v->count > K || v->chosen)
        return;
    int k = v->count;
    v->slot = card[k]++;
    bag[k][v->slot] = i;
}
static void dequeue(int i) {
    vertex *v = graph + i;
    if (v->count > K || v->chosen)
        return;
    int k = v->count, j = bag[k][--card[k]];
    graph[j].slot = v->slot;
    bag[k][v->slot] = j;
}
static void toggle(int i) {
    vertex *v = graph + i;
    int delta = v->chosen ? -1 : 1;
    if (delta > 0 && v->count)
        exit(4);
    dequeue(i);
    v->chosen = !v->chosen;
    count += delta;
    enqueue(i);
    for (int k = 0; k < v->deg; ++k) {
        int j = v->neighbors[k];
        dequeue(j);
        graph[j].count += delta;
        graph[j].sum ^= i;
        enqueue(j);
    }
}
static void output(unsigned step) {
    best = count;
    printf("%d %d %d %d", n, d, w, best);
    for (int i = 0; i < total; ++i)
        if (graph[i].chosen)
            printf(" %" PRIu64, graph[i].word);
    putchar('\n');
    fflush(stdout);
    fprintf(stderr, "A(%d,%d,%d) %d -> %d step %u\n", n, d, w, m, count, step);
}
static void search(unsigned steps) {
    for (int i = 0; i < total; ++i)
        enqueue(i);
    for (int i = 0; i < m; ++i)
        toggle(i);
    best = m;
    for (unsigned step = 1; step <= steps; ++step) {
        while (card[0])
            toggle(bag[0][rnd() % card[0]]);
        if (count > best)
            output(step);
        unsigned r = rnd() % 100;
        int k = (r < 85 || count < best - 1) ? 1 : (r < 99 ? 2 : 3);
        if (card[k] == 0) {
            for (k = 1; k <= K; ++k)
                if (card[k])
                    break;
            if (k > K)
                return;
        }
        int j = 0;
        for (int q = 0; q < 10; ++q) {
            j = bag[k][rnd() % card[k]];
            if (graph[j].avoid <= step)
                break;
        }
        if (k == 1) {
            int i = graph[j].sum;
            graph[i].avoid = step + 10;
            toggle(i);
        } else {
            vertex *v = graph + j;
            for (int z = 0; z < v->deg; ++z) {
                int i = v->neighbors[z];
                if (graph[i].chosen) {
                    graph[i].avoid = step + 10;
                    toggle(i);
                }
            }
        }
        toggle(j);
        if (step % 5000 == 0 && best == m) {
            for (int i = m; i < total; ++i)
                if (graph[i].chosen)
                    toggle(i);
            for (int i = 0; i < m; ++i)
                if (!graph[i].chosen)
                    toggle(i);
        }
    }
}
int main(int argc, char **argv) {
    if (argc != 6)
        return 1;
    FILE *input = fopen(argv[1], "r"), *cand = fopen(argv[2], "r");
    if (!input || !cand)
        return 2;
    int limit = atoi(argv[3]);
    unsigned steps = (unsigned)strtoul(argv[4], NULL, 10);
    rng = strtoull(argv[5], NULL, 10);
    if (fscanf(input, "%d%d%d%d", &n, &d, &w, &m) != 4 || m < 1 || m > CAP || n < 1 || n > 36 ||
        d < 4 || d > n || w < 1 || 2 * w > n)
        return 2;
    for (int i = 0; i < m; ++i)
        if (fscanf(input, "%" SCNu64, &graph[i].word) != 1)
            return 3;
    total = m;
    char line[300];
    while (fgets(line, sizeof line, cand)) {
        int q = 0;
        for (char *p = line; *p; ++p)
            if (*p == ' ')
                ++q;
        if (q > limit)
            continue;
        if (total == CAP)
            return 6;
        graph[total++].word = strtoull(line, NULL, 10);
    }
    fclose(input);
    fclose(cand);
    for (int i = 0; i < total; ++i) {
        uint64_t x = graph[i].word;
        if (x >> n || __builtin_popcountll(x) != w)
            return 3;
        for (int j = 0; j < i; ++j)
            if (__builtin_popcountll(x ^ graph[j].word) < d) {
                add_edge(i, j);
                add_edge(j, i);
            }
    }
    search(steps);
    return 0;
}
