/* CPU-only search for independent sets in neighborhoods of an even binary
 * code. Each vertex is a potential codeword. The fixed-size walk minimizes
 * the number of conflicting pairs and uses short tabu tenures on reinsertion.
 * Input consists of decimal codewords in whitespace-separated form. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MAX_WORDS = 1024, MAX_VERTICES = 100000 };
static uint64_t state = 19;
static uint64_t rand64(void) {
    state ^= state << 13;
    state ^= state >> 7;
    return state ^= state << 17;
}
static unsigned vertex[MAX_VERTICES];
static int degree[MAX_VERTICES], tabu[MAX_VERTICES], in_set[MAX_VERTICES];
static unsigned char *adj;
static int size;
static int dist(unsigned x, unsigned y) { return __builtin_popcount(x ^ y); }

static void update(int i, int sign) {
    in_set[i] = sign > 0;
    unsigned char *row = adj + (size_t)i * size;
    for (int j = 0; j < size; j++)
        degree[j] += sign * row[j];
}
static void emit(int n, int d, const int *set, int m) {
    printf("{\"family\":\"bin\",\"n\":%d,\"d\":%d,\"size\":%d,\"words\":[", n, d, m);
    for (int i = 0; i < m; i++)
        printf("%s%u", i ? "," : "", vertex[set[i]]);
    puts("]}");
}

int main(int argc, char **argv) {
    if (argc != 7) {
        fprintf(stderr,
                "usage: bin_trade length distance neighborhood target steps seed < words\n");
        return 2;
    }
    int n = atoi(argv[1]), d = atoi(argv[2]), k = atoi(argv[3]);
    int target = atoi(argv[4]), steps = atoi(argv[5]);
    state = strtoull(argv[6], NULL, 10);
    if (n < 4 || n > 28 || d < 2 || d > n || (d & 1) || k < 1 || target < 2 || target > MAX_WORDS ||
        steps < 1 || steps > 1000000000 || !state)
        return 2;
    while (size < MAX_WORDS && scanf("%u", &vertex[size]) == 1) {
        if (vertex[size] >= (1u << n) || __builtin_parity(vertex[size]))
            return 2;
        for (int j = 0; j < size; j++)
            if (dist(vertex[j], vertex[size]) < d)
                return 2;
        size++;
    }
    int m = size;
    if (!m || m > target)
        return 2;
    for (unsigned y = 0; y < (1u << (n - 1)); y++) {
        unsigned x = 2 * y + __builtin_parity(y);
        int conflicts = 0;
        for (int i = 0; i < m; i++)
            conflicts += dist(x, vertex[i]) < d;
        if (conflicts > k)
            continue;
        int seen = 0;
        for (int i = 0; i < m; i++)
            seen |= x == vertex[i];
        if (seen)
            continue;
        if (size == MAX_VERTICES)
            return 2;
        vertex[size++] = x;
    }
    fprintf(stderr, "seed %d vertices %d\n", m, size);
    if (size < target)
        return 2;
    adj = malloc((size_t)size * size);
    if (!adj)
        return 2;
    for (int i = 0; i < size; i++) {
        unsigned char *row = adj + (size_t)i * size;
        for (int j = 0; j < size; j++)
            row[j] = dist(vertex[i], vertex[j]) < d;
        row[i] = 0;
    }
    int set[MAX_WORDS], best = target * target;
    for (int step = 1; step <= steps; step++) {
        if (step % 3000 == 1) {
            memset(in_set, 0, sizeof in_set);
            memset(degree, 0, sizeof degree);
            memset(tabu, 0, sizeof tabu);
            for (int i = 0; i < target; i++) {
                int j = i;
                if (i >= m)
                    do {
                        j = m + (int)(rand64() % (size - m));
                    } while (in_set[j]);
                set[i] = j;
                update(j, 1);
            }
        }
        int total = 0;
        for (int i = 0; i < target; i++)
            total += degree[set[i]];
        if (total < best) {
            best = total;
            fprintf(stderr, "step %d conflicts %d\n", step, total / 2);
        }
        if (total == 0) {
            emit(n, d, set, target);
            free(adj);
            return 0;
        }
        int ticket = (int)(rand64() % total), index = 0;
        while ((ticket -= degree[set[index]]) >= 0)
            index++;
        int old = set[index];
        update(old, -1);
        tabu[old] = step + 3 + (int)(rand64() % 12);
        int best_score = target + 1, chosen = -1, ties = 0;
        for (int j = 0; j < size; j++) {
            if (in_set[j] || degree[j] > best_score || tabu[j] > step)
                continue;
            if (degree[j] < best_score) {
                ties = 0;
                best_score = degree[j];
            }
            if (rand64() % (++ties) == 0)
                chosen = j;
        }
        if (chosen < 0)
            chosen = old;
        set[index] = chosen;
        update(chosen, 1);
    }
    free(adj);
    return 1;
}
