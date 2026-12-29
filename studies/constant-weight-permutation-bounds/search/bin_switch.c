/* Start in the extended [16,11,4] Hamming code with a
 * Nordstrom-Robinson core and a collection of extra
 * words at pairwise distances >= 6. Each core word at distance 4 from some
 * extra must move in one of the other coordinates and acquire parity 1.
 * Use a tabu walk for the simultaneous shifts. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum { N = 256, MAX_E = 16, MASK = 65535 };
static unsigned core[N], extra[MAX_E], active[N], delta[N][N], solutions[N];
static unsigned long long calls, budget;
static int nactive;
static unsigned prior[N], state = 17442007;
static int global_best = N, current_case;
static unsigned rng(void) {
    state ^= state << 13;
    state ^= state >> 17;
    return state ^= state << 5;
}
static int count_errors[N][16], neighbor[N][N], nneighbor[N];
static unsigned one(unsigned m) {
    unsigned r = rng() % __builtin_popcount(m);
    while (r--)
        m &= m - 1;
    return m & -m;
}
/* A distance-six pair is spoiled precisely when the two labels are
 * distinct coordinates in its difference set. Update all marginal costs. */
static void adjust(int i, unsigned a, unsigned b) {
    for (int t = 0; t < nneighbor[i]; t++) {
        int j = neighbor[i][t];
        unsigned diff = delta[i][j];
        int k = !!(diff & b) - !!(diff & a);
        if (k) {
            for (unsigned mask = diff; mask; mask &= mask - 1) {
                count_errors[j][__builtin_ctz(mask)] += k;
            }
        }
        if (diff & b)
            count_errors[j][__builtin_ctz(b)]--;
        if (diff & a)
            count_errors[j][__builtin_ctz(a)]++;
    }
}
static int solve(const unsigned *dom) {
    unsigned val[N], tabu[N][16];
    for (int i = 0; i < nactive; i++) {
        nneighbor[i] = 0;
        for (int j = 0; j < nactive; j++)
            if (delta[i][j])
                neighbor[i][nneighbor[i]++] = j;
    }
    int total = 0;
    for (calls = 0; calls < budget; calls++) {
        if (calls % 5000 == 0) {
            memset(tabu, 0, sizeof tabu);
            memset(count_errors, 0, sizeof count_errors);
            total = 0;
            for (int i = 0; i < nactive; i++) {
                unsigned init = prior[active[i]] & dom[i];
                val[i] = init && (calls % 15000 == 0 || rng() % 3) ? init : one(dom[i]);
                total += count_errors[i][__builtin_ctz(val[i])];
                adjust(i, 0, val[i]);
            }
        }
        if (total < global_best) {
            global_best = total;
            fprintf(stderr, "case %d active %d errors %d step %llu\n", current_case, nactive, total,
                    calls);
        }
        if (!total) {
            for (int i = 0; i < nactive; i++)
                solutions[active[i]] = val[i];
            return 1;
        }
        int ticket = (int)(rng() % (2 * total)), i = 0;
        while ((ticket -= count_errors[i][__builtin_ctz(val[i])]) >= 0)
            i++;
        unsigned options = dom[i] ^ val[i];
        if (!options)
            continue;
        int best = N + 1;
        unsigned ties = 0;
        for (unsigned opts = options; opts; opts &= opts - 1) {
            int j = __builtin_ctz(opts);
            int score = count_errors[i][j] + (tabu[i][j] > calls ? 2 : 0);
            if (score < best) {
                best = score;
                ties = 0;
            }
            if (score == best)
                ties |= 1u << j;
        }
        unsigned b = one((rng() % 40 == 0) ? options : ties), a = val[i];
        tabu[i][__builtin_ctz(a)] = (unsigned)calls + 4 + rng() % 30;
        total += count_errors[i][__builtin_ctz(b)] - count_errors[i][__builtin_ctz(a)];
        adjust(i, a, b);
        val[i] = b;
    }
    return 0;
}
static int attempt(int m) {
    unsigned dom[N];
    nactive = 0;
    memset(solutions, 0, sizeof solutions);
    for (int i = 0; i < N; i++) {
        unsigned forbidden = 0;
        for (int j = 0; j < m; j++) {
            unsigned diff = core[i] ^ extra[j];
            int w = __builtin_popcount(diff);
            if (w < 4)
                return 0;
            if (w == 4)
                forbidden |= diff;
        }
        if (forbidden == MASK)
            return 0;
        if (forbidden) {
            active[nactive] = (unsigned)i;
            dom[nactive++] = MASK ^ forbidden;
        }
    }
    for (int i = 0; i < nactive; i++) {
        for (int j = 0; j < nactive; j++) {
            unsigned x = core[active[i]] ^ core[active[j]];
            delta[i][j] = __builtin_popcount(x) == 6 ? x : 0;
        }
    }
    return solve(dom);
}
int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: bin_switch extra-count step-limit < core-priors-and-extra-sets\n");
        return 2;
    }
    int m = atoi(argv[1]);
    if (m < 1 || m > MAX_E)
        return 2;
    budget = strtoull(argv[2], NULL, 10);
    if (!budget || budget > 1000000000)
        return 2;
    for (int i = 0; i < N; i++) {
        if (scanf("%u", &core[i]) != 1 || core[i] > MASK || __builtin_parity(core[i]))
            return 2;
        for (int j = 0; j < i; j++)
            if (__builtin_popcount(core[i] ^ core[j]) < 6)
                return 2;
    }
    for (int i = 0; i < N; i++)
        if (scanf("%u", prior + i) != 1 || __builtin_popcount(prior[i]) > 1)
            return 2;
    while (scanf("%u", extra) == 1) {
        for (int i = 0; i < m; i++) {
            if (i && scanf("%u", extra + i) != 1)
                return 2;
            if (extra[i] > MASK || __builtin_parity(extra[i]))
                return 2;
            for (int j = 0; j < i; j++)
                if (__builtin_popcount(extra[i] ^ extra[j]) < 6)
                    return 2;
        }
        calls = 0;
        current_case++;
        if (attempt(m)) {
            fprintf(stderr, "case %d steps %llu active %d extras", current_case, calls, nactive);
            printf("{\"family\":\"bin\",\"n\":17,\"d\":6,\"size\":%d,\"words\":[", N + m);
            for (int i = 0; i < N; i++) {
                unsigned x = (core[i] ^ solutions[i]) * 2 + (solutions[i] != 0);
                printf("%u,", x);
            }
            for (int i = 0; i < m; i++) {
                fprintf(stderr, " %u", extra[i]);
                printf("%u%s", extra[i] * 2, i + 1 == m ? "]}\n" : ",");
            }
            fputc('\n', stderr);
            return 0;
        }
    }
    fprintf(stderr, "cases %d steps per case %llu\n", current_case, budget);
    return 1;
}
