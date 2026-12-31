/* Standalone C11 constructor. Run with argument 19 or 6, redirect stdout to JSON.
   All arithmetic is modulo the prime field order, except the point at infinity. */
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { P = 19, CAP = P * (2 * P - 1) };
static int rows[CAP][P], total;
static int f[P], best[P], best_count, completed, admissible;
static bool slopes[P];

/* A shift of the input, followed by a shift of the output, yields P^2 words.
   For a fixed nonzero input difference, the multiplicity of an output difference
   equals the corresponding number of agreements. */
static bool passes_shifts(void) {
    for (int t = 1; t < P; ++t) {
        int count[P] = {0};
        for (int x = 0; x < P; ++x) {
            int delta = (P + f[(x + t) % P] - f[x]) % P;
            if (++count[delta] > 2)
                return false;
        }
    }
    return true;
}

/* For a given slope, either all or none of the affine translates are compatible
   with all the nonlinear translates. Distinct affine lines meet at most once. */
static void score(void) {
    ++completed;
    if (!passes_shifts())
        return;
    ++admissible;
    bool keep[P] = {false};
    int score_value = 0;
    for (int a = 1; a < P; ++a) {
        int count[P] = {0};
        keep[a] = true;
        for (int x = 0; x < P; ++x) {
            int intercept = (f[x] + (P - a) * x) % P;
            if (++count[intercept] > 2) {
                keep[a] = false;
                break;
            }
        }
        score_value += keep[a];
    }
    if (score_value > best_count) {
        best_count = score_value;
        memcpy(best, f, sizeof best);
        memcpy(slopes, keep, sizeof slopes);
    }
}

/* Enumerate f with f(0)=0, f(1)=1, f(7x)=m f(x), where 7 and m have order 3.
   Only nonzero arguments are reached, so zero marks an unassigned image. */
static void extend(int x, unsigned used, int m) {
    while (x < P && f[x] != 0)
        ++x;
    if (x == P) {
        score();
        return;
    }
    int limit = x == 1 ? 1 : P - 1;
    for (int y = 1; y <= limit; ++y) {
        if (used & (1u << y))
            continue;
        int i = x, j = y;
        unsigned taken = used;
        for (int k = 0; k < 3; ++k) {
            f[i] = j;
            taken |= 1u << j;
            i = 7 * i % P;
            j = m * j % P;
        }
        extend(x + 1, taken, m);
        for (int k = 0; k < 3; ++k) {
            f[i] = 0;
            i = 7 * i % P;
        }
    }
}

static void translations(void) {
    extend(1, 1u, 7);
    extend(1, 1u, 11);
    fprintf(stderr, "tested %d, admissible %d, slopes %d\n", completed, admissible, best_count);
    if (best_count == 0)
        exit(EXIT_FAILURE);
    for (int t = 0; t < P; ++t)
        for (int u = 0; u < P; ++u) {
            for (int x = 0; x < P; ++x)
                rows[total][x] = (best[(x + t) % P] + u) % P;
            ++total;
        }
    for (int a = 1; a < P; ++a)
        if (slopes[a])
            for (int b = 0; b < P; ++b) {
                for (int x = 0; x < P; ++x)
                    rows[total][x] = (a * x + b) % P;
                ++total;
            }
}

/* PGL(2,5), written as the affine subgroup and maps x -> b + a/(x-t).
   The point at infinity is labeled 5. */
static void projective(void) {
    const int inverse[] = {0, 1, 3, 2, 4};
    for (int t = 0; t <= 5; ++t)
        for (int a = 1; a < 5; ++a)
            for (int b = 0; b < 5; ++b) {
                for (int x = 0; x < 5; ++x) {
                    if (t == 5)
                        rows[total][x] = (a * x + b) % 5;
                    else if (t == x)
                        rows[total][x] = 5;
                    else
                        rows[total][x] = (b + a * inverse[(x + 5 - t) % 5]) % 5;
                }
                rows[total++][5] = t == 5 ? 5 : b;
            }
}

int main(int argc, char **argv) {
    int n;
    if (argc == 2 && !strcmp(argv[1], "19")) {
        n = P;
        translations();
    } else if (argc == 2 && !strcmp(argv[1], "6")) {
        n = 6;
        projective();
    } else {
        fputs("usage: perm_orbits 19|6\n", stderr);
        return EXIT_FAILURE;
    }
    printf("{\"family\":\"perm\",\"n\":%d,\"d\":%d,\"size\":%d,\"words\":[\n", n, n - 2, total);
    for (int i = 0; i < total; ++i) {
        putchar('[');
        for (int j = 0; j < n; ++j)
            printf("%s%d", j ? "," : "", rows[i][j]);
        puts(i + 1 == total ? "]" : "],");
    }
    puts("]}");
    return ferror(stdout) ? EXIT_FAILURE : EXIT_SUCCESS;
}
