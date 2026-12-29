/*
 * Stand-alone C11 constructors for constant-dimension codes.  See subspace.md.
 * Coordinate j of an encoded vector is the coefficient of q^j.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { N = 13, CAP = 7200, MAXFIELD = 8192 };
typedef struct { uint8_t a[8][N]; } Matrix;
typedef struct { int q, n, d, k, size; Matrix *words; } Code;
static Matrix storage[CAP];
static int q, add[5][5], mul[5][5], neg[5], inv[5];
static int order, logt[MAXFIELD], expt[2*MAXFIELD];

static void require(int ok, const char *why) {
    if (!ok) {
        fprintf(stderr, "%s\n", why);
        exit(EXIT_FAILURE);
    }
}

static int power(int x, int e) {
    int z = 1;
    while (e-- > 0) z *= x;
    return z;
}

static void base_field(int base) {
    q = base;
    for (int i = 0; i < q; ++i) {
        for (int j = 0; j < q; ++j) {
            add[i][j] = q == 4 ? i ^ j : (i+j) % q;
            if (q == 4) {
                int p = ((i & 1) * j) ^ ((i & 2) * j);
                mul[i][j] = p & 4 ? p ^ 7 : p;
            } else mul[i][j] = i*j % q;
            if (add[i][j] == 0) neg[i] = j;
            if (mul[i][j] == 1) inv[i] = j;
        }
    }
}

static int linear(int x, int c, int y) {
    if (q == 2) return x ^ (c*y);
    int z = 0;
    for (int a = 1; x || y; x /= q, y /= q, a *= q)
        z += a * add[x%q][mul[c][y%q]];
    return z;
}

/* Test the relation z^m = f(z) by cycling through every nonzero vector. */
static int primitive(int m, int f) {
    order = power(q,m);
    require(order <= MAXFIELD, "extension too large");
    for (int i = 0; i < order; ++i) logt[i] = -1;
    int x = 1, i = 0;
    while (x && logt[x] == -1) {
        logt[x] = i;
        expt[i] = expt[i+order-1] = x;
        ++i;
        x *= q;
        x = linear(x%order, x/order, f);
    }
    return i == order-1 && x == 1;
}

static void extension(int m) {
    for (int f = 1; f < power(q,m); ++f) if (f % q && primitive(m,f)) return;
    require(0,"no primitive relation");
}

static int product(int a, int b) {
    return a && b ? expt[logt[a] + logt[b]] : 0;
}

static int frobenius(int x) {
    return x ? expt[q*logt[x] % (order-1)] : 0;
}

static void put(uint8_t *row, int x, int len) {
    for (int i = 0; i < len; ++i, x /= q) row[i] = (uint8_t)(x%q);
    require(x == 0,"coordinate overflow");
}

static int pack(const uint8_t *a, int n) {
    int x = 0;
    while (n) x = q*x + a[--n];
    return x;
}

static int reduce(Matrix *m, int r, int n) {
    int h = 0;
    for (int j = 0; j < n && h < r; ++j) {
        int p = h;
        while (p < r && !m->a[p][j]) ++p;
        if (p == r) continue;
        require((unsigned)h < 8,"row overflow");
        int c = inv[m->a[p][j]];
        for (int l = j; l < n; ++l) {
            uint8_t b = m->a[p][l];
            m->a[p][l] = m->a[h][l];
            m->a[h][l] = (uint8_t)mul[c][b];
        }
        for (int i = 0; i < r; ++i) if (i != h && m->a[i][j]) {
            c = neg[m->a[i][j]];
            for (int l = j; l < n; ++l)
                m->a[i][l] = (uint8_t)add[m->a[i][l]][mul[c][m->a[h][l]]];
        }
        ++h;
    }
    return h;
}

static Matrix dual(Matrix m, int k, int n) {
    int pivot[N] = {0}, j = 0;
    Matrix z = {0};
    require(reduce(&m,k,n) == k, "dependent dual input");
    for (int i = 0; i < k; ++i) {
        while (m.a[i][j] == 0) ++j;
        pivot[j++] = i+1;
    }
    int r = 0;
    for (int c = 0; c < n; ++c) if (!pivot[c]) {
        require(r < 8, "dual too large");
        z.a[r][c] = 1;
        for (int p = 0; p < n; ++p) if (pivot[p])
            z.a[r][p] = (uint8_t)neg[m.a[pivot[p]-1][c]];
        ++r;
    }
    return z;
}

static void append(Code *c, Matrix m) {
    require(c->size < CAP, "too many codewords");
    require(reduce(&m,c->k,c->n) == c->k, "rank error");
    c->words[c->size++] = m;
}

/* Rank of the concatenation by binary row reduction on bit-packed rows. */
static int binrank(const int *u, const int *v, int k) {
    int basis[N] = {0}, r = 0;
    for (int i = 0; i < 2*k; ++i) {
        int x = i < k ? u[i] : v[i-k];
        for (int b = 0; x; ++b) if (x & (1 << b)) {
            if (basis[b]) x ^= basis[b];
            else { basis[b] = x; ++r; break; }
        }
    }
    return r;
}

static void emit(const Code *c, int target, const char *method) {
    static int bits[CAP][4];
    const int k = c->k, n = c->n;
    int minimum = 2*k;
    require(q == c->q && c->size == target && k <= 4 && n <= N, "bad parameters");
    for (int i = 0; i < c->size; ++i) {
        const Matrix *u = &c->words[i];
        if (q == 2)
            for (int r = 0; r < k; ++r) bits[i][r] = pack(u->a[r],n);
        for (int j = 0; j < i; ++j) {
            int rank;
            if (q == 2) rank = binrank(bits[i],bits[j],k);
            else {
                Matrix m = *u;
                memcpy(m.a+k,c->words[j].a,(size_t)k*sizeof(m.a[0]));
                rank = reduce(&m,2*k,n);
            }
            int d = 2*(rank-k);
            if (d < minimum) minimum = d;
            require(d >= c->d, "pairwise distance violation");
        }
    }
    char name[128];
    snprintf(name,sizeof(name),"witnesses/sub_%d_%02d_%d_%d.json",q,n,c->d,k);
    FILE *f = fopen(name,"w");
    require(f != NULL, "create witnesses/ before running");
    fprintf(f,"{\"q\":%d,\"n\":%d,\"d\":%d,\"k\":%d,\"size\":%d,"
              "\"method\":\"%s\",\"rows\":[\n",q,n,c->d,k,c->size,method);
    for (int i = 0; i < c->size; ++i) {
        fputs("[",f);
        for (int r = 0; r < k; ++r) {
            fputs(r ? ",[" : "[",f);
            for (int j = 0; j < n; ++j)
                fprintf(f,"%s%d",j ? "," : "",c->words[i].a[r][j]);
            fputs("]",f);
        }
        fputs(i+1 == c->size ? "]\n" : "],\n",f);
    }
    fputs("]}\n",f);
    require(!ferror(f) && fclose(f) == 0, "output error");
    printf("%s  M=%d  pairs=%d  d_min=%d\n",name,c->size,c->size*(c->size-1)/2,minimum);
}

/* Evaluate sum a_j x^(q^j) on the indicated prefix of the polynomial basis.
 * An optional deletion removes all maps x -> a x^q - a^q x. */
static void lift(Code *c, int start, int remove) {
    int k = c->k, m = c->n-start-k, t = k+1-c->d/2;
    require(m >= k && t > 0, "bad MRD shape");
    extension(m);
    for (int s = 0; s < power(order,t); ++s) {
        if (remove && linear(s%order,1,frobenius(s/order)) == 0) continue;
        Matrix b = {0};
        for (int i = 0; i < k; ++i) {
            int y = 0, x = power(q,i), a = s;
            for (int j = 0; j < t; ++j) {
                y = linear(y,1,product(a%order,x));
                x = frobenius(x);
                a /= order;
            }
            b.a[i][start+i] = 1;
            put(b.a[i]+start+k,y,m);
        }
        append(c,b);
    }
}

static void linkage(Code *c) {
    int start = 0;
    while (c->n - start >= 2*c->k) {
        lift(c,start,0);
        start += c->k;
    }
    Matrix b = {0};
    for (int i = 0; i < c->k; ++i) b.a[i][start+i] = 1;
    append(c,b);
}

static void complement(Code *c) {
    c->k = c->n-c->k;
    for (int i = 0; i < c->size; ++i) {
        Matrix b = dual(c->words[i], c->n-c->k, c->n);
        require(reduce(&b,c->k,c->n) == c->k, "dual rank");
        c->words[i] = b;
    }
}

static void spreads(void) {
    for (int base = 2; base <= 5; ++base) {
        base_field(base);
        Code c = {q,6,4,2,0,storage};
        linkage(&c);
        complement(&c);
        emit(&c,power(q,4)+q*q+1,"dual of a linked line spread");
        int last[] = {0,0,13,9,8,7};
        for (int n = 6; n <= last[q]; ++n) {
            if (q == 2 && n%3 == 2) continue; /* special seed below */
            c = (Code){q,n,6,3,0,storage};
            linkage(&c);
            int total = 1;
            for (int s = n-3; s >= 3; s -= 3) total += power(q,s);
            emit(&c,total,"recursive linkage of lifted multiplication maps");
            if (n == 7) {
                complement(&c);
                emit(&c,total,"dual of linked partial spread");
            }
        }
    }
}

/* Decompose the removed maps over every 2-space X of the first 3-space.
 * For X=<x,y>, a modulo X specifies one lift with kernel part <T_x(y)>.
 * Finally add a plane over each point p with kernel part {T_a(p)}. */
static int alternating(int a, int x) {
    return linear(product(a,frobenius(x)),neg[1],product(frobenius(a),x));
}

static void augment_planes(Code *c) {
    lift(c,0,1);
    for (int p = 1; p < order; ++p) {
        int t = p;
        while (t % q == 0) t /= q;
        if (t % q != 1) continue;
        Matrix row = {0};
        put(row.a[0],p,3);
        Matrix x = dual(row,1,3);
        int u = pack(x.a[0],3), v = pack(x.a[1],3);
        int outside = 1;
        for (int j = 0; j < 3 && !row.a[0][j]; ++j) outside *= q;
        for (int b = 0; b < q; ++b) {
            Matrix y = x;
            int a = b*outside;
            put(y.a[0]+3,alternating(a,u),3);
            put(y.a[1]+3,alternating(a,v),3);
            put(y.a[2]+3,alternating(u,v),3);
            append(c,y);
        }
        Matrix z = {0};
        for (int j = 0; j < 3; ++j) put(z.a[j]+3,alternating(power(q,j),p),3);
        require(reduce(&z,3,6) == 2, "alternating image");
        int j;
        /* A non-pivot coordinate vector lies outside the image. */
        int pivot[6] = {0};
        for (int i = 0; i < 2; ++i) {
            for (j = 3; !z.a[i][j]; ++j) {}
            pivot[j] = 1;
        }
        for (j = 3; pivot[j]; ++j) {}
        put(z.a[2],p,3);
        z.a[2][j] = 1;
        append(c,z);
    }
}

/* Enumerate binary lines and find a parallelism by DFS. */
static int line[35][2], pts[35], partition[7][5];
static int separate(int step, int covered, uint64_t taken) {
    if (step == 35) return 1;
    if (step%5 == 0) covered = 0;
    int p = 1;
    while (covered & (1 << p)) ++p;
    for (int i = 0; i < 35; ++i)
        if (!(taken & (UINT64_C(1)<<i)) && !(covered & pts[i]) && (pts[i] & (1<<p))) {
            partition[step/5][step%5] = i;
            if (separate(step+1,covered|pts[i],taken|(UINT64_C(1)<<i))) return 1;
            if (step%5 == 0) break; /* fix order of classes */
        }
    return 0;
}

static void parallelism(void) {
    int count = 0;
    for (int a = 1; a < 16; ++a) for (int b = a+1; b < 16; ++b) if (b < (a^b)) {
        line[count][0] = a; line[count][1] = b;
        pts[count++] = (1<<a) | (1<<b) | (1<<(a^b));
    }
    require(count == 35 && separate(0,0,0), "no parallelism");
}

static void binary_lifts(void) {
    base_field(2);
    Code c = {2,8,6,4,0,storage};
    linkage(&c);
    emit(&c,257,"lifted Gabidulin plus complementary 4-space");
    c = (Code){2,9,6,4,0,storage};
    lift(&c,0,0);
    Matrix aux[9];
    Code y = {2,5,4,2,0,aux};
    linkage(&y);
    complement(&y);
    for (int i = 0; i < y.size; ++i) {
        Matrix m = {0};
        put(m.a[0],i+1,4);
        for (int r = 0; r < 3; ++r) memcpy(m.a[r+1]+4,y.words[i].a[r],5);
        append(&c,m);
    }
    emit(&c,1033,"lifted Gabidulin plus nine dual partial spread extensions");
}

/* Example 2, El-Zanati et al. Retain 16 planes, and only the two even
 * generators for each remaining plane. Search for lifts of those lines by
 * pairwise disjoint affine cosets in the odd half. */
static int seed[34][3] = {
    {5,75,169},{6,43,195},{3,29,108},{20,72,130},{33,68,144},
    {63,65,2},{23,66,4},{86,141,1},{9,51,16},{99,147,7},{106,189,38},
    {24,40,69},{12,132,103},{96,160,56},{39,153,94},{34,207,11},
    {15,198,0},{116,159,0},{71,154,0},{80,163,0},{54,142,0},{53,204,0},
    {18,166,0},{95,187,0},{60,90,0},{27,135,0},{77,183,0},{17,105,0},
    {123,170,0},{89,175,0},{10,129,0},{46,83,0},{36,216,0},{119,165,0}
};
static int blocked[256];

static void occupy(int i, int v) {
    int a = seed[i][0], b = seed[i][1], t = seed[i][2];
    blocked[t] = blocked[t^a] = blocked[t^b] = blocked[t^a^b] = v;
}

static int shifts(int remaining) {
    if (remaining == 0) return 1;
    int best = 33, h = -1, options[32];
    for (int i = 16; i < 34; ++i) if (!seed[i][2]) {
        int count = 0, a = seed[i][0], b = seed[i][1], choice[32];
        for (int t = 1; t < 256; ++t) {
            if (t > (t^a) || t > (t^b) || t > (t^a^b)) continue;
            if (!blocked[t] && !blocked[t^a] && !blocked[t^b] && !blocked[t^a^b])
                choice[count++] = t;
        }
        if (count == 0) return 0;
        if (count < best) {
            best = count; h = i;
            memcpy(options,choice,(size_t)count*sizeof(int));
        }
    }
    require(h >= 0, "lost partial spread seed");
    for (int i = 0; i < best; ++i) {
        seed[h][2] = options[i];
        occupy(h,1);
        if (shifts(remaining-1)) return 1;
        occupy(h,0);
        seed[h][2] = 0;
    }
    return 0;
}

static void special_spreads(void) {
    base_field(2);
    for (int i = 0; i < 256; ++i) {
        int parity = 0;
        for (int a = i; a; a >>= 1) parity ^= a&1;
        blocked[i] = !parity;
    }
    for (int i = 5; i < 16; ++i) occupy(i,1);
    require(shifts(18), "no affine completion");
    for (int n = 8; n <= 11; n += 3) {
        Code c = {2,n,6,3,0,storage};
        if (n == 11) lift(&c,0,0);
        for (int i = 0; i < 34; ++i) {
            Matrix m = {0};
            for (int r = 0; r < 3; ++r) put(m.a[r]+n-8,seed[i][r],8);
            append(&c,m);
        }
        emit(&c,n == 8 ? 34 : 290,n == 8 ? "El-Zanati seed with searched affine lifts" :
                                               "linkage with completed El-Zanati seed");
    }
}

/* Binary Singer search. A line has three points, hence six ordered
 * ratios. Distinct line orbits have disjoint sets of ratios.
 * Build a packing of seven-orbit packets from full plane orbits. */
typedef struct { uint64_t lo, hi; } Mask;
static Mask one(int i) {
    require(i >= 0 && i < 128,"label out of range");
    return i < 64 ? (Mask){UINT64_C(1)<<i,0} : (Mask){0,UINT64_C(1)<<(i-64)};
}
static Mask unite(Mask a, Mask b) { return (Mask){a.lo|b.lo,a.hi|b.hi}; }
static int overlap(Mask a, Mask b) { return (a.lo&b.lo) || (a.hi&b.hi); }
static int less(Mask a, Mask b) { return a.hi != b.hi ? a.hi < b.hi : a.lo < b.lo; }
static int equal(Mask a, Mask b) { return a.hi == b.hi && a.lo == b.lo; }

enum { ORBITS = 4096 };
typedef struct { Mask labels; int a, b, canonical; } Packet;
static Packet packet[ORBITS];
static int slots[12][ORBITS], selected[12];
static int ratio_id[512];

static int ratio(int a, int b) {
    return (logt[a] - logt[b] + order-1) % (order-1);
}

static void line_orbits(int n) {
    int total = 0;
    for (int i = 0; i < order; ++i) ratio_id[i] = -1;
    for (int i = 1; i < order-1; ++i) if (ratio_id[i] < 0) {
        int s[3] = {1,expt[i],expt[i]^1};
        for (int a = 0; a < 3; ++a) for (int b = 0; b < 3; ++b) if (a != b)
            ratio_id[ratio(s[a],s[b])] = total;
        ++total;
    }
    require(total == (n == 8 ? 43 : 85), "line quotient");
}

/* Enumerate planes through 1, discard duplicate masks and prune the
 * first choice under the Frobenius generator of the normalizer. */
static int packets(int n) {
    const int reserved = ratio_id[(order-1)/(n == 8 ? 3 : 7)];
    int count = 0;
    for (int a = 2; a < order; a += 2) for (int b = a+2; b < order; b += 2) {
        if ((a^b) < b) continue;
        int s[8] = {0,1,a,a^1,b,b^1,b^a,b^a^1}, ids[7], len = 0;
        for (int i = 1; i < 8; ++i)
            for (int j = i+1; j < 8; ++j)
                if (j < (i^j)) ids[len++] = ratio(s[i],s[j]);
        Mask m = {0};
        int eligible = 1;
        for (int i = 0; i < len; ++i) {
            int id = ratio_id[ids[i]];
            if (id == reserved || overlap(m,one(id))) { eligible = 0; break; }
            m = unite(m,one(id));
        }
        if (!eligible) continue;
        for (int i = 0; i < count; ++i)
            if (equal(packet[i].labels,m)) { eligible = 0; break; }
        if (!eligible) continue;
        int canonical = 1;
        for (int r = 1; r < n; ++r) {
            Mask mr = {0};
            for (int i = 0; i < 7; ++i) {
                ids[i] = (2*ids[i]) % (order-1);
                mr = unite(mr,one(ratio_id[ids[i]]));
            }
            if (less(mr,m)) { canonical = 0; break; }
        }
        require(count < ORBITS,"packet buffer");
        packet[count] = (Packet){m,a,b,canonical};
        slots[0][count] = count;
        ++count;
    }
    return count;
}

static int choose_packets(int depth, int count, int need) {
    for (int i = 0; i <= count-need; ++i) {
        int t = slots[depth][i];
        if (!depth && !packet[t].canonical) continue;
        selected[depth] = t;
        if (need == 1) return 1;
        int next = 0;
        for (int j = i+1; j < count; ++j) {
            int x = slots[depth][j];
            if (!overlap(packet[t].labels,packet[x].labels)) slots[depth+1][next++] = x;
        }
        if (choose_packets(depth+1,next,need-1)) return 1;
    }
    return 0;
}

static void singer(int n) {
    base_field(2);
    extension(n);
    line_orbits(n);
    int count = packets(n), need = n == 8 ? 5 : 11;
    /* Prioritize a four-packet prefix from an initial unseeded run. */
    if (n == 9) {
        int prefix[4][2] = {{2,96},{4,368},{6,34},{8,416}};
        for (int r = 0; r < 4; ++r) for (int j = r; j < count; ++j) {
            int k = slots[0][j];
            if (packet[k].a == prefix[r][0] && packet[k].b == prefix[r][1]) {
                slots[0][j] = slots[0][r];
                slots[0][r] = k;
                break;
            }
        }
    }
    require(choose_packets(0,count,need), "no compatible Singer packet selection");
    Code c = {2,n,4,3,0,storage};
    for (int p = 0; p < need + (n == 9); ++p) {
        int short_orbit = p == need;
        int length = (order-1)/(short_orbit ? 7 : 1);
        int a = short_orbit ? expt[length] : packet[selected[p]].a;
        int b = short_orbit ? expt[2*length] : packet[selected[p]].b;
        for (int j = 0; j < length; ++j) {
            Matrix m = {0};
            put(m.a[0],expt[j],n);
            put(m.a[1],product(expt[j],a),n);
            put(m.a[2],product(expt[j],b),n);
            append(&c,m);
        }
    }
    emit(&c,n == 8 ? 1275 : 5694,"Singer orbits with Frobenius pruning");
}

/* The A_2(6,4;3) seed has 56 graphs, 14 planes with 1-dimensional
 * vertical part and 7 planes with 2-dimensional vertical part. Fix two
 * groups of seven disjoint graphs and reserve plane 56 for a shifted lift.
 * Search for thirteen more groups of disjoint planes of sizes 5 and 4.
 * Each must use one of the remaining 13 planes with vertical part of
 * dimension 1, since any two such planes here share a nonzero point. */
enum { GROUPS = 2048 };
static uint64_t points[77];
static Mask group[GROUPS];
static int group_size[GROUPS], group_count, freq[77], incidence[77][GROUPS];
static int color[77], shift56;

static void enumerate_groups(int lo, int need, int size, int count, Mask picked, uint64_t used) {
    if (!need) {
        if (count != 1) return;
        require(group_count < GROUPS,"too many groups");
        group[group_count] = picked;
        group_size[group_count] = size;
        for (int i = 14; i < 77; ++i) if (overlap(one(i),picked))
            incidence[i][freq[i]++] = group_count;
        ++group_count;
        return;
    }
    for (int i = lo; i <= 77-need; ++i) {
        if (i == 56 || (points[i]&used)) continue;
        enumerate_groups(i+1,need-1,size,count+(i >= 56 && i%3 != 1),
                         unite(picked,one(i)),used|points[i]);
    }
}

static int shifted_lift(void) {
    for (int j = 1; j <= 15; ++j) {
        uint64_t forbidden = 0;
        for (int i = 0; i < 77; ++i) if (i != 56 && color[i] == j && (points[i]&points[56])) {
            /* A second shared direction outside the vertical part arises
             * exactly when the offset belongs to the sum of these planes. */
            for (int x = 0; x < 64; ++x) if ((points[i]|1) & (UINT64_C(1)<<x))
                for (int y = 0; y < 64; ++y) if ((points[56]|1) & (UINT64_C(1)<<y))
                    forbidden |= UINT64_C(1) << (x^y);
        }
        for (int s = 1; s < 64; ++s) if (!(forbidden & (UINT64_C(1)<<s))) {
            color[56] = j;
            shift56 = s;
            return 1;
        }
    }
    return 0;
}

static int cover_groups(Mask done, int fives, int fours) {
    if (!fives && !fours) return shifted_lift();
    int minimum = GROUPS+1, next = -1;
    for (int i = 14; i < 77; ++i) if (!overlap(one(i),done)) {
        int num = 0;
        for (int j = 0; j < freq[i]; ++j) {
            int id = incidence[i][j];
            if ((group_size[id] == 5 ? fives : fours) && !overlap(group[id],done)) ++num;
        }
        if (!num) return 0;
        if (num < minimum) { minimum = num; next = i; }
    }
    require(next >= 0,"group cover");
    for (int j = 0; j < freq[next]; ++j) {
        int id = incidence[next][j], five = group_size[id] == 5;
        if (!(five ? fives : fours) || overlap(group[id],done)) continue;
        for (int i = 14; i < 77; ++i) if (overlap(one(i),group[id]))
            color[i] = 16-fives-fours;
        if (cover_groups(unite(done,group[id]),fives-five,fours-!five)) return 1;
    }
    return 0;
}

static void coset_4173(void) {
    base_field(2);
    Matrix aux[77];
    Code p = {2,6,4,3,0,aux};
    augment_planes(&p);
    Mask done = one(56);
    for (int i = 0; i < 77; ++i) {
        for (int x = 1; x < 8; ++x) {
            int v = 0;
            for (int j = 0; j < 3; ++j) if (x & (1<<j)) v ^= pack(aux[i].a[j],6);
            points[i] |= UINT64_C(1) << v;
        }
        if (i < 14) {
            color[i] = 1 + i/7;
            done = unite(done,one(i));
        }
    }
    for (int size = 5; size >= 4; --size)
        enumerate_groups(14,size,size,0,(Mask){0},0);
    require(cover_groups(done,10,3),"no shifted coset solution");
    Code c = {2,10,6,4,0,storage};
    lift(&c,0,0);
    for (int i = 0; i < 77; ++i) {
        Matrix m = {0};
        put(m.a[0],color[i],4);
        if (i == 56) put(m.a[0]+4,shift56,6);
        for (int j = 0; j < 3; ++j) memcpy(m.a[j+1]+4,aux[i].a[j],6);
        append(&c,m);
    }
    emit(&c,4173,"lifted Gabidulin plus searched plane partition and shifted coset");
}

/* Search eight translated MRD choices against the augmented layer.
 * Bases from Kurz, Appendix A.5. */
static int combination(const int *basis, int x) {
    int z = 0;
    for (int i = 0; x; ++i, x >>= 1) if (x & 1) z ^= basis[i];
    return z;
}
static int action(int matrix, int x) {
    int y = 0;
    for (; x; x >>= 1, matrix >>= 4) if (x & 1) y ^= matrix & 15;
    return y;
}

static void expurgated(void) {
    base_field(2);
    parallelism();
    static const int M[] = {0x24,0x36,0x48,0x83,0x120,0x208,0x403,0x806,
                            0x102c,0x2003,0x4006,0x800c};
    static const int K[] = {0x12,0x104,0x240,0x46f,0x1008,0x2080,0x4800,0x88ad};
    static const int W[2][4] = {{0,6,11,13},{0,7,9,14}};
    int removed[65536] = {0}, lifts[480][4];
    Code c = {2,8,4,4,0,storage};
    for (int i = 0; i < 256; ++i) removed[combination(K,i)] = 1;
    Matrix vertical = {0};
    for (int i = 0; i < 4; ++i) vertical.a[i][4+i] = 1;
    append(&c,vertical);
    for (int i = 0; i < 4096; ++i) {
        int t = combination(M,i);
        if (removed[t]) continue;
        Matrix m = {0};
        for (int j = 0; j < 4; ++j) put(m.a[j],(1<<j) | (action(t,1<<j)<<4),8);
        append(&c,m);
    }
    require(c.size == 3841,"bad expurgation");
    for (int p = 1; p <= 15; ++p) {
        Matrix point = {0};
        put(point.a[0],p,4);
        Matrix h = dual(point,1,4);
        int start = c.size;
        for (int i = 0; i < 256; ++i) {
            Matrix m = h;
            for (int j = 0; j < 3; ++j)
                put(m.a[j]+4,action(combination(K,i),pack(h.a[j],4)),4);
            put(m.a[3]+4,p,4);
            require(reduce(&m,4,8) == 4,"rank of point extension");
            int duplicate = 0;
            for (int j = start; j < c.size; ++j)
                if (!memcmp(m.a,storage[j].a,sizeof(m.a))) duplicate = 1;
            if (!duplicate) append(&c,m);
        }
        require(c.size == start+32,"point extension count");
    }
    for (int i = 0; i < 480; ++i)
        for (int j = 0; j < 4; ++j) lifts[i][j] = pack(storage[3841+i].a[j],8);
    for (int i = 0; i < 7; ++i) for (int j = 0; j < 5; ++j) {
        Matrix l = {0};
        int id = partition[i][j];
        for (int t = 0; t < 2; ++t) put(l.a[t],line[id][t],4);
        Matrix perp = dual(l,2,4);
        int a = pack(perp.a[0],4), b = pack(perp.a[1],4);
        int span = (1<<a) | (1<<b) | (1<<(a^b)), u = 1;
        while (span & (1<<u)) ++u;
        int v = u+1;
        while ((span & (1<<v)) || (span & (1<<(u^v)))) ++v;
        int right[4] = {0,u,v,u^v};
        for (int k = 0; k < 5; ++k) {
            int *x = line[partition[i][k]], ok = 0;
            for (int digit = 0; digit < 8 && !ok; ++digit) {
                int start = c.size;
                ok = 1;
                for (int t = 0; t < 4 && ok; ++t) {
                    int h = W[digit>>2][t] ^ (digit&3);
                    int rows[] = {x[0] | (right[h&3]<<4),x[1] | (right[h>>2]<<4),a<<4,b<<4};
                    for (int r = 0; r < 480; ++r) if (binrank(rows,lifts[r],4)<6) {
                        ok = 0; break;
                    }
                    Matrix m = {0};
                    for (int r = 0; r < 4; ++r) put(m.a[r],rows[r],8);
                    if (ok) append(&c,m);
                }
                if (!ok) c.size = start;
            }
            require(ok,"no compatible translated MRD");
        }
    }
    emit(&c,5021,"Kurz M and K with searched parallelism and translated cosets");
}

/* Kurz, Appendix A.1. The ambient coordinates are W x GF(81), where
 * W is the kernel of the trace. Restore the fourth trit of x in W. */
static int trace_lift(int x) {
    return x + 27*((x%3 + 2*(x/3%3) + x/9)%3);
}

static int in_trace_kernel(int x) {
    return x == trace_lift(x%27);
}

static void ternary_core(Code *c) {
    int omit[81][81] = {{0}};
    for (int u = 1; u < 81; ++u) if (!in_trace_kernel(u))
        for (int r = 1; r < 81; ++r)
            omit[linear(0,2,product(r,frobenius(u)))][product(r,u)] = 1;
    for (int a = 0; a < 81; ++a) for (int b = 0; b < 81; ++b) if (!omit[a][b]) {
        Matrix g = {0};
        for (int i = 0; i < 3; ++i) {
            int x = trace_lift(power(3,i));
            g.a[i][i] = 1;
            put(g.a[i]+3,linear(product(a,x),1,product(b,frobenius(x))),4);
        }
        append(c,g);
    }
    require(c->size == 4401,"ternary graph count");

    /* Non-fourth powers modulo sign give 30 distinct hyperplanes E.
     * Find two independent elements a,b of E intersect W and v in E minus W. */
    for (int j = 1; j < 40; ++j) if (j%4) {
        int a = 0, b = 0, v = 0;
        for (int z = 1; z < 81; ++z) if (in_trace_kernel(product(expt[j],z))) {
            if (!in_trace_kernel(z)) { if (!v) v = z; }
            else if (!a) a = z;
            else if (!b && alternating(a,z)) b = z;
        }
        require(a && b && v,"missing ternary hyperplane basis");
        int inverse = expt[80-logt[alternating(a,b)]];
        int ga = product(alternating(v,a),inverse);
        int gb = product(alternating(v,b),inverse);
        /* The lambda=2 plane at r is the lambda=1 plane at -r. */
        for (int r = 1; r < 81; ++r) {
            Matrix m = {0};
            put(m.a[0]+3,r,4);
            put(m.a[1],a%27,3);
            put(m.a[2],b%27,3);
            put(m.a[1]+3,product(r,ga),4);
            put(m.a[2]+3,product(r,gb),4);
            append(c,m);
        }
    }
    require(c->size == 6801,"ternary core count");
}

static void ternary_seven(void) {
    /* Five seed planes and the 13 rows of exponent data are from A.1.
     * Only the first two projective points are needed to span each line. */
    static const char seeds[5][3][8] = {
        {"1000001","0100122","0001201"},
        {"1000001","0110112","0001011"},
        {"1000011","0101012","0000111"},
        {"1020001","0110200","0001102"},
        {"1020001","0111021","0000110"}
    };
    static const int step[4] = {10,2,1,5};
    static const struct { int m, j, count, shift[10]; } rows[13] = {
        {20,0,10,{0,1,2,3,4,5,6,7,8,9}},
        {22,2,10,{0,2,8,10,16,18,24,26,32,34}},
        {26,2,10,{1,3,9,11,17,19,25,27,33,35}},
        {34,2,10,{4,6,12,14,20,22,28,30,36,38}},
        {38,2,10,{5,7,13,15,21,23,29,31,37,39}},
        {15,1,8,{2,3,13,14,22,23,33,34}},
        {31,1,8,{0,1,4,5,31,32,35,36}},
        {35,1,8,{8,9,17,18,28,29,37,38}},
        {39,1,8,{6,7,10,11,15,16,19,20}},
        { 5,3,8,{0,10,13,17,20,30,33,37}},
        {13,3,8,{9,12,16,19,29,32,36,39}},
        {25,3,8,{1,4,11,14,21,24,31,34}},
        {37,3,8,{2,5,15,18,22,25,35,38}}
    };
    base_field(3);
    require(primitive(4,55),"X^4 = 1 + 2X^3");
    Code c = {3,7,4,3,0,storage};
    ternary_core(&c);
    for (int h = 0; h < 5; ++h) {
        Matrix m = {0};
        for (int i = 0; i < 3; ++i) for (int j = 0; j < 7; ++j)
            m.a[i][j] = (uint8_t)(seeds[h][i][j] - '0');
        Matrix original = m;
        for (int j = 0; j < 16; ++j) {
            append(&c,m);
            for (int i = 0; i < 3; ++i) {
                int x = trace_lift(pack(m.a[i],3)), y = pack(m.a[i]+3,4);
                int u = frobenius(frobenius(x));
                require(in_trace_kernel(u),"ternary orbit projection");
                put(m.a[i],u%27,3);
                put(m.a[i]+3,product(expt[1],frobenius(frobenius(y))),4);
            }
        }
        require(!memcmp(m.a,original.a,sizeof(m.a)),"incomplete ternary orbit");
    }
    for (int h = 0; h < 13; ++h) {
        int x = expt[rows[h].m];
        require(in_trace_kernel(x),"ternary line projection");
        for (int j = 0; j < rows[h].count; ++j) {
            int i = rows[h].shift[j];
            Matrix m = {0};
            put(m.a[0],x%27,3);
            put(m.a[1]+3,expt[i],4);
            put(m.a[2]+3,expt[i+step[rows[h].j]],4);
            append(&c,m);
        }
    }
    emit(&c,6995,"Kurz Appendix A.1 ternary trace kernel and orbit extensions");
}

int main(void) {
    ternary_seven();
    coset_4173();
    special_spreads();
    singer(8);
    singer(9);
    spreads();
    for (int base = 2; base <= 3; ++base) {
        base_field(base);
        Code c = {q,6,4,3,0,storage};
        augment_planes(&c);
        emit(&c,power(q,6)+2*q*q+2*q+1,"alternating expurgation and augmentation");
    }
    binary_lifts();
    expurgated();
    return 0;
}
