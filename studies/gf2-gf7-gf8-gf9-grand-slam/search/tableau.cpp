// Rational primal simplex with a common denominator. Add allowed weights in
// decreasing order. Emit bases for independent exact reconstruction by lp.py.
#include <algorithm>
#include <cmath>
#include <gmpxx.h>
#include <iostream>
#include <vector>
using namespace std;
using Z = mpz_class;
int main(int argc, char **argv) {
  if (argc != 5)
    return 1;
  int q = stoi(argv[1]), n = stoi(argv[2]), lo = stoi(argv[3]),
      hi = stoi(argv[4]);
  int h = q == 2 ? 2 : 1, m = n / h, r = m - lo / h + 1;
  vector<vector<Z>> A(m + 1, vector<Z>(r + 1));
  vector<int> basis(m + 1), nb(r + 1);
  vector<double> logw(n + m + 1);
  for (int j = 0; j <= r; j++) {
    int x = j == 0 ? 0 : (m + 1 - j) * h;
    nb[j] = x;
    A[0][j] = 1;
    A[1][j] = (q - 1) * n - q * x;
    for (int i = 1; i < m; i++)
      A[i + 1][j] = ((A[1][j] - (q - 2) * i) * A[i][j] -
                     (q - 1) * (n - i + 1) * A[i - 1][j]) /
                    (i + 1);
  }
  for (int i = 1; i <= n; i++) {
    logw[i] = logw[i - 1] + log2((q - 1) * (n - i + 1.) / i) / 2;
    if (i <= m) {
      basis[i] = n + i;
      logw[n + i] = logw[i];
    }
  }
  Z den = 1, u, piv, g;
  int total = 0;
  for (int R = 1; R <= r; R++) {
    int steps = 0, d = (m + 1 - R) * h;
    while (true) {
      int in = 0, out = 0;
      double best = 0;
      for (int j = 1; j <= R; j++)
        if (A[0][j] > 0) {
          long expo;
          double v = mpz_get_d_2exp(&expo, A[0][j].get_mpz_t());
          double norm = -logw[nb[j]] * 2;
          double ss = 1;
          long e;
          double base = mpz_get_d_2exp(&e, den.get_mpz_t());
          double denlog = log2(base) + e;
          for (int i = 1; i <= m; i++)
            if (A[i][j] != 0) {
              long x;
              double u = mpz_get_d_2exp(&x, A[i][j].get_mpz_t());
              double dx = (log2(abs(u)) + x - denlog - logw[basis[i]]) * 2;
              if (dx > norm) {
                ss = ss * exp2(norm - dx) + 1;
                norm = dx;
              } else
                ss += exp2(dx - norm);
            }
          double price = log2(v) + expo - 0.5 * (norm + log2(ss));
          if (!in || (steps > 4 * m ? nb[j] < nb[in] : price > best))
            in = j, best = price;
        }
      if (!in)
        break;
      for (int i = 1; i <= m; i++)
        if (A[i][in] < 0) {
          if (!out) {
            out = i;
            continue;
          }
          u = A[i][0] * A[out][in] - A[out][0] * A[i][in];
          if (u > 0 || (u == 0 && basis[i] < basis[out]))
            out = i;
        }
      if (!out || ++steps > 1500)
        return 2;
      total++;
      piv = -A[out][in];
      for (int i = 0; i <= m; i++)
        if (i != out) {
          for (int j = 0; j <= r; j++)
            if (j != in) {
              auto a = A[i][j].get_mpz_t();
              mpz_mul(a, a, piv.get_mpz_t());
              mpz_addmul(a, A[i][in].get_mpz_t(), A[out][j].get_mpz_t());
            }
          A[i][in] *= -den;
        }
      A[out][in] = -den;
      for (int j = 0; j <= r; j++)
        A[out][j] *= den;
      den *= piv;
      swap(basis[out], nb[in]);
      g = den;
      for (int i = 0; i <= m && g > 1; i++)
        for (int j = 0; j <= r && g > 1; j++)
          mpz_gcd(g.get_mpz_t(), g.get_mpz_t(), A[i][j].get_mpz_t());
      if (g > 1) {
        for (auto &row : A)
          for (auto &x : row)
            mpz_divexact(x.get_mpz_t(), x.get_mpz_t(), g.get_mpz_t());
        den /= g;
      }
    }
    if (d <= hi) {
      cout << d << ' ' << steps << ' ' << total << ' '
           << mpz_sizeinbase(den.get_mpz_t(), 2) << " :";
      for (int i = 1; i <= m; i++)
        if (basis[i] <= n)
          cout << ' ' << basis[i];
      cout << " :";
      for (int j = 1; j <= R; j++)
        if (nb[j] > n)
          cout << ' ' << nb[j] - n;
      cout << endl;
    }
  }
}
