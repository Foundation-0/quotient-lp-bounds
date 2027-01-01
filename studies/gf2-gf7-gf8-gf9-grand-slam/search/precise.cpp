// Approximate simplex proposing bases. Add allowed weights in
// decreasing order. Emit bases for independent exact reconstruction by lp.py.
#include <algorithm>
#include <cmath>
#include <gmpxx.h>
#include <iostream>
#include <vector>
using namespace std;

using F = mpf_class;
using Z = mpz_class;
int main(int argc, char **argv) {
  mpf_set_default_prec(448);
  if (argc != 5 && argc != 6)
    return 1;
  const double tol = argc == 6 ? 1e-50 : 0;
  int q = stoi(argv[1]), n = stoi(argv[2]), lo = stoi(argv[3]),
      hi = stoi(argv[4]);
  int h = q == 2 ? 2 : 1, m = n / h, r = m - lo / h + 1;
  vector<vector<F>> A(m + 1, vector<F>(r + 1));
  vector<int> basis(m + 1), nb(r + 1);
  vector<double> w(n + m + 1, 1);
  for (int j = 0; j <= r; j++) {
    int x = j == 0 ? 0 : (m + 1 - j) * h;
    nb[j] = x;
    vector<Z> a(m + 1);
    a[0] = 1;
    a[1] = (q - 1) * n - q * x;
    for (int i = 1; i < m; i++)
      a[i + 1] =
          ((a[1] - (q - 2) * i) * a[i] - (q - 1) * (n - i + 1) * a[i - 1]) /
          (i + 1);
    for (int i = 0; i <= m; i++)
      A[i][j] = a[i];
  }
  for (int i = 1; i <= n; i++) {
    w[i] = w[i - 1] * sqrt((q - 1) * (n - i + 1.) / i);
    if (i <= m) {
      basis[i] = n + i;
      w[n + i] = w[i];
    }
  }

  for (int R = 1; R <= r; R++) {
    int steps = 0, d = (m + 1 - R) * h;
    while (true) {
      int in = 0, out = 0;
      double best = 0;
      for (int j = 1; j <= R; j++)
        if (A[0][j] > tol) {
          double mult = w[nb[j]], ss = 1;
          for (int i = 1; i <= m; i++) {
            double a = A[i][j].get_d() * mult / w[basis[i]];
            ss += a * a;
          }
          double price = A[0][j].get_d() * mult / sqrt(ss);
          if (price > best) {
            in = j;
            best = price;
          }
        }
      if (!in)
        break;
      for (int i = 1; i <= m; i++)
        if (A[i][in] < -tol) {
          if (!out || A[i][0] * A[out][in] > A[out][0] * A[i][in])
            out = i;
        }
      if (!out || ++steps > 500)
        return 2;
      F u;
      F t = -1 / A[out][in];
      A[out][in] = -1;
      for (int j = 0; j <= r; j++)
        A[out][j] *= t;
      for (int i = 0; i <= m; i++)
        if (i != out) {
          F p = A[i][in];
          A[i][in] = 0;
          for (int j = 0; j <= r; j++) {
            u = p * A[out][j];
            A[i][j] += u;
          }
        }
      swap(basis[out], nb[in]);
    }
    if (d <= hi) {
      cout << d << ' ' << steps << " :";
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
