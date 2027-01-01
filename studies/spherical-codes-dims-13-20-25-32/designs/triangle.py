"""RM(1,4) latitude construction, generated without public coordinates."""
from decimal import Decimal, localcontext
from pathlib import Path

HERE = Path(__file__).resolve().parent
D = Decimal


def rows(size):
    if size not in (95, 96, 97, 98):
        raise ValueError(size)
    gap = D(["7.95e-12", "4.50e-12", "1.35e-12", "7.50e-13"][size-95])
    t = D(1)/7 - gap
    c = ((9*t - 1)/8).sqrt()
    d = (t - c*c).sqrt()
    q = D("-0.7559")
    p = (1 - q*q).sqrt()
    a = (1 - t).sqrt()

    def b(h):
        # Positive root of a sqrt(1-b^2-h^2) / 4 = t + c b.
        A, B, C = 1-t+16*c*c, 32*t*c, 16*t*t-(1-t)*(1-h*h)
        return ((B*B-4*A*C).sqrt()-B)/(2*A)

    def root(fun, upper):
        lo, hi = D(0), upper
        if not fun(lo) < 0 < fun(hi):
            raise ValueError("Unbracketed latitude")
        for _ in range(150):
            mid = (lo+hi)/2
            if fun(mid) < 0:
                lo = mid
            else:
                hi = mid
        return (lo+hi)/2

    # Omit the positive pole at odd sizes. Its absence allows a higher
    # starting latitude on that side, limited only by the first signed pair.
    minus = root(lambda u: q*b(u)+p*u-t, D("0.7"))
    plus = (root(lambda u: 2*(b(u)**2+u*u)-1-t, D("0.8"))
            if size % 2 else minus)
    heights = []
    for k in range(8):
        if k == 7 and size < 97:
            heights.append(D("1.85e-6") if size == 95 else D(0))
            break
        heights.extend((plus, -minus))
        if k < (6 if size < 97 else 7):
            plus = root(lambda u: b(plus)*b(u)+plus*u-t, plus)
            minus = root(lambda u: b(minus)*b(u)+minus*u-t, minus)
    for j,h in enumerate(heights):
        B = b(h)
        r = (1-B*B-h*h).sqrt()
        for sign in [1, -1]:
            first = [D(0)]*16
            first[j] = sign*r
            yield [*first, B, D(0), h]

    for side in [1, -1]:
        for i in range(16):
            first = []
            for j in range(16):
                f = (i & j).bit_count()
                if side == -1:
                    f += (j >> 3)*((j >> 2) & 1) + ((j >> 1) & 1)*(j & 1)
                first.append((-1)**f * a/4)
            for sign in [1, -1]:
                yield [*(sign*x for x in first), -c, side*d, D(0)]
    for sign in ([-1] if size % 2 else [1, -1]):
        yield [*([D(0)]*16), q, D(0), sign*p]


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 55
        (HERE/"wins").mkdir(exist_ok=True)
        for n in range(95, 99):
            rays = list(rows(n))
            if len(rays) != n or any(len(r) != 19 for r in rays):
                raise ValueError("Wrong shape")
            data = "".join(",".join(format(x, "f") for x in r)+"\n" for r in rays)
            (HERE/"wins"/f"d19_n{n}.csv").write_text(data, encoding="ascii")
