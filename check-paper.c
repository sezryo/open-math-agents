/* Optional cross-check of the large-index bound in Meng's manuscript.
   Input rows are written by check-paper.py. Directly enumerate every
   feasible (d,x), omitting the analytic and bisection shortcuts. */
#include <stdio.h>

typedef long long Int;

static inline Int smaller(Int a, Int b) { return a < b ? a : b; }
static inline Int larger(Int a, Int b) { return a > b ? a : b; }
static inline Int D(Int n) { return n * (n + 1) / 2; }

int main(void) {
    Int b, t, steps, omega, allowance;
    Int triples = 0, ranks = 0, pairs = 0, smallest = 1000000000000LL;
    while (scanf("%lld %lld %lld %lld %lld", &b, &t, &steps,
                 &omega, &allowance) == 5) {
        if (t < 1 || t > b || b >= 1024 || steps < 0 || steps >= 1024 ||
            omega < 1 || omega >= 1024 || allowance < 0 || allowance > 1000000000)
            return 1;
        ++triples;
        for (Int d = 2; d <= b; ++d) {
            ++ranks;
            const Int e = b - d;
            Int weight = 0, sigma = 0, exact = 0;
            for (Int j = 0; j < e; ++j) {
                weight += D(d) + sigma;
                sigma += smaller(j, d);
                const Int R = j + 1, tail = e - R;
                if (R <= D(d))
                    exact = larger(exact, (R + sigma) * tail +
                                   smaller(d, R) * (tail * (tail - 1) / 2));
            }
            const Int major = 2 * d < e ?
                (2 * d * e * (e - d) + (e - d) * (e - d)) / 4 : e * e * e / 8;
            if (exact > major)
                return 1;
            Int top = 0;
            for (Int x = 2; x <= d; ++x) {
                const Int least = larger(0, t - x);
                if (least > e)
                    continue;
                ++pairs;
                /* Costs times four. As the cost is affine in y, check
                   both endpoints of the entire allowed y interval. */
                const Int fixed = 4 * D(d - x) + x * x;
                const Int moved = 2 * (D(d) - D(d - x));
                top = larger(top, larger(e * moved, (e - least) * fixed + least * moved));
            }
            const Int core = smaller(4 * weight, 4 * (d + 2 * e +
                                     (b <= 64 ? exact : major)) + top);
            const Int gap = 20 * allowance -
                (5 * core + 10 * steps * d * (2 * b - d) + 24 * omega * d);
            if (gap < 0) {
                fprintf(stderr, "Failed at b=%lld d=%lld t=%lld gap=%lld\n", b, d, t, gap);
                return 1;
            }
            smallest = smaller(smallest, gap);
        }
    }
    printf("%lld triples, %lld ranks, %lld (rank,x) pairs.\n", triples, ranks, pairs);
    printf("Minimum slack in units of 1/20 of a bit = %lld.\n", smallest);
    return triples == 31096 && ranks == 16475333 && pairs == 5514711065LL &&
           feof(stdin) ? 0 : 1;
}
