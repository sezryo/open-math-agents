#!/usr/bin/env python3
"""A second calculation for the two comparisons at m = 11 through 30.

Uses only the group-count table and the published rank counts at 1024.
This script never imports the paper verifier. It works in units of 1/L,
takes integer roots of moments, evaluates Gaussian coefficients by products,
and computes the S3 case by subtracting the all-fixed continuations.
Run with Python 3.10 or later.
"""
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb, factorial, prod
from pathlib import Path


def check(ok, *args):
    if not ok:
        raise ValueError(args)


def up(x, n):
    return (x + n - 1) // n


def root(x, n):
    """Ceiling nth root by bisection."""
    if x <= 1:
        return x
    left, right = 0, 1 << up(x.bit_length(), n)
    while right - left > 1:
        mid = (left + right) >> 1
        if mid**n < x:
            left = mid
        else:
            right = mid
    return right


def scale(x, L, m, n):
    """Ceiling of 10000 * x/L * 2^(m^2/n)."""
    return up(root((10_000*x)**n << (m*m), n), L)


def triangle(d):
    return comb(d+1, 2)


def sigma(d, r):
    return sum(min(d, j) for j in range(r))


@cache
def inject(d, k, q=2):
    if k < 0 or k > d:
        return 0
    return prod(q**d - q**i for i in range(k))


@cache
def sub(d, k, q=2):
    return inject(d, k, q) // inject(k, k, q) if 0 <= k <= d else 0


G = {}
for row in (Path(__file__).resolve().parent/"paper/anc/census.txt").read_text().splitlines():
    if row[0].isdigit():
        n, g = map(int, row.split())
        G[n] = g
G[3**7] = 9310
G[3**8] = G[3**9] = 5_937_876_645  # for 3^8 an upper bound
RANKS = {2: 2965, 3: 726896356, 4: 48006401770, 5: 745221348}


@cache
def lower(m):
    # Keep the lower bound used in the paper, computed via subspaces.
    return int(sum(Fraction(sub(triangle(d), m-d), inject(d, d)) for d in range(1, m)))


@cache
def all_rank(n, d):
    """Independent calculation of the pure rank bounds."""
    e = n-d
    if e == 0 or d == 1:
        return 1
    h = triangle(d)
    central = prod(2**(h + sigma(d, j)) - 1 for j in range(e))
    by_layer = 0
    for r in range(1, min(h, e)+1):
        count = sub(h, r)
        for j in range(r, e):
            count *= 2**(h + sigma(d, r) + min(d, r)*(j-r)) - 1
        by_layer += count
    return min(central, by_layer)


@cache
def all_groups(n):
    if n <= 10:
        return G[2**n]
    return min(sum(all_rank(n, d) for d in range(1, n+1)),
               all_groups(n-1) * 2**triangle(n-1))


@cache
def refined(n, d):
    cap = min(all_groups(n), all_rank(n, d))
    e = n-d
    if e == 1:
        return min(cap, 3*(1+d//2))
    if e in RANKS:
        return min(cap, RANKS[e] * prod(2**(e*i) for i in range(11-e, d+1)))
    return cap


@cache
def partitions(c, d):
    # Subtract 1 from each part, then transpose the diagram.
    rows = [1] + [0]*(c-d)
    for j in range(1, d+1):
        for k in range(j, c-d+1):
            rows[k] += rows[k-j]
    return rows[-1]


def ratios(m, L):
    """r[k]/L >= A_k/A_m by the marking inequality before taking logs."""
    r = [all_groups(b) for b in range(m)]
    tails = []
    for t in range(m+1):
        h = triangle(m-t)
        choices = sum(sub(h, j) for j in range(t+1))
        tails.append(min(L, choices*all_groups(m-t)))
    for b in range(1, m-1):
        k = m-b
        # Sum successive differences of the marking weight against tail counts.
        moment = min(L << (k*m), L+sum(tails[t]*(2**(k*t)-2**(k*(t-1)))
                                       for t in range(1, m+1)))
        r[b+1] = min(r[b+1], root(r[b]**(k-1)*moment, k))
    return r


@cache
def fixed_rank(m, d, c=0):
    """Normalized counts in the two versions of the marking lemma."""
    L = lower(m)
    delta = d if c else 0
    c = c or d
    e = m-c
    initial = partitions(c, d)

    def cap(n):
        v = refined(n, d)
        if delta:
            j = n-c
            v = min(v, initial*all_groups(j) << (j*triangle(d)+d*comb(j, 2)))
        return v

    tails = [L]
    for t in range(1, e+1):
        n = m-t
        h = triangle(d) + (sigma(d, n-d) if n > c else 0)
        v = min(L, cap(n)*sub(h, t), tails[-1])
        if t == e:
            for j in range(1, min(e, 5)+1):
                v = min(v, cap(c+j)*sub(triangle(d)-j, e-j))
        tails.append(v)
    tails.append(0)
    value = initial
    for k in range(e, 1, -1):
        moment = sum((tails[t]-tails[t+1])*inject(t, k) for t in range(k, e+1))
        value = min(cap(m+1-k), value*2**(k-1+delta) + root(value**(k-1)*moment, k))
    return value


@cache
def factor(n):
    out = Counter()
    x = 2
    while x*x <= n:
        while n % x == 0:
            out[x] += 1
            n //= x
        x += 1
    if n > 1:
        out[n] += 1
    return out


@cache
def gl(d):
    counts = Counter()
    for j in range(1, d+1):
        counts.update(factor(2**j-1))
    return counts


def normal(m, d):
    a = fixed_rank(m, d)
    three = a*max(2**d, 2**(d-1)+(3**gl(d)[3]-1)//2)
    rest = a*max([(p**k-1)//(p-1) for p, k in gl(d).items() if p > 3] + [0])
    # Sum increasing differences in the weights against upper tails.
    rest += a * 2**d
    tail = 0
    for c in reversed(range(d+1, m)):
        tail = min(a, tail+fixed_rank(m, d, c))
        rest += tail * 2**(c-1)
    return three, rest


@cache
def ways(n):
    # A layer can be any number of fixed vectors and any number of pairs.
    if n == 0:
        return 1
    return sum(ways(n-i-2*j) for i in range(n+1)
               for j in range((n-i)//2+1) if i+2*j > 0)


@cache
def cost(d, e):
    return max([0]+[sum(R+sigma(d, R)+min(d, R)*a for a in range(e-R))
                    for R in range(1, min(e, triangle(d))+1)])


@cache
def neither(a, odd5=False):
    total = 0
    for i in range(1, a):
        for d in range(2, a-i+1):
            e = a-i-d
            for x in range(2**i, d+1, 2**i):
                if odd5 and x < 4:
                    continue
                v = d-x
                h = triangle(v)+x*x//(8 if odd5 else 4)+v+1
                k = triangle(d)-triangle(v)
                bound = max(e*h, up(e*k, 3 if odd5 else 2))
                total += ways(e) << (x-2 + max(0, v-1) + v + cost(d, e) + bound)
    return total


def prime(a, normalized):
    return normalized*(2**a+2**up(6*a, 5)) + neither(a)


@cache
def symmetric(a):
    """All S3 extensions with at least four moved dimensions."""
    total = 0
    for d in range(2, a):
        e = a-1-d
        for x in range(2, d+1, 2):
            if x+e < 4:
                continue
            v = d-x
            f = triangle(v)+x*x//4
            z = (triangle(d)-f)//2

            def layers(fixed_only):
                if e == 0:
                    return 1
                ans = 0
                for R in range(1, e+1):
                    for q in range(1 if fixed_only else R//2+1):
                        p = R-2*q
                        initial = sub(f, p)*sub(z, q, 4) << (p*(v+1))
                        if not initial:
                            continue
                        finish = {e: 1}
                        for n in reversed(range(R, e)):
                            extra = R+sigma(d, R)+min(d, R)*(n-R)
                            # Convolve the two Gaussian sequences at this layer.
                            h = f-p+extra
                            k = z-q+extra//2
                            F = [sub(h, j) << (j*(v+1)) for j in range(e-n+1)]
                            Z = [sub(k, j, 4) for j in range(1 if fixed_only else (e-n)//2+1)]
                            finish[n] = sum(F[i]*Z[j]*finish[n+i+2*j]
                                            for j in range(len(Z))
                                            for i in range(int(j==0), len(F)-2*j))
                        ans += initial*finish[R]
                return ans

            count = layers(False) - (layers(True) if x == 2 else 0)
            init = sum(2**(v-2*j) for j in range(v//2+1))
            total += init*count
    return total


@cache
def solvable(a, i):
    ans = 0
    steps = min(i, 3)
    for d in range(4, a-i+1):
        e = a-i-d
        for x in range(4, d+1, 2):
            v = d-x
            init = 7**(x//2) << (v*triangle(i) + steps*(comb(v, 2)+2*comb(x//2, 2)))
            h = triangle(v) + (x//2)**2 + v*steps + triangle(i)
            k = triangle(d) - triangle(v) + x*steps
            layer = max(2*e*h, e*k)
            ans += (init*ways(e)) << (up(layer, 2)+cost(d, e))
    return ans


def four(m, r):
    a = m-3
    c = prime(a, r[a])
    answer = 2*c + (4*c+r[a])*2**a
    for i in range(5):
        answer += (G[9 << i]+G[15 << i])*solvable(a, i)
    for i, h in [(2, 1), (3, 3)]:
        b = a-i
        here = r[b] << ((i-2)*comb(b, 2))
        for d in range(4, b+1):
            e = b-d
            layer = max((e-y)*(4*triangle(d-x)+x*x)+2*y*(triangle(d)-triangle(d-x))
                        for x in range(2, d+1) for y in range(e+1) if x+y >= 4)
            copies = min(refined(b, d), 2**(d+2*e+cost(d, e)+up(layer, 4)))
            here += (copies*inject(d, d)*5**gl(d)[5]) << (d*e)
        answer += here << (h*b)
    return answer


@cache
def odd(p, k, d):
    if d == 1 or k == d:
        return 1
    if p**k in G:
        return G[p**k]
    return odd(p, k-1, d)*sub(triangle(d)+d*(k-1-d), 1, p)


def simple(u, a):
    """All possible orders of centreless minimal normal subgroups."""
    primes = factor(u)
    if a < 2 or len(primes) < 2:
        return
    for powers in product(*(range(j+1) for j in primes.values())):
        if sum(j > 0 for j in powers) < 2:
            continue
        v = prod(p**j for p, j in zip(primes, powers))
        for two in range(2, a+1):
            if 2**two >= v:
                break
            step = (v << two).bit_length()-1
            for count in range(1, a//two+1):
                if u % v**count:
                    break
                yield a-two*count, u//v**count, step**count * factorial(count)


def gl3(k):
    return sum(factor(3**i-1)[2] for i in range(1, k+1))


@cache
def counts(n):
    """All Sylow ranks for one order n at once."""
    a = (n & -n).bit_length()-1
    u = n >> a
    if n in G:
        return (0,)+(G[n],)*a if a else (G[n],)
    out = [0]*(a+1)
    if u == 1:
        return tuple([0]+[all_rank(a, d) for d in range(1, a+1)])
    if not a and len(factor(u)) == 1:
        ((p, k),) = factor(u).items()
        return (sum(odd(p, k, d) for d in range(1, k+1)),)

    # Remove elementary abelian kernels at odd primes.
    for p, k in factor(u).items():
        for j in range(1, k+1):
            classes = 1 + sub(j*triangle(k-j), 1, p)
            for d, rest in enumerate(counts(n//p**j)):
                mult = 2**d if (p, j) == (3, 1) else n//p**k
                out[d] += rest * mult * classes
    # Lift all quotient ranks at once after removing an elementary 2-kernel.
    for j in range(1, a+1):
        mult = 1 if j == 1 else (u-1)//j
        if not mult:
            continue
        for d, rest in enumerate(counts(n >> j)):
            if not rest:
                continue
            h = triangle(d) + sigma(d, a-j-d)
            for lift in range(j+1):
                if d+lift:
                    out[d+lift] += (mult * rest * sub(j, lift)) << (h*(j-lift))
    for b, v, mult in simple(u, a):
        for d, rest in enumerate(counts(v << b)):
            add = 2*rest*mult**(d+sum(factor(v).values()))
            for new in range(max(d, 1), d+a-b+1):
                out[new] += add

    if len(factor(u)) == 1:
        ((p, k),) = factor(u).items()
        if k == 1:
            for d in range(1, a+1):
                out[d] = min(out[d], prime(a, min(all_groups(a), all_rank(a, d))))
        if p == 3 and a in (1, 2):
            bound = counts(u)[0] << (a*gl3(k))
            if a == 2:
                aa = 3**((k-1)**2) + (counts(u//3)[0]-1)*3**((k-1)*(k-2))
                bound += aa*3**(k-1) << gl3(k-1)
            for d in range(1, a+1):
                out[d] = min(out[d], bound)
        if u == 9 and 8 <= a <= 10:
            bound = (2*prime(a, G[2**a])+G[2**a]) << a
            bound += sum(G[9 << i]*solvable(a, i) for i in range(5))
            for d in range(1, a+1):
                out[d] = min(out[d], bound)
    if u < 32 and a:
        cap = [0, 0, 1, 2, 4, 5][u.bit_length()]
        out[a] = min(out[a], sum(G[u << i]*comb(u-1+a-i, a-i)
                                 for i in range(min(a, cap)+1)))
    return tuple(out)


def bin_count(m, a, b, V):
    """Evaluate the bounds on groups with odd part 3^b z and z <= V."""
    c = 0
    while 5**(c+1) <= V:
        c += 1
    Y = (V-1).bit_length() if c else 0
    n = a+b+c
    k = min(a//2, c, n//4, 10*m//59)
    words = (4**n*factorial(n))//(factorial(a)*factorial(b))
    actions = m**(k*(n-2*k))
    wt = max(sum(triangle(d)+sigma(d, j) for j in range(a-d)) for d in range(a+1))
    threes = 3**(b*(b//2)*(b-b//2)//2)
    pairs = a*b+up(a*Y, 2)+b*Y+max(c-1, 0)*(Y-c)
    return words*actions*threes << (wt+up(c*c*Y, 8)+pairs)


def remaining(m, L):
    total = explicit = 0
    h = m+1
    # Sum every order through m=17. Further on, use the short interval bound
    # unless a whole bin might contribute more than 2^(-m^2/50-12).
    for a in range(m-3):
        start, stop = 2**(m-a), 2**(h-a)
        if m <= 17:
            for u in range(start+1, stop, 2):
                total += sum(counts(u << a))
                explicit += 1
            continue
        b, power = 0, 1
        while power < stop:
            V = (stop-1)//power
            bound = V*bin_count(h, a, b, V)
            if bound << (up(m*m, 50)+12) <= L:
                total += bound
            else:
                for z in range(start//power+1, V+1):
                    if z % 2 and z % 3:
                        total += sum(counts((z*power) << a))
                        explicit += 1
            b, power = b+1, power*3
    return total, explicit


def main():
    print(" m  S bound   p=3    p>=5   r=3   r=4   r>=5  T bound   individual orders")
    for m in range(11, 31):
        L = lower(m)
        r = ratios(m, L)
        old = 2*sum(fixed_rank(m, d) for d in range(1, m))
        three, large = map(sum, zip(*(normal(m, d) for d in range(1, m))))
        three += symmetric(m-1) + (r[m-3] << (2*(m-3)+1))
        large += neither(m-1, True)
        small = 2*prime(m-2, r[m-2])
        mid = four(m, r)
        tail, expanded = remaining(m, L)
        total = old + max(three, large) + small + mid + tail
        check((old**20 << (m*m)) < L**20, m, "S")
        check((total**50 << (m*m)) < L**50, m, "T")
        # The two main columns include the preceding order. All other
        # columns are single contributions scaled with denominator 50.
        fields = [scale(old, L, m, 20)]
        fields += [scale(v, L, m, 50) for v in (three, large, small, mid, tail, total)]
        print(f"{m:2d}", " ".join(f"{v:6d}" for v in fields), f"{expanded:12d}")
    print("All comparisons at m = 11 through 30 passed. Scaled bounds in ten-thousandths.")


if __name__ == "__main__":
    main()
