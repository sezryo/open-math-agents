#!/usr/bin/env python3
"""Exact finite checks for the dyadic group-counting theorem. Python 3.10+.

All the logarithms in comparisons are directed bounds, calculated with
integers. Inputs are census.txt and actions.txt. No network, CAS or third-party
packages are used here. Run the GAP scripts to regenerate both files.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import comb, factorial, prod
from pathlib import Path


def require(test, *where):
    if not test:
        raise ArithmeticError(where)


def ceildiv(n, d):
    return -((-n) // d)


def lg(n):
    """Ceiling of log2 n, n positive."""
    require(n >= 1, n)
    return (n - 1).bit_length()


def v2(n):
    return (n & -n).bit_length() - 1


def factors(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            yield p, e
        p += 1 if p == 2 else 2
    if n > 1:
        yield n, 1


def floorlog(n, base):
    e = 0
    while n >= base:
        n //= base
        e += 1
    return e


def data():
    raw = Path(__file__).with_name("census.txt").read_bytes()
    require(sha256(raw).hexdigest() == "79b9e8ae8092002e1e2c8afd3ee305a86242829e0b61c523c20fc6148d87dff2",
            "Unexpected census. Regenerate it with GAP.")
    counts = [0]
    simple = []
    n7 = 0
    for row in raw.decode("ascii").splitlines():
        if row.startswith("S "):
            n, a = map(int, row.split()[1:])
            simple.append((n, a))
        elif row.startswith("G 2187 "):
            n7 = int(row.split()[2])
        else:
            n, g = map(int, row.split())
            require(n == len(counts) and g > 0, n, g)
            counts.append(g)
    require(len(counts) == 2001 and len(simple) == 22 and n7 == 9310, "GAP data")
    return counts, simple, n7


G, SIMPLE, THREE7 = data()
STATS = Counter()
# Additional census inputs from Burrell, as cited in the paper.
THREE9 = 5_937_876_645
# At order 1024, the last group numbers in ranks 4 through 8 (GRPS1024).
END = {4: 8_844_836, 5: 754_066_184, 6: 48_760_467_954,
       7: 49_487_364_310, 8: 49_487_367_275}


def action_data():
    raw = Path(__file__).with_name("actions.txt").read_bytes()
    require(sha256(raw).hexdigest() == "a06af3bdd3ef3d1ec2d55f63a60236510bdb3a181c8793644eb5aea57ebdcb0b",
            "Unexpected action counts. Regenerate them with GAP.")
    return {row.split()[0]: int(row.split()[1]) for row in raw.decode("ascii").splitlines()}


ACTIONS = action_data()


@cache
def gl_odd_parts(d):
    """For primes >= 5, list the p-parts of |GL_d(2)| that exceed 1."""
    vals = Counter()
    for j in range(2, d + 1):
        for p, e in factors((1 << j) - 1):
            if p >= 5:
                vals[p] += e
    return {p: p**e for p, e in vals.items()}


def nontrivial(d):
    return max(((q - 1) // (p - 1) for p, q in gl_odd_parts(d).items()), default=0)


def linear(v):
    """Sum of 2-adic GL valuations for the odd prime powers in v."""
    return sum(v2(p**j - 1) for p, e in factors(v) for j in range(1, e + 1))


def quotient_caps():
    for n, a in SIMPLE:
        w = n >> v2(n)
        require(15 <= w < 1024 and 3**(2 * (v2(a) + 1)) <= w**5, n, a)
    require([(n, a) for n, a in SIMPLE if (n >> v2(n)) <= 21]
            == [(60, 120), (168, 336)], "small socles")
    maxima = {}
    for u in range(3, 256, 2):
        cap = linear(u)
        for n, aut in SIMPLE:
            w = n >> v2(n)
            if u % w == 0:
                cap = max(cap, linear(u // w) + v2(aut))
        if u == 225:  # Also allow A_5 times A_5.
            cap = max(cap, 7)
        r = u.bit_length()
        maxima[r] = max(cap, maxima.get(r, 0))
        if r == 4 and cap >= 4:
            require(u == 9, u, cap)
        if r == 5 and cap >= 4:
            require(u in (17, 21, 25, 27), u, cap)
        if r == 7 and cap >= 8:
            require(u == 81, u, cap)
    require(maxima == {2: 1, 3: 2, 4: 4, 5: 5, 6: 6, 7: 9, 8: 10}, maxima)
    return maxima


CAP = quotient_caps()


def D(d):
    return d * (d + 1) // 2


def sigma(d, e):
    s = min(d, e)
    return s * e - D(s)


def weight(d, e):
    return e * D(d) + comb(e, 3) - comb(max(e - d, 0), 3)


@cache
def max_weight(a):
    return max((weight(d, a - d) for d in range(1, a + 1)), default=0)


@cache
def gaussian(n, t):
    if t < 0 or t > n:
        return 0
    if t == 0:
        return 1
    return gaussian(n - 1, t - 1) + (gaussian(n - 1, t) << t)


def gauss_upper(n, t):
    require(0 <= t <= n, n, t)
    return 1 << min(n * t, t * (n - t) + 2)


@cache
def rank_count(b, d):
    """Upper bound at a given generator rank, including the first-layer bound."""
    if b == d or d == 1:
        return 1
    e = b - d
    total = 0
    for R in range(1, min(e, D(d)) + 1):
        power = (e - R) * (D(d) + sigma(d, R)) + min(d, R) * comb(e - R, 2)
        total += gauss_upper(D(d), R) << power
    return min(1 << weight(d, e), total)


@cache
def upper(b):
    if b <= 10:
        return G[1 << b]
    return min(sum(rank_count(b, d) for d in range(1, b + 1)),
               upper(b - 1) << comb(b, 2))


@cache
def lower(m):
    """Floor of the sum of the orbit lower bounds."""
    def onto(n, r):
        return prod((1 << n) - (1 << j) for j in range(r))
    return int(sum(Fraction(onto(D(d), m - d), onto(d, d) * onto(m - d, m - d))
                   for d in range(1, m) if m - d <= D(d)))


# All logarithmic ratios below are in units 1/Z. Keep the top 16 bits
# before raising to the Z-th power. This only enlarges the enclosures.
Z = 128


def log_up(n):
    s = max(0, n.bit_length() - 16)
    return s * Z + lg(ceildiv(n, 1 << s)**Z)


def log_down(n):
    s = max(0, n.bit_length() - 16)
    return s * Z + ((n >> s)**Z).bit_length() - 1


def higman(m):
    if m <= 88:
        return log_down(lower(m))
    return 2 * m * m * (m - 6) * Z // 27


def ratios(m):
    """Gamma[r]/Z <= log2(A_m / A_(m-r)), including r=1."""
    L = higman(m)
    if m <= 88:
        low = lower(m)
        tail = [low]
        for t in range(1, m + 1):
            b = m - t
            h = D(b)
            k = min(h, t)
            j = min(h // 2, k)
            # Sum of the first k+1 Gaussian binomials, enlarged.
            cap = (k + 1) * gauss_upper(h, j)
            if k > h // 2:
                # The maximum at floor(h/2) is bounded using the +2 form.
                cap = (k + 1) << (j * (h - j) + 2)
            tail.append(min(low, upper(b) * cap))
        values = [L - log_up(upper(b)) for b in range(m + 1)]
    else:
        values = [L] + [L - ceildiv(2 * Z * b**3, 25) - Z * b * b // 8 - 2 * Z * lg(b)
                        for b in range(1, m + 1)]
    for b in range(1, m - 1):
        k = m - b
        if m <= 88:
            cap = sum(term << (k * t) for t, term in enumerate(tail))
            loss = min(Z * k * m, log_up(cap) - L)
        else:
            loss = Z * k * m
        values[b + 1] = max(values[b + 1], ((k - 1) * values[b] - loss) // k)
    return values[::-1]


def relative(num, c):
    # Convexity of 2^(-x) bounds it above by the chord on [0, 1].
    whole, rem = divmod(c, Z)
    require(whole >= 0, c)
    return Fraction(num * (2 * Z - rem), (2 * Z) << whole)


def divisors(n):
    out = [1]
    for p, e in factors(n):
        out += [u * p**j for u in out for j in range(1, e + 1)]
    return out


def simple_options(a, u):
    """Overcount the possible nonabelian minimal normal subgroups T^k."""
    for v in divisors(u):
        if v < 15 or len(list(factors(v))) < 2:
            continue
        for j in range(2, min(a + 1, lg(v))):
            o = v << j
            k = 1
            while j * k <= a and u % v**k == 0:
                yield j * k, u // v**k, (o.bit_length() - 1)**k * factorial(k)
                k += 1


@cache
def odd_power(p, k, d):
    if k == d or d == 1:
        return 1
    if p**k < len(G):
        return G[p**k]
    if p == 3 and k <= 9:
        return THREE7 if k == 7 else THREE9
    h = D(d) + d * (k - d - 1)
    return odd_power(p, k - 1, d) * ((p**h - 1) // (p - 1))


@cache
def relations(n, d):
    return D(d) + sigma(d, n - d)


@cache
def mixed(a, u, d):
    """Bound at order 2^a u, for Sylow 2-subgroup of generator rank d."""
    if not (0 <= d <= a and (d == 0) == (a == 0)):
        return 0
    n = u << a
    if n < len(G):
        return G[n]
    if u == 1:
        return rank_count(a, d)
    fac = list(factors(u))
    if not a and len(fac) == 1:
        p, k = fac[0]
        if p == 3 and k <= 9:
            return THREE7 if k == 7 else THREE9
        return sum(odd_power(p, k, j) for j in range(1, k + 1))

    total = 0
    for p, k in fac:
        for t in range(1, k + 1):
            actions = (1 << d) if (p, t) == (3, 1) else n // p**k
            classes = 1 + (p**(t * D(k - t)) - 1) // (p - 1)
            total += actions * classes * mixed(a, u // p**t, d)
    for t in range(1, min(a, u - 1) + 1):
        actions = 1 if t == 1 else (u - 1) // t
        for s in range(max(0, t - a + d), min(t, d) + 1):
            j = d - s
            ways = actions * gaussian(t, s) * mixed(a - t, u, j)
            total += ways << ((t - s) * relations(a - t, j))
    for loss, v, out in simple_options(a, u):
        odd_generators = sum(e for p, e in factors(v))
        for j in range(max(0, d - loss), min(d, a - loss) + 1):
            total += 2 * out**(j + odd_generators) * mixed(a - loss, v, j)

    # Alternative upper bounds for selected orders and ranks.
    if len(fac) == 1 and fac[0][1] == 1:
        total = min(total, normal(a) * min(upper(a), rank_count(a, d)) + frobenius(a))
    if a in (1, 2) and len(fac) == 1 and fac[0][0] == 3:
        k = fac[0][1]
        cap = direct(0, u) << (a * linear(u))
        if a == 2:
            base = direct(0, u // 3)
            images = 3**((k - 1)**2) + (base - 1) * 3**((k - 1) * (k - 2))
            cap += (images * 3**(k - 1)) << linear(u // 3)
        total = min(total, cap)
    if u == 9 and 8 <= a <= 10:
        c = normal(a) * upper(a) + frobenius(a)
        cap = ((2 * c + upper(a)) << a) + sum(G[9 << i] * solvable4(a + 3, i)
                                                for i in range(5))
        total = min(total, cap)
    if d == a and u < 32:
        cap = sum(G[u << i] * comb(u + a - i - 1, a - i)
                  for i in range(min(a, CAP[u.bit_length()]) + 1))
        total = min(total, cap)
    return total


def direct(a, u):
    return sum(mixed(a, u, d) for d in range(int(a > 0), a + 1))


def broad(r, a):
    """Uniform log bound for all odd u < 2^r, at order 2^a u."""
    h = 53 * r // 84
    m, n = r + a, h + a
    k = min(a // 2, h // 2, n // 4)
    return (max_weight(a) + ceildiv(r**3, 20)
            + ceildiv(53 * (2 * r * a + r * r), 168)
            + 2 * n + h * lg(m)
            + min(k * (n - 2 * k) * lg(m), ceildiv(m * m * lg(m), 11)))


def bin_bound(m, a, b, limit):
    """Uniform log bound when u=3^b z, z <= limit, gcd(6,z)=1."""
    c = floorlog(limit, 5)
    Y = lg(limit) if c else 0
    n = a + b + c
    k = min(a // 2, c, n // 4, 10 * m // 59)
    pure = max_weight(a) + ceildiv(8 * ((b // 2) * (b - b // 2) * b // 2), 5)
    pure += ceildiv(c * c * Y, 8)
    mix = a * b + ceildiv(a * Y, 2) + b * Y + max(c - 1, 0) * (Y - c)
    paths = 2 * n + lg(factorial(n) // (factorial(a) * factorial(b)))
    return pure + mix + paths + k * (n - 2 * k) * lg(m)


def many_orders(m, first_r, budget):
    """Upper bound on the actual sum over all top-interval orders with r >= first_r."""
    total = 0
    for r in range(first_r, m + 1):
        a = m - r
        U = (1 << r) - 1
        for b in range(floorlog(U, 3) + 1):
            limit = U // 3**b
            bound = limit << bin_bound(m, a, b, limit)
            if (bound << (budget + 12)) <= lower(m - 1):
                total += bound
                STATS["bins"] += 1
            else:
                STATS["expanded"] += 1
                for z in range((1 << (r - 1)) // 3**b + 1, limit + 1):
                    if z % 6 in (1, 5):
                        total += direct(a, 3**b * z)
                        STATS["orders"] += 1
    return total


@cache
def extra(d, e):
    """Accumulated cokernel bound for the lower 2-series."""
    if d + e <= 64:
        return max(((R + sigma(d, R)) * (e - R) + min(d, R) * comb(e - R, 2)
                    for R in range(1, min(e, D(d)) + 1)), default=0)
    if 2 * d < e:
        return (2 * d * e * (e - d) + (e - d)**2) // 4
    return e**3 // 8


@cache
def splits(e):
    """Compositions with an even nonfixed dimension in each layer."""
    if not e:
        return 1
    return sum((size // 2 + 1) * splits(e - size) for size in range(1, e + 1))


@cache
def frobenius(a, large_prime=False):
    """Neither Sylow normal. With large_prime use the savings available for p >= 5."""
    total = 0
    degree = 3 if large_prime else 2
    for b in range(2, a):
        order = 1 << (a - b)
        start = max(4, order) if large_prime else order
        for d in range(start, b + 1):
            e = b - d
            for x in range(start, d + 1, order):
                v = d - x
                fixed = D(v) + x * x // (8 if large_prime else 4)
                rate = max(degree * (fixed + v + 1), D(d) - D(v))
                cost = x - 2 + max(0, v - 1) + v + ceildiv(e * rate, degree) + extra(d, e)
                total += splits(e) << cost
    return total


def normal(a):
    return (1 << a) + (1 << ceildiv(6 * a, 5))


def check_support(b, t, steps, omega, allowance):
    """True if the allowance covers the kernel and action at each rank."""
    if 18 * t >= b:
        rough = ceildiv(57 * b**3 + 300 * b**2, 800) + 2 * b
        if rough + ceildiv(5 * steps * b**2 + 12 * omega * b, 10) <= allowance:
            return True
    for d in range(2 if t else 1, b + 1):
        e = b - d
        room = allowance - ceildiv(5 * steps * d * (2 * b - d) + 12 * omega * d, 10)
        if weight(d, e) <= room:
            continue
        if not t:
            return False
        limit = 4 * (room - d - 2 * e - extra(d, e))

        def A(x):
            return 4 * D(d - x) + x * x

        # A is convex, B is increasing. Subdivide only if necessary.
        stack = [(max(2, t - e), d)]
        while stack:
            l, h = stack.pop()
            fixed = max(A(l), A(h))
            moved = 2 * (D(d) - D(d - h))
            y = e if moved >= fixed else max(0, t - h)
            if (e - y) * fixed + y * moved <= limit:
                continue
            if l == h:
                return False
            mid = (l + h) // 2
            stack.extend([(l, mid), (mid + 1, h)])
    return True


@cache
def quotient(r, i):
    if ((1 << r) - 1) << i < len(G):
        return lg(max(G[u << i] for u in range((1 << (r - 1)) + 1, 1 << r, 2)))
    if r <= 8:
        return min(broad(r, i), lg(max(direct(i, u) for u in range((1 << (r - 1)) + 1, 1 << r, 2))))
    return broad(r, i)


def certify_strip(m, r, gamma, budget):
    """Reserve 2^(-budget-r)/h^2 for each piece, order and valuation."""
    h = m + 1
    a = h - r
    charge = budget + r + 2 * lg(h)
    if r > 3 and Z * (broad(r, a) + charge) <= higman(m):
        STATS["broad"] += 1
        return

    omega = 53 * r // 84
    # For a prime take i = 1 to majorize every positive valuation separately.
    cap = CAP.get(r, 8 * r // 5 - 1)
    if r <= 3:
        omega, cap = 1, 1
    for i in range(1 + min(a, cap)):
        b = a - i
        y = 0 if r <= 3 else quotient(r, i)
        room = gamma[m - a] // Z - charge - y - i * a
        if r > 3 and room >= b * b + (r + 2) * b:
            STATS["bulk"] += 1
            continue

        require(b > 0, m, r, i, b)
        t = max(0, 1 + (room - omega * lg(b + 1)) // (2 * b * omega))
        if r == 5 and t % 2:
            t += 1
        if t > b:
            STATS["small_only"] += 1
            continue
        # When t = 0 the second count applies to all groups.
        steps = min(3, i) if r in (4, 5) else min(7, i) if r == 7 else i
        allowance = higman(m) // Z - b * D(i) - y - lg(b) - charge
        require(check_support(b, t, steps, omega, allowance), m, r, i, b, t)
        STATS["split" if t else "all_ranks"] += 1


def root_ceiling(n, k):
    """Ceiling of n^(1/k), by decreasing integer Newton steps."""
    if n <= 1:
        return n
    v = 1 << ceildiv(n.bit_length(), k)
    while True:
        u = ((k - 1) * v + n // v**(k - 1)) // k
        if u >= v:
            z = v + int(v**k < n)
            require((z - 1)**k < n <= z**k, "root", k)
            return z
        v = u


@cache
def pure_bound(n, d):
    """Use the rank data at 1024, with smaller or larger generator rank."""
    e = n - d
    cap = min(rank_count(n, d), upper(n))
    if e == 1:
        return min(cap, 3 * (1 + d // 2))
    if 2 <= e <= 5:
        j = 10 - e
        count = END[j] - END[j - 1]
        return min(cap, count << (e * (D(d) - D(min(j, d)))))
    return cap


@cache
def partitions(n, d):
    """Partitions of n with d positive parts."""
    if d == 0:
        return int(n == 0)
    if n < d:
        return 0
    return partitions(n - 1, d - 1) + partitions(n - d, d)


@cache
def marked_difference(t, k):
    def markings(j):
        return prod((1 << j) - (1 << i) for i in range(k))
    return markings(t) - markings(t - 1)


@cache
def previous_rank(m, d, c=None):
    """Upper bound on L_m times a fraction of A_m at the preceding order.

    Without c, preserve the generator rank d. With c, preserve also
    the order 2^c of the abelianization.
    """
    derived = c is not None
    if not derived:
        c = d
    e = m - c
    L = lower(m)
    base = partitions(c, d)  # also 1 for c=d

    def cap_at(n):
        cap = pure_bound(n, d)
        if derived:
            j = n - c
            cap = min(cap, (base * upper(j)) << (d * comb(j, 2) + j * D(d)))
        return cap

    caps = [0]
    for t in range(1, e + 1):
        n = m - t
        h = D(d) if n == c else relations(n, d)
        cap = min(L, cap_at(n) * gaussian(h, t))
        if t == e and cap:
            for j in range(1, min(5, e) + 1):
                cap = min(cap, cap_at(c + j) * gaussian(D(d) - j, t - j))
        caps.append(cap)
    R = base
    for n in range(c, m - 1):
        k = m - n
        moment = sum(caps[t] * marked_difference(t, k) for t in range(k, e + 1))
        forbidden = k - 1 + (d if derived else 0)
        update = (R << forbidden) + root_ceiling(R**(k - 1) * moment, k)
        R = min(cap_at(n + 1), update)
    return R


def normal_other(m):
    """At p >= 5, charge the available rank counts to the largest abelianizations first."""
    total = 0
    for d in range(1, m):
        left = previous_rank(m, d)
        total += left * nontrivial(d)
        for c in range(m - 1, d, -1):
            count = min(left, previous_rank(m, d, c))
            total += count << c
            left -= count
            if left == 0:
                break
        total += left << d
    return Fraction(total, lower(m))


def normal_three(m, gamma):
    if m >= 31:
        return relative(normal(m - 1), gamma[1])
    total = 0
    for d in range(1, m):
        q = 3**(d // 2 + d // 6 + d // 18)
        count = max(1 << d, (1 << (d - 1)) + (q - 1) // 2)
        total += previous_rank(m, d) * count
    return Fraction(total, lower(m))


@cache
def gauss4(n, t):
    if not 0 <= t <= n:
        return 0
    if not t:
        return 1
    return gauss4(n - 1, t - 1) + (gauss4(n - 1, t) << (2 * t))


def fixed_rank_s3(b, d, x, t):
    """For quotient S_3, count successive layers by fixed and moving dimensions."""
    v = d - x
    f = D(v) + x * x // 4
    z = (D(d) - f) // 2
    e = b - d

    @cache
    def step(R, R0, left, need):
        if not left:
            return int(need <= 0)
        delta = R + sigma(d, R) + min(R, d) * (e - left - R)
        total = 0
        for l0 in range(left + 1):
            for j in range((left - l0) // 2 + 1):
                size = l0 + 2 * j
                if not size:
                    continue
                choices = gaussian(f - R0 + delta, l0) * gauss4(z - (R - R0) // 2 + delta // 2, j)
                rest = step(R or size, R0 if R else l0, left - size, max(0, need - 2 * j))
                total += (choices * rest) << (l0 * (v + 1))
        return total

    bound = ceildiv(step(0, 0, e, max(0, t - x)) * (4 << v), 3)
    step.cache_clear()
    return bound


def prime_moving(m, t):
    """An upper bound for the contribution with neither Sylow normal and index >= 2^t."""
    b = m - 2
    if m <= 26:  # applied only at p=3
        total = sum(fixed_rank_s3(b, d, x, t) for d in range(2, b + 1)
                    for x in range(2, d + 1, 2))
        return Fraction(total, lower(m))
    # Covers all odd primes. Increase the core exponent to m-2 and
    # bound the sum by the largest term times the number of triples.
    power = 0
    for d in range(2, b + 1):
        e = b - d
        inc = extra(d, e) + lg(splits(e))
        for x in range(2, d + 1, 2):
            v = d - x
            fixed = D(v) + x * x // 4 + v + 1
            moved = D(d) - D(v)
            j = max(0, t - x)
            if j > e:
                continue
            c = ceildiv(max(e * moved, 2 * (e - j) * fixed + j * moved), 2)
            power = max(power, x - 2 + max(0, v - 1) + v + inc + c)
    return relative(b**3, higman(m) - Z * power)


def prime_small(m, gamma):
    t = 4 if m < 60 else 6 if m < 110 else 8 if m < 166 else 10
    z = relative(1 << (2 * (m - 3) + 1), gamma[3])
    for s in range(2, t // 2):
        w = 2 * s + s * s
        n = m - 1 - 2 * s
        count = ((1 + s * s) * upper(w)) << ((2 * s * w + s * s + 1) * n + 2 * s * w)
        z += relative(count, gamma[1 + 2 * s])
    return t, z


def prime_term(m, a, gamma):
    return relative(normal(a), gamma[m - a]) + Fraction(frobenius(a), lower(m))


@cache
def solvable4(m, i):
    """Solvable quotient at u=9 or 15, with no odd normal subgroup in G."""
    b = m - 3 - i
    delta = min(3, i)
    total = 0
    for d in range(4, b + 1):
        e = b - d
        for x in range(4, d + 1, 2):
            v = d - x
            twice = max(2 * (D(v) + x * x // 4 + delta * v + D(i)), D(d) - D(v) + delta * x)
            init = v * D(i) + 3 * x // 2 + delta * (comb(v, 2) + x * (x - 2) // 4)
            total += splits(e) << (init + ceildiv(e * twice, 2) + extra(d, e))
    return total


def moving(b, d, t):
    """Second logarithmic bound for cores admitting an automorphism of support >= t."""
    e = b - d

    def at(x):
        j = D(d - x)
        A = 4 * j + x * x
        B = 2 * (D(d) - j)
        y = e if B >= A else max(0, t - x)
        return (e - y) * A + y * B

    best = max(at(x) for x in range(max(2, t - e), d + 1))
    return d + 2 * e + extra(d, e) + ceildiv(best, 4)


def nonsolvable4(m, i, gamma):
    """The quotients A_5 and S_5, according to the action of A_5."""
    b = m - 3 - i
    h = 1 if i == 2 else 3
    trivial = relative(1 << ((i - 2) * comb(b, 2) + h * b), gamma[m - b])
    total = 0
    for d in range(4, b + 1):
        n = min(1 << moving(b, d, 4), pure_bound(b, d))
        p5 = 5**(d // 4 + d // 20)
        order = prod((1 << d) - (1 << j) for j in range(d))
        total += (n * p5 * order) << (d * (b - d) + h * b)
    return trivial + Fraction(total, lower(m))


def four(m, gamma):
    a = m - 3
    c = prime_term(m, a, gamma)
    odd_normal = (4 * c + relative(1, gamma[3])) * (1 << a)
    solvable = sum((G[9 << i] + G[15 << i]) * solvable4(m, i) for i in range(5))
    simple = sum(nonsolvable4(m, i, gamma) for i in (2, 3))
    return 2 * c + odd_normal + Fraction(solvable, lower(m)) + simple


def previous(m, gamma):
    if m <= 30:
        return Fraction(2 * sum(previous_rank(m, d) for d in range(1, m)), lower(m))
    return relative(2, gamma[1])


def interval(m, gamma, budget):
    """Upper bound for (2 A_(m-1) + I_(m+1)(p)) / A_m, 11 <= m < 192."""
    pre = previous(m, gamma)
    t, small = prime_small(m, gamma)
    prime = normal_three(m, gamma) + small + prime_moving(m, t)
    if m <= 30:
        other = normal_other(m) + Fraction(frobenius(m - 1, True), lower(m))
        if m == 15:
            example = [pre, prime, other]
        prime = max(prime, other)
    total = pre + prime
    if m <= 64:
        if m <= 44:
            total += 2 * prime_term(m, m - 2, gamma)
        else:
            certify_strip(m, 3, gamma, budget)
            total += Fraction(1, (m + 1) << (budget + 1))
        total += four(m, gamma)
        if m >= 41:
            certify_strip(m, 5, gamma, budget)
            total += Fraction(1, (m + 1) << (budget + 1))
        tail = Fraction(many_orders(m + 1, 5 if m <= 40 else 6, budget), lower(m))
        total += tail
        if m == 15:
            example.extend([2 * prime_term(m, m - 2, gamma), four(m, gamma), tail])
            row = [scaled(q, m, 50) for q in example]
            require(row == [58, 4612, 8917, 21, 1, 588] and scaled(total, m, 50) == 9583)
            print("Components at m = 15 in units of 1/10000", row)
    else:
        for r in range(3, m + 2):
            certify_strip(m, r, gamma, budget)
        total += Fraction(1, 2 << budget)
    return total


def small_primes():
    """Check the odd-prime maxima at a <= 7 and bounds for T_m(p) through m=10."""
    maxima = []
    for a in range(8):
        normal_odd = ACTIONS[str(a)]
        cap = normal_odd
        # A nonnormal Sylow of order p forces p | 2^j - 1 for some j <= a.
        for p, q in (gl_odd_parts(a) | ({3: 1} if a >= 2 else {})).items():
            if p << a < len(G):
                cap = max(cap, G[p << a])
            else:
                require(a == 7 and p in (31, 127) and q == p, a, p)
                cap = max(cap, normal_odd - ACTIONS["7.exponents"] + ACTIONS["7.ranks"])
        require(cap == normal_odd, "odd-prime maximum", a)
        maxima.append(cap)
        m = a + 1
        if a < 5:
            require(G[3 << a] >= G[1 << m], "lower cutoff", a)
        else:
            require(cap < G[1 << m], "one power", a)
            require(cap**36 * 267**(m * m) <= G[1 << m]**36 * 247**(m * m), "sharp", a)
        if a == 7:
            require((cap**50 << (m * m)) < G[1 << m]**50, "prime rate", a)
        require((max(cap, G[2 << a])**20 << ((a + 2)**2)) < G[4 << a]**20,
                "two powers", a)
    require(maxima[5] == 247 and G[64] == 267)
    require(267**50 < (247**50 << 36))
    print("Maxima for odd primes and a = 0,...,7", maxima)
    # For a = 8 the exceptions outside the catalogue have no mixed case.
    require(set(gl_odd_parts(8)) == {5, 7, 17, 31, 127})
    cap8 = max(G[3 << 8], G[5 << 8], G[7 << 8], ACTIONS["8.abelianizations"] + G[256])
    cap9 = ((1 << 9) + nontrivial(9)) * G[512] + frobenius(9, True)
    return {8: maxima[7], 9: cap8, 10: cap9}


def initial():
    caps = small_primes()
    for m in range(11):
        n = 1 << m
        S, A = sum(G[1:n]), G[n]
        T = sum(G[1:2 * n]) - A
        for k in range(len(G), 2 * n):
            T += direct(v2(k), k >> v2(k))
        require((S <= A) == (m in (0, 1) or m >= 7), "threshold", m)
        require((S == A) == (m == 1), "equality", m)
        require((T < A) == (m == 0 or m >= 8), "majority", m)
        if m >= 8:
            replaced = T - G[3 << (m - 1)] + max(G[3 << (m - 1)], caps[m])
            require(replaced < A, "replaced majority", m)
            if m == 8:
                require(replaced == 38_363 and A == 56_092 and caps[m] == 21_820)
        if m >= 9:
            require((S**20 << (m * m)) < A**20, "partial sum", m)
            require((replaced**50 << (m * m)) < A**50, "whole interval", m)
        if m >= 2:
            require(max(G[1:n]) < A, "pointwise", m)
        print(f"m = {m:2d}   S = {S:9d}   A = {A:11d}   T <= {T}"
              + (f"   T(p) <= {replaced}" if m >= 8 else ""))
    # Sharp constants at m=7,8 and comparison at the next exponent.
    require(582**64 * 1753**49 < 317**64 * 14023**49)
    require(14023**20 < (1753**20 << 64))
    require(14023**50 < (9178**50 << 64))


def scaled(q, m, den):
    """Upward bound on 10000 q 2^(m^2/den)."""
    j, k = divmod(m * m, den)
    factor = root_ceiling(1 << (20 * den + k), den)
    return ceildiv((10_000 * factor * q.numerator) << j, q.denominator << 20)


def main():
    initial()
    # Report maxima, retaining rigorous upper bounds with denominator 10000.
    ends = (15, 30, 40, 64, 109, 165, 191)
    start = 11
    worst = 0
    for m in range(11, 1024):
        budget = ceildiv(m * m, 50)
        gamma = ratios(m)
        if m <= 30:
            require(scaled(previous(m, gamma), m, 20) < 10_000, "previous", m)
        else:
            require(20 * gamma[1] > Z * (m * m + 20), "previous", m)

        if m < 192:
            ratio = scaled(interval(m, gamma, budget), m, 50)
            require(ratio < 10_000, "interval", m, ratio)
            worst = max(worst, ratio)
            if m in ends:
                print(f"m = {start:3d} to {m:3d}   scaled interval bound <= {worst}/10000")
                start, worst = m + 1, 0
        else:
            require(gamma[1] >= Z * (budget + 2), "previous", m)
            for r in range(2, m + 2):
                certify_strip(m, r, gamma, budget)
    for kind in ("bins", "expanded", "orders", "broad", "bulk", "small_only", "all_ranks", "split"):
        print(f"{kind:>12s}  {STATS[kind]}")
    print("All checks through m = 1023 passed.")


if __name__ == "__main__":
    main()
