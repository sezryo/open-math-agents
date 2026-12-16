#!/usr/bin/env python3
"""Check g(32*97) from multiplication tables, independently of GAP automorphisms.

Use the published value g(32)=51 but verify the groups and pairwise
nonisomorphism from the tables. Try the maps to C_32 explicitly and test
isomorphisms that preserve those maps. The 5-step chain need not be normal
in the full group. At each step the subgroup has index two in the next.
"""
from collections import Counter
from pathlib import Path


def require(condition):
    if not condition:
        raise ValueError("Table verification failed")


N = 32
ALL = range(N)


class Group:
    def __init__(self, table):
        self.t = table
        for a in ALL:
            require(table[0][a] == a == table[a][0])
            require(sorted(table[a]) == list(ALL))
            require(sorted(row[a] for row in table) == list(ALL))
            for b in ALL:
                require(all(table[table[a][b]][c] == table[a][table[b][c]] for c in ALL))

        def color(x):
            order, y = 1, x
            while y:
                order += 1
                y = table[y][x]
            centralizer = sum(table[x][g] == table[g][x] for g in ALL)
            return order, centralizer

        self.colors = [color(x) for x in ALL]
        self.signature = Counter(self.colors)
        self.chain = []
        H = [0]
        while len(H) < N:
            for x in ALL:
                if x not in H and table[x][x] in H:
                    coset = [table[x][h] for h in H]
                    if all(table[h][x] in coset for h in H):
                        self.chain.append((H, x, coset))
                        H = H + coset
                        break
            else:
                raise ValueError("No index-two enlargement")
        require(sorted(H) == list(ALL))

    def characters(self):
        # On xH, a character must have value chi(x) + chi(h).
        chars = [[0] * N]
        for H, x, coset in self.chain:
            lifts = []
            J = H + coset
            for chi in chars:
                for z in ALL:
                    if (2 * z) % N != chi[self.t[x][x]]:
                        continue
                    f = chi.copy()
                    for h, xh in zip(H, coset):
                        f[xh] = (z + chi[h]) % N
                    if all(f[self.t[a][b]] == (f[a] + f[b]) % N for a in J for b in J):
                        lifts.append(f)
            chars = lifts
        return chars

    def equivalent(self, other, chi, psi):
        if self.signature != other.signature:
            return False
        if Counter(zip(chi, self.colors)) != Counter(zip(psi, other.colors)):
            return False

        def search(step, images):
            if step == len(self.chain):
                return True
            H, x, coset = self.chain[step]
            for y in ALL:
                if y in images or self.colors[x] != other.colors[y] or chi[x] != psi[y]:
                    continue
                if images[self.t[x][x]] != other.t[y][y]:
                    continue
                f = images.copy()
                for h, xh in zip(H, coset):
                    f[xh] = other.t[y][images[h]]
                # All new products reduce to old products using x^2 and h*x.
                if not all(f[self.t[h][x]] == other.t[f[h]][y] for h in H):
                    continue
                if step + 1 == len(self.chain):
                    require(sorted(f) == list(ALL))
                    require(all(chi[a] == psi[f[a]] for a in ALL))
                    require(all(f[self.t[a][b]] == other.t[f[a]][f[b]] for a in ALL for b in ALL))
                if search(step + 1, f):
                    return True
            return False

        return search(0, [0] + [-1] * (N - 1))


def main():
    rows = (Path(__file__).parent / "results" / "order32.txt").read_text().splitlines()
    require(len(rows) == 51 * N and all(len(row) == N for row in rows))
    tables = [[int(x, N) for x in row] for row in rows]
    groups = [Group(tables[j:j + N]) for j in range(0, len(rows), N)]
    trivial = [0] * N
    numbers = []
    total = 0
    for i, group in enumerate(groups):
        for other in groups[:i]:
            require(not group.equivalent(other, trivial, trivial))
        reps = []
        for chi in group.characters():
            total += 1
            if not any(group.equivalent(group, chi, existing) for existing in reps):
                reps.append(chi)
        numbers.append(len(reps))
    require(sum(numbers) == 247 and total == 700)
    print("Verified", len(groups), "pairwise nonisomorphic groups of order 32.")
    print("Character orbits in table order", numbers)
    print(total, "characters give", sum(numbers), "orbits. This proves g(3104) = 247 using g(32) = 51.")


if __name__ == "__main__":
    main()
