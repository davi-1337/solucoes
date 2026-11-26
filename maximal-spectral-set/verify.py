"""Exact spectral membership by integer congruence. Run with Python 3."""
from argparse import ArgumentParser
from functools import reduce
from math import gcd, isqrt


def negative_index(vertices):
    a = [[int(i != j and gcd(i, j) > 1) for j in vertices] for i in vertices]
    negative = 0
    while a:
        n = len(a)
        k = next((i for i in range(n) if a[i][i]), None)
        if k is None:
            pair = next(((i, j) for i in range(n) for j in range(i) if a[i][j]), None)
            if pair is None:
                break
            k, j = pair
            # Replace basis vector k by k+j, applying the same row and column operations.
            a[k] = [u + v for u, v in zip(a[k], a[j])]
            for row in a:
                row[k] += row[j]
        pivot = a[k][k]
        negative += int(pivot < 0)
        sign = 1 if pivot > 0 else -1
        idx = [i for i in range(n) if i != k]
        # Positive scalar multiple of the Schur complement.
        a = [[abs(pivot)*a[i][j] - sign*a[i][k]*a[k][j] for j in idx] for i in idx]
        divisor = reduce(gcd, (v for row in a for v in row), 0)
        if divisor > 1:
            a = [[v // divisor for v in row] for row in a]
    return negative


def prime(k):
    return k >= 2 and all(k % d for d in range(2, isqrt(k) + 1))


def greedy(n):
    kept = []
    primes = 0
    for k in range(2, n + 1):
        if prime(k):
            primes += 1
        elif len(kept) + 1 - negative_index(kept + [k]) != primes:
            continue
        kept.append(k)
    return kept


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("cutoff", type=int)
    parser.add_argument("--squarefree", action="store_true")
    args = parser.parse_args()
    if args.squarefree:
        vertices = [k for k in range(2, args.cutoff + 1)
                    if all(k % (j*j) for j in range(2, isqrt(k) + 1))]
        neg = negative_index(vertices)
        print("vertices", len(vertices), "negative", neg, "nonnegative", len(vertices)-neg,
              "primes", sum(map(prime, vertices)))
    else:
        print(greedy(args.cutoff))
