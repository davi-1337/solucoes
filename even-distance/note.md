# Even-distance weights in the coprime graph

For each integer n ≥ 2, join distinct vertices of {2,…,n} when their gcd is 1. Let e(v) count the vertices at even graph distance from v, including v itself. Write W(n) for the sum of 1/e(v), and π(n) for the number of primes up to n.

**Theorem.** W(n) ≤ π(n), with equality exactly when 2 ≤ n ≤ 5. Moreover W(n)/π(n) tends to ζ(2) − 1.

**The inequality.** Bertrand’s postulate provides a prime q with n/2 < q ≤ n (apply it to floor(n/2) for n ≥ 4, and check n = 2,3 directly). This vertex is coprime to every other vertex, so distinct nonadjacent vertices have distance two. Thus e(v) counts precisely those w with gcd(v,w) > 1, including v.

Partition the vertices by their least prime factor. Every vertex in a class of size b shares that prime with all b members, hence contributes at most 1/b. Every prime labels one nonempty class. Summing proves the bound. Up to n = 5 the classes are mutually coprime across classes, so all contributions attain their bounds. For n ≥ 6 the class of 3 omits 6 although gcd(3,6) > 1, so the contribution at 3 is strictly smaller than its bound.

**The limit.** A composite v ≤ n has a prime divisor p ≤ √n. Every positive multiple of p up to n is counted by e(v), so e(v) ≥ floor(√n). Combined, the composites contribute O(√n), which is o(π(n)) by the prime number theorem. A prime p contributes exactly 1/floor(n/p). For fixed j ≥ 1, the primes for which floor(n/p) = j lie in (n/(j+1), n/j]. The prime number theorem shows that their number divided by π(n) tends to 1/j − 1/(j+1). After truncation at j = J, the remaining primes contribute at most π(n)/(J+1). Therefore the normalized sum tends to

    Σ_{j≥1} (1/j)(1/j − 1/(j+1)) = ζ(2) − 1.

The last equality follows by summing 1/j² − 1/j + 1/(j+1).

**Source and scope.** The inequality is item 458 in S. Fajtlowicz’s [Written on the Wall](https://independencenumber.wordpress.com/wp-content/uploads/2012/08/wow-july2004.pdf). It also follows from the classical Caro–Wei bound applied to the complementary graph, whose independence number is π(n). The equality characterization and limit above concern the even-distance reciprocal sum specifically. No historical priority is claimed.
