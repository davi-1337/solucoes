# How many spectral sets have a prescribed density?

For each real number d between zero and one half, exactly continuum many spectral sets have natural density d. There also exists a spectral set whose counting fraction has subsequential limits zero and one half. These statements strengthen the existence assertion in the April 1994 note following item 470 of Fajtlowicz’s [Written on the Wall](https://independencenumber.wordpress.com/wp-content/uploads/2012/08/wow-july2004.pdf). They leave open the question of which densities above one half can occur.

## Keeping the primes

For integers greater than one, join two distinct vertices when they have a common prime factor. A set T is spectral if it contains all primes and, for every n, the adjacency matrix on the elements at most n has exactly π(n) nonnegative eigenvalues, counted with multiplicity.

Suppose T is spectral and S is a subset containing all primes. At each cutoff the prime coordinates span a π(n)-dimensional subspace on which the adjacency form vanishes. Hence the nonnegative index for S is at least π(n). Conversely, any subspace on which the smaller adjacency form is nonnegative embeds by extension by zero into such a subspace for T. The spectral theorem identifies the greatest possible dimension with the nonnegative index. The two bounds agree. In particular, any selection of the positive even integers, together with all primes, is spectral by the half-density theorem.

## Every density, with continuum many examples

Fix 0 ≤ d ≤ 1/2 and put c = 2d. Select the even integer 2(j+1) precisely when floor(c(j+1)) exceeds floor(cj), for j starting at zero. Each increment is zero or one, so the number selected through n telescopes to floor(c floor(n/2)). Dividing by n gives the desired limit d, including at the endpoints.

Reserve the positions 4p with p prime. Remove these positions from the selection. Enumerate the primes without repetition, and for each subset A of the natural numbers include exactly the reserved positions whose indices belong to A. Finally adjoin all primes. Every reserved position is composite, so one recovers A by reading only those positions. At cutoff n, removals affect at most π(n) entries and additions at most 2π(n), including the mandatory primes. Since π(n)/n tends to zero, every encoded set still has density d. The preceding hereditary property proves spectrality for every encoding. This injects the powerset of the natural numbers into the family, and the whole family already lies in that powerset.

## A spectral set without natural density

Put b(k) = (k+2)!. Include all primes and include the even integers in the intervals (b(k), b(k+1)] for even k only. The resulting set is spectral. At the end of a filled interval, at most b(k) earlier evens could be missing and the extra primes contribute at most π(b(k+1)). At the end of an empty interval the entire count is at most b(k) + π(b(k+1)). Since b(k)/b(k+1) = 1/(k+3), the fractions at these two sequences of endpoints tend respectively to one half and zero. Thus there is no natural density.

## Scope

The historical question concerns existence at positive density. The multiplicity and oscillation questions here are follow-ups, with no claim of historical priority. The spectral form, exact density limits, injection, and the two different subsequential limits are formalized in the accompanying Lean files.
