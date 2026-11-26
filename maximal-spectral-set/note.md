# An effective maximal spectral set

Fajtlowicz asks for an explicit example of a maximal spectral set in his April 1994 comment following item 470 of [Written on the Wall](https://independencenumber.wordpress.com/wp-content/uploads/2012/08/wow-july2004.pdf). Here is a membership algorithm with a finite stopping rule for every integer. This answers the question in the computable sense of “explicit”. A closed arithmetic formula would be a stronger interpretation.

For a finite set T of integers greater than one, let A(T) be the zero-diagonal adjacency matrix joining distinct numbers with gcd greater than one. Let h(T) count the nonnegative real eigenvalues of A(T), with multiplicities. A set is spectral if it contains all primes and h on each prefix up to n equals π(n).

**Construction.** Start with an empty set. Process the integers k = 2,3,… in order. Include every prime. At a composite k compute h(T ∪ {k}), where T is the set retained at earlier stages. Include k exactly when this count equals π(k). To decide membership of m, stop after stage m. Each test uses exact finite arithmetic: compute the integer characteristic polynomial, remove its zero roots, use square-free factorization and Sturm’s theorem to count positive roots of each factor, and weight by multiplicity. Add the zero-root multiplicity.

**Spectrality.** Induct on the stage. A newly encountered prime has no multiple among the earlier vertices, so it adds one isolated vertex and one zero eigenvalue. At a composite the target π(k) is unchanged. Acceptance meets the target by the test, and rejection preserves the previous matrix. Later choices never change an earlier prefix.

**Maximality.** Adding vertices cannot decrease h: a nonnegative subspace of the old quadratic form embeds by zero extension into the new one, and the maximal dimension of such a subspace is h by the spectral theorem. At the first rejected integer k in any proposed strict superset of the constructed set, the trial matrix therefore had h ≥ π(k); rejection implies strict inequality. The proposed superset contains this trial prefix, so it too has h > π(k) at that cutoff. This violates spectrality. Thus the constructed set is inclusion-maximal.

The argument establishes neither positive density of this particular maximal set nor historical priority. The separate positive-density construction in this repository has density one half.

## Reproducing the construction and checking the neighboring conjecture

Run `python3 verify.py 40` for the greedy prefix. The implementation uses integer congruence instead of polynomial root counting. After a nonzero diagonal pivot d, the remaining matrix is a positive multiple of the Schur complement. The pivot contributes one negative eigenvalue exactly when d < 0. With zero diagonal and a nonzero off-diagonal entry a(i,j), replacing basis vector i by i+j creates the nonzero diagonal entry 2a(i,j). A zero residual matrix contributes no negative eigenvalues. These congruences preserve inertia.

Running `python3 verify.py 210 --squarefree` on the separate square-free conjecture (item 470 itself) gives 128 vertices, 81 negative eigenvalues and 47 nonnegative eigenvalues, versus 46 primes. This is an exact reproduction of the obstruction already reported numerically in Fajtlowicz’s May 1995 note.
