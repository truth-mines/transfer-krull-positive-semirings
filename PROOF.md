# Proof overview for the disproof of Question 6.6 on transfer Krull positive semirings

This document summarizes the mathematical proof formalized in `TransferKrullPositiveSemirings/*.lean` and maps each step to its Lean declarations.

## 1. Core definitions and monoid bridges (`ChallengeDefs.lean`, `Defs.lean`)

All monoids in the definitions are commutative and cancellative (`[CommMonoid M] [IsCancelMul M]`), matching Section 2 and Section 6 of Bilakanti, Gotti, Kandasamy, and Polo (`arXiv:2611.38692`).

- **Positive semirings and nonzero monoids.** `IsPositiveSemiring S` requires `∀ x ∈ S, (0 : ℝ) ≤ x` for a subsemiring `S : Subsemiring ℝ`, and `NonzeroMonoid S` is the cancellative commutative multiplicative monoid `{ x : S // (x : ℝ) ≠ 0 }`.
- **Divisor theories and Krull monoids.** `IsDivisorHom`, `IsDivisorTheory`, `HasDivisorTheory`, and `IsKrullMonoid` formalize divisor homomorphisms into free commutative monoids `Multiplicative (P →₀ ℕ)`. Any monoid isomorphic to `Multiplicative (P →₀ ℕ)` admits a divisor theory (`hasDivisorTheory_of_mulEquiv_free`) and is Krull (`isKrullMonoid_of_mulEquiv_free`). In particular, `Multiplicative ℕ` is Krull (`isKrullMonoid_multiplicative_nat`).
- **Transfer homomorphisms and half-factoriality.** `IsTransferHom`, `IsTransferKrull`, `IsReducedMonoid`, `IsAtomicMonoid`, and `IsHalfFactorial` formalize transfer homomorphisms and length-preserving factorizations. The bridge theorem `isHalfFactorial_and_isTransferKrull_of_length_hom` proves that if a surjective homomorphism `θ : M →* Multiplicative ℕ` has kernel equal to the unit group and every element with `2 ≤ toAdd (θ x)` splits into two nonunits of `M`, then `M` is half-factorial, `θ` is a transfer homomorphism, and `M` is transfer Krull.

## 2. Iterated Laurent polynomial tower (`LaurentTower.lean`)

We construct an ascending tower of countable unique factorization domains with compatible injective embeddings into $\mathbb{R}$.

1. **UFD preservation.** Over any integral domain $R$, the units of `LaurentPolynomial R` are the monomials `C u * T d` with `IsUnit u` (`laurentPolynomial_isUnit_iff`), and every prime of $R$ stays prime under `LaurentPolynomial.C` (`laurentPolynomial_prime_C`). Localizing `Polynomial R` at powers of `X` gives `UniqueFactorizationMonoid (LaurentPolynomial R)` whenever $R$ is a UFD (`laurentPolynomial_uniqueFactorizationMonoid`).
2. **Tower rings and embeddings.** Define `TowerRing 0 = ℤ` and `TowerRing (n + 1) = LaurentPolynomial (TowerRing n)`, with one-step inclusions `towerStep n = LaurentPolynomial.C` and composite inclusions `towerLift`. Since each `TowerRing n` is countable while $\mathbb{R}$ is uncountable, induction chooses a positive real number `towerStepGen n` transcendental over the embedded image of `TowerRing n` (`exists_pos_transcendental_over`). Evaluating the new Laurent variable at `towerStepGen n` yields compatible injective ring homomorphisms `towerEmb n : TowerRing n →+* ℝ` (`towerEmb_injective`, `towerEmb_lift`, `towerEmb_T_pos`).
3. **Tower-invariant prime-factor multiplicity.** Define `omega n x := (UniqueFactorizationMonoid.factors x).card`. Because primes stay prime along `towerStep n` and `towerT n d` is a unit, `omega` is additive on nonzero products (`omega_mul`), vanishes on nonzero elements precisely at units (`omega_eq_zero_iff`), and is preserved by `towerStep`, `towerLift`, and multiplication by `towerT n d` (`omega_step`, `omega_lift`, `omega_mul_towerT`).
4. **Positive nonunit splitting.** If `0 < towerEmb n x` and `2 ≤ omega n x`, pulling out one irreducible factor $p$ of $x$ and adjusting signs if both factors embed negatively gives positive nonunits $g, h \in \text{TowerRing } n$ with $x = g h$ (`exists_pos_nonunit_factorization`).

## 3. Graded Laurent splitting tower (`SplittingConstruction.lean`)

Fix a surjection `towerEnum : ℕ → Σ m : ℕ, TowerRing m` and schedule every element infinitely often via `Nat.unpair`. Define ascending sets `basisSet n ⊆ TowerRing n` and additive submonoids `semiSet n = AddSubmonoid.closure (basisSet n)` starting from `basisSet 0 = {1}`.

At step `n`, let `(m, raw) = towerEnum (Nat.unpair n).1`. If `m ≤ n` and the lifted element `f = towerLift hmn raw` satisfies `f ∈ semiSet n`, `0 < towerEmb n f`, and `2 ≤ omega n f` (`IsSplitStep n (basisSet n)`), select positive nonunits `g = splitLeft` and `h = splitRight` with `f = g * h`, define

$$\operatorname{coeffFactor}(g, h, d) = \begin{cases} g^d & \text{if } d \ge 0, \\ h^{-d} & \text{if } d < 0, \end{cases}$$

and set

$$\operatorname{basisSet}(n + 1) = \{ T^d \cdot C(\operatorname{coeffFactor}(g, h, d) \cdot b) \mid d \in \mathbb{Z},\ b \in \operatorname{basisSet}(n) \}.$$

Otherwise set `basisSet (n + 1) = towerStep n '' basisSet n`.

Five inductive invariants hold at every stage `n`:

1. **Positivity (`basisSet_one_mem_and_pos`).** `1 ∈ basisSet n` and `0 < towerEmb n b` for every `b ∈ basisSet n`.
2. **Linear independence (`basisSet_linearIndependent`).** `basisSet n` is $\mathbb{Z}$-linearly independent in `TowerRing n`. At a splitting step, extracting the `d`-th Laurent coefficient isolates a single degree layer and cancels the nonzero factor `coeffFactor g h d`.
3. **Multiplicative closure (`semiSet_mul_mem`).** `semiSet n` is closed under multiplication. At a splitting step, the identity `coeffFactor g h d * coeffFactor g h e = coeffFactor g h (d + e) * (g * h) ^ k` (`coeffFactor_mul`) reduces products of generators to sums of generators using `f = g * h ∈ semiSet n`.
4. **Monotonicity (`towerStep_basisSet_subset`, `towerLift_mem_basisSet`).** Taking `d = 0` gives `towerStep n '' basisSet n ⊆ basisSet (n + 1)`.
5. **Trivial unit intersection (`semiSet_unit_eq_one`).** Any ambient unit `u ∈ semiSet n` equals `1`. In `TowerRing (n + 1)`, every unit has the form `T^d * C v` with `v` a unit; extracting the `d`-th coefficient yields `v = coeffFactor g h d * s`, forcing `d = 0` (`coeffFactor_isUnit_imp`) and `s = 1`.

## 4. Limiting positive semiring and main theorems (`SplittingConstruction.lean`, `MainTheorems.lean`)

Define `counterexampleSemiring` on the union carrier `⋃ n, towerEmb n '' semiSet n` and `counterexampleBasis` on `⋃ n, towerEmb n '' basisSet n`.

- **Positive and distinct from $\mathbb{N}$.** Positivity follows from `semiSet_nonneg` (`counterexampleSemiring_isPositive`). Since `4 = 2 * 2` lies in `semiSet 0` with `omega 0 4 = 2`, its scheduled splitting step adjoins `T^1 * C g` to `basisSet (n + 1)`. Its `1`-st Laurent coefficient is `g ≠ 0`, so it cannot equal any natural number (`counterexampleSemiring_ne_nat`).
- **Additive freeness and Krull property.** Finite-support $\mathbb{N}$-linear combinations define a surjective homomorphism `basisSumHom : (counterexampleBasis →₀ ℕ) →+ counterexampleSemiring`. Lifting any finite support to a common stage `topLvl` and applying `basisSet_linearIndependent topLvl` proves injectivity (`basisSumHom_injective`), giving `counterexampleAddEquiv`, `counterexampleSemiring_add_divisorTheory`, and `counterexampleSemiring_add_krull`.
- **Reduced, half-factorial, and transfer Krull multiplicative monoid.** Tower-invariance of `omega` induces a well-defined homomorphism `semiringOmega : NonzeroMonoid counterexampleSemiring →* Multiplicative ℕ` (`semiringOmegaVal_eq`). Evaluating on powers of `2` proves surjectivity (`semiringOmega_surjective`). Trivial unit intersection (`semiSet_unit_eq_one`) gives `semiringOmega x = 1 ↔ x = 1`, proving reducedness (`counterexampleSemiring_mul_reduced`). Every element `x` with `2 ≤ semiringOmegaVal x` splits at its scheduled step `n = Nat.pair k m` into `(T^1 * C g) * (T^(-1) * C h)`, both of length at least `1` (`semiringOmega_split`). Applying `isHalfFactorial_and_isTransferKrull_of_length_hom` establishes `counterexampleSemiring_mul_halfFactorial` and `counterexampleSemiring_mul_transferKrull`, from which `MainTheorems.lean` proves all five headline theorems.
