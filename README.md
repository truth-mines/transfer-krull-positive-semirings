# Disproof of Question 6.6 on transfer Krull positive semirings (Lean 4)

This repository contains a standalone Lean 4.35.0 disproof of Question 6.6 (`ques:mixed`) of Aaditya Bilakanti, Felix Gotti, Amrit Kandasamy, and Harold Polo, "On the bi-Krull property in positive semirings" ([`arXiv:2611.38692`](https://arxiv.org/abs/2611.38692), November 2026). It constructs a positive semiring $S \subset [0, \infty)$ with $S \neq \mathbb{N}$ whose additive monoid $(S, +)$ is free commutative (hence admits a divisor theory and is Krull) and whose nonzero multiplicative monoid $S^\bullet = (S \setminus \{0\}, \cdot)$ is reduced and half-factorial (hence transfer Krull).

Lean 4 verifies every compared theorem without `sorry`, without `native_decide`, and using only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical context

- **Bilakanti, Gotti, Kandasamy, and Polo (2026)** ([`arXiv:2611.38692`](https://arxiv.org/abs/2611.38692)) prove that the only positive semiring $S \subset [0, \infty)$ whose additive monoid $(S, +)$ and nonzero multiplicative monoid $S^\bullet$ are both Krull is $\mathbb{N}$. Section 6.1 constructs a positive semiring $S_t \neq \mathbb{N}$ whose additive monoid is transfer Krull and whose multiplicative monoid is Krull. Section 6.2 rules out polynomial semirings $\mathbb{N}[t]$ for transcendental $t > 0$ and asks in Question 6.6 (`ques:mixed`) whether $(S, +)$ Krull and $S^\bullet$ transfer Krull force $S = \mathbb{N}$.
- **Geroldinger, Schmid, and Zhong (2017)** ([*Rings, Polynomials, and Modules*, pp. 191-235](https://doi.org/10.1007/978-3-319-65874-2_11)) study transfer Krull monoids and sets of lengths via transfer homomorphisms into Krull monoids.

The counterexample constructed here uses transcendental elements of $\mathbb{R}$. The algebraic restriction of Question 6.6 (requiring every element of $S$ to be algebraic over $\mathbb{Q}$) and the Section 6.1 algebraic question remain open.

## Compared theorems

`comparator.json` verifies five public theorems in `Challenge.lean` against `Solution.lean`.

1. `TransferKrullPositiveSemirings.mixed_addKrull_mulTransferKrull_eq_nat_false`. Refutes Question 6.6 (`ques:mixed`) of `arXiv:2611.38692`: not every positive semiring $S$ with Krull additive monoid `(S, +)` and transfer Krull multiplicative monoid `NonzeroMonoid S` satisfies `(S : Set ℝ) = Set.range ((↑) : ℕ → ℝ)`.
2. `TransferKrullPositiveSemirings.exists_addKrull_mulTransferKrull_positiveSemiring_ne_nat`. Exhibits a positive semiring `S : Subsemiring ℝ` distinct from `ℕ` with `IsKrullMonoid (Multiplicative S)` and `IsTransferKrull (NonzeroMonoid S)`.
3. `TransferKrullPositiveSemirings.exists_addFree_mulHalfFactorial_positiveSemiring_ne_nat`. Exhibits a positive semiring `S ≠ ℕ` whose additive monoid is isomorphic to a free commutative monoid `Multiplicative (P →₀ ℕ)` (and has a divisor theory) and whose nonzero multiplicative monoid is reduced and half-factorial.
4. `TransferKrullPositiveSemirings.mixedAdditiveKrullMultiplicativeTransferKrull_disproved`. Proves `¬ MixedAdditiveKrullMultiplicativeTransferKrull`.
5. `TransferKrullPositiveSemirings.addFreeMulHalfFactorialPositiveSemiringExists_proved`. Proves `AddFreeMulHalfFactorialPositiveSemiringExists`.

## Repository layout

| File | Role |
|---|---|
| `Challenge.lean` | Minimal Mathlib-only definitions and `sorry`-stubbed statements of the 5 compared theorems |
| `TransferKrullPositiveSemirings/ChallengeDefs.lean` | Byte-identical core definitions shared with `Solution` (zero `sorry`) |
| `TransferKrullPositiveSemirings/Defs.lean` | Monoid bridge lemmas (`hasDivisorTheory_of_mulEquiv_free`, `isKrullMonoid_multiplicative_nat`, `isHalfFactorial_and_isTransferKrull_of_length_hom`) |
| `TransferKrullPositiveSemirings/LaurentTower.lean` | Iterated Laurent polynomial UFD tower `TowerRing n`, injective real embeddings `towerEmb n`, tower-invariant prime-factor multiplicity `omega`, and positive nonunit splitting |
| `TransferKrullPositiveSemirings/SplittingConstruction.lean` | Graded Laurent splitting tower `(basisSet n, semiSet n)`, five inductive invariants, limiting positive semiring `counterexampleSemiring`, additive basis isomorphism `counterexampleAddEquiv`, and multiplicative length homomorphism `semiringOmega` |
| `TransferKrullPositiveSemirings/MainTheorems.lean` | Exports all 5 compared theorems and `counterexampleSemiring_add_free` |
| `Solution.lean` | Entry module re-exporting `TransferKrullPositiveSemirings` |
| `PROOF.md` | Mathematical proof overview linked to Lean declarations |

## Verification

Build the challenge and solution targets and run Palomar Comparator (Lean `v4.35.0`):

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

For multi-kernel verification (Lean's kernel plus `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, and `con-ron`), run:

```bash
lake comparator --paranoid --config comparator.json
```

If `bubblewrap` user namespaces are unavailable in your environment, pass `--inadvisably-no-sandbox`.

## License

MIT. See [`LICENSE`](LICENSE).
