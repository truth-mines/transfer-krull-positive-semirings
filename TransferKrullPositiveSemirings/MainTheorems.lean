module

public import TransferKrullPositiveSemirings.ChallengeDefs
public import TransferKrullPositiveSemirings.Defs
public import TransferKrullPositiveSemirings.SplittingConstruction

/-!
# Main Theorems: Disproof of Question 6.6 (`ques:mixed`) of `arXiv:2611.38692`

This file exports the headline results establishing a negative answer to Question 6.6
(`ques:mixed`) of Bilakanti, Gotti, Kandasamy, and Polo
(*On the bi-Krull property in positive semirings*, `arXiv:2611.38692`):

There exists a positive semiring `S ⊆ ℝ_{\ge 0}` with `S ≠ ℕ` whose additive monoid `(S, +)` is
free commutative (hence admits a divisor theory and is Krull) and whose nonzero multiplicative
monoid `S^•` is reduced and half-factorial (hence transfer Krull).
-/

set_option autoImplicit false

@[expose] public section

namespace TransferKrullPositiveSemirings

/-- The additive monoid of `counterexampleSemiring` is isomorphic to a free commutative monoid. -/
theorem counterexampleSemiring_add_free :
    ∃ P : Type, Nonempty (Multiplicative counterexampleSemiring ≃* Multiplicative (P →₀ ℕ)) :=
  ⟨counterexampleBasis, ⟨counterexampleAddEquiv⟩⟩

/-- Strong counterexample theorem: there exists a positive semiring `S ≠ ℕ` whose additive monoid
is free commutative (and has a divisor theory) and whose nonzero multiplicative monoid is reduced
and half-factorial. -/
theorem exists_addFree_mulHalfFactorial_positiveSemiring_ne_nat :
    ∃ S : Subsemiring ℝ,
      IsPositiveSemiring S ∧
      (S : Set ℝ) ≠ Set.range ((↑) : ℕ → ℝ) ∧
      (∃ P : Type, Nonempty (Multiplicative S ≃* Multiplicative (P →₀ ℕ))) ∧
      HasDivisorTheory (Multiplicative S) ∧
      IsReducedMonoid (NonzeroMonoid S) ∧
      IsHalfFactorial (NonzeroMonoid S) :=
  ⟨counterexampleSemiring,
    counterexampleSemiring_isPositive,
    counterexampleSemiring_ne_nat,
    counterexampleSemiring_add_free,
    counterexampleSemiring_add_divisorTheory,
    counterexampleSemiring_mul_reduced,
    counterexampleSemiring_mul_halfFactorial⟩

/-- Existence of a positive semiring `S ≠ ℕ` whose additive monoid is Krull and whose nonzero
multiplicative monoid is transfer Krull. -/
theorem exists_addKrull_mulTransferKrull_positiveSemiring_ne_nat :
    ∃ S : Subsemiring ℝ,
      IsPositiveSemiring S ∧
      (S : Set ℝ) ≠ Set.range ((↑) : ℕ → ℝ) ∧
      IsKrullMonoid (Multiplicative S) ∧
      IsTransferKrull (NonzeroMonoid S) :=
  ⟨counterexampleSemiring,
    counterexampleSemiring_isPositive,
    counterexampleSemiring_ne_nat,
    counterexampleSemiring_add_krull,
    counterexampleSemiring_mul_transferKrull⟩

/-- Disproof of Question 6.6 (`ques:mixed`) of Bilakanti, Gotti, Kandasamy, and Polo
(`arXiv:2611.38692`): a positive semiring with Krull additive monoid and transfer Krull
multiplicative monoid need not equal `ℕ`. -/
theorem mixed_addKrull_mulTransferKrull_eq_nat_false :
    ¬ (∀ S : Subsemiring ℝ,
        IsPositiveSemiring S →
        IsKrullMonoid (Multiplicative S) →
        IsTransferKrull (NonzeroMonoid S) →
        (S : Set ℝ) = Set.range ((↑) : ℕ → ℝ)) := by
  intro hAll
  exact counterexampleSemiring_ne_nat
    (hAll counterexampleSemiring
      counterexampleSemiring_isPositive
      counterexampleSemiring_add_krull
      counterexampleSemiring_mul_transferKrull)

/-- Refutation of `MixedAdditiveKrullMultiplicativeTransferKrull`. -/
theorem mixedAdditiveKrullMultiplicativeTransferKrull_disproved :
    ¬ MixedAdditiveKrullMultiplicativeTransferKrull :=
  mixed_addKrull_mulTransferKrull_eq_nat_false

/-- Proof of `AddFreeMulHalfFactorialPositiveSemiringExists`. -/
theorem addFreeMulHalfFactorialPositiveSemiringExists_proved :
    AddFreeMulHalfFactorialPositiveSemiringExists :=
  exists_addFree_mulHalfFactorial_positiveSemiring_ne_nat

end TransferKrullPositiveSemirings
