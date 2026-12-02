module

public import Mathlib.Data.Finsupp.Order
public import TransferKrullPositiveSemirings.ChallengeDefs

/-!
# Monoid Bridge Lemmas for Transfer Krull Positive Semirings

Proves the general monoid-theoretic bridges used by the counterexample construction:
- any monoid isomorphic to a free commutative monoid `Multiplicative (P →₀ ℕ)` has a divisor
  theory and is therefore Krull;
- `Multiplicative ℕ` is a Krull monoid;
- any cancellative commutative monoid admitting a surjective length homomorphism
  `θ : M →* Multiplicative ℕ` whose kernel is the unit group and in which every element of length
  at least two splits into two nonunits is half-factorial and transfer Krull.
-/

set_option autoImplicit false

@[expose] public section

namespace TransferKrullPositiveSemirings

universe u

theorem HasDivisorTheory.isKrullMonoid {M : Type u} [CommMonoid M] [IsCancelMul M]
    (hdt : HasDivisorTheory M) : IsKrullMonoid M := by
  rcases hdt with ⟨P, φ, hdiv, _⟩
  exact ⟨P, φ, hdiv⟩

/-- Any cancellative commutative monoid isomorphic to a free commutative monoid
`Multiplicative (P →₀ ℕ)` admits a divisor theory. -/
theorem hasDivisorTheory_of_mulEquiv_free {M P : Type u} [CommMonoid M] [IsCancelMul M]
    (e : M ≃* Multiplicative (P →₀ ℕ)) : HasDivisorTheory M := by
  refine ⟨P, e.toMonoidHom, ?_, ?_⟩
  · intro a b hle
    let diff : P →₀ ℕ := Multiplicative.toAdd (e b) - Multiplicative.toAdd (e a)
    refine ⟨e.symm (Multiplicative.ofAdd diff), ?_⟩
    apply e.injective
    rw [map_mul, e.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_ofAdd]
    ext p
    exact (Nat.add_sub_of_le (hle p)).symm
  · intro v
    refine ⟨{e.symm (Multiplicative.ofAdd v)}, Finset.singleton_nonempty _, ?_⟩
    intro p
    simp [Finset.inf'_singleton]

/-- Any cancellative commutative monoid isomorphic to a free commutative monoid is Krull. -/
theorem isKrullMonoid_of_mulEquiv_free {M P : Type u} [CommMonoid M] [IsCancelMul M]
    (e : M ≃* Multiplicative (P →₀ ℕ)) : IsKrullMonoid M :=
  (hasDivisorTheory_of_mulEquiv_free e).isKrullMonoid

/-- `Multiplicative ℕ` is a Krull monoid (being free on a singleton). -/
theorem isKrullMonoid_multiplicative_nat : IsKrullMonoid (Multiplicative ℕ) := by
  let equiv : Multiplicative ℕ ≃* Multiplicative (Unit →₀ ℕ) :=
    { toFun := fun n => Multiplicative.ofAdd (Finsupp.single () (Multiplicative.toAdd n))
      invFun := fun f => Multiplicative.ofAdd (Multiplicative.toAdd f ())
      left_inv := fun n => by simp
      right_inv := fun f => by
        apply Multiplicative.toAdd.injective
        ext
        simp
      map_mul' := fun a b => by
        apply Multiplicative.toAdd.injective
        simp [Finsupp.single_add] }
  exact isKrullMonoid_of_mulEquiv_free equiv

theorem isUnit_multiplicative_nat_iff (y : Multiplicative ℕ) :
    IsUnit y ↔ y = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : Multiplicative.toAdd (u.val) + Multiplicative.toAdd (u.inv) = 0 := by
      rw [← toAdd_mul]
      simp
    have hzero : Multiplicative.toAdd u.val = 0 :=
      (Nat.add_eq_zero_iff.mp hmul).left
    exact Multiplicative.toAdd.injective hzero
  · rintro rfl
    exact isUnit_one

/-- If `θ : M →* Multiplicative ℕ` has kernel equal to the units and every element of `θ`-value
at least `2` splits into two nonunits, then `Irreducible a ↔ toAdd (θ a) = 1`. -/
theorem irreducible_iff_length_eq_one {M : Type*} [CommMonoid M]
    (θ : M →* Multiplicative ℕ)
    (hunit : ∀ x : M, θ x = 1 ↔ IsUnit x)
    (hsplit : ∀ x : M, 2 ≤ Multiplicative.toAdd (θ x) →
      ∃ a b : M, x = a * b ∧
        1 ≤ Multiplicative.toAdd (θ a) ∧ 1 ≤ Multiplicative.toAdd (θ b))
    {a : M} : Irreducible a ↔ Multiplicative.toAdd (θ a) = 1 := by
  constructor
  · intro hirr
    have hne : Multiplicative.toAdd (θ a) ≠ 0 := by
      intro hzero
      apply hirr.not_isUnit
      exact (hunit a).mp (Multiplicative.toAdd.injective hzero)
    by_contra hnotone
    have hge : 2 ≤ Multiplicative.toAdd (θ a) := by omega
    rcases hsplit a hge with ⟨b, c, habc, hb, hc⟩
    rcases hirr.isUnit_or_isUnit habc with hbu | hcu
    · have hbzero : Multiplicative.toAdd (θ b) = 0 := by
        simpa using congrArg Multiplicative.toAdd ((hunit b).mpr hbu)
      omega
    · have hczero : Multiplicative.toAdd (θ c) = 0 := by
        simpa using congrArg Multiplicative.toAdd ((hunit c).mpr hcu)
      omega
  · intro hone
    refine ⟨?_, ?_⟩
    · intro hau
      have hazero : Multiplicative.toAdd (θ a) = 0 := by
        simpa using congrArg Multiplicative.toAdd ((hunit a).mpr hau)
      omega
    · intro b c habc
      have hsum : Multiplicative.toAdd (θ b) + Multiplicative.toAdd (θ c) = 1 := by
        rw [← toAdd_mul, ← map_mul, ← habc, hone]
      by_cases hbzero : Multiplicative.toAdd (θ b) = 0
      · exact Or.inl ((hunit b).mp (Multiplicative.toAdd.injective hbzero))
      · have hczero : Multiplicative.toAdd (θ c) = 0 := by omega
        exact Or.inr ((hunit c).mp (Multiplicative.toAdd.injective hczero))

theorem length_list_prod {M : Type*} [CommMonoid M]
    (θ : M →* Multiplicative ℕ)
    (l : List M) (hl : ∀ a ∈ l, Multiplicative.toAdd (θ a) = 1) :
    Multiplicative.toAdd (θ l.prod) = l.length := by
  induction l with
  | nil => simp
  | cons head tail ih =>
    have hhead : Multiplicative.toAdd (θ head) = 1 := hl head List.mem_cons_self
    have htail : Multiplicative.toAdd (θ tail.prod) = tail.length :=
      ih (fun a ha => hl a (List.mem_cons_of_mem head ha))
    simp only [List.prod_cons, map_mul, toAdd_mul, hhead, htail, List.length_cons]
    omega

theorem exists_irreducible_list_of_pos_length {M : Type*} [CommMonoid M]
    (θ : M →* Multiplicative ℕ)
    (hunit : ∀ x : M, θ x = 1 ↔ IsUnit x)
    (hsplit : ∀ x : M, 2 ≤ Multiplicative.toAdd (θ x) →
      ∃ a b : M, x = a * b ∧
        1 ≤ Multiplicative.toAdd (θ a) ∧ 1 ≤ Multiplicative.toAdd (θ b)) :
    ∀ (k : ℕ) (x : M), 1 ≤ k → Multiplicative.toAdd (θ x) = k →
      ∃ l : List M, (∀ a ∈ l, Irreducible a) ∧ l.prod = x ∧ l.length = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hkpos hxlen
    by_cases hkone : k = 1
    · subst hkone
      refine ⟨[x], ?_, by simp, by simp⟩
      intro a ha
      rw [List.mem_singleton.mp ha]
      exact (irreducible_iff_length_eq_one θ hunit hsplit).mpr hxlen
    · have hge : 2 ≤ Multiplicative.toAdd (θ x) := by omega
      rcases hsplit x hge with ⟨a, b, hxab, hapos, hbpos⟩
      have hsum : Multiplicative.toAdd (θ a) + Multiplicative.toAdd (θ b) = k := by
        rw [← toAdd_mul, ← map_mul, ← hxab, hxlen]
      have halt : Multiplicative.toAdd (θ a) < k := by omega
      have hblt : Multiplicative.toAdd (θ b) < k := by omega
      rcases ih (Multiplicative.toAdd (θ a)) halt a hapos rfl with ⟨lA, hlAirr, hlAprod, hlAlen⟩
      rcases ih (Multiplicative.toAdd (θ b)) hblt b hbpos rfl with ⟨lB, hlBirr, hlBprod, hlBlen⟩
      refine ⟨lA ++ lB, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hcA | hcB
        · exact hlAirr c hcA
        · exact hlBirr c hcB
      · rw [List.prod_append, hlAprod, hlBprod, hxab]
      · rw [List.length_append, hlAlen, hlBlen, hsum]

/-- If `θ : M →* Multiplicative ℕ` is surjective, has kernel equal to the unit group, and every
element of length at least `2` splits into two nonunits, then `M` is half-factorial, `θ` is a
transfer homomorphism, and `M` is transfer Krull. -/
theorem isHalfFactorial_and_isTransferKrull_of_length_hom {M : Type} [CommMonoid M] [IsCancelMul M]
    (θ : M →* Multiplicative ℕ)
    (hsurj : Function.Surjective θ)
    (hunit : ∀ x : M, θ x = 1 ↔ IsUnit x)
    (hsplit : ∀ x : M, 2 ≤ Multiplicative.toAdd (θ x) →
      ∃ a b : M, x = a * b ∧
        1 ≤ Multiplicative.toAdd (θ a) ∧ 1 ≤ Multiplicative.toAdd (θ b)) :
    IsHalfFactorial M ∧ IsTransferHom θ ∧ IsTransferKrull M := by
  have hhf : IsHalfFactorial M := by
    refine ⟨?_, ?_⟩
    · intro x hxnu
      have hpos : 1 ≤ Multiplicative.toAdd (θ x) := by
        by_contra hnotpos
        have hzero : Multiplicative.toAdd (θ x) = 0 := by omega
        exact hxnu ((hunit x).mp (Multiplicative.toAdd.injective hzero))
      rcases exists_irreducible_list_of_pos_length θ hunit hsplit
        (Multiplicative.toAdd (θ x)) x hpos rfl with ⟨l, hlirr, hlprod, _⟩
      exact ⟨l, hlirr, hlprod⟩
    · intro lA lB hlA hlB hprod
      have hlenA : Multiplicative.toAdd (θ lA.prod) = lA.length :=
        length_list_prod θ lA fun a ha =>
          (irreducible_iff_length_eq_one θ hunit hsplit).mp (hlA a ha)
      have hlenB : Multiplicative.toAdd (θ lB.prod) = lB.length :=
        length_list_prod θ lB fun b hb =>
          (irreducible_iff_length_eq_one θ hunit hsplit).mp (hlB b hb)
      rw [← hlenA, hprod, hlenB]
  have htr : IsTransferHom θ := by
    refine ⟨?_, ?_, ?_⟩
    · intro y
      rcases hsurj y with ⟨x, rfl⟩
      exact ⟨x, 1, by simp⟩
    · intro x
      rw [isUnit_multiplicative_nat_iff, hunit]
    · intro u b c hubc
      by_cases hb : Multiplicative.toAdd b = 0
      · have hbeq : b = 1 := Multiplicative.toAdd.injective hb
        refine ⟨1, u, (one_mul u).symm, ⟨1, by simp [hbeq]⟩, ⟨1, by simp [hubc, hbeq]⟩⟩
      · by_cases hc : Multiplicative.toAdd c = 0
        · have hceq : c = 1 := Multiplicative.toAdd.injective hc
          refine ⟨u, 1, (mul_one u).symm, ⟨1, by simp [hubc, hceq]⟩, ⟨1, by simp [hceq]⟩⟩
        · have hsum : Multiplicative.toAdd (θ u) =
              Multiplicative.toAdd b + Multiplicative.toAdd c := by
            rw [hubc, toAdd_mul]
          have hupos : 1 ≤ Multiplicative.toAdd (θ u) := by omega
          rcases exists_irreducible_list_of_pos_length θ hunit hsplit
            (Multiplicative.toAdd (θ u)) u hupos rfl with ⟨l, hlirr, hlprod, hllen⟩
          let nb : ℕ := Multiplicative.toAdd b
          let lLeft : List M := l.take nb
          let lRight : List M := l.drop nb
          refine ⟨lLeft.prod, lRight.prod, ?_, ⟨1, ?_⟩, ⟨1, ?_⟩⟩
          · rw [← List.prod_append, List.take_append_drop, hlprod]
          · simp only [Units.val_one, mul_one]
            apply Multiplicative.toAdd.injective
            rw [length_list_prod θ lLeft (fun a ha =>
              (irreducible_iff_length_eq_one θ hunit hsplit).mp
                (hlirr a (List.mem_of_mem_take ha)))]
            have hle : nb ≤ l.length := by omega
            simp [lLeft, List.length_take, hle, nb]
          · simp only [Units.val_one, mul_one]
            apply Multiplicative.toAdd.injective
            rw [length_list_prod θ lRight (fun a ha =>
              (irreducible_iff_length_eq_one θ hunit hsplit).mp
                (hlirr a (List.mem_of_mem_drop ha)))]
            simp only [lRight, List.length_drop, hllen, hsum, nb]
            omega
  exact ⟨hhf, htr, ⟨Multiplicative ℕ, inferInstance, inferInstance,
    isKrullMonoid_multiplicative_nat, θ, htr⟩⟩

end TransferKrullPositiveSemirings
