module

public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Iterated Laurent Polynomial Tower and Prime-Factor Length

This file constructs the abstract iterated Laurent polynomial tower
`TowerRing 0 = ℤ`, `TowerRing (n + 1) = LaurentPolynomial (TowerRing n)`, proves that each stage
is a countable unique factorization domain, embeds the tower injectively into `ℝ` with positive
transcendental generators `T`, and develops the prime-factor multiplicity function `omega`.
-/

set_option autoImplicit false

@[expose] public section

namespace TransferKrullPositiveSemirings

section LaurentCoeff

variable {R : Type*} [CommRing R]

@[simp]
theorem laurent_coeff_C_mul_T (r : R) (d e : ℤ) :
    (LaurentPolynomial.C r * LaurentPolynomial.T d).coeff e = if d = e then r else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  change Finsupp.single d r e = if d = e then r else 0
  exact Finsupp.single_apply

@[simp]
theorem laurent_coeff_T_mul_C (r : R) (d e : ℤ) :
    (LaurentPolynomial.T d * LaurentPolynomial.C r).coeff e = if d = e then r else 0 := by
  rw [LaurentPolynomial.T_mul, laurent_coeff_C_mul_T]

@[simp]
theorem laurent_coeff_C (r : R) (e : ℤ) :
    (LaurentPolynomial.C r).coeff e = if (0 : ℤ) = e then r else 0 := by
  simpa [LaurentPolynomial.T_zero] using laurent_coeff_C_mul_T r 0 e

theorem laurent_C_injective : Function.Injective (LaurentPolynomial.C : R →+* LaurentPolynomial R) := by
  intro a b hab
  have hcoeff := congrArg (fun p : LaurentPolynomial R => p.coeff 0) hab
  simpa using hcoeff

end LaurentCoeff

section LaurentUFD

variable {R : Type*} [CommRing R] [IsDomain R]

theorem isUnit_of_mul_eq_one_comm {A : Type*} [CommMonoid A] {a b : A} (hab : a * b = 1) :
    IsUnit a :=
  ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, rfl⟩

theorem polynomial_eq_C_mul_X_pow_of_mul_eq_X_pow :
    ∀ (k : ℕ) (p q : Polynomial R), p * q = Polynomial.X ^ k →
      ∃ (u : R) (m : ℕ), IsUnit u ∧ p = Polynomial.C u * Polynomial.X ^ m := by
  intro k
  induction k with
  | zero =>
    intro p q hpq
    have hpu : IsUnit p := isUnit_of_mul_eq_one_comm hpq
    have hqu : IsUnit q := isUnit_of_mul_eq_one_comm (mul_comm p q ▸ hpq)
    have hdeg : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hpu
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hqdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
    have hmul : p.coeff 0 * q.coeff 0 = 1 := by
      have hconst := congrArg (fun f : Polynomial R => f.coeff 0) hpq
      rw [hpC, hqC, ← Polynomial.C_mul] at hconst
      simpa using hconst
    exact ⟨p.coeff 0, 0, isUnit_of_mul_eq_one_comm hmul, by simpa using hpC⟩
  | succ k ih =>
    intro p q hpq
    have hzero : p.coeff 0 * q.coeff 0 = 0 := by
      have hconst := congrArg (fun f : Polynomial R => f.coeff 0) hpq
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_pow] at hconst
      simpa using hconst
    have hXne : (Polynomial.X : Polynomial R) ≠ 0 := Polynomial.X_ne_zero
    rcases mul_eq_zero.mp hzero with hpzero | hqzero
    · rcases Polynomial.X_dvd_iff.mpr hpzero with ⟨pQuot, rfl⟩
      have hcancel : pQuot * q = Polynomial.X ^ k := by
        apply mul_left_cancel₀ hXne
        calc
          Polynomial.X * (pQuot * q) = Polynomial.X * pQuot * q := by rw [mul_assoc]
          _ = Polynomial.X ^ (k + 1) := hpq
          _ = Polynomial.X * Polynomial.X ^ k := by rw [pow_succ']
      rcases ih pQuot q hcancel with ⟨u, m, hu, hpQuot⟩
      refine ⟨u, m + 1, hu, ?_⟩
      rw [hpQuot, pow_succ', mul_left_comm]
    · rcases Polynomial.X_dvd_iff.mpr hqzero with ⟨qQuot, rfl⟩
      have hcancel : p * qQuot = Polynomial.X ^ k := by
        apply mul_left_cancel₀ hXne
        calc
          Polynomial.X * (p * qQuot) = p * (Polynomial.X * qQuot) := by rw [mul_left_comm]
          _ = Polynomial.X ^ (k + 1) := hpq
          _ = Polynomial.X * Polynomial.X ^ k := by rw [pow_succ']
      exact ih p qQuot hcancel

/-- The units of `LaurentPolynomial R` over an integral domain `R` are precisely the monomials
`C u * T d` with `u` a unit of `R` and `d : ℤ`. -/
theorem laurentPolynomial_isUnit_iff {f : LaurentPolynomial R} :
    IsUnit f ↔ ∃ (u : R) (d : ℤ), IsUnit u ∧ f = LaurentPolynomial.C u * LaurentPolynomial.T d := by
  constructor
  · intro hf
    rcases hf.exists_right_inv with ⟨g, hfg⟩
    rcases LaurentPolynomial.exists_T_pow f with ⟨kf, pf, hpf⟩
    rcases LaurentPolynomial.exists_T_pow g with ⟨kg, pg, hpg⟩
    have hprod : pf * pg = Polynomial.X ^ (kf + kg) := by
      apply Polynomial.toLaurent_injective
      rw [map_mul, hpf, hpg, Polynomial.toLaurent_X_pow]
      calc
        f * LaurentPolynomial.T kf * (g * LaurentPolynomial.T kg)
            = (f * g) * (LaurentPolynomial.T kf * LaurentPolynomial.T kg) := by ring
        _ = 1 * LaurentPolynomial.T ((kf : ℤ) + (kg : ℤ)) := by
            rw [hfg, LaurentPolynomial.T_add]
        _ = LaurentPolynomial.T ((kf + kg : ℕ) : ℤ) := by
            rw [one_mul, Nat.cast_add]
    rcases polynomial_eq_C_mul_X_pow_of_mul_eq_X_pow (kf + kg) pf pg hprod with ⟨u, m, hu, hpfEq⟩
    refine ⟨u, (m : ℤ) - (kf : ℤ), hu, ?_⟩
    have hmulT : f * LaurentPolynomial.T kf = LaurentPolynomial.C u * LaurentPolynomial.T m := by
      rw [← hpf, hpfEq, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow]
    calc
      f = f * LaurentPolynomial.T kf * LaurentPolynomial.T (-(kf : ℤ)) := by
          rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
      _ = LaurentPolynomial.C u * LaurentPolynomial.T m * LaurentPolynomial.T (-(kf : ℤ)) := by
          rw [hmulT]
      _ = LaurentPolynomial.C u * LaurentPolynomial.T ((m : ℤ) - (kf : ℤ)) := by
          rw [LaurentPolynomial.mul_T_assoc, sub_eq_add_neg]
  · rintro ⟨u, d, hu, rfl⟩
    exact (hu.map LaurentPolynomial.C).mul (LaurentPolynomial.isUnit_T d)

theorem laurentPolynomial_isUnit_C_iff {r : R} :
    IsUnit (LaurentPolynomial.C r) ↔ IsUnit r := by
  constructor
  · intro hunit
    rcases laurentPolynomial_isUnit_iff.mp hunit with ⟨u, d, hu, heq⟩
    have hcoeff := congrArg (fun p : LaurentPolynomial R => p.coeff d) heq
    rw [laurent_coeff_C, laurent_coeff_C_mul_T, ite_eq_left rfl] at hcoeff
    by_cases hd : (0 : ℤ) = d
    · rw [ite_eq_left hd] at hcoeff
      exact hcoeff ▸ hu
    · rw [ite_eq_right hd] at hcoeff
      exact (hu.ne_zero hcoeff.symm).elim
  · intro hr
    exact hr.map LaurentPolynomial.C

/-- Every prime element of an integral domain `R` remains prime in `LaurentPolynomial R`. -/
theorem laurentPolynomial_prime_C {p : R} (hp : Prime p) :
    Prime (LaurentPolynomial.C p : LaurentPolynomial R) := by
  let locMap := IsLocalization.toLocalizationMap
    (Submonoid.powers (Polynomial.X : Polynomial R)) (LaurentPolynomial R)
  have hval : locMap (Polynomial.C p) = LaurentPolynomial.C p := by
    change algebraMap (Polynomial R) (LaurentPolynomial R) (Polynomial.C p) = LaurentPolynomial.C p
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C]
  rw [← hval]
  apply locMap.map_prime (Polynomial.prime_C_iff.mpr hp)
  · rw [hval]
    intro hzero
    exact hp.ne_zero (laurent_C_injective (by simpa using hzero))
  · rw [hval, laurentPolynomial_isUnit_C_iff]
    exact hp.not_isUnit

/-- `LaurentPolynomial R` is a UFD whenever `R` is a UFD integral domain. -/
theorem laurentPolynomial_uniqueFactorizationMonoid_aux {A : Type*} [CommRing A]
    [UniqueFactorizationMonoid A] :
    UniqueFactorizationMonoid (LaurentPolynomial A) :=
  UniqueFactorizationMonoid.of_isLocalization
    (Submonoid.powers (Polynomial.X : Polynomial A)) (LaurentPolynomial A)

end LaurentUFD

/-- `LaurentPolynomial R` is a UFD whenever `R` is a UFD. -/
theorem laurentPolynomial_uniqueFactorizationMonoid {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] :
    UniqueFactorizationMonoid (LaurentPolynomial R) :=
  laurentPolynomial_uniqueFactorizationMonoid_aux

theorem laurent_countable {R : Type*} [CommRing R] [Countable R] :
    Countable (LaurentPolynomial R) := by
  have hinj : Function.Injective (fun p : LaurentPolynomial R => p.coeff) := by
    intro p q hpq
    exact LaurentPolynomial.ext fun d => congrArg (fun f : ℤ →₀ R => f d) hpq
  exact Function.Injective.countable hinj

structure TowerRingData where
  carrier : Type
  commRing : CommRing carrier
  isDomain : IsDomain carrier
  countable : Countable carrier
  ufm : UniqueFactorizationMonoid carrier

noncomputable def towerRingData : ℕ → TowerRingData
  | 0 =>
    { carrier := ℤ
      commRing := inferInstance
      isDomain := inferInstance
      countable := inferInstance
      ufm := inferInstance }
  | n + 1 =>
    let prev := towerRingData n
    letI : CommRing prev.carrier := prev.commRing
    have : IsDomain prev.carrier := prev.isDomain
    have : Countable prev.carrier := prev.countable
    have : UniqueFactorizationMonoid prev.carrier := prev.ufm
    { carrier := LaurentPolynomial prev.carrier
      commRing := inferInstance
      isDomain := inferInstance
      countable := laurent_countable
      ufm := laurentPolynomial_uniqueFactorizationMonoid }

/-- The iterated Laurent polynomial tower starting at `ℤ`. -/
abbrev TowerRing (n : ℕ) : Type :=
  (towerRingData n).carrier

noncomputable instance (n : ℕ) : CommRing (TowerRing n) :=
  (towerRingData n).commRing

instance (n : ℕ) : IsDomain (TowerRing n) :=
  (towerRingData n).isDomain

instance (n : ℕ) : Countable (TowerRing n) :=
  (towerRingData n).countable

instance (n : ℕ) : UniqueFactorizationMonoid (TowerRing n) :=
  (towerRingData n).ufm

/-- One-step inclusion `TowerRing n →+* TowerRing (n + 1)` via `LaurentPolynomial.C`. -/
noncomputable def towerStep (n : ℕ) : TowerRing n →+* TowerRing (n + 1) :=
  LaurentPolynomial.C

theorem towerStep_injective (n : ℕ) : Function.Injective (towerStep n) :=
  laurent_C_injective

/-- The Laurent generator `T ^ d` inside `TowerRing (n + 1)`. -/
noncomputable def towerT (n : ℕ) (d : ℤ) : TowerRing (n + 1) :=
  LaurentPolynomial.T (R := TowerRing n) d

/-- The `d`-th Laurent coefficient of an element of `TowerRing (n + 1)`. -/
noncomputable def towerCoeff (n : ℕ) (f : TowerRing (n + 1)) (d : ℤ) : TowerRing n :=
  AddMonoidAlgebra.coeff (R := TowerRing n) (M := ℤ) f d

@[simp]
theorem towerT_zero (n : ℕ) : towerT n 0 = 1 :=
  LaurentPolynomial.T_zero

theorem towerT_add (n : ℕ) (d e : ℤ) : towerT n (d + e) = towerT n d * towerT n e :=
  LaurentPolynomial.T_add d e

theorem towerT_isUnit (n : ℕ) (d : ℤ) : IsUnit (towerT n d) :=
  LaurentPolynomial.isUnit_T d

@[simp]
theorem towerCoeff_zero (n : ℕ) (d : ℤ) : towerCoeff n 0 d = 0 := by
  change (0 : LaurentPolynomial (TowerRing n)).coeff d = 0
  simp

@[simp]
theorem towerCoeff_add (n : ℕ) (f g : TowerRing (n + 1)) (d : ℤ) :
    towerCoeff n (f + g) d = towerCoeff n f d + towerCoeff n g d := by
  let fL : LaurentPolynomial (TowerRing n) := f
  let gL : LaurentPolynomial (TowerRing n) := g
  exact congrArg (fun p : ℤ →₀ TowerRing n => p d) (AddMonoidAlgebra.coeff_add fL gL)

@[simp]
theorem towerCoeff_zsmul (n : ℕ) (z : ℤ) (f : TowerRing (n + 1)) (d : ℤ) :
    towerCoeff n (z • f) d = z • towerCoeff n f d := by
  let fL : LaurentPolynomial (TowerRing n) := f
  exact congrArg (fun p : ℤ →₀ TowerRing n => p d) (AddMonoidAlgebra.coeff_smul z fL)

/-- The `d`-th Laurent coefficient as an additive homomorphism. -/
noncomputable def towerCoeffHom (n : ℕ) (d : ℤ) : TowerRing (n + 1) →+ TowerRing n where
  toFun f := towerCoeff n f d
  map_zero' := towerCoeff_zero n d
  map_add' f g := towerCoeff_add n f g d

@[simp]
theorem towerCoeffHom_apply (n : ℕ) (d : ℤ) (f : TowerRing (n + 1)) :
    towerCoeffHom n d f = towerCoeff n f d :=
  rfl

@[simp]
theorem towerCoeff_T_mul_step (n : ℕ) (r : TowerRing n) (d e : ℤ) :
    towerCoeff n (towerT n d * towerStep n r) e = if d = e then r else 0 :=
  laurent_coeff_T_mul_C r d e

@[simp]
theorem towerCoeff_step (n : ℕ) (r : TowerRing n) (e : ℤ) :
    towerCoeff n (towerStep n r) e = if (0 : ℤ) = e then r else 0 :=
  laurent_coeff_C r e

theorem towerRing_succ_isUnit_iff {n : ℕ} {f : TowerRing (n + 1)} :
    IsUnit f ↔ ∃ (u : TowerRing n) (d : ℤ), IsUnit u ∧ f = towerT n d * towerStep n u := by
  have hiff := laurentPolynomial_isUnit_iff (R := TowerRing n) (f := f)
  constructor
  · intro hf
    rcases hiff.mp hf with ⟨u, d, hu, hEq⟩
    exact ⟨u, d, hu, hEq.trans (mul_comm (towerStep n u) (towerT n d))⟩
  · rintro ⟨u, d, hu, hEq⟩
    exact hiff.mpr ⟨u, d, hu, hEq.trans (mul_comm (towerT n d) (towerStep n u))⟩

theorem towerStep_isUnit_iff {n : ℕ} {r : TowerRing n} :
    IsUnit (towerStep n r) ↔ IsUnit r :=
  laurentPolynomial_isUnit_C_iff

/-- Canonical inclusion `TowerRing m →+* TowerRing n` for `m ≤ n`. -/
noncomputable def towerLift : ∀ {m n : ℕ}, m ≤ n → TowerRing m →+* TowerRing n
  | _m, 0, hmn =>
    (Nat.eq_zero_of_le_zero hmn).symm ▸ RingHom.id (TowerRing 0)
  | m, n + 1, hmn =>
    if hEq : m = n + 1 then
      hEq.symm ▸ RingHom.id (TowerRing (n + 1))
    else
      (towerStep n).comp (towerLift (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hmn hEq)))

@[simp]
theorem towerLift_rfl (m : ℕ) : towerLift (le_refl m) = RingHom.id (TowerRing m) := by
  cases m <;> simp [towerLift]

theorem towerLift_step {m n : ℕ} (hmn : m ≤ n) :
    towerLift (Nat.le_succ_of_le hmn) = (towerStep n).comp (towerLift hmn) := by
  have hne : m ≠ n + 1 := by omega
  conv_lhs => unfold towerLift
  rw [dite_eq_right hne]

theorem towerLift_succ_self (n : ℕ) :
    towerLift (Nat.le_succ n) = towerStep n := by
  rw [towerLift_step (le_refl n), towerLift_rfl, RingHom.comp_id]

theorem towerLift_trans {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    (towerLift hmn).comp (towerLift hlm) = towerLift (le_trans hlm hmn) := by
  induction n with
  | zero =>
    have hmz : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hmz
    have hlz : l = 0 := Nat.eq_zero_of_le_zero hlm
    subst hlz
    simp
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk
      simp
    · have hle : m ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hmn hmk)
      rw [towerLift_step hle, towerLift_step (le_trans hlm hle), RingHom.comp_assoc, ih hle]

theorem towerLift_injective {m n : ℕ} (hmn : m ≤ n) : Function.Injective (towerLift hmn) := by
  induction n with
  | zero =>
    have hmz : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hmz
    simpa using Function.injective_id
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk
      simpa using Function.injective_id
    · have hle : m ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hmn hmk)
      rw [towerLift_step hle]
      exact (towerStep_injective k).comp (ih hle)

/-- An embedding of `TowerRing n` into `ℝ` together with injectivity. -/
structure TowerStage (n : ℕ) where
  emb : TowerRing n →+* ℝ
  emb_injective : Function.Injective emb

theorem polynomial_countable (n : ℕ) : Countable (Polynomial (TowerRing n)) := by
  have hinj : Function.Injective (fun p : Polynomial (TowerRing n) => p.toFinsupp.coeff) := by
    intro p q hpq
    apply Polynomial.ext
    intro d
    exact congrArg (fun f : ℕ →₀ TowerRing n => f d) hpq
  exact Function.Injective.countable hinj

theorem exists_pos_transcendental_over (n : ℕ) (stage : TowerStage n) :
    ∃ y : ℝ, 0 < y ∧ ∀ p : Polynomial (TowerRing n), p ≠ 0 → Polynomial.eval₂ stage.emb y p ≠ 0 := by
  have : Countable (Polynomial (TowerRing n)) := polynomial_countable n
  let algSet : Set ℝ :=
    ⋃ (p : Polynomial (TowerRing n)) (_ : p ≠ 0), { r : ℝ | (p.map stage.emb).IsRoot r }
  have halgCount : algSet.Countable := by
    refine Set.countable_iUnion fun p => Set.countable_iUnion fun hp => ?_
    have hmapNe : p.map stage.emb ≠ 0 := by
      intro hzero
      apply hp
      exact Polynomial.map_injective stage.emb stage.emb_injective (by simpa using hzero)
    exact (Polynomial.finite_setOfPred_isRoot hmapNe).countable
  let badSet : Set ℝ := algSet ∪ ((fun r : ℝ => -r) '' algSet) ∪ ({0} : Set ℝ)
  have hbadCount : badSet.Countable :=
    (halgCount.union (halgCount.image _)).union (Set.countable_singleton 0)
  have hex : ∃ r : ℝ, r ∉ badSet := by
    by_contra hall
    push Not at hall
    have huniv : (Set.univ : Set ℝ) ⊆ badSet := fun r _ => hall r
    exact Cardinal.not_countable_real (hbadCount.mono huniv)
  rcases hex with ⟨r, hrNotBad⟩
  have hrNotAlg : r ∉ algSet := fun hmem => hrNotBad (Or.inl (Or.inl hmem))
  have hnegNotAlg : -r ∉ algSet := fun hmem =>
    hrNotBad (Or.inl (Or.inr ⟨-r, hmem, neg_neg r⟩))
  have hrNeZero : r ≠ 0 := fun hzero => hrNotBad (Or.inr hzero)
  refine ⟨|r|, abs_pos.mpr hrNeZero, ?_⟩
  intro p hp hroot
  have hmapRoot : (p.map stage.emb).IsRoot |r| := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact hroot
  have habsMem : |r| ∈ algSet :=
    Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, hmapRoot⟩⟩
  rcases abs_choice r with heq | heq
  · exact hrNotAlg (heq ▸ habsMem)
  · exact hnegNotAlg (heq ▸ habsMem)

noncomputable def towerStepGen (n : ℕ) (stage : TowerStage n) : ℝ :=
  Classical.choose (exists_pos_transcendental_over n stage)

theorem towerStepGen_pos (n : ℕ) (stage : TowerStage n) :
    0 < towerStepGen n stage :=
  (Classical.choose_spec (exists_pos_transcendental_over n stage)).left

theorem towerStepGen_eval_ne_zero (n : ℕ) (stage : TowerStage n)
    {p : Polynomial (TowerRing n)} (hp : p ≠ 0) :
    Polynomial.eval₂ stage.emb (towerStepGen n stage) p ≠ 0 :=
  (Classical.choose_spec (exists_pos_transcendental_over n stage)).right p hp

noncomputable def towerStage : (n : ℕ) → TowerStage n
  | 0 =>
    { emb := Int.castRingHom ℝ
      emb_injective := Int.cast_injective }
  | n + 1 =>
    let prev := towerStage n
    let gen := towerStepGen n prev
    let genPos : 0 < gen := towerStepGen_pos n prev
    let genUnit : ℝˣ := Units.mk0 gen (ne_of_gt genPos)
    { emb := LaurentPolynomial.eval₂ prev.emb genUnit
      emb_injective := by
        intro f g hfg
        change LaurentPolynomial (TowerRing n) at f g
        have hfg' : LaurentPolynomial.eval₂ prev.emb genUnit f =
            LaurentPolynomial.eval₂ prev.emb genUnit g := hfg
        have hsub : LaurentPolynomial.eval₂ prev.emb genUnit (f - g) = 0 := by
          rw [map_sub, hfg', sub_self]
        rcases LaurentPolynomial.exists_T_pow (f - g) with ⟨k, p, hp⟩
        have heval : Polynomial.eval₂ prev.emb gen p = 0 := by
          have hto : LaurentPolynomial.eval₂ prev.emb genUnit (Polynomial.toLaurent p) = 0 := by
            rw [hp, map_mul, hsub, zero_mul]
          simpa [LaurentPolynomial.eval₂_toLaurent, genUnit] using hto
        have hpzero : p = 0 := by
          by_contra hpne
          exact towerStepGen_eval_ne_zero n prev hpne heval
        have hmulZero : (f - g) * LaurentPolynomial.T k = 0 := by
          rw [← hp, hpzero, map_zero]
        have hfgZero : f - g = 0 := by
          calc
            f - g = (f - g) * LaurentPolynomial.T k * LaurentPolynomial.T (-(k : ℤ)) := by
                rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
            _ = 0 := by rw [hmulZero, zero_mul]
        exact sub_eq_zero.mp hfgZero }

/-- The real embedding `TowerRing n →+* ℝ` of stage `n` of the Laurent tower. -/
noncomputable def towerEmb (n : ℕ) : TowerRing n →+* ℝ :=
  (towerStage n).emb

theorem towerEmb_injective (n : ℕ) : Function.Injective (towerEmb n) :=
  (towerStage n).emb_injective

@[simp]
theorem towerEmb_zero (z : ℤ) : towerEmb 0 z = (z : ℝ) :=
  rfl

@[simp]
theorem towerEmb_step (n : ℕ) (x : TowerRing n) :
    towerEmb (n + 1) (towerStep n x) = towerEmb n x :=
  LaurentPolynomial.eval₂_C _ _ x

theorem towerEmb_lift {m n : ℕ} (hmn : m ≤ n) (x : TowerRing m) :
    towerEmb n (towerLift hmn x) = towerEmb m x := by
  induction n with
  | zero =>
    have hmz : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hmz
    simp
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk
      simp
    · have hle : m ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hmn hmk)
      rw [towerLift_step hle, RingHom.comp_apply, towerEmb_step, ih hle]

theorem towerEmb_T_pos (n : ℕ) (d : ℤ) :
    0 < towerEmb (n + 1) (towerT n d) := by
  change 0 < LaurentPolynomial.eval₂ (towerStage n).emb
    (Units.mk0 (towerStepGen n (towerStage n)) (ne_of_gt (towerStepGen_pos n (towerStage n))))
    (LaurentPolynomial.T d)
  rw [LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  exact zpow_pos (towerStepGen_pos n (towerStage n)) d

/-- Total number of irreducible factors (counted with multiplicity) of `x : TowerRing n`. -/
noncomputable def omega (n : ℕ) (x : TowerRing n) : ℕ :=
  (UniqueFactorizationMonoid.factors x).card

theorem omega_mul {n : ℕ} {x y : TowerRing n} (hx : x ≠ 0) (hy : y ≠ 0) :
    omega n (x * y) = omega n x + omega n y := by
  unfold omega
  rw [← Multiset.card_add]
  exact Multiset.card_eq_card_of_rel (UniqueFactorizationMonoid.factors_mul hx hy)

theorem omega_eq_zero_iff {n : ℕ} {x : TowerRing n} (hx : x ≠ 0) :
    omega n x = 0 ↔ IsUnit x := by
  unfold omega
  rw [Multiset.card_eq_zero, UniqueFactorizationMonoid.factors_eq_zero hx]

theorem omega_one (n : ℕ) : omega n 1 = 0 :=
  (omega_eq_zero_iff one_ne_zero).mpr isUnit_one

theorem omega_step {n : ℕ} {x : TowerRing n} (hx : x ≠ 0) :
    omega (n + 1) (towerStep n x) = omega n x := by
  let s : Multiset (TowerRing n) := UniqueFactorizationMonoid.factors x
  have hstepNe : towerStep n x ≠ 0 := fun hzero =>
    hx (towerStep_injective n (by simpa using hzero))
  have hsProd : Associated s.prod x := UniqueFactorizationMonoid.factors_prod hx
  have hmapProd : Associated (s.map (towerStep n)).prod (towerStep n x) := by
    rw [← map_multiset_prod]
    exact hsProd.map (towerStep n).toMonoidHom
  have hleftProd : Associated (UniqueFactorizationMonoid.factors (towerStep n x)).prod
      (towerStep n x) :=
    UniqueFactorizationMonoid.factors_prod hstepNe
  have hrel : Multiset.Rel Associated
      (UniqueFactorizationMonoid.factors (towerStep n x)) (s.map (towerStep n)) := by
    apply UniqueFactorizationMonoid.factors_unique
    · intro q hq
      exact UniqueFactorizationMonoid.irreducible_of_factor _ hq
    · intro q hq
      rcases Multiset.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact (laurentPolynomial_prime_C (UniqueFactorizationMonoid.prime_of_factor _ hp)).irreducible
    · exact hleftProd.trans hmapProd.symm
  unfold omega
  calc
    (UniqueFactorizationMonoid.factors (towerStep n x)).card
        = (s.map (towerStep n)).card := Multiset.card_eq_card_of_rel hrel
    _ = s.card := Multiset.card_map _ _

theorem omega_lift {m n : ℕ} (hmn : m ≤ n) {x : TowerRing m} (hx : x ≠ 0) :
    omega n (towerLift hmn x) = omega m x := by
  induction n with
  | zero =>
    have hmz : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hmz
    simp
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk
      simp
    · have hle : m ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hmn hmk)
      have hneLift : towerLift hle x ≠ 0 := fun hzero =>
        hx (towerLift_injective hle (by simpa using hzero))
      rw [towerLift_step hle, RingHom.comp_apply, omega_step hneLift, ih hle]

theorem omega_mul_towerT {n : ℕ} {x : TowerRing n} (hx : x ≠ 0) (d : ℤ) :
    omega (n + 1) (towerT n d * towerStep n x) = omega n x := by
  have hassoc : Associated (towerT n d * towerStep n x) (towerStep n x) :=
    associated_unit_mul_left (towerStep n x) (towerT n d) (towerT_isUnit n d)
  unfold omega
  rw [hassoc.card_factors_eq]
  exact omega_step hx

theorem omega_two : omega 0 (2 : TowerRing 0) = 1 := by
  have hprime : Prime (2 : TowerRing 0) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
  rcases UniqueFactorizationMonoid.factors_eq_singleton_of_irreducible hprime.irreducible with
    ⟨q, _, hfac⟩
  unfold omega
  rw [hfac, Multiset.card_singleton]

/-- Every positive element of `TowerRing n` with at least two prime factors splits into two
positive nonunits of `TowerRing n`. -/
theorem exists_pos_nonunit_factorization {n : ℕ} {x : TowerRing n}
    (hxPos : 0 < towerEmb n x) (hxOmega : 2 ≤ omega n x) :
    ∃ g h : TowerRing n,
      x = g * h ∧ 0 < towerEmb n g ∧ 0 < towerEmb n h ∧ ¬ IsUnit g ∧ ¬ IsUnit h := by
  have hxNe : x ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at hxPos
    exact lt_irrefl 0 hxPos
  let s : Multiset (TowerRing n) := UniqueFactorizationMonoid.factors x
  have hcardPos : 0 < s.card := by
    change 0 < omega n x
    omega
  rcases Multiset.card_pos_iff_exists_mem.mp hcardPos with ⟨p, hp⟩
  rcases Multiset.exists_cons_of_mem hp with ⟨t, hst⟩
  have hprod : Associated s.prod x := UniqueFactorizationMonoid.factors_prod hxNe
  rcases hprod with ⟨u, hu⟩
  let gRaw : TowerRing n := p
  let hRaw : TowerRing n := t.prod * (u : TowerRing n)
  have hxEq : x = gRaw * hRaw := by
    rw [← hu, hst, Multiset.prod_cons, mul_assoc]
  have hpIrr : Irreducible gRaw := UniqueFactorizationMonoid.irreducible_of_factor _ hp
  have hgNotUnit : ¬ IsUnit gRaw := hpIrr.not_isUnit
  have hgNe : gRaw ≠ 0 := hpIrr.ne_zero
  have hhNe : hRaw ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hxEq
    exact hxNe hxEq
  have hgOmega : omega n gRaw = 1 := by
    rcases UniqueFactorizationMonoid.factors_eq_singleton_of_irreducible hpIrr with ⟨q, _, hfac⟩
    unfold omega
    rw [hfac, Multiset.card_singleton]
  have hsum : omega n x = omega n gRaw + omega n hRaw := by
    rw [hxEq, omega_mul hgNe hhNe]
  have hhNotUnit : ¬ IsUnit hRaw := by
    intro hunit
    have hzero : omega n hRaw = 0 := (omega_eq_zero_iff hhNe).mpr hunit
    omega
  have hmulPos : 0 < towerEmb n gRaw * towerEmb n hRaw := by
    rw [← map_mul, ← hxEq]
    exact hxPos
  rcases mul_pos_iff.mp hmulPos with ⟨hgPos, hhPos⟩ | ⟨hgNeg, hhNeg⟩
  · exact ⟨gRaw, hRaw, hxEq, hgPos, hhPos, hgNotUnit, hhNotUnit⟩
  · refine ⟨-gRaw, -hRaw, ?_, ?_, ?_, ?_, ?_⟩
    · rw [neg_mul_neg]
      exact hxEq
    · rw [map_neg]
      exact neg_pos.mpr hgNeg
    · rw [map_neg]
      exact neg_pos.mpr hhNeg
    · intro hneg
      exact hgNotUnit (by simpa using hneg.neg)
    · intro hneg
      exact hhNotUnit (by simpa using hneg.neg)

end TransferKrullPositiveSemirings
