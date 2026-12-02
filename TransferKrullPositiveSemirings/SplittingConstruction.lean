module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Data.Nat.Pairing
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TransferKrullPositiveSemirings.Defs
public import TransferKrullPositiveSemirings.LaurentTower

/-!
# Transcendental Splitting Construction

This file constructs the counterexample positive semiring `counterexampleSemiring : Subsemiring ℝ`
disproving Question 6.6 (`ques:mixed`) of Bilakanti, Gotti, Kandasamy, and Polo
(*On the bi-Krull property in positive semirings*, `arXiv:2611.38692v1`).

At each stage `n` of the iterated Laurent tower `TowerRing n`, if the scheduled element `f` lies
in the current positive subsemiring `semiSet n` and has `omega n f ≥ 2`, we factor `f = g * h` into
two positive nonunits of `TowerRing n` and adjoin the basis elements `T^d * C (c_d * b)` where
`c_d = g^d` for `d ≥ 0` and `c_d = h^(-d)` for `d < 0`.

In the union `counterexampleSemiring = ⋃ n, towerEmb n '' semiSet n`:
- `(counterexampleSemiring, +)` is free on `counterexampleBasis` (hence has a divisor theory and
  is Krull);
- `NonzeroMonoid counterexampleSemiring` is reduced, half-factorial, and transfer Krull via the
  global prime-factor length homomorphism `semiringOmega`;
- `counterexampleSemiring` is not `ℕ` (splitting `4` produces a non-natural element).
-/

set_option autoImplicit false

@[expose] public section

namespace TransferKrullPositiveSemirings

section CoeffFactor

variable {R : Type*} [CommRing R]

/-- The splitting coefficient `g ^ d` for `d ≥ 0` and `h ^ (-d)` for `d < 0`. -/
def coeffFactor (g h : R) (d : ℤ) : R :=
  if 0 ≤ d then g ^ d.toNat else h ^ (-d).toNat

@[simp]
theorem coeffFactor_zero (g h : R) : coeffFactor g h 0 = 1 := by
  simp [coeffFactor]

@[simp]
theorem coeffFactor_one (g h : R) : coeffFactor g h 1 = g := by
  simp [coeffFactor]

@[simp]
theorem coeffFactor_neg_one (g h : R) : coeffFactor g h (-1) = h := by
  simp [coeffFactor]

theorem coeffFactor_mul_nonneg_neg (g h : R) {d e : ℤ} (hd : 0 ≤ d) (he : e < 0) :
    ∃ k : ℕ, coeffFactor g h d * coeffFactor g h e = coeffFactor g h (d + e) * (g * h) ^ k := by
  have heNot : ¬ 0 ≤ e := not_le.mpr he
  by_cases hde : 0 ≤ d + e
  · refine ⟨(-e).toNat, ?_⟩
    have hnat : d.toNat = (d + e).toNat + (-e).toNat := by omega
    simp only [coeffFactor, ite_eq_left hd, ite_eq_right heNot, ite_eq_left hde]
    rw [hnat, pow_add, mul_pow, mul_assoc]
  · refine ⟨d.toNat, ?_⟩
    have hnat : (-e).toNat = (-(d + e)).toNat + d.toNat := by omega
    simp only [coeffFactor, ite_eq_left hd, ite_eq_right heNot, ite_eq_right hde]
    rw [hnat, pow_add, mul_pow]
    ring

/-- Multiplicative closure identity for `coeffFactor`: the product of `coeffFactor g h d` and
`coeffFactor g h e` equals `coeffFactor g h (d + e)` times a nonnegative power of `g * h`. -/
theorem coeffFactor_mul (g h : R) (d e : ℤ) :
    ∃ k : ℕ, coeffFactor g h d * coeffFactor g h e = coeffFactor g h (d + e) * (g * h) ^ k := by
  by_cases hd : 0 ≤ d
  · by_cases he : 0 ≤ e
    · refine ⟨0, ?_⟩
      have hde : 0 ≤ d + e := add_nonneg hd he
      have hnat : (d + e).toNat = d.toNat + e.toNat := by omega
      simp only [coeffFactor, ite_eq_left hd, ite_eq_left he, ite_eq_left hde, hnat, pow_add, pow_zero, mul_one]
    · exact coeffFactor_mul_nonneg_neg g h hd (lt_of_not_ge he)
  · by_cases he : 0 ≤ e
    · rcases coeffFactor_mul_nonneg_neg g h he (lt_of_not_ge hd) with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [mul_comm, add_comm]
      exact hk
    · refine ⟨0, ?_⟩
      have hde : ¬ 0 ≤ d + e := by omega
      have hnat : (-(d + e)).toNat = (-d).toNat + (-e).toNat := by omega
      simp only [coeffFactor, ite_eq_right hd, ite_eq_right he, ite_eq_right hde, hnat, pow_add, pow_zero, mul_one]

theorem coeffFactor_isUnit_imp {g h : R} (hg : ¬ IsUnit g) (hh : ¬ IsUnit h) {d : ℤ}
    (hunit : IsUnit (coeffFactor g h d)) : d = 0 := by
  by_cases hd : 0 ≤ d
  · simp only [coeffFactor, ite_eq_left hd] at hunit
    by_cases hdz : d = 0
    · exact hdz
    · have hne : d.toNat ≠ 0 := by omega
      exact (hg ((isUnit_pow_iff hne).mp hunit)).elim
  · simp only [coeffFactor, ite_eq_right hd] at hunit
    have hne : (-d).toNat ≠ 0 := by omega
    exact (hh ((isUnit_pow_iff hne).mp hunit)).elim

end CoeffFactor

theorem coeffFactor_towerEmb_pos {n : ℕ} {g h : TowerRing n}
    (hg : 0 < towerEmb n g) (hh : 0 < towerEmb n h) (d : ℤ) :
    0 < towerEmb n (coeffFactor g h d) := by
  by_cases hd : 0 ≤ d
  · simp only [coeffFactor, ite_eq_left hd, map_pow]
    exact pow_pos hg _
  · simp only [coeffFactor, ite_eq_right hd, map_pow]
    exact pow_pos hh _

theorem sigma_towerRing_nonempty : Nonempty (Σ m : ℕ, TowerRing m) :=
  ⟨⟨0, 0⟩⟩

noncomputable def towerEnum : ℕ → Σ m : ℕ, TowerRing m :=
  have : Nonempty (Σ m : ℕ, TowerRing m) := sigma_towerRing_nonempty
  Classical.choose (exists_surjective_nat (Σ m : ℕ, TowerRing m))

theorem towerEnum_surjective : Function.Surjective towerEnum := by
  have : Nonempty (Σ m : ℕ, TowerRing m) := sigma_towerRing_nonempty
  exact Classical.choose_spec (exists_surjective_nat (Σ m : ℕ, TowerRing m))

/-- Condition triggering a splitting step at level `n` with current basis `B`. -/
def IsSplitStep (n : ℕ) (B : Set (TowerRing n)) : Prop :=
  ∃ hmn : (towerEnum (Nat.unpair n).1).1 ≤ n,
    let f := towerLift hmn (towerEnum (Nat.unpair n).1).2
    f ∈ AddSubmonoid.closure B ∧ 0 < towerEmb n f ∧ 2 ≤ omega n f

noncomputable def splitTarget (n : ℕ) (B : Set (TowerRing n))
    (hsplit : IsSplitStep n B) : TowerRing n :=
  towerLift hsplit.choose (towerEnum (Nat.unpair n).1).2

theorem splitTarget_spec (n : ℕ) (B : Set (TowerRing n)) (hsplit : IsSplitStep n B) :
    splitTarget n B hsplit ∈ AddSubmonoid.closure B ∧
      0 < towerEmb n (splitTarget n B hsplit) ∧
      2 ≤ omega n (splitTarget n B hsplit) :=
  hsplit.choose_spec

noncomputable def splitLeft (n : ℕ) (B : Set (TowerRing n))
    (hsplit : IsSplitStep n B) : TowerRing n :=
  Classical.choose (exists_pos_nonunit_factorization
    (splitTarget_spec n B hsplit).2.1 (splitTarget_spec n B hsplit).2.2)

noncomputable def splitRight (n : ℕ) (B : Set (TowerRing n))
    (hsplit : IsSplitStep n B) : TowerRing n :=
  Classical.choose (Classical.choose_spec (exists_pos_nonunit_factorization
    (splitTarget_spec n B hsplit).2.1 (splitTarget_spec n B hsplit).2.2))

theorem split_spec (n : ℕ) (B : Set (TowerRing n)) (hsplit : IsSplitStep n B) :
    splitTarget n B hsplit = splitLeft n B hsplit * splitRight n B hsplit ∧
      0 < towerEmb n (splitLeft n B hsplit) ∧
      0 < towerEmb n (splitRight n B hsplit) ∧
      ¬ IsUnit (splitLeft n B hsplit) ∧
      ¬ IsUnit (splitRight n B hsplit) :=
  Classical.choose_spec (Classical.choose_spec (exists_pos_nonunit_factorization
    (splitTarget_spec n B hsplit).2.1 (splitTarget_spec n B hsplit).2.2))

noncomputable def stepBasis (n : ℕ) (B : Set (TowerRing n)) : Set (TowerRing (n + 1)) := by
  classical
  exact if hsplit : IsSplitStep n B then
    { x | ∃ (d : ℤ) (b : TowerRing n), b ∈ B ∧
        x = towerT n d * towerStep n
          (coeffFactor (splitLeft n B hsplit) (splitRight n B hsplit) d * b) }
  else
    towerStep n '' B

/-- The `n`-th additive basis `B_n ⊆ TowerRing n`. -/
noncomputable def basisSet : (n : ℕ) → Set (TowerRing n)
  | 0 => {1}
  | n + 1 => stepBasis n (basisSet n)

/-- The `n`-th additive submonoid `S_n = ⟨B_n⟩_+ ⊆ TowerRing n`. -/
noncomputable def semiSet (n : ℕ) : AddSubmonoid (TowerRing n) :=
  AddSubmonoid.closure (basisSet n)

theorem basisSet_succ_of_split {n : ℕ} (hsplit : IsSplitStep n (basisSet n)) :
    basisSet (n + 1) =
      { x | ∃ (d : ℤ) (b : TowerRing n), b ∈ basisSet n ∧
          x = towerT n d * towerStep n
            (coeffFactor (splitLeft n (basisSet n) hsplit)
              (splitRight n (basisSet n) hsplit) d * b) } := by
  conv_lhs => unfold basisSet stepBasis
  rw [dite_eq_left hsplit]

theorem basisSet_succ_of_not_split {n : ℕ} (hnot : ¬ IsSplitStep n (basisSet n)) :
    basisSet (n + 1) = towerStep n '' basisSet n := by
  conv_lhs => unfold basisSet stepBasis
  rw [dite_eq_right hnot]

theorem mem_basisSet_succ_of_split {n : ℕ} (hsplit : IsSplitStep n (basisSet n))
    {x : TowerRing (n + 1)} :
    x ∈ basisSet (n + 1) ↔
      ∃ (d : ℤ) (b : TowerRing n), b ∈ basisSet n ∧
        x = towerT n d * towerStep n
          (coeffFactor (splitLeft n (basisSet n) hsplit)
            (splitRight n (basisSet n) hsplit) d * b) := by
  rw [basisSet_succ_of_split hsplit]
  rfl

theorem mem_basisSet_succ_of_not_split {n : ℕ} (hnot : ¬ IsSplitStep n (basisSet n))
    {x : TowerRing (n + 1)} :
    x ∈ basisSet (n + 1) ↔ x ∈ towerStep n '' basisSet n := by
  rw [basisSet_succ_of_not_split hnot]

/-! ## Inductive invariants for `(basisSet n, semiSet n)` -/

/-- Invariant 4 (one step): `towerStep n '' basisSet n ⊆ basisSet (n + 1)`. -/
theorem towerStep_basisSet_subset (n : ℕ) :
    towerStep n '' basisSet n ⊆ basisSet (n + 1) := by
  rintro x ⟨b, hb, rfl⟩
  by_cases hsplit : IsSplitStep n (basisSet n)
  · rw [basisSet_succ_of_split hsplit]
    exact ⟨0, b, hb, by simp⟩
  · rw [basisSet_succ_of_not_split hsplit]
    exact ⟨b, hb, rfl⟩

theorem towerStep_mem_basisSet {n : ℕ} {b : TowerRing n} (hb : b ∈ basisSet n) :
    towerStep n b ∈ basisSet (n + 1) :=
  towerStep_basisSet_subset n ⟨b, hb, rfl⟩

theorem towerStep_mem_semiSet {n : ℕ} {x : TowerRing n} (hx : x ∈ semiSet n) :
    towerStep n x ∈ semiSet (n + 1) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem b hb => exact AddSubmonoid.subset_closure (towerStep_mem_basisSet hb)
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add xA xB _ _ ihA ihB =>
    rw [map_add]
    exact add_mem ihA ihB

theorem towerLift_mem_basisSet {m n : ℕ} (hmn : m ≤ n) {b : TowerRing m} (hb : b ∈ basisSet m) :
    towerLift hmn b ∈ basisSet n := by
  induction n with
  | zero =>
    have hmz : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hmz
    simpa using hb
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk
      simpa using hb
    · have hle : m ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hmn hmk)
      rw [towerLift_step hle, RingHom.comp_apply]
      exact towerStep_mem_basisSet (ih hle)

theorem towerLift_mem_semiSet {m n : ℕ} (hmn : m ≤ n) {x : TowerRing m} (hx : x ∈ semiSet m) :
    towerLift hmn x ∈ semiSet n := by
  induction hx using AddSubmonoid.closure_induction with
  | mem b hb => exact AddSubmonoid.subset_closure (towerLift_mem_basisSet hmn hb)
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add xA xB _ _ ihA ihB =>
    rw [map_add]
    exact add_mem ihA ihB

/-- Invariant 1: `1 ∈ basisSet n` and every element of `basisSet n` embeds to a positive real. -/
theorem basisSet_one_mem_and_pos :
    ∀ n : ℕ, (1 : TowerRing n) ∈ basisSet n ∧ ∀ b ∈ basisSet n, 0 < towerEmb n b
  | 0 => by
    refine ⟨Set.mem_singleton 1, ?_⟩
    intro b hb
    rw [Set.mem_singleton_iff.mp hb]
    simp
  | n + 1 => by
    rcases basisSet_one_mem_and_pos n with ⟨hone, hpos⟩
    refine ⟨by simpa [map_one] using towerStep_mem_basisSet hone, ?_⟩
    intro x hx
    by_cases hsplit : IsSplitStep n (basisSet n)
    · rw [basisSet_succ_of_split hsplit] at hx
      rcases hx with ⟨d, b, hb, rfl⟩
      rcases split_spec n (basisSet n) hsplit with ⟨_, hgPos, hhPos, _, _⟩
      rw [map_mul, towerEmb_step, map_mul]
      exact mul_pos (towerEmb_T_pos n d)
        (mul_pos (coeffFactor_towerEmb_pos hgPos hhPos d) (hpos b hb))
    · rw [basisSet_succ_of_not_split hsplit] at hx
      rcases hx with ⟨b, hb, rfl⟩
      rw [towerEmb_step]
      exact hpos b hb

theorem one_mem_basisSet (n : ℕ) : (1 : TowerRing n) ∈ basisSet n :=
  (basisSet_one_mem_and_pos n).left

theorem basisSet_pos {n : ℕ} {b : TowerRing n} (hb : b ∈ basisSet n) : 0 < towerEmb n b :=
  (basisSet_one_mem_and_pos n).right b hb

theorem semiSet_zero_or_pos {n : ℕ} {x : TowerRing n} (hx : x ∈ semiSet n) :
    x = 0 ∨ 0 < towerEmb n x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem b hb => exact Or.inr (basisSet_pos hb)
  | zero => exact Or.inl rfl
  | add xA xB _ _ ihA ihB =>
    rcases ihA with rfl | hposA
    · simpa using ihB
    · rcases ihB with rfl | hposB
      · simp [hposA]
      · exact Or.inr (by rw [map_add]; exact add_pos hposA hposB)

theorem semiSet_nonneg {n : ℕ} {x : TowerRing n} (hx : x ∈ semiSet n) :
    0 ≤ towerEmb n x := by
  rcases semiSet_zero_or_pos hx with rfl | hpos
  · simp
  · exact le_of_lt hpos

theorem semiSet_pos_of_ne_zero {n : ℕ} {x : TowerRing n} (hx : x ∈ semiSet n) (hne : x ≠ 0) :
    0 < towerEmb n x :=
  (semiSet_zero_or_pos hx).resolve_left hne

theorem finset_sum_image_relabel {α β M : Type*} [AddCommMonoid M] [DecidableEq β]
    (s : Finset α) (proj : α → β) (hinj : Set.InjOn proj (s : Set α))
    (c : α → ℤ) (v : β → M) [Module ℤ M] :
    ∃ liftC : β → ℤ,
      (∀ x ∈ s, liftC (proj x) = c x) ∧
      ∑ x ∈ s, c x • v (proj x) = ∑ b ∈ s.image proj, liftC b • v b := by
  classical
  let liftC : β → ℤ := fun b =>
    if h : ∃ x ∈ s, proj x = b then c (Classical.choose h) else 0
  have hlift : ∀ x ∈ s, liftC (proj x) = c x := by
    intro x hx
    have hex : ∃ y ∈ s, proj y = proj x := ⟨x, hx, rfl⟩
    simp only [liftC, dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = x := hinj hspec.1 hx hspec.2
    rw [heq]
  refine ⟨liftC, hlift, ?_⟩
  rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hlift x hx]

/-- Invariant 2: `basisSet n` is `ℤ`-linearly independent in `TowerRing n`. -/
theorem basisSet_linearIndependent :
    ∀ n : ℕ, LinearIndependent ℤ (fun b : basisSet n => (b : TowerRing n))
  | 0 => by
    rw [linearIndependent_iff'ₛ]
    intro s cLeft cRight hsum x hx
    have hEq : ∀ y ∈ s, y = x := fun y _ => Subtype.ext (by
      have hy : (y : TowerRing 0) = 1 := Set.mem_singleton_iff.mp y.property
      have hxval : (x : TowerRing 0) = 1 := Set.mem_singleton_iff.mp x.property
      rw [hy, hxval])
    have hsEq : s = {x} := Finset.Subset.antisymm
      (fun y hy => Finset.mem_singleton.mpr (hEq y hy))
      (Finset.singleton_subset_iff.mpr hx)
    rw [hsEq, Finset.sum_singleton, Finset.sum_singleton] at hsum
    have hxval : (x : TowerRing 0) = 1 := Set.mem_singleton_iff.mp x.property
    have hEmb := congrArg (towerEmb 0) hsum
    rw [hxval, map_zsmul, map_zsmul, map_one, zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_one] at hEmb
    exact Int.cast_injective hEmb
  | n + 1 => by
    classical
    have hPrev := basisSet_linearIndependent n
    rw [linearIndependent_iff'ₛ] at hPrev ⊢
    intro s cLeft cRight hsum xTarget hxTarget
    by_cases hsplit : IsSplitStep n (basisSet n)
    · let g := splitLeft n (basisSet n) hsplit
      let h := splitRight n (basisSet n) hsplit
      have hspec := split_spec n (basisSet n) hsplit
      have hmemRep : ∀ x : basisSet (n + 1),
          ∃ (d : ℤ) (b : TowerRing n), b ∈ basisSet n ∧
            (x : TowerRing (n + 1)) = towerT n d * towerStep n (coeffFactor g h d * b) := by
        intro x
        exact (mem_basisSet_succ_of_split hsplit).mp x.property
      let degOf : basisSet (n + 1) → ℤ := fun x => Classical.choose (hmemRep x)
      let baseOf : basisSet (n + 1) → TowerRing n :=
        fun x => Classical.choose (Classical.choose_spec (hmemRep x))
      have hbaseMem : ∀ x : basisSet (n + 1), baseOf x ∈ basisSet n :=
        fun x => (Classical.choose_spec (Classical.choose_spec (hmemRep x))).left
      have hrepEq : ∀ x : basisSet (n + 1),
          (x : TowerRing (n + 1)) =
            towerT n (degOf x) * towerStep n (coeffFactor g h (degOf x) * baseOf x) :=
        fun x => (Classical.choose_spec (Classical.choose_spec (hmemRep x))).right
      let dTarget : ℤ := degOf xTarget
      let cTarget : TowerRing n := coeffFactor g h dTarget
      let sFilt : Finset (basisSet (n + 1)) := s.filter (fun x => degOf x = dTarget)
      have hxFilt : xTarget ∈ sFilt := Finset.mem_filter.mpr ⟨hxTarget, rfl⟩
      have hcoeffSum :
          ∑ x ∈ s, towerCoeffHom n dTarget (cLeft x • (x : TowerRing (n + 1))) =
          ∑ x ∈ s, towerCoeffHom n dTarget (cRight x • (x : TowerRing (n + 1))) := by
        rw [← map_sum, ← map_sum, hsum]
      have hterm : ∀ (c : basisSet (n + 1) → ℤ) (x : basisSet (n + 1)),
          towerCoeffHom n dTarget (c x • (x : TowerRing (n + 1))) =
            if degOf x = dTarget then cTarget * (c x • baseOf x) else 0 := by
        intro c x
        rw [towerCoeffHom_apply, towerCoeff_zsmul, hrepEq x, towerCoeff_T_mul_step]
        by_cases hdx : degOf x = dTarget
        · rw [ite_eq_left hdx, ite_eq_left hdx, hdx]
          exact (mul_smul_comm (c x) cTarget (baseOf x)).symm
        · rw [ite_eq_right hdx, ite_eq_right hdx, smul_zero]
      have hfiltSum :
          cTarget * (∑ x ∈ sFilt, cLeft x • baseOf x) =
          cTarget * (∑ x ∈ sFilt, cRight x • baseOf x) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hL : ∑ x ∈ sFilt, cTarget * (cLeft x • baseOf x) =
            ∑ x ∈ s, towerCoeffHom n dTarget (cLeft x • (x : TowerRing (n + 1))) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => (hterm cLeft x).symm
        have hR : ∑ x ∈ sFilt, cTarget * (cRight x • baseOf x) =
            ∑ x ∈ s, towerCoeffHom n dTarget (cRight x • (x : TowerRing (n + 1))) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => (hterm cRight x).symm
        rw [hL, hR, hcoeffSum]
      have hcNe : cTarget ≠ 0 := by
        intro hzero
        have hpos : 0 < towerEmb n cTarget :=
          coeffFactor_towerEmb_pos hspec.2.1 hspec.2.2.1 dTarget
        rw [hzero, map_zero] at hpos
        exact lt_irrefl 0 hpos
      have hcancel :
          ∑ x ∈ sFilt, cLeft x • baseOf x = ∑ x ∈ sFilt, cRight x • baseOf x :=
        mul_left_cancel₀ hcNe hfiltSum
      let proj : basisSet (n + 1) → basisSet n := fun x => ⟨baseOf x, hbaseMem x⟩
      have hinj : Set.InjOn proj (sFilt : Set (basisSet (n + 1))) := by
        intro xA hxA xB hxB hproj
        have hdA : degOf xA = dTarget := (Finset.mem_filter.mp hxA).2
        have hdB : degOf xB = dTarget := (Finset.mem_filter.mp hxB).2
        have hbEq : baseOf xA = baseOf xB := congrArg Subtype.val hproj
        apply Subtype.ext
        rw [hrepEq xA, hrepEq xB, hdA, hdB, hbEq]
      rcases finset_sum_image_relabel sFilt proj hinj cLeft (fun b : basisSet n => (b : TowerRing n))
        with ⟨liftL, hliftL, hsumL⟩
      rcases finset_sum_image_relabel sFilt proj hinj cRight (fun b : basisSet n => (b : TowerRing n))
        with ⟨liftR, hliftR, hsumR⟩
      have himgEq :
          ∑ b ∈ sFilt.image proj, liftL b • (b : TowerRing n) =
          ∑ b ∈ sFilt.image proj, liftR b • (b : TowerRing n) := by
        rw [← hsumL, ← hsumR]
        exact hcancel
      have htargetEq := hPrev (sFilt.image proj) liftL liftR himgEq (proj xTarget)
        (Finset.mem_image_of_mem proj hxFilt)
      rw [hliftL xTarget hxFilt, hliftR xTarget hxFilt] at htargetEq
      exact htargetEq
    · have hmemRep : ∀ x : basisSet (n + 1),
          ∃ b : TowerRing n, b ∈ basisSet n ∧ (x : TowerRing (n + 1)) = towerStep n b := by
        intro x
        rcases (mem_basisSet_succ_of_not_split hsplit).mp x.property with ⟨b, hb, hEq⟩
        exact ⟨b, hb, hEq.symm⟩
      let baseOf : basisSet (n + 1) → TowerRing n := fun x => Classical.choose (hmemRep x)
      have hbaseMem : ∀ x : basisSet (n + 1), baseOf x ∈ basisSet n :=
        fun x => (Classical.choose_spec (hmemRep x)).left
      have hrepEq : ∀ x : basisSet (n + 1), (x : TowerRing (n + 1)) = towerStep n (baseOf x) :=
        fun x => (Classical.choose_spec (hmemRep x)).right
      have hcoeffSum :
          ∑ x ∈ s, cLeft x • baseOf x = ∑ x ∈ s, cRight x • baseOf x := by
        have hmap :
            ∑ x ∈ s, towerCoeffHom n 0 (cLeft x • (x : TowerRing (n + 1))) =
            ∑ x ∈ s, towerCoeffHom n 0 (cRight x • (x : TowerRing (n + 1))) := by
          rw [← map_sum, ← map_sum, hsum]
        have hsimp : ∀ (c : basisSet (n + 1) → ℤ) (x : basisSet (n + 1)),
            towerCoeffHom n 0 (c x • (x : TowerRing (n + 1))) = c x • baseOf x := by
          intro c x
          rw [towerCoeffHom_apply, towerCoeff_zsmul, hrepEq x, towerCoeff_step, ite_eq_left rfl]
        rw [Finset.sum_congr rfl (fun x _ => hsimp cLeft x),
          Finset.sum_congr rfl (fun x _ => hsimp cRight x)] at hmap
        exact hmap
      let proj : basisSet (n + 1) → basisSet n := fun x => ⟨baseOf x, hbaseMem x⟩
      have hinj : Set.InjOn proj (s : Set (basisSet (n + 1))) := by
        intro xA _ xB _ hproj
        have hbEq : baseOf xA = baseOf xB := congrArg Subtype.val hproj
        apply Subtype.ext
        rw [hrepEq xA, hrepEq xB, hbEq]
      rcases finset_sum_image_relabel s proj hinj cLeft (fun b : basisSet n => (b : TowerRing n))
        with ⟨liftL, hliftL, hsumL⟩
      rcases finset_sum_image_relabel s proj hinj cRight (fun b : basisSet n => (b : TowerRing n))
        with ⟨liftR, hliftR, hsumR⟩
      have himgEq :
          ∑ b ∈ s.image proj, liftL b • (b : TowerRing n) =
          ∑ b ∈ s.image proj, liftR b • (b : TowerRing n) := by
        rw [← hsumL, ← hsumR]
        exact hcoeffSum
      have htargetEq := hPrev (s.image proj) liftL liftR himgEq (proj xTarget)
        (Finset.mem_image_of_mem proj hxTarget)
      rw [hliftL xTarget hxTarget, hliftR xTarget hxTarget] at htargetEq
      exact htargetEq

theorem closure_mul_closed {R : Type*} [Semiring R] {B : Set R}
    (hB : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ AddSubmonoid.closure B) :
    ∀ x ∈ AddSubmonoid.closure B, ∀ y ∈ AddSubmonoid.closure B, x * y ∈ AddSubmonoid.closure B := by
  have hgen : ∀ a ∈ B, ∀ y ∈ AddSubmonoid.closure B, a * y ∈ AddSubmonoid.closure B := by
    intro a ha y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem b hb => exact hB a ha b hb
    | zero =>
      rw [mul_zero]
      exact zero_mem _
    | add yA yB _ _ ihA ihB =>
      rw [mul_add]
      exact add_mem ihA ihB
  intro x hx y hy
  induction hx using AddSubmonoid.closure_induction with
  | mem a ha => exact hgen a ha y hy
  | zero =>
    rw [zero_mul]
    exact zero_mem _
  | add xA xB _ _ ihA ihB =>
    rw [add_mul]
    exact add_mem ihA ihB

theorem semiSet_pow_mem_of_mul_closed {n : ℕ}
    (hmul : ∀ x ∈ semiSet n, ∀ y ∈ semiSet n, x * y ∈ semiSet n)
    {x : TowerRing n} (hx : x ∈ semiSet n) :
    ∀ k : ℕ, x ^ k ∈ semiSet n
  | 0 => by
    rw [pow_zero]
    exact AddSubmonoid.subset_closure (one_mem_basisSet n)
  | k + 1 => by
    rw [pow_succ]
    exact hmul (x ^ k) (semiSet_pow_mem_of_mul_closed hmul hx k) x hx

/-- Invariant 3: `semiSet n` is closed under multiplication. -/
theorem semiSet_mul_mem :
    ∀ (n : ℕ) {x y : TowerRing n}, x ∈ semiSet n → y ∈ semiSet n → x * y ∈ semiSet n
  | 0, x, y, hx, hy => by
    refine closure_mul_closed ?_ x hx y hy
    intro a ha b hb
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb, mul_one]
    exact AddSubmonoid.subset_closure (Set.mem_singleton 1)
  | n + 1, x, y, hx, hy => by
    have hPrev : ∀ u ∈ semiSet n, ∀ v ∈ semiSet n, u * v ∈ semiSet n :=
      fun _ hu _ hv => semiSet_mul_mem n hu hv
    refine closure_mul_closed ?_ x hx y hy
    intro a ha b hb
    by_cases hsplit : IsSplitStep n (basisSet n)
    · let g := splitLeft n (basisSet n) hsplit
      let h := splitRight n (basisSet n) hsplit
      let f := splitTarget n (basisSet n) hsplit
      have hspec := split_spec n (basisSet n) hsplit
      have hfMem : f ∈ semiSet n := (splitTarget_spec n (basisSet n) hsplit).1
      rw [basisSet_succ_of_split hsplit] at ha hb
      rcases ha with ⟨d, bA, hbA, rfl⟩
      rcases hb with ⟨e, bB, hbB, rfl⟩
      rcases coeffFactor_mul g h d e with ⟨k, hk⟩
      have hfg : g * h = f := hspec.1.symm
      have hrMem : f ^ k * (bA * bB) ∈ semiSet n :=
        hPrev _ (semiSet_pow_mem_of_mul_closed hPrev hfMem k) _
          (hPrev _ (AddSubmonoid.subset_closure hbA) _ (AddSubmonoid.subset_closure hbB))
      have hprodEq :
          (towerT n d * towerStep n (coeffFactor g h d * bA)) *
          (towerT n e * towerStep n (coeffFactor g h e * bB)) =
          towerT n (d + e) * towerStep n (coeffFactor g h (d + e) * (f ^ k * (bA * bB))) := by
        rw [towerT_add]
        have hstepEq :
            towerStep n (coeffFactor g h d * bA) * towerStep n (coeffFactor g h e * bB) =
            towerStep n (coeffFactor g h (d + e) * (f ^ k * (bA * bB))) := by
          rw [← map_mul]
          congr 1
          calc
            coeffFactor g h d * bA * (coeffFactor g h e * bB)
                = (coeffFactor g h d * coeffFactor g h e) * (bA * bB) := by ring
            _ = (coeffFactor g h (d + e) * (g * h) ^ k) * (bA * bB) := by rw [hk]
            _ = coeffFactor g h (d + e) * (f ^ k * (bA * bB)) := by rw [hfg, mul_assoc]
        calc
          (towerT n d * towerStep n (coeffFactor g h d * bA)) *
            (towerT n e * towerStep n (coeffFactor g h e * bB))
              = (towerT n d * towerT n e) *
                (towerStep n (coeffFactor g h d * bA) * towerStep n (coeffFactor g h e * bB)) := by
                  ring
          _ = (towerT n d * towerT n e) *
                towerStep n (coeffFactor g h (d + e) * (f ^ k * (bA * bB))) := by rw [hstepEq]
      rw [hprodEq]
      generalize f ^ k * (bA * bB) = rVal at hrMem ⊢
      induction hrMem using AddSubmonoid.closure_induction with
      | mem r hr =>
        apply AddSubmonoid.subset_closure
        rw [mem_basisSet_succ_of_split hsplit]
        exact ⟨d + e, r, hr, rfl⟩
      | zero =>
        rw [mul_zero, map_zero, mul_zero]
        exact zero_mem _
      | add rA rB _ _ ihA ihB =>
        rw [mul_add, map_add, mul_add]
        exact add_mem ihA ihB
    · rw [basisSet_succ_of_not_split hsplit] at ha hb
      rcases ha with ⟨bA, hbA, rfl⟩
      rcases hb with ⟨bB, hbB, rfl⟩
      rw [← map_mul]
      exact towerStep_mem_semiSet
        (hPrev _ (AddSubmonoid.subset_closure hbA) _ (AddSubmonoid.subset_closure hbB))

theorem semiSet_coeff_split {n : ℕ} (hsplit : IsSplitStep n (basisSet n))
    {x : TowerRing (n + 1)} (hx : x ∈ semiSet (n + 1)) (e : ℤ) :
    ∃ s ∈ semiSet n,
      towerCoeff n x e =
        coeffFactor (splitLeft n (basisSet n) hsplit) (splitRight n (basisSet n) hsplit) e * s := by
  induction hx using AddSubmonoid.closure_induction with
  | mem b hb =>
    rw [basisSet_succ_of_split hsplit] at hb
    rcases hb with ⟨d, base, hbase, rfl⟩
    rw [towerCoeff_T_mul_step]
    by_cases hde : d = e
    · subst hde
      exact ⟨base, AddSubmonoid.subset_closure hbase, by simp⟩
    · exact ⟨0, zero_mem _, by simp [hde]⟩
  | zero =>
    exact ⟨0, zero_mem _, by simp⟩
  | add xA xB _ _ ihA ihB =>
    rcases ihA with ⟨sA, hsA, hEqA⟩
    rcases ihB with ⟨sB, hsB, hEqB⟩
    refine ⟨sA + sB, add_mem hsA hsB, ?_⟩
    rw [towerCoeff_add, hEqA, hEqB, mul_add]

theorem semiSet_mem_of_not_split {n : ℕ} (hnot : ¬ IsSplitStep n (basisSet n))
    {x : TowerRing (n + 1)} (hx : x ∈ semiSet (n + 1)) :
    ∃ v ∈ semiSet n, towerStep n v = x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem b hb =>
    rw [basisSet_succ_of_not_split hnot] at hb
    rcases hb with ⟨v, hv, rfl⟩
    exact ⟨v, AddSubmonoid.subset_closure hv, rfl⟩
  | zero =>
    exact ⟨0, zero_mem _, map_zero _⟩
  | add xA xB _ _ ihA ihB =>
    rcases ihA with ⟨vA, hvA, rfl⟩
    rcases ihB with ⟨vB, hvB, rfl⟩
    exact ⟨vA + vB, add_mem hvA hvB, map_add _ _ _⟩

/-- Invariant 5: the only unit of `TowerRing n` lying in `semiSet n` is `1`. -/
theorem semiSet_unit_eq_one :
    ∀ (n : ℕ) {u : TowerRing n}, u ∈ semiSet n → IsUnit u → u = 1
  | 0, u, hu, hunit => by
    let uInt : ℤ := u
    have hnn : (0 : ℝ) ≤ (uInt : ℝ) := semiSet_nonneg hu
    have hnnInt : (0 : ℤ) ≤ uInt := by exact_mod_cast hnn
    have hunitInt : IsUnit uInt := hunit
    have habs : |uInt| = 1 := Int.isUnit_iff_abs_eq.mp hunitInt
    rw [abs_of_nonneg hnnInt] at habs
    exact habs
  | n + 1, u, hu, hunit => by
    by_cases hsplit : IsSplitStep n (basisSet n)
    · rcases towerRing_succ_isUnit_iff.mp hunit with ⟨v, d, hvUnit, huEq⟩
      rcases semiSet_coeff_split hsplit hu d with ⟨s, hsMem, hcoeff⟩
      have hcoeffVal : towerCoeff n u d = v := by
        rw [huEq, towerCoeff_T_mul_step, ite_eq_left rfl]
      rw [hcoeffVal] at hcoeff
      have hspec := split_spec n (basisSet n) hsplit
      have hcfUnit : IsUnit (coeffFactor (splitLeft n (basisSet n) hsplit)
          (splitRight n (basisSet n) hsplit) d) :=
        isUnit_of_mul_isUnit_left (hcoeff ▸ hvUnit)
      have hsUnit : IsUnit s := isUnit_of_mul_isUnit_right (hcoeff ▸ hvUnit)
      have hdZero : d = 0 := coeffFactor_isUnit_imp hspec.2.2.2.1 hspec.2.2.2.2 hcfUnit
      have hsOne : s = 1 := semiSet_unit_eq_one n hsMem hsUnit
      rw [hdZero, coeffFactor_zero, hsOne, mul_one] at hcoeff
      rw [huEq, hdZero, towerT_zero, one_mul, hcoeff, map_one]
    · rcases semiSet_mem_of_not_split hsplit hu with ⟨v, hvMem, rfl⟩
      have hvUnit : IsUnit v := towerStep_isUnit_iff.mp hunit
      rw [semiSet_unit_eq_one n hvMem hvUnit, map_one]

theorem isSplitStep_of_pair {m k : ℕ} {raw : TowerRing m}
    (hk : towerEnum k = ⟨m, raw⟩)
    (hrawMem : raw ∈ semiSet m) (hrawPos : 0 < towerEmb m raw) (hrawOmega : 2 ≤ omega m raw) :
    ∃ hsplit : IsSplitStep (Nat.pair k m) (basisSet (Nat.pair k m)),
      splitTarget (Nat.pair k m) (basisSet (Nat.pair k m)) hsplit =
        towerLift (Nat.right_le_pair k m) raw := by
  let n : ℕ := Nat.pair k m
  have hrawNe : raw ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at hrawPos
    exact lt_irrefl 0 hrawPos
  have hpairEq : towerEnum (Nat.unpair n).1 = ⟨m, raw⟩ := by
    simp only [n, Nat.unpair_pair]
    exact hk
  have haux : ∀ p : Σ j : ℕ, TowerRing j, p = ⟨m, raw⟩ →
      ∃ hmn : p.1 ≤ n,
        let f := towerLift hmn p.2
        f ∈ semiSet n ∧ 0 < towerEmb n f ∧ 2 ≤ omega n f ∧
          f = towerLift (Nat.right_le_pair k m) raw := by
    rintro _ rfl
    refine ⟨Nat.right_le_pair k m, ?_, ?_, ?_, rfl⟩
    · exact towerLift_mem_semiSet (Nat.right_le_pair k m) hrawMem
    · rw [towerEmb_lift]
      exact hrawPos
    · rw [omega_lift (Nat.right_le_pair k m) hrawNe]
      exact hrawOmega
  rcases haux (towerEnum (Nat.unpair n).1) hpairEq with ⟨hmn, hmem, hpos, hom, hEq⟩
  have hsplit : IsSplitStep n (basisSet n) := ⟨hmn, hmem, hpos, hom⟩
  exact ⟨hsplit, hEq⟩

/-! ## The limiting positive semiring `counterexampleSemiring` -/

/-- Underlying carrier set of the limiting positive semiring `⋃ n, towerEmb n '' semiSet n`. -/
def counterexampleCarrier : Set ℝ :=
  { r : ℝ | ∃ (n : ℕ) (x : TowerRing n), x ∈ semiSet n ∧ towerEmb n x = r }

/-- Limiting additive basis `⋃ n, towerEmb n '' basisSet n ⊆ ℝ`. -/
def counterexampleBasis : Set ℝ :=
  { r : ℝ | ∃ (n : ℕ) (b : TowerRing n), b ∈ basisSet n ∧ towerEmb n b = r }

theorem counterexampleBasis_subset : counterexampleBasis ⊆ counterexampleCarrier := by
  rintro r ⟨n, b, hb, rfl⟩
  exact ⟨n, b, AddSubmonoid.subset_closure hb, rfl⟩

/-- The counterexample positive semiring `S = ⋃ n, towerEmb n '' semiSet n ⊆ ℝ`. -/
noncomputable def counterexampleSemiring : Subsemiring ℝ where
  carrier := counterexampleCarrier
  zero_mem' := ⟨0, 0, zero_mem _, map_zero _⟩
  one_mem' := ⟨0, 1, AddSubmonoid.subset_closure (one_mem_basisSet 0), map_one _⟩
  add_mem' := by
    rintro rA rB ⟨mA, xA, hxA, rfl⟩ ⟨mB, xB, hxB, rfl⟩
    let mMax : ℕ := max mA mB
    refine ⟨mMax, towerLift (le_max_left mA mB) xA + towerLift (le_max_right mA mB) xB,
      add_mem (towerLift_mem_semiSet (le_max_left mA mB) hxA)
        (towerLift_mem_semiSet (le_max_right mA mB) hxB), ?_⟩
    rw [map_add, towerEmb_lift, towerEmb_lift]
  mul_mem' := by
    rintro rA rB ⟨mA, xA, hxA, rfl⟩ ⟨mB, xB, hxB, rfl⟩
    let mMax : ℕ := max mA mB
    refine ⟨mMax, towerLift (le_max_left mA mB) xA * towerLift (le_max_right mA mB) xB,
      semiSet_mul_mem mMax (towerLift_mem_semiSet (le_max_left mA mB) hxA)
        (towerLift_mem_semiSet (le_max_right mA mB) hxB), ?_⟩
    rw [map_mul, towerEmb_lift, towerEmb_lift]

theorem counterexampleSemiring_isPositive : IsPositiveSemiring counterexampleSemiring := by
  rintro r ⟨n, x, hx, rfl⟩
  exact semiSet_nonneg hx

theorem two_mem_semiSet_zero : (2 : TowerRing 0) ∈ semiSet 0 := by
  have hone : (1 : TowerRing 0) ∈ semiSet 0 :=
    AddSubmonoid.subset_closure (one_mem_basisSet 0)
  have htwoEq : (2 : TowerRing 0) = (1 : TowerRing 0) + (1 : TowerRing 0) := by
    change (2 : ℤ) = 1 + 1
    norm_num
  rw [htwoEq]
  exact add_mem hone hone

theorem two_ne_zero_towerZero : (2 : TowerRing 0) ≠ 0 := by
  change (2 : ℤ) ≠ 0
  norm_num

theorem counterexampleSemiring_ne_nat :
    (counterexampleSemiring : Set ℝ) ≠ Set.range ((↑) : ℕ → ℝ) := by
  have hfourMem : (4 : TowerRing 0) ∈ semiSet 0 := by
    have hfourEq : (4 : TowerRing 0) = (2 : TowerRing 0) + (2 : TowerRing 0) := by
      change (4 : ℤ) = 2 + 2
      norm_num
    rw [hfourEq]
    exact add_mem two_mem_semiSet_zero two_mem_semiSet_zero
  have hfourPos : 0 < towerEmb 0 (4 : TowerRing 0) := by
    change (0 : ℝ) < ((4 : ℤ) : ℝ)
    norm_num
  have hfourOmega : 2 ≤ omega 0 (4 : TowerRing 0) := by
    have hfourEq : (4 : TowerRing 0) = (2 : TowerRing 0) * (2 : TowerRing 0) := by
      change (4 : ℤ) = 2 * 2
      norm_num
    rw [hfourEq, omega_mul two_ne_zero_towerZero two_ne_zero_towerZero, omega_two]
  rcases towerEnum_surjective ⟨0, (4 : TowerRing 0)⟩ with ⟨k, hk⟩
  set n : ℕ := Nat.pair k 0
  rcases isSplitStep_of_pair hk hfourMem hfourPos hfourOmega with ⟨hsplit, _⟩
  let g := splitLeft n (basisSet n) hsplit
  have hspec := split_spec n (basisSet n) hsplit
  let elem : TowerRing (n + 1) := towerT n 1 * towerStep n g
  have helemBasis : elem ∈ basisSet (n + 1) := by
    rw [mem_basisSet_succ_of_split hsplit]
    exact ⟨1, 1, one_mem_basisSet n, by simp [elem, g]; rfl⟩
  have helemMem : towerEmb (n + 1) elem ∈ (counterexampleSemiring : Set ℝ) :=
    ⟨n + 1, elem, AddSubmonoid.subset_closure helemBasis, rfl⟩
  intro hEqNat
  rw [hEqNat] at helemMem
  rcases helemMem with ⟨q, hq⟩
  have hqEmb : towerEmb (n + 1) (towerStep n (q : TowerRing n)) = (q : ℝ) := by
    rw [towerEmb_step, map_natCast]
  have helemEq : elem = towerStep n (q : TowerRing n) :=
    towerEmb_injective (n + 1) (by rw [← hq, hqEmb])
  have hcoeff := congrArg (fun p : TowerRing (n + 1) => towerCoeff n p 1) helemEq
  simp only [elem, towerCoeff_T_mul_step, towerCoeff_step, ite_true] at hcoeff
  have hzeroNe : (0 : ℤ) ≠ 1 := by omega
  rw [ite_eq_right hzeroNe] at hcoeff
  have hgPos : 0 < towerEmb n g := hspec.2.1
  rw [hcoeff, map_zero] at hgPos
  exact lt_irrefl 0 hgPos

/-! ## Additive freeness and Krull property of `(counterexampleSemiring, +)` -/

noncomputable def basisSumHom :
    (counterexampleBasis →₀ ℕ) →+ counterexampleSemiring where
  toFun v :=
    v.sum fun b k => k • (⟨b.val, counterexampleBasis_subset b.property⟩ : counterexampleSemiring)
  map_zero' := by simp
  map_add' vA vB := by
    rw [Finsupp.sum_add_index']
    · intro b; exact zero_nsmul _
    · intro b kA kB; exact add_nsmul _ kA kB

theorem basisSumHom_coe_apply (v : counterexampleBasis →₀ ℕ) :
    ((basisSumHom v : counterexampleSemiring) : ℝ) =
      ∑ b ∈ v.support, (v b : ℝ) * b.val := by
  simp only [basisSumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum]
  push_cast
  simp [nsmul_eq_mul]

theorem basisSumHom_surjective : Function.Surjective basisSumHom := by
  rintro ⟨r, ⟨n, x, hx, rfl⟩⟩
  induction hx using AddSubmonoid.closure_induction with
  | mem b hb =>
    let elem : counterexampleBasis := ⟨towerEmb n b, ⟨n, b, hb, rfl⟩⟩
    refine ⟨Finsupp.single elem 1, ?_⟩
    apply Subtype.ext
    rw [basisSumHom_coe_apply]
    simp [elem]
  | zero =>
    refine ⟨0, ?_⟩
    apply Subtype.ext
    simp
  | add xA xB _ _ ihA ihB =>
    rcases ihA with ⟨vA, hvA⟩
    rcases ihB with ⟨vB, hvB⟩
    refine ⟨vA + vB, ?_⟩
    apply Subtype.ext
    rw [map_add]
    have hA : ((basisSumHom vA : counterexampleSemiring) : ℝ) = towerEmb n xA :=
      congrArg Subtype.val hvA
    have hB : ((basisSumHom vB : counterexampleSemiring) : ℝ) = towerEmb n xB :=
      congrArg Subtype.val hvB
    change ((basisSumHom vA : counterexampleSemiring) : ℝ) +
      ((basisSumHom vB : counterexampleSemiring) : ℝ) = towerEmb n (xA + xB)
    rw [hA, hB, map_add]

theorem basisSumHom_injective : Function.Injective basisSumHom := by
  classical
  intro vA vB hEq
  let supSet : Finset counterexampleBasis := vA.support ∪ vB.support
  let lvl : counterexampleBasis → ℕ := fun b => Classical.choose b.property
  let pre : (b : counterexampleBasis) → TowerRing (lvl b) :=
    fun b => Classical.choose (Classical.choose_spec b.property)
  have hpreMem : ∀ b : counterexampleBasis, pre b ∈ basisSet (lvl b) :=
    fun b => (Classical.choose_spec (Classical.choose_spec b.property)).left
  have hpreEmb : ∀ b : counterexampleBasis, towerEmb (lvl b) (pre b) = b.val :=
    fun b => (Classical.choose_spec (Classical.choose_spec b.property)).right
  let topLvl : ℕ := supSet.sup lvl
  let lifted : { b : counterexampleBasis // b ∈ supSet } → basisSet topLvl :=
    fun b =>
      ⟨towerLift (Finset.le_sup b.property) (pre b.val),
        towerLift_mem_basisSet (Finset.le_sup b.property) (hpreMem b.val)⟩
  have hliftedEmb : ∀ b : { b : counterexampleBasis // b ∈ supSet },
      towerEmb topLvl (lifted b).val = b.val.val := by
    intro b
    dsimp [lifted]
    rw [towerEmb_lift, hpreEmb]
  have hEmbEq :
      towerEmb topLvl (∑ b ∈ supSet.attach, (vA b.val : ℤ) • (lifted b).val) =
      towerEmb topLvl (∑ b ∈ supSet.attach, (vB b.val : ℤ) • (lifted b).val) := by
    have hcompute : ∀ (v : counterexampleBasis →₀ ℕ), v.support ⊆ supSet →
        towerEmb topLvl (∑ b ∈ supSet.attach, (v b.val : ℤ) • (lifted b).val) =
          ((basisSumHom v : counterexampleSemiring) : ℝ) := by
      intro v hvSub
      rw [map_sum, basisSumHom_coe_apply]
      have hterm : ∀ b ∈ supSet.attach,
          towerEmb topLvl ((v b.val : ℤ) • (lifted b).val) = (v b.val : ℝ) * b.val.val := by
        intro b _
        rw [map_zsmul, hliftedEmb b, zsmul_eq_mul, Int.cast_natCast]
      rw [Finset.sum_congr rfl hterm]
      have hattach : ∑ b ∈ supSet.attach, (v b.val : ℝ) * b.val.val =
          ∑ b ∈ supSet, (v b : ℝ) * b.val :=
        Finset.sum_attach supSet (fun b => (v b : ℝ) * b.val)
      rw [hattach]
      symm
      refine Finset.sum_subset hvSub fun b _ hbNot => ?_
      have hzero : v b = 0 := Finsupp.notMem_support_iff.mp hbNot
      simp [hzero]
    rw [hcompute vA Finset.subset_union_left, hcompute vB Finset.subset_union_right, hEq]
  have hRingEq :
      ∑ b ∈ supSet.attach, (vA b.val : ℤ) • (lifted b).val =
      ∑ b ∈ supSet.attach, (vB b.val : ℤ) • (lifted b).val :=
    towerEmb_injective topLvl hEmbEq
  have hinj : Set.InjOn lifted (supSet.attach : Set { b : counterexampleBasis // b ∈ supSet }) := by
    intro bA _ bB _ hliftEq
    apply Subtype.ext
    apply Subtype.ext
    rw [← hliftedEmb bA, ← hliftedEmb bB, congrArg Subtype.val hliftEq]
  rcases finset_sum_image_relabel supSet.attach lifted hinj
    (fun b => (vA b.val : ℤ)) (fun e : basisSet topLvl => (e : TowerRing topLvl))
    with ⟨liftA, hliftA, hsumA⟩
  rcases finset_sum_image_relabel supSet.attach lifted hinj
    (fun b => (vB b.val : ℤ)) (fun e : basisSet topLvl => (e : TowerRing topLvl))
    with ⟨liftB, hliftB, hsumB⟩
  have hLin := linearIndependent_iff'ₛ.mp (basisSet_linearIndependent topLvl)
    (supSet.attach.image lifted) liftA liftB (by rw [← hsumA, ← hsumB]; exact hRingEq)
  ext b
  by_cases hb : b ∈ supSet
  · let bSub : { b : counterexampleBasis // b ∈ supSet } := ⟨b, hb⟩
    have hbMem : bSub ∈ supSet.attach := Finset.mem_attach supSet bSub
    have hIntEq := hLin (lifted bSub) (Finset.mem_image_of_mem lifted hbMem)
    rw [hliftA bSub hbMem, hliftB bSub hbMem] at hIntEq
    exact Int.ofNat.inj hIntEq
  · have hbA : b ∉ vA.support := fun hmem => hb (Finset.mem_union_left _ hmem)
    have hbB : b ∉ vB.support := fun hmem => hb (Finset.mem_union_right _ hmem)
    rw [Finsupp.notMem_support_iff.mp hbA, Finsupp.notMem_support_iff.mp hbB]

/-- Explicit isomorphism showing `(counterexampleSemiring, +)` is free on `counterexampleBasis`. -/
noncomputable def counterexampleAddEquiv :
    Multiplicative counterexampleSemiring ≃* Multiplicative (counterexampleBasis →₀ ℕ) :=
  let addEq : (counterexampleBasis →₀ ℕ) ≃+ counterexampleSemiring :=
    AddEquiv.ofBijective basisSumHom ⟨basisSumHom_injective, basisSumHom_surjective⟩
  { toFun := fun x => Multiplicative.ofAdd (addEq.symm (Multiplicative.toAdd x))
    invFun := fun v => Multiplicative.ofAdd (addEq (Multiplicative.toAdd v))
    left_inv := fun x => by simp
    right_inv := fun v => by simp
    map_mul' := fun x y => by
      apply Multiplicative.toAdd.injective
      simp [map_add] }

theorem counterexampleSemiring_add_divisorTheory :
    HasDivisorTheory (Multiplicative counterexampleSemiring) :=
  hasDivisorTheory_of_mulEquiv_free counterexampleAddEquiv

theorem counterexampleSemiring_add_krull :
    IsKrullMonoid (Multiplicative counterexampleSemiring) :=
  counterexampleSemiring_add_divisorTheory.isKrullMonoid

/-! ## Global prime-factor length and transfer Krull property of `counterexampleSemiring^•` -/

noncomputable def semiringOmegaVal (x : NonzeroMonoid counterexampleSemiring) : ℕ :=
  let n := Classical.choose x.val.property
  let rx := Classical.choose (Classical.choose_spec x.val.property)
  omega n rx

theorem semiringOmegaVal_eq (x : NonzeroMonoid counterexampleSemiring)
    {m : ℕ} {rx : TowerRing m} (_hrx : rx ∈ semiSet m) (hemb : towerEmb m rx = (x.val : ℝ)) :
    semiringOmegaVal x = omega m rx := by
  let n := Classical.choose x.val.property
  let ry : TowerRing n := Classical.choose (Classical.choose_spec x.val.property)
  have hryEmb : towerEmb n ry = (x.val : ℝ) :=
    (Classical.choose_spec (Classical.choose_spec x.val.property)).2
  have hrxNe : rx ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at hemb
    exact x.property hemb.symm
  have hryNe : ry ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at hryEmb
    exact x.property hryEmb.symm
  let mMax : ℕ := max m n
  have hEqLift : towerLift (le_max_left m n) rx = towerLift (le_max_right m n) ry := by
    apply towerEmb_injective mMax
    rw [towerEmb_lift, towerEmb_lift, hemb, hryEmb]
  change omega n ry = omega m rx
  calc
    omega n ry = omega mMax (towerLift (le_max_right m n) ry) := (omega_lift _ hryNe).symm
    _ = omega mMax (towerLift (le_max_left m n) rx) := by rw [hEqLift]
    _ = omega m rx := omega_lift _ hrxNe

/-- Global prime-factor length homomorphism `S^• →* Multiplicative ℕ`. -/
noncomputable def semiringOmega :
    NonzeroMonoid counterexampleSemiring →* Multiplicative ℕ where
  toFun x := Multiplicative.ofAdd (semiringOmegaVal x)
  map_one' := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_one]
    have hone : (1 : TowerRing 0) ∈ semiSet 0 :=
      AddSubmonoid.subset_closure (one_mem_basisSet 0)
    rw [semiringOmegaVal_eq 1 hone (by simp), omega_one]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_mul]
    rcases x.val.property with ⟨mX, rx, hrx, hembX⟩
    rcases y.val.property with ⟨mY, ry, hry, hembY⟩
    have hrxNe : rx ≠ 0 := by
      intro hzero
      rw [hzero, map_zero] at hembX
      exact x.property hembX.symm
    have hryNe : ry ≠ 0 := by
      intro hzero
      rw [hzero, map_zero] at hembY
      exact y.property hembY.symm
    let mMax : ℕ := max mX mY
    let lx : TowerRing mMax := towerLift (le_max_left mX mY) rx
    let ly : TowerRing mMax := towerLift (le_max_right mX mY) ry
    have hlxNe : lx ≠ 0 := fun hzero =>
      hrxNe (towerLift_injective (le_max_left mX mY) (by simpa [lx] using hzero))
    have hlyNe : ly ≠ 0 := fun hzero =>
      hryNe (towerLift_injective (le_max_right mX mY) (by simpa [ly] using hzero))
    have hmulMem : lx * ly ∈ semiSet mMax :=
      semiSet_mul_mem mMax (towerLift_mem_semiSet _ hrx) (towerLift_mem_semiSet _ hry)
    have hmulEmb : towerEmb mMax (lx * ly) = ((x * y).val : ℝ) := by
      rw [map_mul, towerEmb_lift, towerEmb_lift, hembX, hembY]
      rfl
    rw [semiringOmegaVal_eq (x * y) hmulMem hmulEmb,
      semiringOmegaVal_eq x hrx hembX, semiringOmegaVal_eq y hry hembY,
      omega_mul hlxNe hlyNe, omega_lift _ hrxNe, omega_lift _ hryNe]

theorem semiringOmega_surjective : Function.Surjective semiringOmega := by
  intro y
  let k : ℕ := Multiplicative.toAdd y
  have hpowMem : (2 : TowerRing 0) ^ k ∈ semiSet 0 :=
    semiSet_pow_mem_of_mul_closed (fun _ hx _ hy => semiSet_mul_mem 0 hx hy) two_mem_semiSet_zero k
  have hpowEmb : towerEmb 0 ((2 : TowerRing 0) ^ k) = (2 : ℝ) ^ k := by
    rw [map_pow]
    change ((2 : ℤ) : ℝ) ^ k = (2 : ℝ) ^ k
    norm_num
  have hpowPos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  let elem : NonzeroMonoid counterexampleSemiring :=
    ⟨⟨(2 : ℝ) ^ k, ⟨0, (2 : TowerRing 0) ^ k, hpowMem, hpowEmb⟩⟩, ne_of_gt hpowPos⟩
  refine ⟨elem, ?_⟩
  apply Multiplicative.toAdd.injective
  change semiringOmegaVal elem = k
  rw [semiringOmegaVal_eq elem hpowMem hpowEmb]
  clear hpowMem hpowEmb hpowPos elem
  induction k with
  | zero =>
    simpa using omega_one 0
  | succ m ih =>
    rw [pow_succ, omega_mul (pow_ne_zero m two_ne_zero_towerZero) two_ne_zero_towerZero,
      ih, omega_two]

theorem semiringOmega_eq_one_iff_eq_one (x : NonzeroMonoid counterexampleSemiring) :
    semiringOmega x = 1 ↔ x = 1 := by
  constructor
  · intro hone
    have hzero : semiringOmegaVal x = 0 := by
      simpa [semiringOmega] using congrArg Multiplicative.toAdd hone
    rcases x.val.property with ⟨n, rx, hrx, hemb⟩
    have hrxNe : rx ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hemb
      exact x.property hemb.symm
    rw [semiringOmegaVal_eq x hrx hemb] at hzero
    have hunit : IsUnit rx := (omega_eq_zero_iff hrxNe).mp hzero
    have hrxOne : rx = 1 := semiSet_unit_eq_one n hrx hunit
    apply NonzeroMonoid.ext
    rw [← hemb, hrxOne, map_one, NonzeroMonoid.val_one]
  · rintro rfl
    exact map_one semiringOmega

/-- `NonzeroMonoid counterexampleSemiring` is reduced (`S^•` has trivial unit group). -/
theorem counterexampleSemiring_mul_reduced :
    IsReducedMonoid (NonzeroMonoid counterexampleSemiring) := by
  intro u hu
  rcases hu.exists_right_inv with ⟨v, huv⟩
  have hsum : semiringOmegaVal u + semiringOmegaVal v = 0 := by
    have hmap := congrArg (fun z => Multiplicative.toAdd (semiringOmega z)) huv
    rw [map_mul, toAdd_mul, map_one, toAdd_one] at hmap
    exact hmap
  have huzero : semiringOmegaVal u = 0 := (Nat.add_eq_zero_iff.mp hsum).left
  exact (semiringOmega_eq_one_iff_eq_one u).mp (Multiplicative.toAdd.injective huzero)

theorem semiringOmega_eq_one_iff_isUnit (x : NonzeroMonoid counterexampleSemiring) :
    semiringOmega x = 1 ↔ IsUnit x := by
  rw [semiringOmega_eq_one_iff_eq_one]
  exact ⟨fun hx => hx ▸ isUnit_one, fun hu => counterexampleSemiring_mul_reduced x hu⟩

theorem semiringOmega_split (x : NonzeroMonoid counterexampleSemiring)
    (hge : 2 ≤ Multiplicative.toAdd (semiringOmega x)) :
    ∃ a b : NonzeroMonoid counterexampleSemiring,
      x = a * b ∧
      1 ≤ Multiplicative.toAdd (semiringOmega a) ∧
      1 ≤ Multiplicative.toAdd (semiringOmega b) := by
  rcases x.val.property with ⟨m, raw, hrawMem, hrawEmb⟩
  have hrawNe : raw ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at hrawEmb
    exact x.property hrawEmb.symm
  have hrawPos : 0 < towerEmb m raw := semiSet_pos_of_ne_zero hrawMem hrawNe
  have hrawOmega : 2 ≤ omega m raw := by
    change 2 ≤ semiringOmegaVal x at hge
    rwa [semiringOmegaVal_eq x hrawMem hrawEmb] at hge
  rcases towerEnum_surjective ⟨m, raw⟩ with ⟨k, hk⟩
  set n : ℕ := Nat.pair k m
  have hmnRaw : m ≤ n := Nat.right_le_pair k m
  rcases isSplitStep_of_pair hk hrawMem hrawPos hrawOmega with ⟨hsplit, htargetEq⟩
  let g := splitLeft n (basisSet n) hsplit
  let h := splitRight n (basisSet n) hsplit
  have hspec := split_spec n (basisSet n) hsplit
  have hfgEq : g * h = towerLift hmnRaw raw := hspec.1.symm.trans htargetEq
  let aRaw : TowerRing (n + 1) := towerT n 1 * towerStep n g
  let bRaw : TowerRing (n + 1) := towerT n (-1) * towerStep n h
  have haBasis : aRaw ∈ basisSet (n + 1) := by
    rw [mem_basisSet_succ_of_split hsplit]
    exact ⟨1, 1, one_mem_basisSet n, by simp [aRaw, g]; rfl⟩
  have hbBasis : bRaw ∈ basisSet (n + 1) := by
    rw [mem_basisSet_succ_of_split hsplit]
    exact ⟨-1, 1, one_mem_basisSet n, by simp [bRaw, h]; rfl⟩
  have haPos : 0 < towerEmb (n + 1) aRaw := basisSet_pos haBasis
  have hbPos : 0 < towerEmb (n + 1) bRaw := basisSet_pos hbBasis
  let a : NonzeroMonoid counterexampleSemiring :=
    ⟨⟨towerEmb (n + 1) aRaw, ⟨n + 1, aRaw, AddSubmonoid.subset_closure haBasis, rfl⟩⟩,
      ne_of_gt haPos⟩
  let b : NonzeroMonoid counterexampleSemiring :=
    ⟨⟨towerEmb (n + 1) bRaw, ⟨n + 1, bRaw, AddSubmonoid.subset_closure hbBasis, rfl⟩⟩,
      ne_of_gt hbPos⟩
  have hgNe : g ≠ 0 := by
    intro hzero
    have hgPos : 0 < towerEmb n g := hspec.2.1
    rw [hzero, map_zero] at hgPos
    exact lt_irrefl 0 hgPos
  have hhNe : h ≠ 0 := by
    intro hzero
    have hhPos : 0 < towerEmb n h := hspec.2.2.1
    rw [hzero, map_zero] at hhPos
    exact lt_irrefl 0 hhPos
  refine ⟨a, b, ?_, ?_, ?_⟩
  · apply NonzeroMonoid.ext
    rw [NonzeroMonoid.val_mul]
    change (x.val : ℝ) = towerEmb (n + 1) aRaw * towerEmb (n + 1) bRaw
    rw [← map_mul]
    have hprodRaw : aRaw * bRaw = towerStep n (towerLift hmnRaw raw) := by
      calc
        (towerT n 1 * towerStep n g) * (towerT n (-1) * towerStep n h)
            = (towerT n 1 * towerT n (-1)) * (towerStep n g * towerStep n h) := by ring
        _ = towerT n (1 + (-1)) * towerStep n (g * h) := by rw [← towerT_add, ← map_mul]
        _ = towerStep n (towerLift hmnRaw raw) := by rw [add_neg_cancel, towerT_zero, one_mul, hfgEq]
    rw [hprodRaw, towerEmb_step, towerEmb_lift, hrawEmb]
  · change 1 ≤ semiringOmegaVal a
    rw [semiringOmegaVal_eq a (AddSubmonoid.subset_closure haBasis) rfl, omega_mul_towerT hgNe]
    by_contra hlt
    have hzero : omega n g = 0 := by omega
    exact hspec.2.2.2.1 ((omega_eq_zero_iff hgNe).mp hzero)
  · change 1 ≤ semiringOmegaVal b
    rw [semiringOmegaVal_eq b (AddSubmonoid.subset_closure hbBasis) rfl, omega_mul_towerT hhNe]
    by_contra hlt
    have hzero : omega n h = 0 := by omega
    exact hspec.2.2.2.2 ((omega_eq_zero_iff hhNe).mp hzero)

/-- `NonzeroMonoid counterexampleSemiring` is half-factorial, `semiringOmega` is a transfer
homomorphism, and `NonzeroMonoid counterexampleSemiring` is transfer Krull. -/
theorem counterexampleSemiring_mul_properties :
    IsHalfFactorial (NonzeroMonoid counterexampleSemiring) ∧
    IsTransferHom semiringOmega ∧
    IsTransferKrull (NonzeroMonoid counterexampleSemiring) :=
  isHalfFactorial_and_isTransferKrull_of_length_hom
    semiringOmega semiringOmega_surjective semiringOmega_eq_one_iff_isUnit semiringOmega_split

theorem counterexampleSemiring_mul_halfFactorial :
    IsHalfFactorial (NonzeroMonoid counterexampleSemiring) :=
  counterexampleSemiring_mul_properties.1

theorem counterexampleSemiring_mul_transferKrull :
    IsTransferKrull (NonzeroMonoid counterexampleSemiring) :=
  counterexampleSemiring_mul_properties.2.2

end TransferKrullPositiveSemirings
