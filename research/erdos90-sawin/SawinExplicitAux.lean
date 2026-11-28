import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

/-! Auxiliary results for the formalization of Sawin's explicit exponent
(arXiv:2605.20579, Lemmas 6 and 11–12). -/

namespace SawinExplicitAux

open Finset

/-- The primes defining the auxiliary real quadratic field. -/
def definingPrimes : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43}

/-- The selected primes dividing the auxiliary discriminant. -/
def ramifiedPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29}

/-- The remaining selected primes, with Jacobi symbol `-1` at the discriminant. -/
def inertPrimes : Finset ℕ := {47, 71, 79, 97, 101, 107, 109, 139, 151, 163, 167, 179}

def selectedPrimes : Finset ℕ := ramifiedPrimes ∪ inertPrimes

def auxiliaryDiscriminant : ℕ := 4 * ∏ p ∈ definingPrimes, p

theorem auxiliaryDiscriminant_value : auxiliaryDiscriminant = 26165522663340060 := by
  decide +kernel

theorem definingPrimes_conditions :
    (∀ p ∈ definingPrimes, p.Prime ∧ p % 2 = 1) ∧
    (definingPrimes.filter fun p => p % 4 = 3).card % 2 = 1 := by
  decide +kernel

theorem ramifiedPrimes_conditions :
    ∀ p ∈ ramifiedPrimes, p.Prime ∧ p ∣ auxiliaryDiscriminant := by
  rw [auxiliaryDiscriminant_value]
  decide +kernel

theorem inertPrimes_conditions : ∀ p ∈ inertPrimes,
    p.Prime ∧ 2 < p ∧ jacobiSym (auxiliaryDiscriminant : ℤ) p = -1 := by
  intro p hp
  rw [auxiliaryDiscriminant_value]
  simp only [inertPrimes, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

/-- For the selected odd primes, a prime `q` defining the tower witnesses the
quadratic nonresidue condition whenever the selected prime is not `1 mod 4`.
The case `p = 2` has the separate witness `q = 5`, with `q = 5 mod 8`. -/
theorem selectedPrimes_local_conditions : ∀ p ∈ selectedPrimes,
    p % 4 = 1 ∨
      ∃ q ∈ definingPrimes, (p = 2 ∧ q % 8 = 5) ∨
        (2 < p ∧ jacobiSym (q : ℤ) p = -1) := by
  intro p hp
  simp only [selectedPrimes, ramifiedPrimes, inertPrimes, mem_union, mem_insert,
    mem_singleton, or_assoc] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (left; decide) | (right; first
    | (refine ⟨3, by decide, ?_⟩; norm_num; done)
    | (refine ⟨5, by decide, ?_⟩; norm_num; done)
    | (refine ⟨7, by decide, ?_⟩; norm_num))

/-- Equation (9) with zero split selected primes, multiplied through by four. -/
theorem towerCountingCondition :
    4 * (definingPrimes.card + selectedPrimes.card + 1) = (definingPrimes.card - 1)^2 := by
  decide +kernel

/-- The generator and relation bounds for the chosen primes imply the
hypothesis of the non-strict Golod–Shafarevich infinitude criterion. -/
theorem towerRelationBound {d r : ℕ} (hd : definingPrimes.card - 1 ≤ d)
    (hr : r ≤ d + selectedPrimes.card + 2) : 4 * r ≤ d ^ 2 := by
  have ht : definingPrimes.card = 13 := by decide
  have hs : selectedPrimes.card = 22 := by decide
  rw [ht] at hd
  rw [hs] at hr
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ d from hd)
  rw [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

open NumberField
open scoped nonZeroDivisors

/-- A prime representative of residue degree one in every base ideal class
suffices for surjectivity of the ordinary class-group norm. -/
theorem classGroupNorm_surjective_of_residueDegreeOne
    (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (norm : ClassGroup (𝓞 K) →* ClassGroup (𝓞 F))
    (norm_spec : ∀ I : (Ideal (𝓞 K))⁰, ∃ J : (Ideal (𝓞 F))⁰,
      J.val = Ideal.relNorm (𝓞 F) I.val ∧ norm (ClassGroup.mk0 I) = ClassGroup.mk0 J)
    (represent : ∀ c : ClassGroup (𝓞 F),
      ∃ p : (Ideal (𝓞 F))⁰, ∃ P : (Ideal (𝓞 K))⁰,
        p.val.IsMaximal ∧ P.val.IsMaximal ∧ P.val.LiesOver p.val ∧
          P.val.inertiaDeg (𝓞 F) = 1 ∧ ClassGroup.mk0 p = c) :
    Function.Surjective norm := by
  intro c
  obtain ⟨p, P, hp, hP, hlies, hdegree, hc⟩ := represent c
  obtain ⟨J, hJ, hnorm⟩ := norm_spec P
  have hrel : Ideal.relNorm (𝓞 F) P.val = p.val := by
    rw [Ideal.relNorm_eq_pow_of_isMaximal P.val p.val, hdegree, pow_one]
  have hJp : J = p := Subtype.ext (hJ.trans hrel)
  exact ⟨ClassGroup.mk0 P, hnorm.trans ((congrArg ClassGroup.mk0 hJp).trans hc)⟩

end SawinExplicitAux

#print axioms SawinExplicitAux.auxiliaryDiscriminant_value
#print axioms SawinExplicitAux.definingPrimes_conditions
#print axioms SawinExplicitAux.ramifiedPrimes_conditions
#print axioms SawinExplicitAux.inertPrimes_conditions
#print axioms SawinExplicitAux.selectedPrimes_local_conditions
#print axioms SawinExplicitAux.towerCountingCondition
#print axioms SawinExplicitAux.towerRelationBound
#print axioms SawinExplicitAux.classGroupNorm_surjective_of_residueDegreeOne
