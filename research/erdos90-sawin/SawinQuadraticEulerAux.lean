import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Local Euler factorization for a quadratic extension of number fields
and the multiplicative ideal weight defined by its prime splitting. -/

open NumberField
open scoped NumberField

namespace SawinQuadraticEulerAux

variable (F K : Type*) [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K]

private theorem triple_of_mul_eq_two {g e f : ℕ} (h : g * (e * f) = 2) :
    (g = 2 ∧ e = 1 ∧ f = 1) ∨
      (g = 1 ∧ e = 1 ∧ f = 2) ∨ (g = 1 ∧ e = 2 ∧ f = 1) := by
  have hprime : Nat.Prime 2 := Nat.prime_two
  rcases hprime.eq_one_or_self_of_dvd g ⟨e * f, h.symm⟩ with hg | hg
  · simp only [hg, one_mul] at h
    rcases hprime.eq_one_or_self_of_dvd e ⟨f, h.symm⟩ with he | he
    · exact Or.inr (Or.inl ⟨hg, he, by simpa [he] using h⟩)
    · exact Or.inr (Or.inr ⟨hg, he, by subst e; omega⟩)
  · have hef : e * f = 1 := by rw [hg] at h; omega
    have he : e = 1 := Nat.eq_one_of_dvd_one ⟨f, hef.symm⟩
    exact Or.inl ⟨hg, he, by simpa [he] using hef⟩

/-- The triples `(g,e,f)` for a split, inert, or ramified prime in a
quadratic extension. -/
theorem splitting_trichotomy (p : Ideal (𝓞 F)) [p.IsMaximal] :
    ((p.primesOver (𝓞 K)).ncard = 2 ∧
      p.ramificationIdxIn (𝓞 K) = 1 ∧ p.inertiaDegIn (𝓞 K) = 1) ∨
    ((p.primesOver (𝓞 K)).ncard = 1 ∧
      p.ramificationIdxIn (𝓞 K) = 1 ∧ p.inertiaDegIn (𝓞 K) = 2) ∨
    ((p.primesOver (𝓞 K)).ncard = 1 ∧
      p.ramificationIdxIn (𝓞 K) = 2 ∧ p.inertiaDegIn (𝓞 K) = 1) := by
  apply triple_of_mul_eq_two
  rw [Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 K) Gal(K/F),
    IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]

/-- The quadratic weight on a prime is `1` for split, `-1` for inert,
and `0` for ramified. -/
noncomputable def splittingWeight (p : Ideal (𝓞 F)) : ℂ :=
  if (p.primesOver (𝓞 K)).ncard = 2 then 1
  else if p.inertiaDegIn (𝓞 K) = 2 then -1 else 0

omit [NumberField F] [NumberField K] [Algebra.IsQuadraticExtension F K] in
theorem norm_splittingWeight_le (p : Ideal (𝓞 F)) :
    ‖splittingWeight F K p‖ ≤ 1 := by
  unfold splittingWeight
  split_ifs <;> simp

/-- The local identity as a rational expression in the base prime parameter. -/
theorem localEulerFactor_identity (p : Ideal (𝓞 F)) [p.IsMaximal] (z : ℂ) :
    (1 - z)⁻¹ * (1 - splittingWeight F K p * z)⁻¹ =
      ((1 - z ^ p.inertiaDegIn (𝓞 K))⁻¹) ^ (p.primesOver (𝓞 K)).ncard := by
  rcases splitting_trichotomy F K p with ⟨hg, _, hf⟩ | ⟨hg, _, hf⟩ | ⟨hg, _, hf⟩
  · simp [splittingWeight, hg, hf, pow_two]
  · have h12 : (1 : ℕ) ≠ 2 := by decide
    simp only [splittingWeight, hg, hf, h12, if_false, if_true, neg_one_mul, pow_one]
    rw [← mul_inv_rev]
    congr 1
    ring
  · simp [splittingWeight, hg, hf]

/-- The finite product of the Euler factors at all primes above `p`. -/
noncomputable def extensionEulerFactor (p : Ideal (𝓞 F)) [p.IsMaximal] (s : ℂ) : ℂ := by
  let : Fintype (p.primesOver (𝓞 K)) := (IsDedekindDomain.primesOver_finite p (𝓞 K)).fintype
  exact ∏ P : p.primesOver (𝓞 K), (1 - (P.val.absNorm : ℂ) ^ (-s))⁻¹

/-- The local Dedekind factor upstairs is the product of the base Dedekind
factor and the factor with the quadratic splitting weight. -/
theorem extensionEulerFactor_eq (p : Ideal (𝓞 F)) [p.IsMaximal] (s : ℂ) :
    extensionEulerFactor F K p s =
      (1 - (p.absNorm : ℂ) ^ (-s))⁻¹ *
        (1 - splittingWeight F K p * (p.absNorm : ℂ) ^ (-s))⁻¹ := by
  let : Fintype (p.primesOver (𝓞 K)) := (IsDedekindDomain.primesOver_finite p (𝓞 K)).fintype
  have hnorm (P : p.primesOver (𝓞 K)) :
      (P.val.absNorm : ℂ) ^ (-s) =
        ((p.absNorm : ℂ) ^ (-s)) ^ p.inertiaDegIn (𝓞 K) := by
    have : P.val.IsPrime := P.prop.1
    have : P.val.LiesOver p := P.prop.2
    rw [← Ideal.absNorm_pow_inertiaDeg p P.val,
      ← Ideal.inertiaDegIn_eq_inertiaDeg p P.val Gal(K/F),
      Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  unfold extensionEulerFactor
  simp only [hnorm, Finset.prod_const, Finset.card_univ, Set.fintypeCard_eq_ncard]
  exact (localEulerFactor_identity F K p _).symm

/-- The splitting weight extended multiplicatively to integral ideals.
The zero ideal has weight zero. -/
noncomputable def quadraticIdealWeight : Ideal (𝓞 F) →*₀ ℂ where
  toFun I := if I = 0 then 0 else
    ((UniqueFactorizationMonoid.normalizedFactors I).map (splittingWeight F K)).prod
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero, UniqueFactorizationMonoid.normalizedFactors_one,
      Multiset.map_zero, Multiset.prod_zero]
  map_mul' I J := by
    by_cases hI : I = 0
    · subst I
      simp
    by_cases hJ : J = 0
    · subst J
      simp
    rw [if_neg (mul_ne_zero hI hJ), if_neg hI, if_neg hJ,
      UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.map_add, Multiset.prod_add]

omit [NumberField K] [Algebra.IsQuadraticExtension F K] in
theorem quadraticIdealWeight_apply_prime (p : Ideal (𝓞 F)) (hp : Prime p) :
    quadraticIdealWeight F K p = splittingWeight F K p := by
  change (if p = 0 then 0 else _) = _
  rw [if_neg hp.ne_zero, UniqueFactorizationMonoid.normalizedFactors_irreducible hp.irreducible,
    normalize_eq]
  simp

omit [NumberField K] [Algebra.IsQuadraticExtension F K] in
theorem quadraticIdealWeight_apply_maximal (p : Ideal (𝓞 F)) [p.IsMaximal] :
    quadraticIdealWeight F K p = splittingWeight F K p :=
  quadraticIdealWeight_apply_prime F K p
    (Ideal.prime_of_isPrime (show p ≠ ⊥ from NeZero.ne p) inferInstance)

omit [NumberField K] [Algebra.IsQuadraticExtension F K] in
theorem norm_quadraticIdealWeight_le (I : Ideal (𝓞 F)) :
    ‖quadraticIdealWeight F K I‖ ≤ 1 := by
  change ‖if I = 0 then 0 else _‖ ≤ 1
  split
  · simp
  · generalize UniqueFactorizationMonoid.normalizedFactors I = m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons p m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_one₀ (norm_splittingWeight_le F K p) (norm_nonneg _) ih

omit [Algebra.IsQuadraticExtension F K] [NumberField K] in
private theorem norm_prime_parameter_lt_one (p : Ideal (𝓞 F)) [p.IsMaximal]
    {s : ℂ} (hs : 0 < s.re) : ‖(p.absNorm : ℂ) ^ (-s)‖ < 1 := by
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField
    (inferInstance : p.IsMaximal) (RingOfIntegers.not_isField F)
  have hn0 : p.absNorm ≠ 0 := fun h => hp0 (Ideal.absNorm_eq_zero_iff.mp h)
  have hn1 : p.absNorm ≠ 1 := fun h =>
    (inferInstance : p.IsMaximal).ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hn : 1 < p.absNorm := by omega
  rw [Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans hn), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn) (neg_lt_zero.mpr hs)

/-- The two Dedekind Euler product identities, with the upper factors grouped
by the prime below, give an Euler product for their quotient. -/
theorem hasProd_quadratic_of_dedekindEulerProducts {s : ℂ} (hs : 1 < s.re)
    (hF0 : dedekindZeta F s ≠ 0)
    (hF : HasProd (fun p : {I : Ideal (𝓞 F) // I.IsMaximal} =>
      (1 - (p.val.absNorm : ℂ) ^ (-s))⁻¹) (dedekindZeta F s))
    (hK : HasProd (fun p : {I : Ideal (𝓞 F) // I.IsMaximal} =>
      let : p.val.IsMaximal := p.prop
      extensionEulerFactor F K p.val s) (dedekindZeta K s)) :
    HasProd (fun p : {I : Ideal (𝓞 F) // I.IsMaximal} =>
      (1 - quadraticIdealWeight F K p.val * (p.val.absNorm : ℂ) ^ (-s))⁻¹)
      (dedekindZeta K s / dedekindZeta F s) := by
  refine (hK.div₀ hF hF0).congr_fun (fun p => ?_)
  let : p.val.IsMaximal := p.prop
  let z := (p.val.absNorm : ℂ) ^ (-s)
  change (1 - quadraticIdealWeight F K p.val * z)⁻¹ =
    extensionEulerFactor F K p.val s / (1 - z)⁻¹
  rw [quadraticIdealWeight_apply_maximal]
  have hz : z ≠ 1 := by
    intro h
    have hn := norm_prime_parameter_lt_one F p.val (zero_lt_one.trans hs)
    change ‖z‖ < 1 at hn
    rw [h] at hn
    simp at hn
  apply (eq_div_iff (inv_ne_zero (sub_ne_zero.mpr hz.symm))).mpr
  rw [extensionEulerFactor_eq]
  exact mul_comm _ _

end SawinQuadraticEulerAux

#print axioms SawinQuadraticEulerAux.splitting_trichotomy
#print axioms SawinQuadraticEulerAux.localEulerFactor_identity
#print axioms SawinQuadraticEulerAux.extensionEulerFactor_eq
#print axioms SawinQuadraticEulerAux.quadraticIdealWeight_apply_prime
#print axioms SawinQuadraticEulerAux.quadraticIdealWeight_apply_maximal
#print axioms SawinQuadraticEulerAux.norm_quadraticIdealWeight_le
#print axioms SawinQuadraticEulerAux.hasProd_quadratic_of_dedekindEulerProducts
