import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Discriminant and constant estimates for Sawin's Lemma 9
(arXiv:2605.20579). The analytic estimate from Louboutin is an explicit premise. -/

namespace SawinClassNumberAux

open Finset NumberField

private theorem cast_natAbs_real (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem rootDiscr_nonneg (K : Type*) [Field K] [NumberField K] :
    0 ≤ rootDiscr K := by
  rw [rootDiscr_def, Int.cast_abs]
  exact Real.rpow_nonneg (abs_nonneg _) _

private theorem rootDiscr_pow_finrank (K : Type*) [Field K] [NumberField K] :
    rootDiscr K ^ Module.finrank ℚ K = |(discr K : ℝ)| := by
  have h : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [rootDiscr_def, Int.cast_abs, ← Real.rpow_mul_natCast (abs_nonneg _), inv_mul_cancel₀ h, Real.rpow_one]

private theorem absDiscr_pow_le_of_algebra (F K : Type*) [Field F] [Field K]
    [NumberField F] [NumberField K] [Algebra F K] :
    |(discr F : ℝ)| ^ Module.finrank F K ≤ |(discr K : ℝ)| := by
  rw [← cast_natAbs_real, ← cast_natAbs_real]
  exact_mod_cast (show (discr F).natAbs ^ Module.finrank F K ≤ (discr K).natAbs from by
    rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)]
    apply Nat.le_mul_of_pos_left
    exact Nat.pos_of_ne_zero (by
      intro hz
      have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)
      rw [hz, zero_mul] at h
      exact discr_ne_zero K (Int.natAbs_eq_zero.mp h)))

/-- The root discriminant is monotone under extensions of number fields. -/
theorem rootDiscr_le_of_algebra (F K : Type*) [Field F] [Field K]
    [NumberField F] [NumberField K] [Algebra F K] : rootDiscr F ≤ rootDiscr K := by
  apply le_of_pow_le_pow_left₀ (n := Module.finrank ℚ K) Module.finrank_pos.ne'
    (rootDiscr_nonneg K)
  calc
    rootDiscr F ^ Module.finrank ℚ K =
        (rootDiscr F ^ Module.finrank ℚ F) ^ Module.finrank F K := by
          rw [← pow_mul, Module.finrank_mul_finrank]
    _ ≤ rootDiscr K ^ Module.finrank ℚ K := by
          rw [rootDiscr_pow_finrank, rootDiscr_pow_finrank]
          exact absDiscr_pow_le_of_algebra F K

private theorem squaredCyclotomicDenominator_le {n : ℕ} (hn : 0 < n) :
    (∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1))) ^ 2 ≤ 2 ^ n.totient * n ^ n.totient := by
  calc
    _ = ∏ p ∈ n.primeFactors, p ^ ((n.totient / (p - 1)) * 2) := by
      rw [← Finset.prod_pow]; simp only [pow_mul]
    _ ≤ ∏ p ∈ n.primeFactors, (if p = 2 then p ^ n.totient else 1) * p ^ n.totient := by
      apply Finset.prod_le_prod'
      intro p hp
      have hp' := (Nat.prime_of_mem_primeFactors hp).two_le
      by_cases h : p = 2
      · subst p
        simp [← pow_add, Nat.mul_two]
      · rw [if_neg h, one_mul]
        apply pow_le_pow_right' (by omega)
        have hmul := Nat.div_mul_le_self n.totient (p - 1)
        have htwo : 2 ≤ p - 1 := by omega
        exact (Nat.mul_le_mul_left _ htwo).trans hmul
    _ ≤ 2 ^ n.totient * n ^ n.totient := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_pow]
      apply Nat.mul_le_mul
      · split
        · exact le_rfl
        · exact one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)
      · exact Nat.pow_le_pow_left (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)) _

/-- For a cyclotomic field of conductor `n`, `n ≤ 2 * rootDiscr²`. -/
theorem conductor_le_two_mul_rootDiscr_sq (n : ℕ) [NeZero n] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {n} ℚ K] : (n : ℝ) ≤ 2 * rootDiscr K ^ 2 := by
  let D := ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1))
  have hn : 0 < n := NeZero.pos n
  have hdisc : (discr K).natAbs * D = n ^ n.totient := by
    rw [IsCyclotomicExtension.Rat.natAbs_discr (n := n)]
    exact Nat.div_mul_cancel (Nat.prod_primeFactors_pow_totient_ediv_dvd hn)
  have hden : D ^ 2 ≤ 2 ^ n.totient * n ^ n.totient := squaredCyclotomicDenominator_le hn
  have hnat : n ^ n.totient ≤ 2 ^ n.totient * (discr K).natAbs ^ 2 := by
    have hmul : n ^ n.totient * n ^ n.totient ≤
        n ^ n.totient * (2 ^ n.totient * (discr K).natAbs ^ 2) := by
      calc
        _ = D ^ 2 * (discr K).natAbs ^ 2 := by rw [← hdisc]; ring
        _ ≤ (2 ^ n.totient * n ^ n.totient) * (discr K).natAbs ^ 2 := by
          exact Nat.mul_le_mul_right _ hden
        _ = _ := by ac_rfl
    exact (mul_le_mul_iff_of_pos_left (pow_pos hn _)).mp hmul
  apply le_of_pow_le_pow_left₀ (n := n.totient) (Nat.totient_pos.mpr hn).ne' (by positivity)
  rw [mul_pow, pow_right_comm (rootDiscr K), ← IsCyclotomicExtension.Rat.finrank n K,
    rootDiscr_pow_finrank, ← cast_natAbs_real, IsCyclotomicExtension.Rat.finrank n K]
  exact_mod_cast hnat

private theorem exists_primitiveRoot_torsionOrder (K : Type*) [Field K] [NumberField K] :
    ∃ ζ : K, IsPrimitiveRoot ζ (Units.torsionOrder K) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Units.torsion K)
  have hg' : IsPrimitiveRoot g (Units.torsionOrder K) := by
    rw [Units.torsionOrder, ← orderOf_eq_card_of_forall_mem_zpowers hg]
    exact IsPrimitiveRoot.orderOf g
  let toField : Units.torsion K →* K :=
    ((algebraMap (𝓞 K) K).toMonoidHom.comp (_root_.Units.coeHom (𝓞 K))).comp
      (Units.torsion K).subtype
  have hInj : Function.Injective toField :=
    (Units.coe_injective K).comp Subtype.val_injective
  exact ⟨toField g, hg'.map_of_injective hInj⟩

/-- The order of the roots of unity of a number field is at most twice the
square of its root discriminant. -/
theorem torsionOrder_le_two_mul_rootDiscr_sq (K : Type*) [Field K] [NumberField K] :
    (Units.torsionOrder K : ℝ) ≤ 2 * rootDiscr K ^ 2 := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_torsionOrder K
  let E := IntermediateField.adjoin ℚ ({ζ} : Set K)
  have : IsCyclotomicExtension {Units.torsionOrder K} ℚ E :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  calc
    (Units.torsionOrder K : ℝ) ≤ 2 * rootDiscr E ^ 2 :=
      conductor_le_two_mul_rootDiscr_sq (Units.torsionOrder K) E
    _ ≤ 2 * rootDiscr K ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (rootDiscr_nonneg E) (rootDiscr_le_of_algebra E K) 2) (by norm_num)

/-- In a quadratic extension the relative discriminant bound used by Sawin
also gives an upper bound on the root discriminant of the larger field. -/
theorem rootDiscr_le_of_relative_bound (F K : Type*) [Field F] [Field K]
    [NumberField F] [NumberField K] [Algebra F K] [Algebra.IsQuadraticExtension F K]
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hdisc : |(discr K : ℝ)| / |(discr F : ℝ)| ≤ lam ^ Module.finrank ℚ F) :
    rootDiscr K ≤ lam := by
  let a : ℝ := |(discr F : ℝ)|
  let b : ℝ := |(discr K : ℝ)|
  have ha : 0 < a := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have hb : 0 < b := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hab : a ^ 2 ≤ b := by
    simpa only [Algebra.IsQuadraticExtension.finrank_eq_two] using absDiscr_pow_le_of_algebra F K
  have hratio : b ≤ (b / a) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity : 0 < a ^ 2)]
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hab hb.le
  apply le_of_pow_le_pow_left₀ (n := Module.finrank ℚ K) Module.finrank_pos.ne' hlam
  rw [rootDiscr_pow_finrank, ← Module.finrank_mul_finrank ℚ F K,
    Algebra.IsQuadraticExtension.finrank_eq_two F K, pow_mul]
  exact hratio.trans (pow_le_pow_left₀ (by positivity : 0 ≤ b / a) hdisc 2)

/-- The comparison of constants after bounding the Hasse index and torsion.
`rd` is the relative root discriminant in the application. -/
theorem classNumberBound_of_louboutin {d : ℕ} {h Q w rd lam : ℝ}
    (hQ : Q ≤ 2) (hw : w ≤ 2 * rd ^ 2) (hw0 : 0 ≤ w)
    (hrd : 1 ≤ rd) (hrdlam : rd ≤ lam)
    (hlouboutin : h ≤ 2 * Q * w * (Real.sqrt rd * Real.log rd *
      (Real.exp 1 / (4 * Real.pi))) ^ d) :
    h ≤ 8 * lam ^ 2 * (Real.sqrt lam * Real.log lam *
      (Real.exp 1 / (4 * Real.pi))) ^ d := by
  have hbase : 0 ≤ Real.sqrt rd * Real.log rd * (Real.exp 1 / (4 * Real.pi)) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hrd)) (by positivity)
  refine hlouboutin.trans ?_
  calc
    _ ≤ 2 * 2 * (2 * rd ^ 2) * (Real.sqrt rd * Real.log rd *
        (Real.exp 1 / (4 * Real.pi))) ^ d := by gcongr
    _ = 8 * rd ^ 2 * (Real.sqrt rd * Real.log rd *
        (Real.exp 1 / (4 * Real.pi))) ^ d := by ring
    _ ≤ _ := by
      have hlog := Real.log_nonneg hrd
      have hrd0 : 0 ≤ rd := by linarith
      gcongr

/-- The relative root discriminant used in Sawin's Lemma 9. -/
noncomputable def relativeRootDiscr (F K : Type*) [Field F] [Field K]
    [NumberField F] [NumberField K] : ℝ :=
  (|(discr K : ℝ)| / |(discr F : ℝ)|) ^ (Module.finrank ℚ F : ℝ)⁻¹

/-- Louboutin's analytic inequality implies the class number estimate used in
`Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3`. -/
theorem relativeClassNumberBound_of_louboutin (F K : Type*) [Field F] [Field K]
    [NumberField F] [NumberField K] [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsCMField K]
    {lam : ℝ} (hlam : 1 < lam)
    (hdisc : |(discr K : ℝ)| / |(discr F : ℝ)| ≤ lam ^ Module.finrank ℚ F)
    (hlouboutin : let rd := relativeRootDiscr F K
      (classNumber K : ℝ) / (classNumber F : ℝ) ≤
        2 * (IsCMField.indexRealUnits K : ℝ) * (Units.torsionOrder K : ℝ) *
          (Real.sqrt rd * Real.log rd * (Real.exp 1 / (4 * Real.pi))) ^ Module.finrank ℚ F) :
    (classNumber K : ℝ) ≤ (classNumber F : ℝ) *
      (8 * lam ^ 2 * (Real.sqrt lam * Real.log lam * (Real.exp 1 / (4 * Real.pi))) ^
        Module.finrank ℚ F) := by
  let rd := relativeRootDiscr F K
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hdReal : (Module.finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hratio0 : 0 ≤ |(discr K : ℝ)| / |(discr F : ℝ)| := by positivity
  have hrd0 : 0 ≤ rd := Real.rpow_nonneg hratio0 _
  have hrdPow : rd ^ Module.finrank ℚ F = |(discr K : ℝ)| / |(discr F : ℝ)| := by
    change (relativeRootDiscr F K) ^ Module.finrank ℚ F = _
    rw [relativeRootDiscr, ← Real.rpow_mul_natCast hratio0, inv_mul_cancel₀ hdReal, Real.rpow_one]
  have hroot : rootDiscr K ≤ rd := rootDiscr_le_of_relative_bound F K hrd0 hrdPow.ge
  have hone : 1 ≤ rootDiscr K := by
    simpa only [rootDiscr_rat] using rootDiscr_le_of_algebra ℚ K
  have hrdlam : rd ≤ lam := le_of_pow_le_pow_left₀ hd.ne' (by linarith) (hrdPow.trans_le hdisc)
  have hQNat : IsCMField.indexRealUnits K ≤ 2 := by
    rcases IsCMField.indexRealUnits_eq_one_or_two K with h | h <;> omega
  have hw : (Units.torsionOrder K : ℝ) ≤ 2 * rd ^ 2 :=
    (torsionOrder_le_two_mul_rootDiscr_sq K).trans <| mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (rootDiscr_nonneg K) hroot 2) (by norm_num)
  have hbound := classNumberBound_of_louboutin (by exact_mod_cast hQNat) hw
    (by positivity) (hone.trans hroot) hrdlam hlouboutin
  have hclass : 0 < (classNumber F : ℝ) := by exact_mod_cast classNumber_pos F
  simpa only [mul_comm _ (classNumber F : ℝ)] using (div_le_iff₀ hclass).mp hbound

private theorem torsionOrder_eq_two_of_totallyReal (F : Type*) [Field F] [NumberField F]
    [IsTotallyReal F] : Units.torsionOrder F = 2 := by
  have hle : Units.torsionOrder F ≤ 2 := by
    by_contra! hlt
    obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_torsionOrder F
    have hz := NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hlt hζ
    have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
    rw [IsTotallyReal.finrank F, hz] at hd
    exact (Nat.lt_irrefl 0) hd
  have hp := Units.torsionOrder_pos F
  obtain ⟨t, ht⟩ := Units.even_torsionOrder F
  omega

open scoped NumberField nonZeroDivisors
open NumberField.InfinitePlace

/-- The relative class number of a CM field in terms of the ratio of the
Dedekind zeta residues at `1`. The base is the maximal real subfield. -/
theorem relativeClassNumber_eq_zetaResidueRatio (K : Type*) [Field K] [NumberField K]
    [IsCMField K] :
    let F := maximalRealSubfield K
    (classNumber K : ℝ) / (classNumber F : ℝ) =
      ((IsCMField.indexRealUnits K : ℝ) * Units.torsionOrder K *
        Real.sqrt (|(discr K : ℝ)| / |(discr F : ℝ)|) / (2 * Real.pi) ^ Module.finrank ℚ F) *
      (dedekindZeta_residue K / dedekindZeta_residue F) := by
  let F := maximalRealSubfield K
  let d := Module.finrank ℚ F
  have hd : 0 < d := Module.finrank_pos
  have hcomplex : nrComplexPlaces K = d := by
    have hd2 := Module.finrank_mul_finrank ℚ F K
    rw [Algebra.IsQuadraticExtension.finrank_eq_two F K, IsTotallyComplex.finrank K] at hd2
    change d * 2 = 2 * nrComplexPlaces K at hd2
    omega
  have hrank : Units.rank K = d - 1 := by
    rw [Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero K, zero_add, hcomplex]
  have hReg := IsCMField.regulator_div_regulator_eq_two_pow_mul_indexRealUnits_inv K
  change Units.regulator K / Units.regulator F = _ at hReg
  rw [hrank, inv_eq_one_div, mul_one_div] at hReg
  have hRegEq := (div_eq_iff (Units.regulator_pos F).ne').mp hReg
  have hQ : 0 < (IsCMField.indexRealUnits K : ℝ) := by
    rcases IsCMField.indexRealUnits_eq_one_or_two K with h | h <;> rw [h] <;> norm_num
  have hw : 0 < (Units.torsionOrder K : ℝ) := by exact_mod_cast Units.torsionOrder_pos K
  have hK : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have hhF : 0 < (classNumber F : ℝ) := by exact_mod_cast classNumber_pos F
  have hPow : (2 : ℝ) ^ d = 2 ^ (d - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hd]
    rw [pow_succ]
  change (classNumber K : ℝ) / (classNumber F : ℝ) = _
  rw [dedekindZeta_residue_def K, dedekindZeta_residue_def F,
    IsTotallyComplex.nrRealPlaces_eq_zero K, IsTotallyReal.nrComplexPlaces_eq_zero F,
    hcomplex, ← IsTotallyReal.finrank F, torsionOrder_eq_two_of_totallyReal F,
    hRegEq, Real.sqrt_div hK.le]
  change (classNumber K : ℝ) / (classNumber F : ℝ) =
    ((IsCMField.indexRealUnits K : ℝ) * Units.torsionOrder K *
        (Real.sqrt |(discr K : ℝ)| / Real.sqrt |(discr F : ℝ)|) / (2 * Real.pi) ^ d) *
      ((2 ^ (0 : ℕ) * (2 * Real.pi) ^ d *
          (2 ^ (d - 1) / (IsCMField.indexRealUnits K : ℝ) * Units.regulator F) *
            classNumber K) / (Units.torsionOrder K * Real.sqrt |(discr K : ℝ)|) /
        ((2 ^ d * (2 * Real.pi) ^ (0 : ℕ) * Units.regulator F * classNumber F) /
          ((2 : ℝ) * Real.sqrt |(discr F : ℝ)|)))
  rw [hPow, pow_zero, pow_zero, one_mul, mul_one]
  have hRegPos := Units.regulator_pos F
  have hsK := Real.sqrt_pos.2 hK
  have hsF := Real.sqrt_pos.2 hF
  field_simp

private theorem classNumber_le_of_ringEquiv (F E : Type*) [Field F] [Field E]
    [NumberField F] [NumberField E] (e : F ≃+* E) : classNumber E ≤ classNumber F := by
  let f := RingOfIntegers.mapRingEquiv e
  let : Algebra (𝓞 F) (𝓞 E) := f.toRingHom.toAlgebra
  have : Module.IsTorsionFree (𝓞 F) (𝓞 E) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 f.injective
  apply Fintype.card_le_of_surjective (ClassGroup.extendedHom (𝓞 F) (𝓞 E))
  intro c
  obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective c
  let I := J.val.comap f.toRingHom
  have hm : I.map f.toRingHom = J.val := J.val.map_comap_of_surjective _ f.surjective
  have hI : I ≠ ⊥ := by
    intro h
    rw [h, Ideal.map_bot] at hm
    exact (mem_nonZeroDivisors_iff_ne_zero.mp J.prop) hm.symm
  let I' : (Ideal (𝓞 F))⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
  refine ⟨ClassGroup.mk0 I', ?_⟩
  rw [ClassGroup.extendedHom_mk0]
  exact congrArg ClassGroup.mk0 (Subtype.ext hm)

/-- Number field isomorphisms preserve the ideal class number. -/
theorem classNumber_eq_of_ringEquiv (F E : Type*) [Field F] [Field E]
    [NumberField F] [NumberField E] (e : F ≃+* E) : classNumber F = classNumber E :=
  le_antisymm (classNumber_le_of_ringEquiv E F e.symm) (classNumber_le_of_ringEquiv F E e)

/-- The estimate on the ratio of Dedekind zeta residues needed for Sawin's
class-number inequality, expressed over the maximal real subfield. -/
def ResidueBound (K : Type*) [Field K] [NumberField K] : Prop :=
  let F := maximalRealSubfield K
  let rd := relativeRootDiscr F K
  dedekindZeta_residue K / dedekindZeta_residue F ≤
    2 * (Real.exp 1 * Real.log rd / 2) ^ Module.finrank ℚ F

private theorem louboutin_of_residueBound (K : Type*) [Field K] [NumberField K]
    [IsCMField K] (hresidue : ResidueBound K) :
    let F := maximalRealSubfield K
    let rd := relativeRootDiscr F K
    (classNumber K : ℝ) / (classNumber F : ℝ) ≤
      2 * (IsCMField.indexRealUnits K : ℝ) * (Units.torsionOrder K : ℝ) *
        (Real.sqrt rd * Real.log rd * (Real.exp 1 / (4 * Real.pi))) ^ Module.finrank ℚ F := by
  let F := maximalRealSubfield K
  let d := Module.finrank ℚ F
  let rd := relativeRootDiscr F K
  let D := |(discr K : ℝ)| / |(discr F : ℝ)|
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hrd : 0 ≤ rd := Real.rpow_nonneg hD _
  have hpow : rd ^ d = D := by
    change (D ^ (d : ℝ)⁻¹) ^ d = D
    rw [← Real.rpow_mul_natCast hD, inv_mul_cancel₀ hd, Real.rpow_one]
  have hsqrt : Real.sqrt D = Real.sqrt rd ^ d := by
    rw [← hpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast_mul hrd, ← Real.rpow_mul_natCast hrd, mul_comm]
  change (classNumber K : ℝ) / (classNumber F : ℝ) ≤ _
  rw [relativeClassNumber_eq_zetaResidueRatio K]
  refine (mul_le_mul_of_nonneg_left hresidue (by positivity)).trans_eq ?_
  change ((IsCMField.indexRealUnits K : ℝ) * Units.torsionOrder K * Real.sqrt D /
    (2 * Real.pi) ^ d) * (2 * (Real.exp 1 * Real.log rd / 2) ^ d) = _
  calc
    _ = 2 * (IsCMField.indexRealUnits K : ℝ) * Units.torsionOrder K *
        ((Real.sqrt rd / (2 * Real.pi)) * (Real.exp 1 * Real.log rd / 2)) ^ d := by
      rw [hsqrt, mul_div_assoc, ← div_pow, mul_pow]
      ring
    _ = _ := by
      rw [show (Real.sqrt rd / (2 * Real.pi)) * (Real.exp 1 * Real.log rd / 2) =
        Real.sqrt rd * Real.log rd * (Real.exp 1 / (4 * Real.pi)) by ring]

/-- For any CM extension `K/F`, the explicit residue inequality gives exactly
Sawin's relative class-number bound for the pair `K/F`. -/
theorem relativeClassNumberBound_of_residueBound (F K : Type*) [Field F] [Field K]
    [NumberField F] [NumberField K] [IsTotallyReal F] [IsTotallyComplex K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K]
    {lam : ℝ} (hlam : 1 < lam)
    (hdisc : |(discr K : ℝ)| / |(discr F : ℝ)| ≤ lam ^ Module.finrank ℚ F)
    (hresidue : ResidueBound K) :
    (classNumber K : ℝ) ≤ (classNumber F : ℝ) *
      (8 * lam ^ 2 * (Real.sqrt lam * Real.log lam * (Real.exp 1 / (4 * Real.pi))) ^
        Module.finrank ℚ F) := by
  have : IsCMField K := IsCMField.ofCMExtension F K
  let E := maximalRealSubfield K
  let e : F ≃+* E := CMExtension.equivMaximalRealSubfield F K
  let eqQ : F ≃ₐ[ℚ] E := AlgEquiv.ofRingEquiv (f := e) (fun _ => by simp)
  have hdegree : Module.finrank ℚ F = Module.finrank ℚ E := eqQ.toLinearEquiv.finrank_eq
  have hclass := classNumber_eq_of_ringEquiv F E e
  have hdiscr := discr_eq_discr_of_ringEquiv F e
  rw [hdegree, hdiscr] at hdisc
  rw [hdegree, hclass]
  exact relativeClassNumberBound_of_louboutin E K hlam hdisc (louboutin_of_residueBound K hresidue)

open Filter
open scoped Topology

/-- The zeta quotient tends from the right to the quotient of residues. -/
theorem tendsto_dedekindZeta_quotient_at_one (F K : Type*) [Field F] [Field K]
    [NumberField F] [NumberField K] :
    Tendsto (fun s : ℝ => dedekindZeta K s / dedekindZeta F s) (𝓝[>] (1 : ℝ))
      (𝓝 ((dedekindZeta_residue K : ℂ) / (dedekindZeta_residue F : ℂ))) := by
  have hF : (dedekindZeta_residue F : ℂ) ≠ 0 := by
    exact_mod_cast dedekindZeta_residue_ne_zero F
  refine ((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).div
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT F) hF).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : ((s : ℂ) - 1) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (Set.mem_Ioi.mp hs).ne' : s - 1 ≠ 0)
  exact mul_div_mul_left _ _ hs'

end SawinClassNumberAux

#print axioms SawinClassNumberAux.rootDiscr_le_of_algebra
#print axioms SawinClassNumberAux.conductor_le_two_mul_rootDiscr_sq
#print axioms SawinClassNumberAux.torsionOrder_le_two_mul_rootDiscr_sq
#print axioms SawinClassNumberAux.rootDiscr_le_of_relative_bound
#print axioms SawinClassNumberAux.classNumberBound_of_louboutin
#print axioms SawinClassNumberAux.relativeClassNumberBound_of_louboutin
#print axioms SawinClassNumberAux.relativeClassNumber_eq_zetaResidueRatio
#print axioms SawinClassNumberAux.classNumber_eq_of_ringEquiv
#print axioms SawinClassNumberAux.relativeClassNumberBound_of_residueBound
#print axioms SawinClassNumberAux.tendsto_dedekindZeta_quotient_at_one
