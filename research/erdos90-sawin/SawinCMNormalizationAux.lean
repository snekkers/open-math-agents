import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.NumberField.CMField
import SawinClassNumberAux
import SawinQuadraticDirichletAux

/-! Match the totally odd completion used in Sawin's analytic estimate to the
quotient of the two Dedekind completions. -/

open Complex Filter NumberField NumberField.InfinitePlace
open scoped NumberField Topology

namespace SawinCMNormalizationAux

variable (F K : Type*) [Field F] [Field K] [NumberField F] [NumberField K]

private noncomputable def logDiscrHalf (L : Type*) [Field L] [NumberField L] : ℝ :=
  Real.log ((discr L).natAbs : ℝ) / 2

private noncomputable def logPiDegreeHalf : ℝ :=
  (Module.finrank ℚ F : ℝ) * Real.log Real.pi / 2

private noncomputable def logRelativeScale : ℝ :=
  logDiscrHalf K - logDiscrHalf F - logPiDegreeHalf F

/-- The positive scale of the relative Mellin kernel. -/
noncomputable def relativeScale : ℝ := Real.exp (logRelativeScale F K)

/-- The height-independent factor left by the odd real gamma factors. -/
noncomputable def relativeConstant : ℝ := Real.exp (-logPiDegreeHalf F)

theorem relativeScale_pos : 0 < relativeScale F K := Real.exp_pos _

private theorem relativeScale_cpow (s : ℂ) :
    (relativeScale F K : ℂ) ^ s = Complex.exp (s * (logRelativeScale F K : ℂ)) := by
  have hA := relativeScale_pos F K
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hA.ne'),
    ← Complex.ofReal_log hA.le, relativeScale, Real.log_exp, mul_comm]

/-- The explicit absolute normalization used for the Dedekind completions. -/
noncomputable def dedekindPrefactor (L : Type*) [Field L] [NumberField L] (s : ℂ) : ℂ :=
  Complex.exp (s * (logDiscrHalf L : ℂ)) *
    Gammaℝ s ^ nrRealPlaces L * Gammaℂ s ^ nrComplexPlaces L

section Quadratic

variable [Algebra F K] [Algebra.IsQuadraticExtension F K]

/-- The gamma-completed splitting-weight series in the Louboutin normalization. -/
noncomputable def relativeCompletedSeries (s : ℂ) : ℂ :=
  (relativeScale F K : ℂ) ^ s * Complex.Gamma ((s + 1) / 2) ^ Module.finrank ℚ F *
    LSeries (SawinHeckeAux.groupedCoefficient F
      (SawinQuadraticEulerAux.quadraticIdealWeight F K)) s

/-- The completed series agrees with the normalized Dedekind zeta quotient on
the half-plane in which the Dirichlet series converges absolutely. -/
theorem relativeCompletedSeries_eq_zetaQuotient {s : ℂ} (hs : 1 < s.re) :
    relativeCompletedSeries F K s =
      (relativeScale F K : ℂ) ^ s * Complex.Gamma ((s + 1) / 2) ^ Module.finrank ℚ F *
        (dedekindZeta K s / dedekindZeta F s) := by
  rw [relativeCompletedSeries, SawinQuadraticDirichletAux.quadraticIdeal_LSeries_eq_zetaQuotient F K hs]

/-- The limit of the completed series at one is the scale times the quotient
of the two Dedekind residues. -/
theorem tendsto_relativeCompletedSeries_one :
    Tendsto (fun t : ℝ => relativeCompletedSeries F K (t : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 ((relativeScale F K : ℂ) *
        ((dedekindZeta_residue K : ℂ) / (dedekindZeta_residue F : ℂ)))) := by
  let f (t : ℝ) := (relativeScale F K : ℂ) ^ (t : ℂ) *
    Complex.Gamma (((t : ℂ) + 1) / 2) ^ Module.finrank ℚ F
  have hArg : ContinuousAt (fun t : ℝ => ((t : ℂ) + 1) / 2) 1 := by fun_prop
  have hΓ : ContinuousAt Complex.Gamma (((((1 : ℝ) : ℂ) + 1) / 2)) := by
    rw [show (((1 : ℝ) : ℂ) + 1) / 2 = 1 by norm_num]
    exact Complex.continuousAt_Gamma_one
  have hA : ContinuousAt (fun t : ℝ => (relativeScale F K : ℂ) ^ (t : ℂ)) 1 :=
    (continuousAt_const_cpow (Complex.ofReal_ne_zero.mpr (relativeScale_pos F K).ne')).comp
      Complex.continuous_ofReal.continuousAt
  have hΓ' : ContinuousAt (fun t : ℝ => Complex.Gamma (((t : ℂ) + 1) / 2)) 1 :=
    hΓ.comp (f := fun t : ℝ => ((t : ℂ) + 1) / 2) hArg
  have hf : ContinuousAt f (1 : ℝ) := hA.mul (hΓ'.pow _)
  have hf1 : f 1 = (relativeScale F K : ℂ) := by
    simp only [f, Complex.ofReal_one, cpow_one]
    rw [show ((1 : ℂ) + 1) / 2 = 1 by norm_num, Complex.Gamma_one, one_pow, mul_one]
  have hPrefactor : Tendsto f (𝓝[>] (1 : ℝ)) (𝓝 (relativeScale F K : ℂ)) := by
    rw [← hf1]
    exact hf.tendsto.mono_left nhdsWithin_le_nhds
  refine (hPrefactor.mul (SawinClassNumberAux.tendsto_dedekindZeta_quotient_at_one F K)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : 1 < (t : ℂ).re := by simpa using (Set.mem_Ioi.mp ht : 1 < t)
  rw [relativeCompletedSeries_eq_zetaQuotient F K h]

section Signature

variable [IsTotallyReal F] [IsTotallyComplex K]

omit [IsTotallyReal F] in
private theorem nrComplexPlaces_eq_baseDegree :
    nrComplexPlaces K = Module.finrank ℚ F := by
  have h := IsTotallyComplex.finrank K
  rw [← Module.finrank_mul_finrank ℚ F K, Algebra.IsQuadraticExtension.finrank_eq_two F K] at h
  omega

/-- In the CM signature the ratio of the absolute archimedean prefactors is
the relative gamma factor times the height-independent power of pi. -/
theorem cm_dedekindPrefactor_ratio {s : ℂ} (hs : 0 < s.re) :
    dedekindPrefactor K s / dedekindPrefactor F s =
      (relativeConstant F : ℂ) *
        ((relativeScale F K : ℂ) ^ s * Complex.Gamma ((s + 1) / 2) ^ Module.finrank ℚ F) := by
  let d := Module.finrank ℚ F
  have hΓ : Gammaℝ s ^ d ≠ 0 := pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs)
  have hExp :
      Complex.exp (s * (logDiscrHalf K : ℂ)) / Complex.exp (s * (logDiscrHalf F : ℂ)) =
        Complex.exp (s * ((logDiscrHalf K - logDiscrHalf F : ℝ) : ℂ)) := by
    rw [← Complex.exp_sub, Complex.ofReal_sub]
    congr 1
    ring
  have hGamma :
      Gammaℝ (s + 1) ^ d =
        Complex.exp (-(d : ℂ) * (s + 1) / 2 * (Real.log Real.pi : ℂ)) *
          Complex.Gamma ((s + 1) / 2) ^ d := by
    rw [Gammaℝ_def, mul_pow, ← Complex.cpow_nat_mul,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      ← Complex.ofReal_log Real.pi_pos.le]
    congr 2
    ring
  have hcombine :
      Complex.exp (s * ((logDiscrHalf K - logDiscrHalf F : ℝ) : ℂ)) *
        Complex.exp (-(d : ℂ) * (s + 1) / 2 * (Real.log Real.pi : ℂ)) =
      (relativeConstant F : ℂ) * (relativeScale F K : ℂ) ^ s := by
    rw [relativeScale_cpow, relativeConstant, Complex.ofReal_exp,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [logRelativeScale, logPiDegreeHalf, d, ofReal_sub, ofReal_neg, ofReal_div,
      ofReal_mul, ofReal_natCast, ofReal_ofNat]
    ring
  have hK0 : nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have hF0 : nrComplexPlaces F = 0 := IsTotallyReal.nrComplexPlaces_eq_zero F
  have hF : nrRealPlaces F = d := (IsTotallyReal.finrank F).symm
  rw [dedekindPrefactor, dedekindPrefactor, hK0, hF0, nrComplexPlaces_eq_baseDegree F K, hF]
  simp only [pow_zero, mul_one]
  change (Complex.exp (s * (logDiscrHalf K : ℂ)) * Gammaℂ s ^ d) /
      (Complex.exp (s * (logDiscrHalf F : ℂ)) * Gammaℝ s ^ d) = _
  calc
    _ = (Complex.exp (s * (logDiscrHalf K : ℂ)) /
        Complex.exp (s * (logDiscrHalf F : ℂ))) * Gammaℝ (s + 1) ^ d := by
      rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_pow]
      field_simp [hΓ, Complex.exp_ne_zero]
    _ = _ := by rw [hExp, hGamma, ← mul_assoc, hcombine, mul_assoc]

/-- The same comparison for the completed Dedekind series themselves. -/
theorem cm_completedDedekind_ratio {s : ℂ} (hs : 1 < s.re) :
    (dedekindPrefactor K s * dedekindZeta K s) /
      (dedekindPrefactor F s * dedekindZeta F s) =
        (relativeConstant F : ℂ) * relativeCompletedSeries F K s := by
  rw [← div_mul_div_comm, cm_dedekindPrefactor_ratio F K (zero_lt_one.trans hs),
    relativeCompletedSeries_eq_zetaQuotient F K hs, mul_assoc]

end Signature

end Quadratic
end SawinCMNormalizationAux

#print axioms SawinCMNormalizationAux.relativeScale_pos
#print axioms SawinCMNormalizationAux.relativeCompletedSeries_eq_zetaQuotient
#print axioms SawinCMNormalizationAux.tendsto_relativeCompletedSeries_one
#print axioms SawinCMNormalizationAux.cm_dedekindPrefactor_ratio
#print axioms SawinCMNormalizationAux.cm_completedDedekind_ratio
