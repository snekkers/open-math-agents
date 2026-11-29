import SawinIdealInversionAux
import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LSeries.Deriv

/-! Inversion on a line of absolute convergence for the completed relative ideal series. -/

open Complex Filter MeasureTheory NumberField
open SawinCMNormalizationAux SawinHeckeAux SawinHeckeBoundAux SawinIdealMellinAux
open scoped NumberField

namespace SawinIdealInversionAux

open OMA.R_ERH_extended_riemann_hypothesis_R1_H1_R1_H2_R1
  (gamma_vertical norm_Gamma_le_real)

variable (F K : Type*) [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]

/-- The relative series is integrable on the line with real part three.
The argument of its gamma factor then lies on the previously checked line
with real part two. -/
theorem relativeCompletedSeries_verticalIntegrable_three :
    VerticalIntegrable (relativeCompletedSeries F K) 3 := by
  let d := Module.finrank ℚ F
  let A := relativeScale F K
  let χ : Ideal (𝓞 F) → ℂ := SawinQuadraticEulerAux.quadraticIdealWeight F K
  let z (y : ℝ) : ℂ := (3 : ℂ) + (y : ℂ) * I
  let G (y : ℝ) : ℂ := Gamma ((z y + 1) / 2)
  let L (y : ℝ) : ℂ := LSeries (groupedCoefficient F χ) (z y)
  have hA : 0 < A := relativeScale_pos F K
  have hd : 0 < d := Module.finrank_pos
  have hχ (J : Ideal (𝓞 F)) : ‖χ J‖ ≤ 1 := SawinQuadraticEulerAux.norm_quadraticIdealWeight_le F K J
  have hz (y : ℝ) : (z y).re = 3 := by simp [z]
  have harg (y : ℝ) : (z y + 1) / 2 = (2 : ℂ) + ↑(y * (2 : ℝ)⁻¹) * I := by
    push_cast
    dsimp only [z]
    ring
  have hGre (y : ℝ) : ((z y + 1) / 2).re = 2 := by simp [harg]
  have hG : Integrable G := by
    have h := gamma_vertical
    change Integrable (fun y : ℝ => Gamma (((2 : ℝ) : ℂ) + y * I)) at h
    refine (h.comp_mul_right' (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).congr (ae_of_all _ fun y => ?_)
    simp only [G, harg, Complex.ofReal_ofNat]
  have hzcont : Continuous z := by dsimp only [z]; fun_prop
  have hLcont : Continuous L := by
    have hsum := groupedCoefficient_LSeriesSummable F χ hχ
      (s := (2 : ℂ)) (by norm_num)
    have ha : LSeries.abscissaOfAbsConv (groupedCoefficient F χ) ≤ ((2 : ℝ) : EReal) := by
      simpa using hsum.abscissaOfAbsConv_le
    apply (LSeries_differentiableOn (groupedCoefficient F χ)).continuousOn.comp_continuous hzcont
    intro y
    change LSeries.abscissaOfAbsConv (groupedCoefficient F χ) < ((z y).re : EReal)
    rw [hz]
    exact ha.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))
  have hpow : Continuous (fun y => (A : ℂ) ^ z y) :=
    hzcont.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hA.ne'))
  let B := A ^ (3 : ℝ) * Real.Gamma 2 ^ (d - 1) * (riemannZeta (3 : ℂ)).re ^ d
  change Integrable (fun y => (A : ℂ) ^ z y * G y ^ d * L y)
  refine (hG.norm.const_mul B).mono'
    ((hpow.aestronglyMeasurable.mul (hG.aestronglyMeasurable.pow d)).mul
      hLcont.aestronglyMeasurable) ?_
  filter_upwards with y
  have hGnorm : ‖G y‖ ≤ Real.Gamma 2 := by
    simpa only [G, hGre] using
      (norm_Gamma_le_real (s := (z y + 1) / 2) (by rw [hGre]; norm_num))
  have hLnorm : ‖L y‖ ≤ (riemannZeta (3 : ℂ)).re ^ d := by
    simpa only [L, d, Complex.ofReal_ofNat] using
      (norm_groupedCoefficient_LSeries_le_riemannZeta_pow F χ hχ
        (σ := 3) (by norm_num) (show 3 ≤ (z y).re by rw [hz]))
  have hD : ‖G y‖ ^ d ≤ Real.Gamma 2 ^ (d - 1) * ‖G y‖ := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hGnorm _) (norm_nonneg _)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hA, hz]
  calc
    _ ≤ (A ^ (3 : ℝ) * (Real.Gamma 2 ^ (d - 1) * ‖G y‖)) *
        (riemannZeta (3 : ℂ)).re ^ d :=
      mul_le_mul (mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg hA.le _)) hLnorm
        (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hA.le _)
          (mul_nonneg (pow_nonneg ((norm_nonneg _).trans hGnorm) _) (norm_nonneg _)))
    _ = _ := by dsimp only [B]; ring

/-- The line with real part three satisfies the vertical integrability condition
for the actual quadratic splitting weights. -/
theorem relativeCompletedSeries_mellinInv_three_ae :
    mellinInv 3 (relativeCompletedSeries F K) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      idealKernel F (SawinQuadraticEulerAux.quadraticIdealWeight F K) (relativeScale F K) :=
  relativeCompletedSeries_mellinInv_ae F K (by norm_num)
    (relativeCompletedSeries_verticalIntegrable_three F K)

end SawinIdealInversionAux

#print axioms SawinIdealInversionAux.relativeCompletedSeries_verticalIntegrable_three
#print axioms SawinIdealInversionAux.relativeCompletedSeries_mellinInv_three_ae
