import SawinIdealInversionThreeAux
import SawinStripDecayAux

/-! Contour shift and reciprocal kernel for a holomorphic continuation of
the completed relative ideal series. -/

open Complex Filter MeasureTheory NumberField Set
open SawinCMNormalizationAux SawinHeckeAux SawinHeckeBoundAux SawinIdealMellinAux
open scoped NumberField Topology

namespace SawinIdealContourAux

open OMA.R_ERH_extended_riemann_hypothesis_R1_H1_R1_H2_R1
  (gamma_shift_bound norm_Gamma_le_real)

variable (F K : Type*) [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]

private theorem right_boundary_bounds :
    ∃ C₀ C₁ : ℝ, ∀ z : ℂ, z.re = 3 →
      ‖relativeCompletedSeries F K z‖ ≤ C₀ ∧
      |z.im| * ‖relativeCompletedSeries F K z‖ ≤ C₁ := by
  let d := Module.finrank ℚ F
  let A := relativeScale F K
  let χ : Ideal (𝓞 F) → ℂ := SawinQuadraticEulerAux.quadraticIdealWeight F K
  let B := (riemannZeta (3 : ℂ)).re ^ d
  let C := A ^ (3 : ℝ) * Real.Gamma 2 ^ (d - 1) * B
  have hd : 0 < d := Module.finrank_pos
  have hA : 0 < A := relativeScale_pos F K
  have hχ (J : Ideal (𝓞 F)) : ‖χ J‖ ≤ 1 :=
    SawinQuadraticEulerAux.norm_quadraticIdealWeight_le F K J
  refine ⟨C * Real.Gamma 2, C * (2 * Real.Gamma 3), fun z hz => ?_⟩
  let w := (z + 1) / 2
  have hwre : w.re = 2 := by norm_num [w, Complex.div_ofNat_re, hz]
  have hwim : w.im = z.im / 2 := by simp [w, Complex.div_ofNat_im]
  have hΓ : ‖Gamma w‖ ≤ Real.Gamma 2 := by
    simpa only [hwre] using norm_Gamma_le_real (s := w) (by rw [hwre]; norm_num)
  have hΓ₁ : |z.im| * ‖Gamma w‖ ≤ 2 * Real.Gamma 3 := by
    have h := gamma_shift_bound (s := w) (by rw [hwre]; norm_num) 1
    rw [hwim, hwre, Nat.cast_one, show (2 : ℝ) + 1 = 3 by norm_num, pow_one, abs_div,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    linarith only [h]
  have hL : ‖LSeries (groupedCoefficient F χ) z‖ ≤ B :=
    norm_groupedCoefficient_LSeries_le_riemannZeta_pow F χ hχ
      (σ := 3) (by norm_num) (by rw [hz])
  have hΓpow : ‖Gamma w‖ ^ d ≤ Real.Gamma 2 ^ (d - 1) * ‖Gamma w‖ := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hΓ _) (norm_nonneg _)
  have hΓ0 : 0 ≤ Real.Gamma 2 := (Real.Gamma_pos_of_pos (by norm_num)).le
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (Real.rpow_nonneg hA.le _) (pow_nonneg hΓ0 _))
    ((norm_nonneg _).trans hL)
  have hG : ‖relativeCompletedSeries F K z‖ ≤ C * ‖Gamma w‖ := by
    change ‖(A : ℂ) ^ z * Gamma w ^ d * LSeries (groupedCoefficient F χ) z‖ ≤ _
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hA, hz]
    calc
      _ ≤ (A ^ (3 : ℝ) * (Real.Gamma 2 ^ (d - 1) * ‖Gamma w‖)) * B :=
        mul_le_mul (mul_le_mul_of_nonneg_left hΓpow (by positivity)) hL
          (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hA.le _)
            (mul_nonneg (pow_nonneg hΓ0 _) (norm_nonneg _)))
      _ = _ := by dsimp only [C]; ring
  refine ⟨hG.trans (mul_le_mul_of_nonneg_left hΓ hC), ?_⟩
  calc
    _ ≤ |z.im| * (C * ‖Gamma w‖) := mul_le_mul_of_nonneg_left hG (abs_nonneg _)
    _ = C * (|z.im| * ‖Gamma w‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hΓ₁ hC

/-- Given an entire symmetric continuation and an exponential quadratic bound in the
open strip, the inverse transforms on the two boundary lines coincide. -/
theorem relative_mellinInv_shift (H : ℂ → ℂ) (hH : Differentiable ℂ H)
    (hSym : ∀ z, H (1 - z) = H z)
    (hRight : ∀ z : ℂ, 1 < z.re → H z = relativeCompletedSeries F K z)
    {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hGrowth : ∀ z : ℂ, z.re ∈ Ioo (-2 : ℝ) 3 → ‖H z‖ ≤ D * Real.exp (B * (1 + |z.im|) ^ 2))
    {x : ℝ} (hx : 0 < x) : mellinInv (-2) H x = mellinInv 3 H x := by
  obtain ⟨C₀, C₁, hBd⟩ := right_boundary_bounds F K
  have hBoundary (z : ℂ) (hz : z.re = -2 ∨ z.re = 3) :
      ‖H z‖ ≤ C₀ ∧ |z.im| ^ (1 : ℕ) * ‖H z‖ ≤ C₁ := by
    rcases hz with hz | hz
    · have hz' : (1 - z).re = 3 := by norm_num [Complex.sub_re, hz]
      have hIm : |(1 - z).im| = |z.im| := by simp
      have hlt : 1 < (1 - z).re := by rw [hz']; norm_num
      rw [← hSym z, hRight _ hlt, ← hIm, pow_one]
      exact hBd (1 - z) hz'
    · have hlt : 1 < z.re := by rw [hz]; norm_num
      rw [hRight z hlt, pow_one]
      exact hBd z hz
  let C : ℝ := (max |(-2 : ℝ)| |(3 : ℝ)| + 1) ^ (1 : ℕ) * max C₀ C₁
  have hStrip {z : ℂ} (hz : z.re ∈ Icc (-2 : ℝ) 3) : |z.im| * ‖H z‖ ≤ C := by
    simpa only [pow_one, C] using SawinStripDecayAux.imPower_bound_on_strip hH
      (by norm_num : (-2 : ℝ) < 3) hD hB hGrowth 1 hBoundary hz
  have h3 : VerticalIntegrable H 3 := by
    refine (SawinIdealInversionAux.relativeCompletedSeries_verticalIntegrable_three F K).congr
      (ae_of_all _ fun y => ?_)
    exact (hRight _ (by norm_num)).symm
  have hneg (y : ℝ) : (1 - ((-2 : ℝ) : ℂ) - (y : ℂ) * I) =
      ((3 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by push_cast; ring
  have hLeft (y : ℝ) : H (((-2 : ℝ) : ℂ) + (y : ℂ) * I) =
      H (((3 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) := by
    rw [← hSym (((-2 : ℝ) : ℂ) + (y : ℂ) * I), sub_add_eq_sub_sub, hneg]
  have h2 : VerticalIntegrable H (-2) :=
    (h3.comp_neg).congr (ae_of_all _ fun y => (hLeft y).symm)
  have hWeighted (a : ℝ) (ha : VerticalIntegrable H a) :
      Integrable (fun y : ℝ => (x : ℂ) ^ (-((a : ℂ) + (y : ℂ) * I)) *
        H ((a : ℂ) + (y : ℂ) * I)) := by
    have hLine : Continuous (fun y : ℝ => (a : ℂ) + (y : ℂ) * I) := by fun_prop
    have hPower := hLine.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    refine (ha.norm.const_mul (x ^ (-a))).mono'
      (hPower.mul (hH.continuous.comp hLine)).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
      simp
  let M := Real.exp (3 * |Real.log x|)
  have hHeight (t y : ℝ) (ht : t ∈ Icc (-2 : ℝ) 3) (hy : 0 < |y|) :
      ‖(x : ℂ) ^ (-((t : ℂ) + (y : ℂ) * I)) * H ((t : ℂ) + (y : ℂ) * I)‖ ≤
        (M * C) * (|y|)⁻¹ := by
    let z : ℂ := (t : ℂ) + (y : ℂ) * I
    have hre : z.re = t := by simp [z]
    have him : z.im = y := by simp [z]
    have ht' : |t| ≤ 3 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hp : x ^ (-t) ≤ M := by
      change x ^ (-t) ≤ Real.exp (3 * |Real.log x|)
      rw [Real.rpow_def_of_pos hx]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right ht' (abs_nonneg _)
    have hg : ‖H z‖ ≤ C * |y|⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hy).mpr
      have hz : z.re ∈ Icc (-2 : ℝ) 3 := by simpa only [hre] using ht
      simpa only [him, mul_comm] using hStrip hz
    change ‖(x : ℂ) ^ (-z) * H z‖ ≤ _
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, neg_re, hre, mul_assoc]
    exact mul_le_mul hp hg (norm_nonneg _) (Real.exp_pos _).le
  have htend : Tendsto (fun R : ℝ => (M * C) * R⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero.const_mul (M * C))
  apply mellinInv_eq_of_uniform_decay H (-2) 3 (by norm_num) hx hH htend
    (hWeighted _ h2) (hWeighted _ h3)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR t ht
    simpa only [abs_of_pos hR] using hHeight t R ht (by simpa only [abs_of_pos hR])
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR t ht
    simpa only [abs_neg, abs_of_pos hR] using hHeight t (-R) ht (by simpa only [abs_neg, abs_of_pos hR])

/-- A canonical representative of the ideal kernel satisfies the exact
reciprocal identity on the positive half-line. -/
theorem relative_mellinInv_reciprocal (H : ℂ → ℂ) (hH : Differentiable ℂ H)
    (hSym : ∀ z, H (1 - z) = H z)
    (hRight : ∀ z : ℂ, 1 < z.re → H z = relativeCompletedSeries F K z)
    {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hGrowth : ∀ z : ℂ, z.re ∈ Ioo (-2 : ℝ) 3 → ‖H z‖ ≤ D * Real.exp (B * (1 + |z.im|) ^ 2)) :
    (mellinInv 3 H =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      idealKernel F (SawinQuadraticEulerAux.quadraticIdealWeight F K) (relativeScale F K)) ∧
    ∀ x : ℝ, 0 < x → mellinInv 3 H x⁻¹ = (x : ℂ) * mellinInv 3 H x := by
  have hLine (y : ℝ) : H (((3 : ℝ) : ℂ) + (y : ℂ) * I) =
      relativeCompletedSeries F K (((3 : ℝ) : ℂ) + (y : ℂ) * I) := hRight _ (by norm_num)
  have hEq : mellinInv 3 H = mellinInv 3 (relativeCompletedSeries F K) := by
    funext x
    simp only [mellinInv, hLine]
  refine ⟨hEq ▸ SawinIdealInversionAux.relativeCompletedSeries_mellinInv_three_ae F K,
    fun x hx => ?_⟩
  have h := mellinInv_reflect_of_functional_eq H H 1 3 (fun z => by simp [hSym z]) hx
  rw [show (1 : ℝ) - 3 = -2 by norm_num,
    relative_mellinInv_shift F K H hH hSym hRight hD hB hGrowth (inv_pos.mpr hx), one_mul] at h
  exact h

end SawinIdealContourAux

#print axioms SawinIdealContourAux.relative_mellinInv_shift
#print axioms SawinIdealContourAux.relative_mellinInv_reciprocal
