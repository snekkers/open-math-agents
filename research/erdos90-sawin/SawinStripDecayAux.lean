import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Boundary decay propagates across a vertical strip under an exponential
growth bound. The reflection lemma transfers right boundary decay to the
left boundary when a functional equation is available. -/

open Asymptotics Complex Filter Set
open scoped Asymptotics Topology

namespace SawinStripDecayAux

private theorem norm_le_add_abs (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  calc
    ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = _ := by simp [Real.norm_eq_abs]

private theorem norm_le_add_abs_im {a b : ℝ} {z : ℂ} (hz : z.re ∈ Icc a b) :
    ‖z‖ ≤ max |a| |b| + |z.im| := by
  apply (norm_le_add_abs z).trans
  have hzAbs : |z.re| ≤ max |a| |b| := by
    apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hz.1),
      hz.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  linarith

/-- Polynomial vertical decay on both boundary lines propagates to the entire
closed strip for a holomorphic function of at most exponential quadratic growth in the
open strip. The order-zero boundary estimate controls the bounded heights. -/
theorem imPower_bound_on_strip {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {a b D B C₀ Cn : ℝ} (hab : a < b) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hg : ∀ z : ℂ, z.re ∈ Ioo a b → ‖F z‖ ≤ D * Real.exp (B * (1 + |z.im|) ^ 2))
    (n : ℕ) (hBoundary : ∀ z : ℂ, z.re = a ∨ z.re = b →
      ‖F z‖ ≤ C₀ ∧ |z.im| ^ n * ‖F z‖ ≤ Cn)
    {z : ℂ} (hz : z.re ∈ Icc a b) :
    |z.im| ^ n * ‖F z‖ ≤ (max |a| |b| + 1) ^ n * max C₀ Cn := by
  let R := max |a| |b|
  let G (w : ℂ) := w ^ n * F w
  have hR : 0 ≤ R := (abs_nonneg a).trans (le_max_left _ _)
  have hG : Differentiable ℂ G := (differentiable_id.pow n).mul hF
  have hBd (w : ℂ) (hw : w.re = a ∨ w.re = b) :
      ‖G w‖ ≤ (R + 1) ^ n * max C₀ Cn := by
    have hw' : w.re ∈ Icc a b := by
      rcases hw with ha | hb
      · simp [ha, hab.le]
      · simp [hb, hab.le]
    have hn := norm_le_add_abs_im hw'
    have hR1 : 0 ≤ R + 1 := by positivity
    change ‖w ^ n * F w‖ ≤ _
    rw [norm_mul, norm_pow]
    by_cases ht : 1 ≤ |w.im|
    · have hnorm : ‖w‖ ≤ (R + 1) * |w.im| := by
        change ‖w‖ ≤ R + |w.im| at hn
        refine hn.trans ?_
        rw [add_mul, one_mul]
        have hRt : R ≤ R * |w.im| := by simpa using mul_le_mul_of_nonneg_left ht hR
        linarith
      calc
        _ ≤ ((R + 1) * |w.im|) ^ n * ‖F w‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (norm_nonneg _)
        _ = (R + 1) ^ n * (|w.im| ^ n * ‖F w‖) := by rw [mul_pow, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((hBoundary w hw).2.trans (le_max_right _ _)) (pow_nonneg hR1 _)
    · have hnorm : ‖w‖ ≤ R + 1 := hn.trans (by change R + |w.im| ≤ R + 1; linarith)
      calc
        _ ≤ (R + 1) ^ n * ‖F w‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((hBoundary w hw).1.trans (le_max_left _ _)) (pow_nonneg hR1 _)
  let c := Real.pi / (2 * (b - a))
  have hwidth : 0 < b - a := sub_pos.mpr hab
  have hc0 : 0 < c := div_pos Real.pi_pos (mul_pos (by norm_num) hwidth)
  have hc : c < Real.pi / (b - a) := by
    dsimp [c]
    exact div_lt_div_of_pos_left Real.pi_pos hwidth (by linarith)
  let k := c / 2
  have hk : 0 < k := half_pos hc0
  let H := ((n : ℝ) + B) * (1 + k⁻¹) ^ 2
  have hH : 0 ≤ (n : ℝ) + B := add_nonneg (Nat.cast_nonneg _) hB
  let L := comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b)
  have hGrowth : G =O[L] (fun w : ℂ => Real.exp (H * Real.exp (c * |w.im|))) := by
    refine Asymptotics.IsBigO.of_bound ((R + 1) ^ n * D) ?_
    have hS : ∀ᶠ w in L, w ∈ Complex.re ⁻¹' Ioo a b :=
      (show ∀ᶠ w in 𝓟 (Complex.re ⁻¹' Ioo a b), w ∈ Complex.re ⁻¹' Ioo a b from
        Filter.mem_principal_self _).filter_mono inf_le_right
    filter_upwards [hS] with w hw
    let t := |w.im|
    have ht : 0 ≤ t := abs_nonneg _
    have h1 : 1 ≤ Real.exp t := by simpa using Real.exp_le_exp.mpr ht
    have htExp : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hnorm : ‖w‖ ≤ (R + 1) * Real.exp t := by
      have hn := norm_le_add_abs_im (Ioo_subset_Icc_self hw)
      change ‖w‖ ≤ R + t at hn
      refine hn.trans ?_
      rw [add_mul, one_mul]
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_left h1 hR) htExp
    have hP : ‖w‖ ^ n ≤ (R + 1) ^ n * Real.exp ((n : ℝ) * t) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hnorm n).trans_eq ?_
      rw [mul_pow, Real.exp_nat_mul]
    have htB : t ≤ (1 + t) ^ 2 := by nlinarith [sq_nonneg t]
    have he1 : 1 ≤ Real.exp (k * t) := by
      simpa using Real.exp_le_exp.mpr (mul_nonneg hk.le ht)
    have he2 : t ≤ k⁻¹ * Real.exp (k * t) := by
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ hk).mpr
      linarith [Real.add_one_le_exp (k * t)]
    have htExp' : 1 + t ≤ (1 + k⁻¹) * Real.exp (k * t) := by
      rw [add_mul, one_mul]
      exact add_le_add he1 he2
    have hEx : (n : ℝ) * t + B * (1 + t) ^ 2 ≤ H * Real.exp (c * t) := by
      calc
        _ ≤ ((n : ℝ) + B) * (1 + t) ^ 2 := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left htB (Nat.cast_nonneg _)) le_rfl
        _ ≤ ((n : ℝ) + B) * ((1 + k⁻¹) * Real.exp (k * t)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) htExp' _) hH
        _ = _ := by
          have he : Real.exp (k * t) ^ 2 = Real.exp (c * t) := by
            rw [pow_two, ← Real.exp_add]
            congr 1
            dsimp [k]
            ring
          rw [mul_pow, ← mul_assoc, he]
    change ‖w ^ n * F w‖ ≤ (R + 1) ^ n * D * ‖Real.exp (H * Real.exp (c * t))‖
    rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ ((R + 1) ^ n * Real.exp ((n : ℝ) * t)) * (D * Real.exp (B * (1 + t) ^ 2)) :=
        mul_le_mul hP (hg w hw) (norm_nonneg _)
          (mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le)
      _ = (R + 1) ^ n * D * Real.exp ((n : ℝ) * t + B * (1 + t) ^ 2) := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEx)
        (mul_nonneg (pow_nonneg (by positivity) _) hD)
  have hStrip : ‖G z‖ ≤ (R + 1) ^ n * max C₀ Cn :=
    PhragmenLindelof.vertical_strip hG.diffContOnCl ⟨c, hc, H, hGrowth⟩
      (fun w ha => hBd w (Or.inl ha)) (fun w hb => hBd w (Or.inr hb)) hz.1 hz.2
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) n) (norm_nonneg _)).trans ?_
  simpa only [G, norm_mul, norm_pow] using hStrip

/-- Reflection under a functional equation transfers right-line decay to the
opposite boundary when the root number has modulus at most one. -/
theorem reflected_imPower_bound {F G : ℂ → ℂ} {W : ℂ} (hW : ‖W‖ ≤ 1)
    (hFE : ∀ z, F z = W * G (1 - z)) {σ C : ℝ} (n : ℕ)
    (hRight : ∀ z : ℂ, z.re = σ → |z.im| ^ n * ‖G z‖ ≤ C)
    {z : ℂ} (hz : z.re = 1 - σ) : |z.im| ^ n * ‖F z‖ ≤ C := by
  have hz' : (1 - z).re = σ := by simp only [sub_re, one_re, hz]; ring
  have hIm : |(1 - z).im| = |z.im| := by simp
  rw [hFE z, norm_mul]
  calc
    _ = ‖W‖ * (|(1 - z).im| ^ n * ‖G (1 - z)‖) := by rw [hIm]; ring
    _ ≤ |(1 - z).im| ^ n * ‖G (1 - z)‖ :=
      mul_le_of_le_one_left (mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _)) hW
    _ ≤ C := hRight _ hz'

end SawinStripDecayAux

#print axioms SawinStripDecayAux.imPower_bound_on_strip
#print axioms SawinStripDecayAux.reflected_imPower_bound
