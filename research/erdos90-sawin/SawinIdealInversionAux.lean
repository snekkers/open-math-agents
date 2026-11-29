import SawinIdealMellinAux
import SawinMellinInversionAux

/-! Inversion on a line of absolute convergence for the completed relative ideal series. -/

open Complex Filter MeasureTheory NumberField
open SawinCMNormalizationAux SawinHeckeAux SawinHeckeBoundAux SawinIdealMellinAux
open scoped NumberField

namespace SawinIdealInversionAux

variable (F K : Type*) [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]

/-- On an integrable line to the right of one, the inverse transform gives the
weighted gamma density almost everywhere. -/
theorem relativeCompletedSeries_mellinInv_ae {σ : ℝ} (hσ : 1 < σ)
    (hF : VerticalIntegrable (relativeCompletedSeries F K) σ) :
    mellinInv σ (relativeCompletedSeries F K) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      idealKernel F (SawinQuadraticEulerAux.quadraticIdealWeight F K) (relativeScale F K) := by
  let f := idealKernel F (SawinQuadraticEulerAux.quadraticIdealWeight F K) (relativeScale F K)
  have hr (y : ℝ) : mellin f ((σ : ℂ) + y * I) = relativeCompletedSeries F K ((σ : ℂ) + y * I) :=
    (relativeCompletedSeries_hasMellin K F (by simpa using hσ)).2
  have hf : MellinConvergent f (σ : ℂ) :=
    (relativeCompletedSeries_hasMellin K F (by simpa using hσ)).1
  have hMf : VerticalIntegrable (mellin f) σ :=
    hF.congr (ae_of_all _ fun y => (hr y).symm)
  have hinv : mellinInv σ (mellin f) = mellinInv σ (relativeCompletedSeries F K) := by
    funext x
    simp only [mellinInv, hr]
  exact hinv ▸ SawinMellinInversionAux.mellinInv_mellin_ae σ f hf hMf

end SawinIdealInversionAux

#print axioms SawinIdealInversionAux.relativeCompletedSeries_mellinInv_ae
