import Mathlib

open MeasureTheory

def wishpool_target_prop : Prop :=
  let besselK (ν u : ℝ) : ℝ :=
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-u * Real.cosh t) * Real.cosh (ν * t)
  ∀ ν : ℝ, |ν| ≤ (1 / 2 : ℝ) →
    StrictAntiOn (fun u : ℝ => u ^ (2 : ℕ) * deriv (besselK ν) u)
      (Set.Ioo (0 : ℝ) 2)
