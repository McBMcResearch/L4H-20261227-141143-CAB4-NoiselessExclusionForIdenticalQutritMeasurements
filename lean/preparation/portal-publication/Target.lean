import Mathlib

open scoped BigOperators
def routColumnStochastic (s : Fin 5 → Fin 3 → ℝ) : Prop :=
  (∀ a i, 0 ≤ s a i) ∧ ∀ i, (∑ a : Fin 5, s a i) = 1

def routLatentLaw (l : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ i j, 0 ≤ l i j) ∧ (∑ i : Fin 3, ∑ j : Fin 3, l i j) = 1

def routSameMapProbability (s : Fin 5 → Fin 3 → ℝ)
    (l : Fin 3 → Fin 3 → ℝ) (a b : Fin 5) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, s a i * l i j * s b j

/-- The nonnegative diagonal summands and latent diagonal in v2 Eq. (42). -/
def routZeroDiagonalClaim : Prop :=
  ∀ (s : Fin 5 → Fin 3 → ℝ) (l : Fin 3 → Fin 3 → ℝ),
    routColumnStochastic s →
    routLatentLaw l →
    (∀ a, routSameMapProbability s l a a = 0) →
      (∀ a i j, s a i * l i j * s a j = 0) ∧ (∀ i, l i i = 0)

/-- The independent transcription of arXiv v2 Eq. (38), with denominator 48. -/
def routEquation38Numerator : Fin 5 → Fin 5 → ℝ :=
  ![ ![0, 4, 4, 8, 0],
     ![4, 0, 2, 1, 1],
     ![4, 2, 0, 1, 1],
     ![8, 1, 1, 0, 2],
     ![0, 1, 1, 2, 0] ]

noncomputable def routEquation38 (a b : Fin 5) : ℝ :=
  routEquation38Numerator a b / 48

/-- The exact noiseless exclusion in v2 Theorem 12. -/
def routNoiselessExclusion : Prop :=
  ¬ ∃ (s : Fin 5 → Fin 3 → ℝ) (l : Fin 3 → Fin 3 → ℝ),
    routColumnStochastic s ∧ routLatentLaw l ∧
    ∀ a b, routSameMapProbability s l a b = routEquation38 a b

open scoped Kronecker ComplexOrder

abbrev RoutNoiselessQutrit := Fin 3
abbrev RoutNoiselessSystem := Fin 3 × Fin 3

/-- V2 Theorem 12 with a common three-outcome rank-one projective measurement. -/
def wishpool_target_prop : Prop :=
  ∀ (rho : Matrix RoutNoiselessSystem RoutNoiselessSystem ℂ),
    rho.PosSemidef → rho.trace = 1 →
    ∀ (F : Fin 3 → Matrix RoutNoiselessQutrit RoutNoiselessQutrit ℂ),
      (∀ i, (F i).PosSemidef) → (∑ i, F i) = 1 →
      (∀ i, (F i).trace = 1) →
      (∀ i j, F i * F j = if i = j then F i else 0) →
      ∀ (s : Fin 5 → Fin 3 → ℝ), routColumnStochastic s →
        ¬ (∀ a b : Fin 5,
          (((∑ i, s a i • F i) ⊗ₖ (∑ j, s b j • F j)) * rho).trace.re =
            routEquation38 a b)
