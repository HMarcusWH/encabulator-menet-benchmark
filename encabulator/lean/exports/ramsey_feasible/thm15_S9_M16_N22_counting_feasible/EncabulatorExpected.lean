import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section
open Matrix

namespace EncabulatorExpected

def objective : Fin 4 → ℝ := ![(0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)]
def constraints : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of ![![(1 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)], ![(0 : ℝ), (1 : ℝ), (0 : ℝ), (1 : ℝ)], ![(1 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)]]
def rhs : Fin 3 → ℝ := ![(77 : ℝ), (154 : ℝ), (231 : ℝ)]
def targetPoint : Fin 4 → ℝ := ![(77 : ℝ), (154 : ℝ), (0 : ℝ), (0 : ℝ)]
def targetValue : ℝ := (0 : ℝ)
def Statement : Prop :=
  (∀ j, 0 ≤ targetPoint j) ∧ constraints *ᵥ targetPoint = rhs ∧ objective ⬝ᵥ targetPoint = targetValue ∧
    ∀ q : Fin 4 → ℝ, (∀ j, 0 ≤ q j) → constraints *ᵥ q = rhs → targetValue ≤ objective ⬝ᵥ q

end EncabulatorExpected
