import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section

open Matrix

namespace EncabulatorExpected

def objective : Fin 4 → ℝ := ![(0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)]
def constraints : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of ![![(1 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)], ![(0 : ℝ), (1 : ℝ), (0 : ℝ), (1 : ℝ)], ![(1 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)]]
def rhs : Fin 3 → ℝ := ![(25 : ℝ), (102 : ℝ), (136 : ℝ)]
def Statement : Prop := ¬ ∃ x : Fin 4 → ℝ, (∀ j, 0 ≤ x j) ∧ constraints *ᵥ x = rhs

end EncabulatorExpected
