import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section

open Matrix

namespace EncabulatorExpected

def inputMatrix : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(2 : ℝ)], ![(1 : ℝ)], ![(1 : ℝ)]]
def rhs : Fin 3 → ℝ := ![(0 : ℝ), (0 : ℝ), (1 : ℝ)]
def Statement : Prop := ¬ ∃ x : Fin 1 → ℝ, inputMatrix *ᵥ x = rhs

end EncabulatorExpected
