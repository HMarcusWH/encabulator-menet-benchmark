import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section

open Matrix

namespace EncabulatorExpected

def objective : Fin 6 → ℝ := ![(0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)]
def constraints : Matrix (Fin 4) (Fin 6) ℝ := Matrix.of ![![(1 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)], ![(0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)], ![(0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ)], ![(1 : ℝ), (1 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)]]
def rhs : Fin 4 → ℝ := ![(14 : ℝ), (3 : ℝ), (27 : ℝ), (45 : ℝ)]
def Statement : Prop := ¬ ∃ x : Fin 6 → ℝ, (∀ j, 0 ≤ x j) ∧ constraints *ᵥ x = rhs

end EncabulatorExpected
