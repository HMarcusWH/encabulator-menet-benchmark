import EncabulatorExpected
import EncabulatorLinearSystem
import Mathlib.Tactic.NormNum

noncomputable section
set_option maxHeartbeats 1000000

open Matrix EncabulatorExpected

namespace EncabulatorConsumer

private def multiplier : Fin 7 → ℝ := ![(0 : ℝ), (0 : ℝ), (-1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ)]

theorem checked : EncabulatorExpected.Statement := by
  have hleft : multiplier ᵥ* inputMatrix = 0 := by
    funext j
    fin_cases j
    all_goals norm_num [multiplier, inputMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  have hrhs : multiplier ⬝ᵥ rhs ≠ 0 := by
    norm_num [multiplier, rhs, dotProduct, Fin.sum_univ_succ]
  exact Encabulator.LinearSystem.inconsistent inputMatrix rhs multiplier hleft hrhs

end EncabulatorConsumer

#print axioms Encabulator.LinearSystem.inconsistent
#print axioms EncabulatorConsumer.checked
