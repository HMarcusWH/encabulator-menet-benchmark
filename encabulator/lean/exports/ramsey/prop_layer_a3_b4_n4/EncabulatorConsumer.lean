import EncabulatorExpected
import EncabulatorLinearProgram
import Mathlib.Tactic.NormNum

noncomputable section
set_option maxHeartbeats 1000000

open Matrix EncabulatorExpected

namespace EncabulatorConsumer

private def multiplier : Fin 4 → ℝ := ![(1 : ℝ), (1 : ℝ), (1 : ℝ), (-1 : ℝ)]

theorem checked : EncabulatorExpected.Statement := by
  have hdual (j : Fin 6) : 0 ≤ (multiplier ᵥ* constraints) j := by
    fin_cases j
    all_goals norm_num [multiplier, constraints, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  have hneg : multiplier ⬝ᵥ rhs < 0 := by
    norm_num [multiplier, rhs, dotProduct, Fin.sum_univ_succ]
  exact Encabulator.LinearProgram.farkas_infeasible constraints rhs multiplier hdual hneg

end EncabulatorConsumer

#print axioms Encabulator.LinearProgram.farkas_infeasible
#print axioms EncabulatorConsumer.checked
