import EncabulatorExpected
import EncabulatorLinearProgramBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section
set_option maxHeartbeats 1000000
open Matrix EncabulatorExpected Encabulator.LinearProgramBounds

namespace EncabulatorConsumer

private def primal : Fin 4 → ℝ := ![(77 : ℝ), (154 : ℝ), (0 : ℝ), (0 : ℝ)]
private def dual : Fin 3 → ℝ := ![(0 : ℝ), (0 : ℝ), (0 : ℝ)]

theorem checked : EncabulatorExpected.Statement := by
  have hx (j : Fin 4) : 0 ≤ primal j := by
    fin_cases j
    all_goals norm_num [primal]
  have hAx : constraints *ᵥ primal = rhs := by
    funext i
    fin_cases i
    all_goals norm_num [constraints, primal, rhs, mulVec, dotProduct, Fin.sum_univ_succ]
  have hdual (j : Fin 4) : (dual ᵥ* constraints) j ≤ objective j := by
    fin_cases j
    all_goals norm_num [dual, constraints, objective, vecMul, dotProduct, Fin.sum_univ_succ]
  have hdualValue : dual ⬝ᵥ rhs = targetValue := by
    norm_num [dual, rhs, targetValue, dotProduct, Fin.sum_univ_succ]
  have hcost : objective ⬝ᵥ primal = targetValue := by
    norm_num [objective, primal, targetValue, dotProduct, Fin.sum_univ_succ]
  have hpoint : targetPoint = primal := rfl
  exact ⟨hpoint ▸ hx, hpoint ▸ hAx, hpoint ▸ hcost,
    dual_bound constraints rhs dual objective targetValue hdual hdualValue⟩

end EncabulatorConsumer

#print axioms Encabulator.LinearProgramBounds.dual_bound
#print axioms EncabulatorConsumer.checked
