import Init
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem orbit_e22a09281a562cb7f4cb696e (x0 x1 x2 : Nat → Int)
    (h0 : ∀ t, x0 (t+1) = (1 : Int) * (x0 t) + (1 : Int) * (x1 t))
    (h1 : ∀ t, x1 (t+1) = (1 : Int) * (x1 t) + (1 : Int) * (x2 t))
    (h2 : ∀ t, x2 (t+1) = (1 : Int) * (x2 t))
    (n : Nat) :
    (-1 : Int) * ((1 : Int) * (x0 (n+0))) + (3 : Int) * ((1 : Int) * (x0 (n+1))) + (-3 : Int) * ((1 : Int) * (x0 (n+2))) + (1 : Int) * ((1 : Int) * (x0 (n+3))) = 0 := by
  let f0 := fun t : Nat => (1 : Int) * (x0 t)
  let f1 := fun t : Nat => (1 : Int) * (x0 t) + (1 : Int) * (x1 t)
  let f2 := fun t : Nat => (1 : Int) * (x0 t) + (2 : Int) * (x1 t) + (1 : Int) * (x2 t)
  let f3 := fun t : Nat => (1 : Int) * (x0 t) + (3 : Int) * (x1 t) + (3 : Int) * (x2 t)
  change (-1 : Int) * (f0 (n+0)) + (3 : Int) * (f0 (n+1)) + (-3 : Int) * (f0 (n+2)) + (1 : Int) * (f0 (n+3)) = 0
  have e0 (t : Nat) : f0 (t+1) = f1 t := by
    dsimp only [f0, f1]
    all_goals simp only [h0, h1, h2]
    all_goals omega
  have e1 (t : Nat) : f1 (t+1) = f2 t := by
    dsimp only [f1, f2]
    all_goals simp only [h0, h1, h2]
    all_goals omega
  have e2 (t : Nat) : f2 (t+1) = f3 t := by
    dsimp only [f2, f3]
    all_goals simp only [h0, h1, h2]
    all_goals omega
  rw [e0 (n+0)]
  rw [e0 (n+1), e1 (n+0)]
  rw [e0 (n+2), e1 (n+1), e2 (n+0)]
  dsimp only [f0, f1, f2, f3]
  omega
#print axioms orbit_e22a09281a562cb7f4cb696e
