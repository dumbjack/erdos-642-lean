module

public import Erdos642

@[expose] public section

#check (Erdos642.erdos_642_disproof : Erdos642.TargetStatement)
#print axioms Erdos642.erdos_642_disproof

def main : IO Unit := do
  IO.println "Erdos Problem #642 (JSP-000522): DISPROVED"
  IO.println "Theorem: Erdos642.erdos_642_disproof : Erdos642.TargetStatement"
  IO.println "Statement: ¬ ((fun n : ℕ => (Erdos642.maxEdges n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ)))"
