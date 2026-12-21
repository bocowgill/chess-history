module

public import Solution

/-! Local transitive axiom audit of the submitted theorems and key supporting results. -/

#print axioms Chess.History.winning_memory
#print axioms Chess.History.winning_claim_memory
#print axioms Chess.History.enriched_memory
#print axioms Chess.History.optimal_plain
#print axioms Chess.History.optimal_informed
#print axioms Chess.History.value_memory
#print axioms Chess.History.claim_value_memory
#print axioms Chess.History.determined
#print axioms Chess.result_exists
#print axioms Chess.History.common96
#print axioms Chess.History.Return.unique
#print axioms Chess.History.Sufficient.common
#print axioms Chess.History.memory_lower
#print axioms Chess.History.Boundary.must_claim
#print axioms Chess.History.Boundary.entry_draw
#print axioms Chess.History.Boundary.entry_win
#print axioms Chess.History.Boundary.close_after
#print axioms Chess.History.Boundary.far_after

/- The explicit recursor agrees pointwise with the original source's match.
Both implementations return the strategy of the same color. -/
example (c : Chess.Color) (w b : Chess.Strategy) :
    Chess.seat c w b = (match c with | .white => w | .black => b) := by
  cases c <;> rfl
