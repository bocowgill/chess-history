module

public import ChessPerfectPlay.Chess5154.OptimalMemory
public import ChessPerfectPlay.Chess5154.ValueMemory

/-!
# Proofs of the exact history thresholds

The imported modules prove the six original declarations. The statement
with the claim-availability bit alone follows from the stronger lower
bound that additionally supplies game length.
-/

@[expose] public section

namespace Chess.History

/-- The sharp winning-policy threshold with claim availability supplied. -/
theorem winning_claim_memory (k : ℕ) :
    (∃ s, UsesClaimWindow k s ∧ WinningPolicy s) ↔ 96 ≤ k := by
  constructor
  · rintro ⟨s, uses, win⟩
    exact memory_lower win (fun g h _ _ _ _ view _ claim ↦ uses g h view claim)
  · intro hk
    obtain ⟨s, uses, win⟩ := (winning_memory k).mpr hk
    exact ⟨s, fun g h view _ ↦ uses g h view, win⟩

end Chess.History
