module

public import ChessPerfectPlay.Chess5154.Boundary

@[expose] public section

/-!
# Sharp suffix lengths for WDL evaluation on live games

Winning for either side determines the value by exact determinacy.
-/

namespace Chess.History

open Boundary

def ValueWindow (k : ℕ) : Prop :=
  ∀ g h, Reachable g → Reachable h → Live g → Live h →
    SameView k g h → ∀ c, WinsFrom c g ↔ WinsFrom c h

def ClaimValueWindow (k : ℕ) : Prop :=
  ∀ g h, Reachable g → Reachable h → Live g → Live h →
    SameView k g h → (CanClaimDraw g ↔ CanClaimDraw h) →
    ∀ c, WinsFrom c g ↔ WinsFrom c h

theorem value_memory (k : ℕ) : ValueWindow k ↔ 98 ≤ k := by
  constructor
  · intro ok
    by_contra! low
    have e := ok _ _ close_after.1 far_after.1 close_after.2 far_after.2
      (after_view.mono (by omega)) .white
    exact exit_blocked (e.mpr exit_win)
  intro le g h rg rh lg lh v
  exact evaluate (v.mono (by omega)) rg rh lg lh
    (same_claim (v.mono le) rg.sequence rh.sequence)

theorem claim_value_memory (k : ℕ) : ClaimValueWindow k ↔ 97 ≤ k := by
  constructor
  · intro ok
    by_contra! low
    have e := ok _ _ close_live.1 far_live.1 close_live.2 far_live.2
      (view.mono (by omega)) (iff_of_true both_claim.1 both_claim.2) .white
    exact entry_blocked (e.mpr entry_win)
  intro le g h rg rh lg lh v
  exact evaluate (v.mono le) rg rh lg lh

end Chess.History
