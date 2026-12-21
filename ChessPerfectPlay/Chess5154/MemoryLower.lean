module

public import ChessPerfectPlay.Chess5154.Escape
public import ChessPerfectPlay.Chess5154.WinningPolicy

@[expose] public section

/-!
# The 95-position suffix does not suffice

Even when the two players are told the game length and whether an
immediate or prospective claim is available to the mover, a policy
must distinguish two such histories to preserve their wins.
-/

namespace Chess.History

open Escapes

def Enriched (n : ℕ) (s : Strategy) : Prop :=
  ∀ g h, Reachable g → Reachable h → Live g → Live h →
    SameView n g h → g.previous.length = h.previous.length →
    (CanClaimDraw g ↔ CanClaimDraw h) → s g = s h

theorem Escapes.Decision.requires {g : Game} {good bad : Ply} {s : Strategy}
    (d : Decision g good bad) (win : WinningPolicy s) : s g = .play good := by
  obtain ⟨a,sel,leg,next⟩ := win.choice (g := g) ⟨d.reach,d.live,by rw [d.turn]; exact d.win⟩
  rw [d.turn] at next
  exact sel.trans (congrArg Action.play (d.unique a leg next))

theorem requires_history {s : Strategy} (policy : WinningPolicy s) :
    s (game toA large) ≠ s (game toB large) ∧
    s (game toA small) ≠ s (game toB small) := by
  rw [long_left.requires policy,long_right.requires policy,
    short_left.requires policy,short_right.requires policy]
  decide

theorem memory_lower {n : ℕ} {s : Strategy} (win : WinningPolicy s)
    (uses : Enriched n s) : 96 ≤ n := by
  by_contra! low
  obtain ⟨_,_,la,lb,_⟩ := lengths
  have view : SameView 95 (game toA large) (game toB large) := ⟨sameL,tailL⟩
  exact (requires_history win).1 (uses _ _ long_left.reach long_right.reach
    long_left.live long_right.live (view.mono (by omega)) (la.trans lb.symm)
      (iff_of_false long_left.quiet long_right.quiet))

theorem UsesWindow.enriched {n : ℕ} {s : Strategy} (uses : UsesWindow n s) : Enriched n s :=
  fun g h _ _ _ _ e _ _ ↦ uses g h e

end Chess.History
