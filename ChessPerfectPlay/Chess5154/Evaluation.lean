module

public import ChessPerfectPlay.Chess5154.WinningMemory

@[expose] public section

/-!
# Upper bounds for exact continuation values

The current mover's potential to force a win in a live game depends
on 97 predecessors. A potential win by the other player can also
depend on the mover's entitlement to claim. The latter depends on 98.
-/

namespace Chess.History

variable {p : Position} {g h : Game} {c : Color} {bad : Finset ℕ} {n : ℕ}

theorem attack_data (win : Race c bad n p) (own : p.turn = c) :
    p.halfmoveClock < 150 ∧
      ∃ m, IsLegalPly p m ∧ CanWin c bad (applyPly p m) := by
  cases win with
  | mate ht => exact (ht own).elim
  | defend ht => exact (ht own).elim
  | attack _ clock hl more => exact ⟨clock,_,hl,more.bounded⟩

theorem late_mover (path : Sequence g) (high : 98 ≤ g.current.halfmoveClock)
    (yes : CanWin g.current.turn bad g.current) :
    CanWin g.current.turn (stale g.previous) g.current := by
  obtain ⟨clock,m,hl,win⟩ := attack_data yes rfl
  refine .attack rfl clock hl ?_
  by_cases zero : Resets g.current m
  · exact behind path (strict hl zero) win
  have large : 99 ≤ (g.play m).current.halfmoveClock := by
    change 99 ≤ (applyPly _ _).halfmoveClock
    rw [clock_succ zero]
    omega
  have step : CanWin g.current.turn (stale (g.play m).previous) (g.play m).current := by
    by_contra no
    have clock := (late_obstacle (path.play hl) (Cover.apart _) (by omega) win no).1
    omega
  exact step.unblock fun _ _ mem ↦ stale_grows g.current g.previous mem

theorem SameView.mover (v : SameView 97 g h) (sg : Sequence g) (sh : Sequence h)
    (win : CanWin g.current.turn (stale g.previous) g.current) :
    CanWin h.current.turn (stale h.previous) h.current := by
  rw [v.1] at win
  by_cases low : h.current.halfmoveClock ≤ 97
  · have eq := v.race sg sh low h.current.turn
    rw [v.1] at eq
    exact eq.mp win
  exact late_mover sh (by omega) win

theorem same_self (v : SameView 97 g h) (rg : Reachable g) (rh : Reachable h)
    (lg : Live g) (lh : Live h) :
    WinsFrom g.current.turn g ↔ WinsFrom h.current.turn h := by
  rw [wins_iff _ rg, test_live _ lg, wins_iff _ rh, test_live _ lh]
  exact ⟨v.mover rg.sequence rh.sequence,v.symm.mover rh.sequence rg.sequence⟩

theorem SameView.third (v : SameView n g h) (sg : Sequence g) (sh : Sequence h)
    (low : h.current.halfmoveClock ≤ n) :
    g.RepeatedAtLeast 3 ↔ h.RepeatedAtLeast 3 := by
  have eq := (v.mono low).2
  rw [repeats sg 2,repeats sh 2,earlier,earlier,v.1,eq]

theorem long_claim (path : Sequence g) (high : 99 ≤ g.current.halfmoveClock) :
    CanClaimDraw g ↔ 100 ≤ g.current.halfmoveClock ∨
      ∃ m, IsLegalPly g.current m ∧ ¬Resets g.current m := by
  constructor
  · rintro ((now | ⟨a,ha,later⟩) | (clock | ⟨a,ha,clock⟩))
    · obtain ⟨a,ha,le⟩ := past_stamp path (three.mp now)
      exact .inr ⟨a,ha,fun r ↦ (strict ha r).not_ge le⟩
    · exact .inr ⟨a,ha,fun r ↦ by
        have low := (path.play ha).clock_min later
        change 4 * (3 - 1) ≤ (applyPly g.current a).halfmoveClock at low
        rw [clock_zero r] at low
        omega⟩
    · exact .inl clock
    exact .inr ⟨a,ha,fun r ↦ by rw [clock_zero r] at clock; omega⟩
  rintro (now | ⟨a,ha,free⟩)
  · exact .inr (.inl now)
  exact .inr (.inr ⟨a,ha,by rw [clock_succ free]; omega⟩)

theorem same_claim (v : SameView 98 g h) (sg : Sequence g) (sh : Sequence h) :
    CanClaimDraw g ↔ CanClaimDraw h := by
  by_cases high : 99 ≤ h.current.halfmoveClock
  · rw [long_claim sg (by rw [v.1]; exact high),long_claim sh high,v.1]
  have before := v.third sg sh (by omega)
  have after : (∃ a, IsLegalPly g.current a ∧ (g.play a).RepeatedAtLeast 3) ↔
      ∃ a, IsLegalPly h.current a ∧ (h.play a).RepeatedAtLeast 3 := by
    refine exists_congr fun a ↦ ?_
    have eq : IsLegalPly g.current a ↔ IsLegalPly h.current a := by rw [v.1]
    rw [←eq]
    refine and_congr_right fun hg ↦ ?_
    have hh := eq.mp hg
    apply (v.play a).third (sg.play hg) (sh.play hh)
    change (applyPly h.current a).halfmoveClock ≤ 99
    rcases Progress.step hh with h₁ | h₁ <;> omega
  unfold CanClaimDraw CanClaimThreefold CanClaimFiftyMove
  rw [before,after,v.1]

theorem same_enemy (v : SameView 96 g h) (rg : Reachable g) (rh : Reachable h)
    (lg : Live g) (lh : Live h) (claim : CanClaimDraw g ↔ CanClaimDraw h) :
    WinsFrom g.current.turn.other g ↔ WinsFrom h.current.turn.other h := by
  rw [reply_test rg (Ne.symm (Cover.apart _)) lg,reply_test rh (Ne.symm (Cover.apart _)) lh]
  rw [←claim]
  apply and_congr_right
  intro free
  have other := mt claim.mpr free
  have actual (t : Game) (reach : Reachable t) (live : Live t) (no : ¬CanClaimDraw t)
      (a : Ply) (ha : IsLegalPly t.current a) :
      WinsFrom t.current.turn.other (t.play a) ↔
        CanWin (t.play a).current.turn (stale (t.play a).previous) (t.play a).current := by
    rw [wins_iff _ (reach.play ⟨live,ha⟩)]
    exact ⟨And.left,fun yes ↦ ⟨yes,fun _ rep ↦ no (.inl (.inr ⟨a,ha,five_three rep⟩))⟩⟩
  constructor
  · intro all a hl
    have ha : IsLegalPly g.current a := v.1.symm ▸ hl
    exact (actual h rh lh other a hl).mpr ((v.play a).mover (rg.sequence.play ha)
      (rh.sequence.play hl) ((actual g rg lg free a ha).mp (all a ha)))
  intro all a hl
  have ha : IsLegalPly h.current a := v.1 ▸ hl
  exact (actual g rg lg free a hl).mpr ((v.symm.play a).mover (rh.sequence.play ha)
    (rg.sequence.play hl) ((actual h rh lh other a ha).mp (all a ha)))

theorem evaluate (v : SameView 97 g h) (rg : Reachable g) (rh : Reachable h)
    (lg : Live g) (lh : Live h) (claim : CanClaimDraw g ↔ CanClaimDraw h) (d : Color) :
    WinsFrom d g ↔ WinsFrom d h := by
  by_cases own : g.current.turn = d
  · have eq := same_self v rg rh lg lh
    rw [←v.1,own] at eq
    exact eq
  have eq := same_enemy (v.mono (by decide)) rg rh lg lh claim
  rw [←v.1,Color.other_of_ne own] at eq
  exact eq

end Chess.History
