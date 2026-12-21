module

public import ChessPerfectPlay.Chess5154.SharedChoice
public import ChessPerfectPlay.Chess5154.ValueMemory

@[expose] public section

/-!
# A single optimal strategy without a draw-claim indicator

In the critical pair one of the opponents must claim. Every move
on the board loses. The identical visible suffix in the other game
forbids the claim. Thus an extra two positions beyond the 96 needed
for wins are necessary and sufficient.
-/

namespace Chess.History

variable {g h : Game} {n : ℕ}

theorem almost (v : SameView n g h) (sg : Sequence g) (sh : Sequence h)
    (clock : g.current.halfmoveClock ≤ n + 1)
    (rep : g.RepeatedAtLeast 5) : h.RepeatedAtLeast 3 := by
  by_cases low : g.current.halfmoveClock ≤ n
  · exact (v.symm.third sh sg low).mpr (five_three rep)
  have eq : g.current.halfmoveClock = n + 1 := by omega
  have bound := (repeats sg 4).mp rep
  rw [earlier,eq,List.take_add_one,List.map_append,List.count_append] at bound
  have extra : (g.previous[n]?.toList.map stamp).count (stamp g.current) ≤ 1 := by
    apply (List.count_le_length ..).trans
    cases g.previous[n]? <;> simp
  rw [repeated,Game.positions,List.map_cons,List.count_cons_self]
  have le := ((List.take_sublist n h.previous).map stamp).count_le (stamp h.current)
  rw [v.2,v.1] at bound
  rw [v.1] at extra
  omega

namespace Boundary

theorem all_lose {a : Ply} (legal : IsLegalPly (exit close).current a) :
    WinsFrom .white ((exit close).play a) := by
  have ha : IsLegalPly (exit far).current a := after_view.1 ▸ legal
  have yes := exit_win.reply (by rw [turn_exit other_shape]; decide) ha
  have near := close_after.1.play (ply := a) ⟨close_after.2,legal⟩
  have dist := far_after.1.play (ply := a) ⟨far_after.2,ha⟩
  have view := after_view.play a
  have move1 : ((exit far).play a).current.turn = .white := by
    rw [next_turn,turn_exit other_shape]; rfl
  have move2 : ((exit close).play a).current.turn = .white := by
    rw [next_turn,turn_exit shape]; rfl
  have can := ((wins_iff _ dist).mp yes).1
  rw [←move1] at can
  have potential := (view.symm.mono (by decide : 97 ≤ 98)).mover dist.sequence near.sequence can
  rw [move2] at potential
  refine (wins_iff _ near).mpr ⟨potential,?_⟩
  intro _ rep
  have low : ((exit close).play a).current.halfmoveClock ≤ 99 := by
    have clk := lengths.2.2.2
    change (applyPly (exit close).current a).halfmoveClock ≤ _
    rcases Progress.step legal with h | h <;> omega
  exact different_claim.2 (.inl (.inr ⟨a,ha,almost view near.sequence dist.sequence low rep⟩))

theorem must_claim {s : Strategy} (policy : OptimalPolicy s) :
    s (exit close) = .claimDraw ∧ s (exit far) ≠ .claimDraw := by
  have legal := policy.1.1 _ _ close_after.1 (turn_exit shape) close_after.2
  have illegal := policy.1.1 _ _ far_after.1 (turn_exit other_shape) far_after.2
  constructor
  · cases pick : s (exit close) with
    | claimDraw => rfl
    | play a =>
      rw [pick] at legal
      exact (policy.step close_after.1 exit_draw.2 (turn_exit shape) legal pick
        (all_lose legal.2)).elim
  intro eq
  rw [eq] at illegal
  exact different_claim.2 illegal.2

end Boundary

theorem optimal_plain (k : ℕ) : (∃ s, UsesWindow k s ∧ OptimalPolicy s) ↔ 98 ≤ k := by
  constructor
  · rintro ⟨s,uses,policy⟩
    by_contra! low
    obtain ⟨a,b⟩ := Boundary.must_claim policy
    exact b ((uses _ _ (Boundary.after_view.mono (by omega))).symm.trans a)
  intro le
  obtain ⟨s,uses,policy⟩ := enough_plain
  exact ⟨s,fun g h v ↦ uses g h (v.mono le),policy⟩

end Chess.History
