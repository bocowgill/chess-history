module

public import ChessPerfectPlay.Chess5154.EscapeData
public import ChessPerfectPlay.Chess5154.Choice

@[expose] public section

/-!
# Winning the game but having to remember the correct escape

A wrong move still mates if the opponent plays on. It permits a
claim by announcement. After the right move there is no such claim.
-/

namespace Chess.History

open Line Exec

variable {g : Game} {p : Position} {good bad m : Ply}

theorem through_valid {xs : List Ply} (ok : through g xs) : valid g.current xs := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    simp only [through,valid,Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1.2,ih (g := step g x) ok.2⟩

namespace Escapes

theorem safe_rule (path : Sequence g) (h : safe g) :
    g.current.halfmoveClock < 100 ∧ ¬g.RepeatedAtLeast 3 := by
  obtain ⟨cl,n⟩ := of_decide_eq_true h
  exact ⟨cl,fun rep ↦ n.not_ge ((repeats path 2).mp rep)⟩

theorem no_claim (path : Sequence g) (h : noClaim g) : ¬ CanClaimDraw g := by
  simp only [noClaim,Bool.and_eq_true,List.all_eq_true,mem_moves,step_eq] at h
  have now := safe_rule path h.1
  have next := fun a (leg : IsLegalPly g.current a) ↦ safe_rule (path.play leg) (h.2 a leg)
  rintro ((r | ⟨a,ha,r⟩) | (c | ⟨a,ha,c⟩))
  · exact now.2 r
  · exact (next a ha).2 r
  · exact now.1.not_ge c
  exact (next a ha).1.not_ge c

theorem attack_after (h : answer p) :
    IsLegalPly p repeatMove ∧
    ∀ a, IsLegalPly p a → IsLegalPly (applyPly p a) finish ∧
      IsCheckmate (applyPly (applyPly p a) finish) := by
  simpa [answer] using h

theorem danger (h : answer p) : ¬ IsDeadPosition p := by
  obtain ⟨leg,next⟩ := attack_after h
  obtain ⟨hl,mate⟩ := next _ leg
  exact before_not_dead leg (before_not_dead hl fun no ↦ no _ .refl mate)

theorem punish (reach : Reachable g) (turn : g.current.turn = .black)
    (h : answer g.current) (quiet : noClaim g) : WinsFrom .white g := by
  have no := no_claim reach.sequence quiet
  have opp : g.current.turn ≠ .white := by rw [turn]; decide
  obtain ⟨now,later⟩ := clear_of_no_claim (Finset.Subset.refl _) no
  obtain ⟨leg,next⟩ := attack_after h
  refine (wins_iff _ reach).mpr ⟨CanWin.defend opp now ⟨_,leg⟩ later ?_,
    fun yes ↦ (opp yes).elim⟩
  intro a ha
  obtain ⟨hl,mate⟩ := next _ ha
  have clk := (later a ha).1
  have own : (applyPly g.current a).turn = .white := by
    change g.current.turn.other = _
    rw [turn]; rfl
  exact CanWin.attack own (by omega) hl (Race.mate (by
    change (applyPly g.current a).turn.other ≠ _
    rw [own]; decide) mate)

theorem choices (h : position p good bad) :
    p.turn = .white ∧ (∀ a, IsLegalPly p a ↔ a = good ∨ a = bad) ∧
    answer (applyPly p good) ∧ answer (applyPly p bad) := by
  simp only [position,Bool.and_eq_true,decide_eq_true_eq,play_eq] at h
  refine ⟨h.1.1.1,?_,h.1.2,h.2⟩
  intro a
  rw [←mem_moves]
  rcases h.1.1.2 with t | t <;> simp [t,or_comm]

theorem exchange (h : position p good bad) : position p bad good := by
  simp only [position,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨⟨⟨h.1.1.1,h.1.1.2.symm⟩,h.2⟩,h.1.2⟩

structure Decision (g : Game) (good bad : Ply) : Prop where
  reach : Reachable g
  live : Live g
  turn : g.current.turn = .white
  quiet : ¬CanClaimDraw g
  win : WinsFrom .white g
  chosen : IsLegalPly g.current good ∧ WinsFrom .white (g.play good)
  alternative : IsLegalPly g.current bad
  claim : IsLegalAction (g.play bad) .claimDraw
  unique : ∀ a, IsLegalPly g.current a → WinsFrom .white (g.play a) → a = good

theorem decide_game {k : Ply} {xs : Ply → List Ply}
    (beginning : clean initialPosition (introMoves k))
    (route : through (start k) (xs k))
    (board : position (game k xs).current good bad)
    (test : claims (game k xs) good bad) : Decision (game k xs) good bad := by
  let u := game k xs
  obtain ⟨turn,moves,fight,repeatAns⟩ := choices board
  have hg := (moves good).mpr (.inl rfl)
  have hb := (moves bad).mpr (.inr rfl)
  have nd : ¬ IsDeadPosition u.current := before_not_dead hg (danger fight)
  have reachFirst : Reachable (start k) :=
    follow .initial beginning (Line.not_dead (through_valid route) nd)
  obtain ⟨(reach : Reachable u),limit,_⟩ := replay route reachFirst nd
  have live := still reach.sequence limit ⟨_,hg⟩ nd
  simp only [claims,Bool.and_eq_true,step_eq,decide_eq_true_eq] at test
  obtain ⟨⟨⟨free,ok⟩,low⟩,third⟩ := test
  have black : ∀ a, (u.play a).current.turn = .black := by
    intro a
    change (game k xs).current.turn.other = _
    rw [turn]; rfl
  have winGood := punish (reach.play ⟨live,hg⟩) (black good) fight ok
  have reachBad := reach.play (ply := bad) ⟨live,hb⟩
  have can := (attack_after repeatAns).1
  have aliveBad : Live (u.play bad) :=
    still reachBad.sequence low ⟨_,can⟩ (danger repeatAns)
  have draw : CanClaimDraw (u.play bad) := .inl (.inr
    ⟨repeatMove,can,(repeats (reachBad.sequence.play can) 2).mpr third⟩)
  refine ⟨reach,live,turn,no_claim reach.sequence free,attack reach turn ⟨live,hg⟩ winGood,
    ⟨hg,winGood⟩,hb,⟨aliveBad,draw⟩,?_⟩
  intro a ha hw
  rcases (moves a).mp ha with e | rfl
  · exact e
  exact (hw.no_claim reachBad (by rw [black]; decide) aliveBad draw).elim

theorem short_left : Decision (game toA small) toB toA :=
  decide_game before.1 shortA twoS sa

theorem short_right : Decision (game toB small) toA toB :=
  decide_game before.2 shortB (exchange (sameS ▸ twoS)) sb

theorem long_left : Decision (game toA large) toB toA :=
  decide_game before.1 longA twoL la

theorem long_right : Decision (game toB large) toA toB :=
  decide_game before.2 longB (exchange (sameL ▸ twoL)) lb

end Escapes
end Chess.History
