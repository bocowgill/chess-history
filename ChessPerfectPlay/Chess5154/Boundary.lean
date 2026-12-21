module

public import ChessPerfectPlay.Chess5154.BoundaryData
public import ChessPerfectPlay.Chess5154.Evaluation

@[expose] public section

/-!
# A pair of values concealed by the oldest position

At both starts, after 160 plies, White can already claim a draw.
Only one of the two permits a forced win. After the same king
move the difference in values persists with a longer common history.
-/

namespace Chess.History
namespace Boundary

open Escapes Line

variable {k : Ply}

theorem entered (startOk : clean initialPosition (first k))
    (route : through (base k) (segment k))
    (setup : position (entry k).current toA toB) :
    Reachable (entry k) ∧ Live (entry k) := by
  obtain ⟨_,moves,answerA,_⟩ := choices setup
  have act := (moves toA).mpr (.inl rfl)
  have nd := before_not_dead act (danger answerA)
  have prior : Reachable (base k) :=
    follow .initial startOk (Line.not_dead (through_valid route) nd)
  obtain ⟨reach,limit,_⟩ := replay route prior nd
  exact ⟨reach,still reach.sequence limit ⟨_,act⟩ nd⟩

theorem close_live : Reachable (entry close) ∧ Live (entry close) :=
  entered first_ok.1 past_close shape

theorem other_shape : position (entry far).current toA toB := same ▸ shape

theorem far_live : Reachable (entry far) ∧ Live (entry far) :=
  entered first_ok.2 past_far other_shape

theorem turn_close : (entry close).current.turn = .white := (choices shape).1

theorem turn_far : (entry far).current.turn = .white := (choices other_shape).1

theorem legalA (setup : position (entry k).current toA toB) :
    IsLegalPly (entry k).current toA := ((choices setup).2.1 _).mpr (.inl rfl)

theorem threefold {g : Game} (path : Sequence g) (number : count g = 2) :
    CanClaimDraw g := .inl (.inl ((repeats path 2).mpr (le_of_eq number.symm)))

theorem both_claim : CanClaimDraw (entry close) ∧ CanClaimDraw (entry far) :=
  ⟨threefold close_live.1.sequence counts.1,threefold far_live.1.sequence counts.2.1⟩

theorem exits {g : Game} {a : Ply} (path : Reachable g) (alive : Live g)
    (ha : IsLegalPly g.current a) (net : answer (applyPly g.current a))
    (limit : below (step g a)) : Reachable (step g a) ∧ Live (step g a) := by
  rw [step_eq] at limit ⊢
  have reach := path.play (ply := a) ⟨alive,ha⟩
  exact ⟨reach,still reach.sequence limit ⟨_,(attack_after net).1⟩ (danger net)⟩

theorem close_after : Reachable (exit close) ∧ Live (exit close) :=
  exits close_live.1 close_live.2 (legalA shape) (choices shape).2.2.1 low.1

theorem far_after : Reachable (exit far) ∧ Live (exit far) :=
  exits far_live.1 far_live.2 (legalA other_shape) (choices other_shape).2.2.1 low.2.1

theorem next_turn (g : Game) (a : Ply) : (g.play a).current.turn = g.current.turn.other := rfl

theorem turn_exit (setup : position (entry k).current toA toB) :
    (exit k).current.turn = .black := by
  rw [exit,step_eq,next_turn,(choices setup).1]
  rfl

theorem different_claim : CanClaimDraw (exit close) ∧ ¬CanClaimDraw (exit far) :=
  ⟨threefold close_after.1.sequence counts.2.2.1, no_claim far_after.1.sequence clear⟩

theorem exit_win : WinsFrom .white (exit far) := by
  refine punish far_after.1 (turn_exit other_shape) ?_ clear
  rw [exit,step_eq]
  exact (choices other_shape).2.2.1

theorem exit_blocked : ¬WinsFrom .white (exit close) :=
  fun yes ↦ yes.no_claim close_after.1 (by rw [turn_exit shape]; decide)
    close_after.2 different_claim.1

theorem entry_win : WinsFrom .white (entry far) := by
  have yes := exit_win
  rw [exit,step_eq] at yes
  exact attack far_live.1 turn_far ⟨far_live.2,legalA other_shape⟩ yes

theorem entry_blocked : ¬WinsFrom .white (entry close) := by
  intro win
  obtain ⟨a,leg,next⟩ := win.choose turn_close
  rcases ((choices shape).2.1 a).mp leg.2 with rfl | rfl
  · exact exit_blocked (by rw [exit,step_eq]; exact next)
  have info := exits close_live.1 close_live.2 leg.2 (choices shape).2.2.2 low.2.2.1
  have draw := threefold info.1.sequence counts.2.2.2.1
  rw [step_eq] at info draw
  exact next.no_claim info.1 (by
    rw [next_turn,turn_close]; decide) info.2 draw

theorem view : SameView 96 (entry close) (entry far) := ⟨same,tail⟩

theorem after_view : SameView 97 (exit close) (exit far) := by
  rw [exit,exit,step_eq,step_eq]
  exact view.play _

theorem entry_draw : AvoidsFrom .white (entry close) ∧ AvoidsFrom .black (entry close) := by
  refine ⟨(determined .black close_live.1).mpr ?_,(determined .white close_live.1).mpr entry_blocked⟩
  exact fun w ↦ w.no_claim close_live.1 (by rw [turn_close]; decide) close_live.2 both_claim.1

theorem exit_draw : AvoidsFrom .white (exit close) ∧ AvoidsFrom .black (exit close) := by
  refine ⟨(determined .black close_after.1).mpr ?_,(determined .white close_after.1).mpr exit_blocked⟩
  intro w
  obtain ⟨a,hl,win⟩ := w.choose (turn_exit shape)
  have net : answer (exit close).current := by
    rw [exit,step_eq]
    exact (choices shape).2.2.1
  obtain ⟨legal,mate⟩ := (attack_after net).2 _ hl.2
  have more := win.reply (by
    rw [next_turn,turn_exit shape]; decide) legal
  have terminal : ¬ Live (((exit close).play a).play finish) := fun live ↦ live ⟨_,.checkmate mate⟩
  have impossible := (more.terminal terminal).2
  rw [next_turn,next_turn,turn_exit shape] at impossible
  cases impossible

end Boundary
end Chess.History
