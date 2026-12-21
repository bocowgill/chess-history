module

public import ChessPerfectPlay.Chess5154.Evaluation

@[expose] public section

/-!
# Winning all available wins while saving all available draws

A secure move prevents the opponent from winning even if we ignore
the automatic fifth occurrence test at the new board. An available
claim is always secure.
-/

namespace Chess.History

def OptimalPolicy (s : Strategy) : Prop :=
  WinningPolicy s ∧
  ∀ (c : Color) (g : Game), Reachable g → AvoidsFrom c g →
    ∀ w b, IsLegalStrategy .white w → IsLegalStrategy .black b →
      seat c w b = s → ∃ o, ResultsIn w b g o ∧ o ≠ .win c.other

def Secure (g : Game) : Action → Prop
  | .claimDraw => True
  | .play m =>
    ¬ CanWin (g.play m).current.turn (stale (g.play m).previous) (g.play m).current

structure Best (g : Game) (a : Action) : Prop where
  legal : IsLegalAction g a
  wins : WinsFrom g.current.turn g → ∃ m, a = .play m ∧ Good g m
  saves : ¬WinsFrom g.current.turn.other g → Secure g a

variable {g h : Game} {d : Color} {m : Ply} {s : Strategy} {o : Outcome}

theorem nonloss (r : Reachable g) : AvoidsFrom d g ↔ ¬WinsFrom d.other g := by
  simpa only [Color.other_other] using determined d.other r

theorem nonloss_of_win (win : WinsFrom d g) : AvoidsFrom d g := by
  obtain ⟨t,ht,take⟩ := win
  exact ⟨t,ht,fun w b hw hb eq ↦ ⟨_,take w b hw hb eq,
    fun e ↦ Cover.apart _ (Outcome.win.inj e).symm⟩⟩

theorem win_of_terminal (endgame : AutomaticOutcome g (.win d)) : WinsFrom d g :=
  ⟨fallback,fallback_legal _,fun _ _ _ _ _ ↦ .automatic endgame⟩

theorem Good.secure (yes : Good g m) (reach : Reachable g) (live : Live g) :
    Secure g (.play m) := by
  intro can
  obtain ⟨_,a,ha,_⟩ := attack_data can rfl
  have alive := yes.2.live (fun mate ↦ mate.2 ⟨a,ha⟩)
  have r := reach.play (ply := m) ⟨live,yes.1⟩
  exact (nonloss r).mp (nonloss_of_win yes.2)
    ((wins_iff _ r).mpr ((test_live _ alive).mpr can))

theorem secure_play (rg : Reachable g) (lg : Live g)
    (safe : ¬WinsFrom g.current.turn.other g) (no : ¬CanClaimDraw g) :
    ∃ m, IsLegalPly g.current m ∧ Secure g (.play m) := by
  by_contra! fail
  apply safe
  apply defend rg (Ne.symm (Cover.apart _)) lg no
  intro a ha
  exact (wins_iff _ (rg.play ⟨lg,ha⟩)).mpr ⟨Classical.byContradiction (fail a ha),
    fun _ rep ↦ no (.inl (.inr ⟨a,ha,five_three rep⟩))⟩

theorem secure_transfer (v : SameView 96 g h) (sg : Sequence g) (sh : Sequence h)
    (leg : IsLegalPly g.current m) (ok : Secure g (.play m)) : Secure h (.play m) :=
  fun win ↦ ok ((v.symm.play m).mover (sh.play (v.1 ▸ leg)) (sg.play leg) win)

theorem optimal_of_best (best : ∀ g, Reachable g → Live g → Best g (s g)) :
    OptimalPolicy s := by
  have legal : ∀ c, IsLegalStrategy c s := fun _ g r _ l ↦ (best g r l).legal
  refine ⟨policy_of_choices legal (fun g hi ↦ (best g hi.1 hi.2.1).wins hi.2.2),?_⟩
  intro d start reach safe w b hw hb side
  obtain ⟨o,res⟩ := result_exists hw hb start reach
  refine ⟨o,res,?_⟩
  suffices ok : ∀ {g o}, ResultsIn w b g o → Reachable g → ¬WinsFrom d.other g →
      o ≠ .win d.other from ok res reach ((nonloss reach).mp safe)
  intro g o result
  induction result with
  | automatic terminal =>
    rintro _ no rfl
    exact no (win_of_terminal terminal)
  | claimDraw => exact fun _ _ ↦ by simp
  | @play g a _ eq hl _ ih =>
    intro rg no
    have rh := rg.play hl
    apply ih rh
    intro yes
    by_cases turn : g.current.turn = d
    · subst d
      have secure := (best g rg hl.live).saves no
      rw [←selected_eq rfl side,eq] at secure
      exact secure ((wins_iff _ rh).mp yes).1
    exact no (attack rg (Color.other_of_ne (Ne.symm turn)).symm hl yes)

theorem OptimalPolicy.step (policy : OptimalPolicy s) (reach : Reachable g)
    (safe : AvoidsFrom d g) (turn : g.current.turn = d) (leg : IsLegalAction g (.play m))
    (chosen : s g = .play m) : ¬WinsFrom d.other (g.play m) := by
  rintro ⟨t,ht,win⟩
  have play := policy.2 _ _ reach safe
  cases d with
  | white =>
    obtain ⟨o,res,ne⟩ := play s t (policy.1.1 _) ht rfl
    exact ne (res.unique (.play (by simp [selectedAction,turn,chosen]) leg
      (win s t (policy.1.1 _) ht rfl)))
  | black =>
    obtain ⟨o,res,ne⟩ := play t s ht (policy.1.1 _) rfl
    exact ne (res.unique (.play (by simp [selectedAction,turn,chosen]) leg
      (win t s ht (policy.1.1 _) rfl)))

end Chess.History
