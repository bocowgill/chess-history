module

public import ChessPerfectPlay.Chess5154.WaitingSide
public import ChessPerfectPlay.Chess5154.MemoryLower

@[expose] public section

/-!
# Sharp suffix length for winning all winnable continuations

If an otherwise winning move fails in one compatible history, choose
a win in that history. This second move works in all compatible winning
histories. The two potential obstructions would have the same key.
-/

namespace Chess.History

variable {g h u : Game} {a b : Ply} {n : ℕ}

theorem SameView.trans (v : SameView n g h) (w : SameView n h u) : SameView n g u :=
  ⟨v.1.trans w.1,v.2.trans w.2⟩

theorem Return.side (r : Return g a) :
    ∃ q, g.previous[95]? = some q ∧ SideEq g.current.turn (applyPly g.current a) q := by
  obtain ⟨p,m,hl,quiet,eq,edge⟩ := r.predecessor
  have other : p.turn ≠ g.current.turn := eq.2.1.trans_ne (Cover.apart _)
  exact ⟨_,edge,(side_eq _ eq.symm).trans (waiting hl quiet other).1⟩

theorem Return.unique (v : SameView 96 g h) (first : Return g a) (second : Return h b) :
    SamePosition (applyPly g.current a) (applyPly h.current b) := by
  obtain ⟨p,ep,ma⟩ := first.side
  obtain ⟨q,eq,mb⟩ := second.side
  have same := Option.some.inj (ep.symm.trans ((v.entry (i := 95) (by decide)).trans eq))
  subst q
  obtain ⟨wa,xa⟩ := waiting first.legal first.quiet (Ne.symm (Cover.apart _))
  obtain ⟨wb,xb⟩ := waiting second.legal second.quiet (Ne.symm (Cover.apart _))
  rw [v.1] at ma wa xa ⊢
  exact together (ma.trans mb.symm) (wa.symm.trans wb) rfl (xa.trans xb.symm)

theorem common96 : CommonMoves 96 := by
  intro g hg
  obtain ⟨a,ga⟩ := hg.move
  by_cases works : ∀ h, Opportunity h → SameView 96 g h → Good h a
  · exact ⟨a,works⟩
  push Not at works
  obtain ⟨h,hh,v,no⟩ := works
  have first := (obstruction hg.1 hh.1 hg.2.1 hh.2.1 v ga no).1
  obtain ⟨b,hb⟩ := hh.move
  refine ⟨b,?_⟩
  intro u hu w
  by_contra fail
  have view := v.symm.trans w
  obtain ⟨second,safe⟩ := obstruction hh.1 hu.1 hh.2.1 hu.2.1 view hb fail
  have eq := stamp_eq.mpr (Return.unique view first second)
  rw [←eq] at safe
  exact safe first.hit

/-- The current position includes its clock. This theorem concerns a
fixed-length suffix of full previous positions, not arbitrary encodings. -/
theorem winning_memory (k : ℕ) :
    (∃ s, UsesWindow k s ∧ WinningPolicy s) ↔ 96 ≤ k := by
  constructor
  · rintro ⟨s,uses,win⟩
    exact memory_lower win uses.enriched
  intro le
  obtain ⟨s,uses,win⟩ := policy_of_common common96
  exact ⟨s,fun g h v ↦ uses g h (v.mono le),win⟩

/-- Extra information about game length and the ability to claim a draw
does not improve this threshold. Only live reachable games are compared. -/
theorem enriched_memory (k : ℕ) :
    (∃ s, Enriched k s ∧ WinningPolicy s) ↔ 96 ≤ k := by
  constructor
  · rintro ⟨s,uses,win⟩
    exact memory_lower win uses
  intro le
  obtain ⟨s,uses,win⟩ := (winning_memory k).mpr le
  exact ⟨s,uses.enriched,win⟩

end Chess.History
