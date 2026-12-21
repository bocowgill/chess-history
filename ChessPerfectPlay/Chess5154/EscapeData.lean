module

public import ChessPerfectPlay.Chess5154.EscapeLines

@[expose] public section

/-!
# Kernel tests for the two king escapes

Use the complete move generator to cover every defense. Compute
prior occurrences separately in each of four actual games.
-/

namespace Chess.History.Escapes

open Exec Line

def safe (g : Game) : Bool :=
  decide (g.current.halfmoveClock < 100 ∧ (earlier g).count (stamp g.current) < 2)

def noClaim (g : Game) : Bool :=
  safe g && (moves g.current).all fun a ↦ safe (step g a)

def answer (p : Position) : Bool :=
  legal p repeatMove && (moves p).all fun a ↦
    let q := play p a
    legal q finish && mate (play q finish)

def position (p : Position) (good bad : Ply) : Bool :=
  decide (p.turn = .white) && decide (moves p = [good,bad] ∨ moves p = [bad,good]) &&
    answer (play p good) && answer (play p bad)

def claims (g : Game) (good bad : Ply) : Bool :=
  let last := step (step g bad) repeatMove
  noClaim g && noClaim (step g good) && below (step g bad) &&
    decide (2 ≤ (earlier last).count (stamp last.current))

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem sameS : (game toA small).current = (game toB small).current := by
  apply Pack.injective
  decide +kernel

theorem sameL : (game toA large).current = (game toB large).current := by
  apply Pack.injective
  decide +kernel

theorem tailS : (game toA small).previous.take 1 = (game toB small).previous.take 1 := by
  apply List.map_injective_iff.mpr Pack.injective
  decide +kernel

theorem tailL : (game toA large).previous.take 95 = (game toB large).previous.take 95 := by
  apply List.map_injective_iff.mpr Pack.injective
  decide +kernel

theorem lengths :
    (game toA small).previous.length = 64 ∧ (game toB small).previous.length = 64 ∧
    (game toA large).previous.length = 154 ∧ (game toB large).previous.length = 154 ∧
    (game toA small).current.halfmoveClock = 6 ∧
    (game toA large).current.halfmoveClock = 96 := by decide +kernel

theorem twoS : position (game toA small).current toB toA = true := by decide +kernel
theorem twoL : position (game toA large).current toB toA = true := by decide +kernel

theorem sa : claims (game toA small) toB toA = true := by decide +kernel
theorem sb : claims (game toB small) toA toB = true := by decide +kernel
theorem la : claims (game toA large) toB toA = true := by decide +kernel
theorem lb : claims (game toB large) toA toB = true := by decide +kernel

end Chess.History.Escapes
