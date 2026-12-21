module

public import ChessPerfectPlay.Chess5154.Escape

@[expose] public section

/-!
# A difference at clocks 97 and 98

Black moves from a5 to b3 or c6 just before White's last capture.
The knight returns immediately to a5. The next 96 plies are identical.
-/

namespace Chess.History.Boundary

open Line Exec Escapes

def beforeFork := common.take 46 ++ [
  move 5 6 4 6, move 4 7 5 7, move 6 5 3 5, move 5 7 6 7, move 3 5 6 5,
  move 6 7 7 7, move 2 1 2 3, move 0 4 2 3, move 0 0 0 1, move 2 3 0 4,
  move 4 6 4 0, move 3 6 5 6, move 4 0 5 0, move 3 2 3 1, move 5 0 5 4]
def close := move 0 4 1 2
def far := move 0 4 2 5
def first (k : Ply) := beforeFork ++ [k,move 5 4 5 6]
def base (k : Ply) := run .initial (first k)
def suffix : List Ply := [
  move 0 1 1 0, move 0 4 1 2, move 1 0 0 1, move 1 2 2 4,
  move 0 1 0 0, move 2 4 1 2, move 0 0 1 0, move 1 2 0 4, move 1 0 0 0,
  move 0 4 1 2, move 0 0 1 0, move 1 2 0 4, move 1 0 0 0, move 0 4 2 5,
  move 6 5 3 5, move 7 7 6 7, move 5 6 5 5, move 6 7 7 6, move 5 5 5 4,
  move 7 6 7 7, move 5 4 5 6, move 2 5 0 4, move 3 5 3 4, move 0 4 2 5,
  move 3 4 2 4, move 2 5 0 4, move 2 4 3 4, move 0 4 2 5, move 3 4 3 5,
  move 2 5 0 4, move 3 5 4 5, move 0 4 2 5, move 4 5 4 6, move 2 5 0 4,
  move 4 6 4 5, move 0 4 2 5, move 4 5 4 6, move 2 5 0 4, move 4 6 4 5,
  move 0 4 2 5, move 4 5 4 6, move 2 5 0 4, move 4 6 3 6, move 0 4 2 5,
  move 3 6 3 2, move 2 5 0 4, move 3 2 3 6, move 0 4 2 5, move 3 6 3 2,
  move 2 5 0 4, move 3 2 3 6, move 0 4 2 5, move 3 6 3 2, move 2 5 0 4,
  move 3 2 4 2, move 0 4 2 5, move 4 2 4 1, move 2 5 0 4, move 4 1 4 2,
  move 0 4 2 5, move 4 2 4 1, move 2 5 0 4, move 4 1 4 2, move 0 4 2 5,
  move 4 2 4 1, move 2 5 0 4, move 4 1 5 1, move 0 4 2 5, move 5 1 5 2,
  move 2 5 0 4, move 5 2 5 1, move 0 4 2 5, move 5 1 5 2, move 2 5 0 4,
  move 5 2 5 1, move 0 4 2 5, move 5 1 5 2, move 2 5 0 4, move 5 2 6 2,
  move 0 4 2 5, move 6 2 6 4, move 2 5 0 4, move 6 4 6 2, move 0 4 2 5,
  move 6 2 6 4, move 2 5 0 4, move 6 4 6 2, move 0 4 2 5, move 6 2 6 4,
  move 2 5 0 4, move 6 4 6 3, move 0 4 2 5, move 6 3 6 2, move 2 5 0 4,
  move 6 2 6 5, move 0 4 1 2]
def segment (k : Ply) := [⟨k.dst,⟨0,4⟩,none⟩] ++ suffix
def entry (k : Ply) := run (base k) (segment k)
def exit (k : Ply) := step (entry k) toA

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem first_ok : clean initialPosition (first close) = true ∧
    clean initialPosition (first far) = true := by decide +kernel

theorem past_close : through (base close) (segment close) = true := by decide +kernel
theorem past_far : through (base far) (segment far) = true := by decide +kernel

theorem same : (entry close).current = (entry far).current := by
  apply Pack.injective
  decide +kernel

theorem tail : (entry close).previous.take 96 = (entry far).previous.take 96 := by
  apply List.map_injective_iff.mpr Pack.injective
  decide +kernel

theorem lengths : (entry close).previous.length = 160 ∧ (entry far).previous.length = 160 ∧
    (entry close).current.halfmoveClock = 97 ∧
    (exit close).current.halfmoveClock = 98 := by decide +kernel

theorem shape : position (entry close).current toA toB = true := by decide +kernel

def count (g : Game) := (earlier g).count (stamp g.current)

theorem counts : count (entry close) = 2 ∧ count (entry far) = 2 ∧
    count (exit close) = 2 ∧ count (step (entry close) toB) = 2 ∧
    count (step (entry far) toB) = 2 := by decide +kernel

theorem low : below (exit close) = true ∧ below (exit far) = true ∧
    below (step (entry close) toB) = true ∧ below (step (entry far) toB) = true := by
  decide +kernel

theorem clear : noClaim (exit far) = true := by decide +kernel

end Chess.History.Boundary
