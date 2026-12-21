module

public import ChessPerfectPlay.Chess5154.LongTrace

@[expose] public section

/-!
# Two escapes requiring incompatible histories

The only difference between the branches before the reset is
29.Kb1 or 29.Ka2. A short or long reversible segment
then leads to a White king on a1 checked by a knight on b3.
-/

namespace Chess.History.Escapes

open Line Exec

def common : List Ply := [
  move 3 1 3 3, move 7 6 7 5, move 2 0 7 5, move 4 6 4 4, move 7 5 6 6,
  move 4 4 3 3, move 3 0 3 3, move 7 7 7 1, move 3 3 0 6, move 7 1 7 0,
  move 0 6 1 6, move 7 0 6 0, move 1 6 2 7, move 6 0 6 1, move 2 7 1 7,
  move 0 7 0 1, move 0 0 0 1, move 6 1 5 1, move 0 1 0 6, move 5 7 6 6,
  move 0 6 2 6, move 3 6 3 4, move 2 6 5 6, move 3 4 3 3, move 1 0 2 2,
  move 3 3 3 2, move 4 0 3 0, move 6 7 4 6, move 3 0 2 0, move 4 6 2 5,
  move 1 7 1 5, move 2 5 0 4, move 2 0 1 0, move 6 6 7 5, move 1 0 0 0,
  move 7 5 2 0, move 2 2 3 4, move 3 7 3 5, move 3 4 4 6, move 3 5 6 5,
  move 1 5 6 5, move 5 1 4 1, move 5 0 7 2, move 4 1 4 6, move 7 2 3 6,
  move 4 6 3 6, move 5 6 3 6, move 4 7 5 7, move 6 5 3 5, move 5 7 6 7,
  move 3 5 6 5, move 6 7 7 7, move 2 1 2 3, move 0 4 2 3, move 3 6 5 6,
  move 2 3 0 4]

def toA := move 0 0 0 1
def toB := move 0 0 1 0
def drop := move 3 2 3 1
def repeatMove := move 1 2 0 4
def finish := move 5 6 5 7

def introMoves (k : Ply) := common ++ [k,drop]
def start (k : Ply) := run .initial (introMoves k)

def back (k : Ply) := if k = toA then move 0 1 0 0 else move 1 0 0 0

def small (k : Ply) : List Ply := [
  move 5 6 5 5, move 0 4 2 5, move 5 5 5 6, move 2 5 0 4, back k,
  move 0 4 1 2]

def large (k : Ply) : List Ply := [
  back k, move 0 4 2 5, move 0 0 1 0, move 2 5 0 4, move 1 0 0 0,
  move 0 4 2 5, move 0 0 0 1, move 2 5 0 4, move 0 1 0 0, move 0 4 2 5,
  move 6 5 3 5, move 7 7 6 7, move 5 6 5 5, move 6 7 7 6, move 5 5 5 4,
  move 7 6 7 7, move 5 4 5 6, move 2 5 0 4, move 3 5 3 4, move 0 4 2 5,
  move 3 4 2 4, move 2 5 0 4, move 2 4 3 4, move 0 4 2 5, move 3 4 3 5,
  move 2 5 0 4, move 3 5 3 4, move 0 4 2 5, move 3 4 3 5, move 2 5 0 4,
  move 3 5 4 5, move 0 4 2 5, move 4 5 4 6, move 2 5 0 4, move 4 6 4 5,
  move 0 4 2 5, move 4 5 4 6, move 2 5 0 4, move 4 6 4 5, move 0 4 2 5,
  move 4 5 4 6, move 2 5 0 4, move 4 6 3 6, move 0 4 2 5, move 3 6 3 2,
  move 2 5 0 4, move 3 2 3 6, move 0 4 2 5, move 3 6 3 2, move 2 5 0 4,
  move 3 2 3 6, move 0 4 2 5, move 3 6 3 2, move 2 5 0 4, move 3 2 4 2,
  move 0 4 2 5, move 4 2 4 1, move 2 5 0 4, move 4 1 4 2, move 0 4 2 5,
  move 4 2 4 1, move 2 5 0 4, move 4 1 4 2, move 0 4 2 5, move 4 2 4 1,
  move 2 5 0 4, move 4 1 5 1, move 0 4 2 5, move 5 1 5 2, move 2 5 0 4,
  move 5 2 5 1, move 0 4 2 5, move 5 1 5 2, move 2 5 0 4, move 5 2 5 1,
  move 0 4 2 5, move 5 1 5 2, move 2 5 0 4, move 5 2 6 2, move 0 4 2 5,
  move 6 2 6 4, move 2 5 0 4, move 6 4 6 2, move 0 4 2 5, move 6 2 6 4,
  move 2 5 0 4, move 6 4 6 2, move 0 4 2 5, move 6 2 6 4, move 2 5 0 4,
  move 6 4 6 3, move 0 4 2 5, move 6 3 6 2, move 2 5 0 4, move 6 2 6 5,
  move 0 4 1 2]

def game (k : Ply) (xs : Ply → List Ply) := run (start k) (xs k)

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option Elab.async false

theorem before : clean initialPosition (introMoves toA) = true ∧
    clean initialPosition (introMoves toB) = true := by decide +kernel

theorem shortA : through (start toA) (small toA) = true := by decide +kernel
theorem shortB : through (start toB) (small toB) = true := by decide +kernel
theorem longA : through (start toA) (large toA) = true := by decide +kernel
theorem longB : through (start toB) (large toB) = true := by decide +kernel

theorem sizes : common.length = 56 ∧ (small toA).length = 6 ∧ (large toA).length = 96 := by decide +kernel

end Chess.History.Escapes
