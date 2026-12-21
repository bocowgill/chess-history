module

public import Solution
public meta import ChessPerfectPlay.Chess5154.EscapeLines
public meta import ChessPerfectPlay.Chess5154.BoundaryData

/-! Display the literal move lists used in the four lower-bound histories. -/

open Chess Chess.History

private def squareName (s : Square) : String :=
  String.ofList [Char.ofNat (97 + s.file.val), Char.ofNat (49 + s.rank.val)]

private def moveName (m : Ply) : String :=
  squareName m.src ++ squareName m.dst ++
    (match m.promotion with
     | none => ""
     | some .queen => "q"
     | some .rook => "r"
     | some .bishop => "b"
     | some .knight => "n"
     | some _ => "?")

private def showLine (xs : List Ply) : IO Unit :=
  IO.println (String.intercalate " " (xs.map moveName))

#eval showLine (Escapes.introMoves Escapes.toB ++ Escapes.large Escapes.toB)
#eval showLine (Escapes.introMoves Escapes.toA ++ Escapes.large Escapes.toA)
#eval showLine (Boundary.first Boundary.close ++ Boundary.segment Boundary.close)
#eval showLine (Boundary.first Boundary.far ++ Boundary.segment Boundary.far)
