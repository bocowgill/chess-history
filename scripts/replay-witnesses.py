#!/usr/bin/env python3
"""Independent executable control of the four supplied PGN witnesses.

Use python-chess 1.11.2. The Lean proofs, including legal move completeness,
are the mathematical evidence. This script checks the PGN representation
with an independent library and the frozen model's claim condition.
"""
from collections import Counter
from pathlib import Path
import argparse
import chess
import chess.pgn

PGN = Path(__file__).resolve().parents[1] / "witnesses" / "history.pgn"


def full_position(board):
    # FEN with the raw en passant field, flags, side and halfmove clock.
    # Fullmove number is not part of the Lean Position.
    return tuple(board.fen(en_passant="fen").split()[:5])


def repetition_key(board):
    return tuple(board.fen(en_passant="legal").split()[:4])


def prior_keys(board):
    cursor = board.copy(stack=True)
    counts = Counter()
    while True:
        counts[repetition_key(cursor)] += 1
        if not cursor.move_stack:
            return counts
        cursor.pop()


def claim(board):
    counts = prior_keys(board)
    if counts[repetition_key(board)] >= 3 or board.halfmove_clock >= 100:
        return True
    for move in list(board.legal_moves):
        board.push(move)
        available = counts[repetition_key(board)] >= 2 or board.halfmove_clock >= 100
        board.pop()
        if available:
            return True
    return False


def snapshots(board):
    cursor = board.copy(stack=True)
    values = [full_position(cursor)]
    while cursor.move_stack:
        cursor.pop()
        values.append(full_position(cursor))
    return values


def check_reply_mate(board):
    replies = list(board.legal_moves)
    assert replies
    for reply in replies:
        board.push(reply)
        mate = board.parse_san("Rf8#")
        assert mate in board.legal_moves
        board.push(mate)
        assert board.is_checkmate()
        board.pop()
        board.pop()
    return len(replies)


def check_live(board):
    assert board.is_valid()
    assert not board.is_game_over(claim_draw=False)
    assert prior_keys(board)[repetition_key(board)] < 5
    assert board.halfmove_clock < 150


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-moves", type=Path, help="output of lake env lean scripts/WitnessMoves.lean")
    args = parser.parse_args()
    assert chess.__version__ == "1.11.2"
    with PGN.open() as handle:
        games = []
        while (game := chess.pgn.read_game(handle)) is not None:
            assert not game.errors
            games.append(game)
    assert len(games) == 4
    if args.lean_moves is not None:
        lean_lines = [line.split() for line in args.lean_moves.read_text().splitlines() if line.strip()]
        assert len(lean_lines) == 4
        for i, (game, line) in enumerate(zip(games, lean_lines)):
            entry = (154, 154, 160, 160)[i]
            actual = [move.uci() for move in game.mainline_moves()][:entry]
            assert actual == line, (i + 1, "PGN differs from Lean fixture")
        print("PASS: all four PGN prefixes equal the move lists emitted by Lean")
    roots = []
    for i, game in enumerate(games):
        board = game.board()
        entry = (154, 154, 160, 160)[i]
        for move in game.mainline_moves():
            check_live(board)
            assert move in board.legal_moves
            board.push(move)
            if len(board.move_stack) == entry:
                roots.append(board.copy(stack=True))
        # This explicit legal mate continuation excludes deadness of
        # every earlier prefix independently of insufficient-material tests.
        assert board.is_checkmate() and board.turn == chess.BLACK
    for i, board in enumerate(roots):
        check_live(board)
        assert board.halfmove_clock == (96 if i < 2 else 97)
        assert sorted(board.san(move) for move in board.legal_moves) == ["Ka2", "Kb1"]
        assert claim(board) == (i >= 2)
        assert claim(board) == board.can_claim_draw()
        claims = ((False, True), (True, False), (True, True), (False, True))[i]
        for j, san in enumerate(("Ka2", "Kb1")):
            child = board.copy(stack=True)
            child.push_san(san)
            check_live(child)
            assert claim(child) == claims[j] == child.can_claim_draw()
            if claims[j] and i < 2:
                assert prior_keys(child)[repetition_key(child)] < 3
                child.push_san("Na5")
                assert prior_keys(child)[repetition_key(child)] >= 3
                child.pop()
            print(f"case {i+1}, {san}: claim={claim(child)}, "
                  f"all {check_reply_mate(child)} legal replies allow Rf8#")
    for a, b, n in ((roots[0], roots[1], 95), (roots[2], roots[3], 96)):
        assert len(a.move_stack) == len(b.move_stack)
        av, bv = snapshots(a), snapshots(b)
        assert av[:n+1] == bv[:n+1] and av[n+1] != bv[n+1]
        assert claim(a) == claim(b)
        print(f"equal current + exactly {n} predecessors, equal length and claim bit")
    a, b = roots[2].copy(stack=True), roots[3].copy(stack=True)
    a.push_san("Ka2")
    b.push_san("Ka2")
    assert a.halfmove_clock == b.halfmove_clock == 98
    assert snapshots(a)[:98] == snapshots(b)[:98]
    assert snapshots(a)[98] != snapshots(b)[98]
    assert claim(a) and not claim(b)
    assert prior_keys(a)[repetition_key(a)] >= 3
    print("after Ka2: equal current + 97 previous positions, different claim availability")
    print("PASS: all four complete main lines reach mate without automatic outcomes in their prefixes")


if __name__ == "__main__":
    main()
