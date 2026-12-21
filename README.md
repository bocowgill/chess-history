# Sharp history windows for optimal play and valuation in chess

How much of the previous game must a chess player see in order to play
optimally? Consider the full current position, including the halfmove clock,
castling rights and en passant target, together with the most recent $k$
previous full positions. The game is the standard-board chess model of Formal
Conjectures, with its abstract draw-claim action.

We prove the following exact minimum history lengths.

| Task | Position history | With draw-claim availability |
| --- | ---: | ---: |
| Preserve every attainable win | 96 | 96 |
| Play optimally, including saving draws | 98 | 96 |
| Determine the win/draw/loss value | 98 | 97 |

In particular, when the observer is given a bit recording draw-claim availability,
**96 previous positions suffice for optimal play, while 97 are necessary for
exact valuation.** A single legal policy works from every reachable history in
both seats. Supplying the length of the game as well does not improve the
winning-policy threshold of 96.

These are existence and necessity results for a fixed observation format.
The claim bit records the formal predicate `CanClaimDraw`. At a live game
it indicates whether the abstract draw-claim action is legal, including
when a legal announced move would satisfy a claim rule. The action need not
specify that move. Exact valuation compares live reachable histories. The
result does not determine the value of the standard initial position.

**An accompanying working paper is in preparation.** Codex was used to
formalize the results in Lean.

## Formal statement

[Challenge.lean](Challenge.lean) defines the chess model and states seven
declarations in `Chess.History`. [Solution.lean](Solution.lean) proves them
using the [history proof development](ChessPerfectPlay/Chess5154).

| Declaration | Exact threshold |
| --- | --- |
| `winning_memory` | 96, winning policy |
| `winning_claim_memory` | 96, winning policy with claim bit |
| `enriched_memory` | 96, winning policy with claim bit and game length |
| `optimal_plain` | 98, optimal policy |
| `optimal_informed` | 96, optimal policy with claim bit |
| `value_memory` | 98, value determination |
| `claim_value_memory` | 97, value determination with claim bit |

The chess rules follow the definitions in [Formal Conjectures PR #5216](https://github.com/google-deepmind/formal-conjectures/pull/5216).
The formalization includes optional claims and automatic draws, checkmate,
stalemate, and dead positions.

## Proof outline

1. Use a repetition key and a decreasing winning-tree rank to reduce
   history-dependent winning tests to a fixed set of relevant past repetitions.
2. Analyze the fifty-move boundary. Two compatible 96-position views can
   differ in a relevant predecessor at halfmove clock 97. The pieces, turn
   and rights determine the only possible obstructing repetition key,
   allowing a common winning move among all compatible winning histories.
3. Extend common choices to optimal play using claim availability and prove
   the sharp value-determination bounds by transferring the reduced winning
   tests.
4. Establish necessity through explicit reachable pairs of histories with
   identical observations and either incompatible winning actions or
   different continuation values.

See the [research note](research-note.md), [annotated games](witnesses/history.pgn)
and [interactive history demonstration](witnesses/history.html).
Related work and a literature assessment are documented in
[novelty-audit.md](novelty-audit.md).

## Local verification

Run from the project root with Elan installed.

```sh
lake exe cache get
lake --wfail build Solution
lake build Challenge
lake env lean scripts/Audit.lean
```

On Linux with Bubblewrap and unprivileged user namespaces, run
`scripts/verify-comparator.sh`. On macOS, run
`scripts/verify-comparator.sh --local-exports` from a trusted checkout.
The macOS command compares exports from separate local builds without the
Linux sandbox. Both commands run Lean Comparator with NanoDa and con-ron.
Challenge contains seven deliberate statement placeholders for Comparator.
The axiom allowlist is `propext`, `Quot.sound` and `Classical.choice`.

The clean build, exact declaration comparison and all three kernels
passed locally. See the [verification report](verification/REPORT.md).

The project uses Apache-2.0. See [LICENSE](LICENSE),
[NOTICE](NOTICE) and [formalization.yaml](formalization.yaml) for
attribution and provenance.
