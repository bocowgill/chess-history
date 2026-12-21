# Sharp history windows for optimal play and valuation in chess

## Statement

Fix the chess game with optional threefold-repetition and fifty-move
claims and the automatic outcomes specified in `Challenge.lean`.
For a played game g, let Vₖ(g) be the pair consisting of its full
current position and the newest k previous full positions (or all
predecessors if fewer exist). Let C(g) be the truth value of `CanClaimDraw g`. At a live game this bit
indicates whether the abstract draw-claim action is legal, including
when an announced move would satisfy a claim condition.

A winning policy is a single legal strategy for both seats which wins
from every reachable continuation where its seat can force a win,
against every legal opposing strategy. An optimal policy also secures
nonloss at every continuation where nonloss is attainable. A policy
uses an observation if its action is constant on every class of games
with that observation. Valuation uses the equivalence of each color's
forced-win predicate at every pair of live reachable games with equal
observations. Determinacy and mutual exclusion of the two wins give the
usual three values.

**Theorem.** The exact minima for plain observations and observations
enriched by C are respectively 96 and 96 for winning policies, 98
and 96 for optimal policies, and 98 and 97 for valuation. Adding total
game length as well does not reduce the winning-policy minimum.

In particular, choosing one action which preserves the perfect-play
value can require strictly less history than determining which value
can be preserved. An optimizer can choose the same action at two
indistinguishable games of different value.

## Rules and the relevant past

A full position includes turn, rights, raw en passant target, and the
halfmove clock. A repetition key uses only legally relevant en passant
availability and omits the halfmove clock. The mark function in
`Stamp.lean` identifies exactly this equivalence. See the FIDE rules
(articles 9.2, 9.3 and 9.6) for the motivation. In the formal model a
claim is one action. It may be available either on the current position
or because some legal announced next ply would meet the rule. The
informed observer receives availability only. An implementation that
must actually announce the witness move would require a further
statement.

A pawn move or capture decreases a finite material-and-pawn-progress
potential. A nonreset move increments the halfmove clock. These facts
give termination of legal play subject to automatic outcomes. Let
B(g) be the repetition keys occurring at least twice in the strict
past. A reduced winning test can use (B(g)) as a fixed obstruction
set, checking a defender's current and announced-move claims, clocks
and automatic outcomes. The proof of the converse constructs a
defensive strategy for the actual game. For the forward implication
choose a winning continuation of minimum worst-case height at every
attack node. A repeated repetition key during such continuation
would permit a winning test at a previous, no-later clock with
strictly smaller height, a contradiction. This also handles hypothetical
announcements. Thus there is no need to update the old set with keys
seen during the winning continuation. The current automatic fivefold
condition is handled separately.

Any predecessor earlier than the last irreversible pawn move or
capture has larger potential than the present position. Its key
cannot interfere with future play. Consequently all relevant old keys
lie among the last h previous positions, where h is the present
halfmove clock. The exact transfer is formalized in `Continuation.lean`
and `Window.lean`. Related fixed-history reductions already appear
in the literature and in other Lean developments. See the novelty audit.

## Upper bounds for valuation

For a live game with h ≤ 97, a window of 97 contains all relevant
old keys. At h ≥ 98, a winning mover's test is independent of
the earlier history. To see the boundary, consider the defender after
a quiet move. At halfmove clock 99 or above a nonterminal defender
without a draw claim can have only clock-resetting replies. If the
defender position was a previously occurring repetition key, an earlier
move from that key without material loss must have existed. Its legal
image is a quiet option now, giving the defender a fifty-move claim.
At clock 98 the only possible new obstruction to the winning test is
a repetition hit at the defender position or one of its legal
announcements. Immediate mate is a separate terminal case.
The reset case has strictly smaller potential, so older keys cannot
block it.

This establishes history-independence for the late **mover's** win.
For an opposing win, a nonclaiming defender can play any legal move.
The child has one additional observed predecessor, so the mover test
can be applied there. If the defender cannot claim, its child cannot
be an automatic fifth occurrence. The result is `same_self` and
`evaluate` in `Evaluation.lean`. Informed valuation needs 97.
At clock 99 or above claim availability follows from the clock and
the existence of a nonreset legal move. Below that threshold, checking
current and announced repetitions requires at most 98 previous
positions. This proves `same_claim` and the plain bound 98.

## Why 96 suffice for an optimal informed policy

The subtle case has halfmove clock 97, with just one potentially
relevant predecessor missing from a window of 96.

Take two live reachable games with the same 96-view. Suppose a move
wins in the first game, but not the second. The move is legal in
both games, since legality depends on the current full position.
If it resets the clock, no key from before that move can obstruct
the winning continuation. If the child's clock is at least 99,
the late-clock transfer applies. If it is below 98 the relevant
past agrees. Thus failure must occur after a quiet move at clock
97 to a defender at clock 98. The only possibility is a repeated
key involving the one missing predecessor. The announced successor
has the opposite side to move from that predecessor, and so cannot
supply a different obstruction.

There can be only one dangerous immediate successor key for the
whole observation class. The missing predecessor and the oldest
visible position are consecutive across a quiet move by the side
opposite the present mover, hence the present mover's army and
rights at the missing position are determined by the oldest
visible position. After the contemplated quiet move the other army
and its rights are determined by the current position. The en
passant field is empty after a quiet move. These facts, including
the castling cases, determine the repetition key. This is the role
of `MissingKey.obstruction`, `WaitingSide.waiting` and
`WinningMemory.Return.unique`.

Choose a winning move in one winning game in the class. If it fails
in another winning game, choose a winning move in that second game.
If the new move fails in a third winning game, both failure keys
must be equal. But that key is already blocked in the second game,
where the new move is winning. Contradiction. One move therefore
works across all winning games in the observation class.

For the informed case this common winning move is safe at all
drawn games in the class as well: an opposing win after it would
transfer through the 97-view of the child. In a class with no
winning mover, claim if possible. If there is a drawn game but no
claim, choose a safe legal move there, and transfer safety through
the 97-view of the child. In a class containing exclusively losing
games any legal action suffices. Classically choose one action for
each observation. Induction on the actual finite result proves
the global winning and nonloss guarantees. See `common96`,
`Sufficient.common`, `Sufficient.policy` and `optimal_of_best`.
This proof also supplies a plain winning policy, using no claim bit.
The plain optimal upper bound follows from the 98-view determining
claim availability.

## Sharp lower bounds from reachable histories

The four PGN witnesses in `witnesses/history.pgn` exhibit identical
boards with two legal White moves. At the critical board White has
king a1, pawn b2, rook f7, queen g6. Black has king h8, knight b3,
bishop c1 and pawn d2. White is in check. White must play Ka2 or Kb1.
After either move, every legal Black board reply admits Rf8 mate,
including all underpromotions. Whether Black can claim before
playing a reply determines the win. White can decline an available
claim when seeking a win.

* At ply 154 with clock 96, two games share the current position,
  the 95 most recent predecessors, their full length and a false
  claim bit. One wins only with Ka2, the other only with Kb1.
  Under the wrong choice Black may announce Na5 and claim.
  These are the two long escape histories in `EscapeLines.lean`,
  `EscapeData.lean` and `Escape.lean`. They give the 96 lower
  bound even when length and the claim bit are supplied.
* At ply 160 with clock 97, two other games share the current
  position and 96 previous positions, and both have a present
  claim. In one game both board moves permit Black to claim,
  so the value is draw. In the other Ka2 wins for White. This
  proves that 96 predecessors and the claim bit fail to determine
  value, although Ka2 is an optimal decision in both.
* Play Ka2 in both latter games. On Black's turn at clock 98,
  the games have equal current positions and 97 predecessors.
  In one Black must claim to save the draw, while in the other
  the claim is illegal and all continuations lose. This gives
  both plain lower bounds of 98.

These are witnesses from actual legal histories from the ordinary
start; they are not arbitrary diagrams. The construction follows
a legal continuation to mate, establishing nondeadness of all
earlier positions. The verified history tests establish that no
automatic result interrupts any required prefix. The Lean
proofs quantify over all legal replies. The PGN illustrations
and independently replayed legal moves provide an additional
checkable presentation.

## Relation to prior work

The broad observation that a chess state can depend on its history
is well known. Kishimoto and Müller investigate graph-history
interaction in game search. Mehmet Mars Seven proved clock
monotonicity and a fresh-start elimination of repetition history.
Other Lean work by ElodinLaarz treats fixed-history value reductions
and positional strategies for individual input histories.
The distinction between information required for a policy and
information required for a value is familiar in state abstraction
for decision processes. The specific contribution of this development
is the matching integer thresholds for a fixed suffix observation
in the chess model and the strict gap in the informed case. See the
[novelty audit](novelty-audit.md) for source links, precise comparisons,
and the limitations of the literature search.

The result measures historical information in units of full positions.
It neither specifies the most compact encoding of history nor yields
a practical optimal chess algorithm. The choice proof is nonconstructive.
