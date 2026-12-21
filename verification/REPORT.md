# Local verification

The standalone proof uses Lean v4.35.0 and Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The pinned dependencies
and verifier executable hashes are recorded in [environment.txt](environment.txt).

| Gate | Result |
| --- | --- |
| Clean warning-strict Solution build | [PASS](clean-build.txt) |
| Seven exact statement signatures and model fidelity | [PASS](fidelity.txt) |
| Transitive axiom audit | [PASS](axioms.txt) |
| Independent replay of the four witness histories | [PASS](witness-replay.txt) |
| Comparator (Lean, con-ron, NanoDa) | [PASS](comparator-final.txt) |

Comparator ran in explicit local-export mode on macOS, without its
Linux sandbox. Con-ron accepted 6,483 declarations. The command completed
successfully in 279.75 seconds. The final export and exact comparison
logs are linked above. The seven headline theorems depend only on
`propext`, `Classical.choice` and `Quot.sound`.

The independently replayed four histories use the literal move lists
exported from Lean. The four examples reach the stated critical boards
and cover the 72 Black reply branches following their two possible
White escapes. [Move lists](lean-witness-moves.txt).

## Review

A separate fresh-context GPT-6.3 Astra Extra High review returned
pass with editorial qualifications for the seven statements and proof
dependencies. The qualifications concerned wording in the prose and
metadata, and were corrected. The full reviewed inputs and report are
preserved in the local validation archive. The publication presentation
retains the reviewed Challenge, Solution, support modules, toolchain
and Comparator configuration byte-for-byte. Check their hashes using

```sh
shasum -a 256 -c verification/reviewed-proof.sha256
python3 scripts/check-fidelity.py
```

Original review input manifest SHA-256:
`f1f415626bb667268b8c718fd3365ddc79f26105ca4b977abc63e66b3f70c066`.
Independent review report SHA-256:
`5a745bbe9c64becfb1ff2e86e2fd805e20a05d87504ab1c45968fc88a731c187`.

The current repository page and metadata have been edited for public
presentation; the dated local build and Comparator logs concern the
unchanged proof sources. The initial public snapshot
`810181fb6cea9cd02c6f04cbe10e834b03c8daf9` passed
[hosted Palomar mechanical verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50702778040).
The author-review metadata revision requires its own exact-commit verification.
