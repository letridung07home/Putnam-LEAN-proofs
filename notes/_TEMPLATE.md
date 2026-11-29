# Putnam <year> — <A1 ... B6>

## Metadata

- Status: `draft` | `proved` | `blocked`
- Lean toolchain: `v4.36.0`
- Mathlib rev: `6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9`
- Lean file: `Putnam/Y<year>/<label>.lean`
- Statement: `statements/Y<year>/<label>.md`

## Problem statement

> Paste or summarize the statement (the full text lives in `statements/`).

## Formalization choices

- Domain / type choices:
- Definitions introduced:
- Interpretation decisions:

## Proof plan

- High-level argument, broken into steps.

## Attempt log

### YYYY-MM-DD — attempt 1

- Goal:
- Tools and commands used:
- Result:
- What was learned:

## Scripts / snippets

Copy the useful commands and snippets here as code blocks — e.g. `#check` /
`#eval` probes, `#print axioms`, build commands. Do **not** point to paths under
`drafts/`: those files are gitignored and local-only, so they will not exist for
other readers. This note must stand on its own.

## Dead ends

- Approaches that failed and why.

## Verification

- `lake build` — whole collection
- `lake build +Putnam.Y<year>.<label>` — single problem
- `#print axioms putnam_<year>_<label>`
