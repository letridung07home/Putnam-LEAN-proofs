# Contributor instructions

This repository contains Lean 4 formalizations of Putnam competition problems.
AI agents do most of the work here, so follow these conventions exactly.
For the reasoning behind these choices, see `CONTEXT.md`.

## Layout

- `Putnam/Y<year>/<label>.lean` — one compiled Lean file per problem.
  Example: `Putnam/Y2024/A1.lean`, labels are `A1`–`A6` and `B1`–`B6`
  (older years may have different counts; use the labels that actually existed).
- `Putnam/Common.lean` — shared imports and general-purpose helpers.
- `Putnam/All.lean` — imports every finished proof. Only modules imported here
  (directly or transitively) are compiled by `lake build`, so keep this list complete.
- `statements/Y<year>/<label>.md` — the exact problem statement plus its source.
- `notes/Y<year>/<label>.md` — the agent's working journal for that problem.
- `drafts/` — local scratch files. Gitignored; never commit anything here.
- `templates/` — skeletons for new problem and note files. Not compiled.

## Toolchain

- `lean-toolchain` pins Lean to `v4.36.0`.
- `lakefile.toml` pins mathlib to rev `6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9`.
- Do not update either pin without an explicit request.

Setup and verification:

```sh
lake update
lake exe cache get
lake build                    # compiles the whole Putnam library
lake build +Putnam.Y2024.A1   # compile a single problem module
```

## Naming

- Namespace: `Putnam.Y2024.A1`
- Main theorem: `putnam_2024_a1`
- Helper theorems: `putnam_2024_a1_aux1`, etc.
- The Lean file must open with a comment block containing the problem statement
  and its source, so the theorem is self-documenting.
- Start problem files with `import Putnam.Common` (as in `templates/problem.lean`).
  Do **not** add `module` at the top of a problem file: it changes import
  semantics so Mathlib's tactics and instances are not inherited.

## Proof style

- Prefer existing mathlib lemmas and tactics. Before writing a local lemma, try
  `#check`, `#find`, `exact?`, `apply?`, or library search, and try standard tactics
  (`nlinarith`, `linarith`, `ring_nf`, `norm_num`, `positivity`, `omega`,
  `field_simp`, `gcongr`, `aesop`) first.
- Putnam problems are undergraduate-level and mathlib covers nearly all the
  needed background. New definitions should be limited to the problem's own
  objects, plus a few small helpers named `putnam_<year>_<label>_aux*`.
- If a proof file grows unusually large, stop and look for a simpler argument
  or a missing mathlib lemma instead of accumulating boilerplate. The exploratory
  mess belongs in `notes/`, not in `Putnam/`.

## Problem statements

Use the statement the user supplies; only go online if none was supplied.

- If the user pastes the statement (plain text with LaTeX math is preferred),
  use it verbatim. Do **not** fetch it from the web.
  In `Source:`, write `Provided by user`.
- If the user supplies an image or scan, first transcribe it to plain-text LaTeX
  and show the transcription to the user for confirmation **before** writing any
  Lean. Keep the image in `drafts/` as a cross-check.
- Only if the user supplied no statement at all, fetch it from
  https://kskedlaya.org/putnam-archive/ and record the exact source URL.
- Never paraphrase the statement. Subtle symbols (`≤` vs `<`, `∀` vs `∃`,
  domains, exponents) must be preserved exactly.

## Workflow for solving a problem

1. Copy `templates/problem.lean` to `Putnam/Y<year>/<label>.lean` and
   `statements/_TEMPLATE.md` to `statements/Y<year>/<label>.md`.
2. Write the exact problem statement into the statement file, following the
   rules in "Problem statements" above.
3. Copy `notes/_TEMPLATE.md` to `notes/Y<year>/<label>.md` and record the
   formalization choices and proof plan **before** writing the proof.
4. Experiment in `drafts/` (not committed). Log every significant attempt in
   the note: what was tried, which tools/commands were used, what failed, and why.
   The note must stand on its own: copy important commands and snippets inline
   into "Scripts / snippets" rather than pointing to paths under `drafts/`,
   which are local-only and will not exist for other readers.
5. When a proof compiles, move the final code into `Putnam/Y<year>/<label>.lean`.
6. Add `import Putnam.Y<year>.<label>` to `Putnam/All.lean`.
7. Verify with `lake build` and `#print axioms putnam_<year>_<label>`; record
   the commands and results in the note.
8. Update the matrix in `PROGRESS.md` and the summary counts in `README.md`.

## Hard rules

- Never commit `sorry` or `admit` in a proof file: `warningAsError = true` in
  `lakefile.toml` turns Lean's "declaration uses `sorry`" warning into a build error.
- Review axioms with `#print axioms` and record the output in the note; keep only
  the expected ones (`Classical.choice`, `propext`, `Quot.sound`, etc.).
- Never commit files under `drafts/`.
- Every `.lean` file under `Putnam/` must be imported by `Putnam/All.lean`; CI
  checks this so no module can hide from the build.
- Every problem must have both a statement file and a note file.
- Keep the note honest and chronological; it is the record of the work, including
  failed approaches and tool usage.
- Notes must be self-contained: never rely on paths under `drafts/` (which are
  gitignored and local-only). Put useful code, commands, and probe snippets
  directly in the note.
