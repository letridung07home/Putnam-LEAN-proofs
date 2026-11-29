# Context and decisions

A record of the choices made while setting up this repository, so future agents
don't relitigate settled questions. `AGENTS.md` has the binding operational rules;
this file explains *why* things are the way they are.

## Purpose

- Store Lean 4 proofs of Putnam mathematics problems across all years.
- AI agents do most of the solving and Lean writing.

## Repository shape

- Standard Lean/Lake project: `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`.
- `Putnam/` holds only compiled Lean source; one file per problem.
- `statements/` holds the original problem statements (plain text with LaTeX math).
- `notes/` holds each AI agent's working journal: thoughts, tool uses, scripts,
  attempts, dead ends, verification.
- `templates/` holds copy-paste skeletons; kept outside `Putnam/` so they are not
  compiled (they contain placeholder names and `sorry`).
- `drafts/` is local scratch space, gitignored and never committed. Notes must
  therefore be self-contained: useful commands and snippets are copied inline
  into the note's "Scripts / snippets" section rather than referenced by draft
  file path. This was added after the first problem's note referenced local draft
  files that would not exist for other readers.
- `README.md` is the overview and progress summary; `PROGRESS.md` is the detailed
  per-problem matrix.
- No `scripts/` directory: it was considered and dropped as unnecessary automation.
  An AI agent can create the few required files itself by following `AGENTS.md`.

## Naming

- Year folders use `Y<year>` (e.g. `Y2024`), not `Year2024` or `2024`.
- Namespace: `Putnam.Y2024.A1`; main theorem: `putnam_2024_a1`.
- Older years can have different problem counts; use the labels that actually
  existed rather than forcing them into A1–B6.

## Proof style

- Prefer existing mathlib lemmas and tactics over local re-derivations; search
  mathlib (`#check`, `#find`, `exact?`, `apply?`, library search) before writing a
  helper lemma. Reason: Putnam problems are undergraduate-level and mathlib
  covers nearly all the required background. Unlike research-level RH/FLT
  formalizations, no large body of new definitions should be needed here.
- New declarations should be limited to the problem's own objects and a few small
  `*_aux*` helpers; unusually large proof files are a signal to simplify.
- Problem files start with `import Putnam.Common` and must not use the `module`
  command: in this setup `module` changes import semantics so Mathlib's tactics
  and instances are not inherited through `Putnam.Common`. The template reflects
  this; `Putnam/Common.lean` itself keeps `module` to silence mathlib's warning.

## Toolchain

- Lean pinned to `v4.36.0` in `lean-toolchain`; mathlib pinned to rev
  `6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9` in `lakefile.toml`.
- Reason for the mathlib pin: master at setup time required `v4.37.0-rc1`,
  which conflicts with the installed 4.36.0 toolchain.
- `lake-manifest.json` is committed for reproducibility.

## Problem statements

- The user generally supplies statements by hand. When supplied, use them
  verbatim — do not go online. Plain text with LaTeX math is the preferred form.
- If a statement is supplied as an image/scan, transcribe it to LaTeX and get
  confirmation before writing any Lean; keep the image in `drafts/`.
- Only when no statement is supplied should the agent fetch it from
  https://kskedlaya.org/putnam-archive/ and record the URL.
- The archive covers 1985 onward; pre-1985 years need statements from the MAA
  compilations and are tracked in a separate section of `PROGRESS.md`.
- The README statement-source wording and the statement template's archive URL
  were intentionally left as-is: the user only takes problems from that source,
  so there is no practical difference.

## Build and CI

- `Putnam/All.lean` must import every proof module. Only modules reachable from
  this list are compiled by `lake build` — Lake's default library glob covers only
  the root module `Putnam`, not every file in the directory.
- `warningAsError = true` in `[leanOptions]`: Lean's "declaration uses `sorry`"
  warning (for `sorry` and `admit`) becomes a build error. This is intentional
  strictness — warnings in compiled modules are fatal.
- CI (`.github/workflows/ci.yml`) also checks that every `.lean` file under
  `Putnam/` is imported by `All.lean`, so an unimported file cannot hide a
  placeholder. This replaced an earlier text grep that false-positive on comments.
- Axioms are not blanket-banned: `#print axioms` legitimately lists
  `Classical.choice`, `propext`, `Quot.sound`, etc. Agents review and record the
  output in the problem's note.

## Progress tracking

- `PROGRESS.md`: matrix with rows 1985–2025 and columns A1–A6/B1–B6, plus a
  section for earlier years. Statuses: ✅ proved, 🔄 in progress, ⬜ not started,
  ⛔ blocked.
- `README.md` keeps a small summary table (proved / in progress / blocked /
  not started) linking to the matrix.

## Deferred / undecided

- No `LICENSE` file yet.
- No decision yet on exactly how to represent pre-1985 years (different problem
  counts and labels) beyond the placeholder section in `PROGRESS.md`.
- No work has started on any actual proof.
