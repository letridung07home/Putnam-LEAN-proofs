# Putnam-LEAN-proofs

Lean 4 formalizations and verified proofs of Putnam competition problems.

## Quick start

The project pins Lean `v4.36.0` (see `lean-toolchain`) and a compatible mathlib
revision (see `lakefile.toml`).

```sh
lake update
lake exe cache get
lake build            # compiles every module under Putnam/
```

To compile a single problem: `lake build +Putnam.Y2024.A1`.

## Repository layout

| Path | Purpose |
| --- | --- |
| `Putnam/Y<year>/<label>.lean` | One compiled Lean proof per problem (`A1`–`A6`, `B1`–`B6`) |
| `Putnam/Common.lean` | Shared imports and helper definitions |
| `Putnam/All.lean` | Imports all proofs; the default build target |
| `statements/Y<year>/<label>.md` | Exact problem statement and source link |
| `notes/Y<year>/<label>.md` | AI working journal: thoughts, tool uses, scripts, attempts |
| `drafts/` | Local scratch space; gitignored, never committed |
| `templates/` | Skeletons for new proofs and notes |
| `AGENTS.md` | Conventions and workflow for AI contributors |
| `PROGRESS.md` | Year-by-year, per-problem status matrix |

Problem statements are sourced from
[Kiran Kedlaya's Putnam archive](https://kskedlaya.org/putnam-archive/),
which covers 1985 onward. Each theorem is named `putnam_<year>_<label>` inside
namespace `Putnam.Y<year>.<label>`.

## Progress

Summary of the matrix in [PROGRESS.md](PROGRESS.md). A proof counts as proved
only when it compiles without `sorry`/`admit` and is imported by
`Putnam/All.lean`.

| Proved | In progress | Blocked | Not started |
| ---: | ---: | ---: | ---: |
| 28 | 0 | 0 | 464 |

See `AGENTS.md` before contributing.
