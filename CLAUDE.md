# Instructions for Claude

- Before starting, read the project status and decisions: @../ba-thesis/STATUS.md
- Build with `make`. Every change must build before committing.
- `theories/` is the real development.
- The old prototype is kept locally only, outside this repo, at `../_old/ifgraphdata` (its `theories/*.v` and `test.v`). It is read-only reference: never edit it, never copy it wholesale into this repo, and never add it to `_RocqProject`.
- Definitions must follow the written definitions in the thesis (repo `ba-thesis`, Chapters 4–7). If code and text disagree, stop and ask.
- No `Admitted` in `theories/` unless marked `(* TODO: ... *)` and noted in `ba-thesis/STATUS.md`.
- `theories/Examples.v` comes last in `_RocqProject`. No file in `theories/` other than later example files may import it.
- Port lemmas from the old prototype one at a time, only when asked.
- Small commits with clear messages.
- Keep commit messages succinct: After the subject line at most 2–3 short lines on what changed and why. Don't list every lemma or repeat what the diff shows; details belong in the report. The fixed AI-usage paragraph still ends every message.
