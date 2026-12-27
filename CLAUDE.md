*Changed once repo went public. Previous version referred to local files and the thesis text (see commit `6504f36`).*

# Instructions for Claude

- Before starting, read the project status and decisions, if a status file is given.
- Build with `make`. Every change must build before committing.
- `theories/` is the real development.
- Definitions must follow given written specification. If code and specification disagree, or a definition is not covered by it, stop and ask.
- No `Axiom` or `Admitted` in `theories/` unless marked `(* TODO: ... *)` and reported.
- `theories/Examples.v` comes last in `_RocqProject`. No file in `theories/` other than later example files may import it.
- Small commits with clear messages.
- Keep commit messages succinct: After the subject line at most 2–3 short lines on what changed and why. Don't list every lemma or repeat what the diff shows; details belong in the report. The fixed AI-usage paragraph ends every message.
