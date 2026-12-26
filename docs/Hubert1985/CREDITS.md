# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper.
- Formalization: Claude Code in the VS Code extension, version 2.1.358, one session, with the model Claude
  Opus 5.6 (`claude-opus-5-6`) for the main session and the sub-agents that checked its work. One sub-agent that
  read web pages used Claude Haiku 5.5 (`claude-haiku-5-5`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.3.
- Review: no person has reviewed the proofs. Sub-agents independent of the writer (Claude Opus 5.6)
  checked the statements, the proofs, the findings and the report against the pages of the paper, and the
  report's account of the literature against the sources.

## First formalization (2026-12-26)

How it was made:

- The main session read the pages of the paper as images, since it exists only as a scan, wrote the inventory of
  its claims, the definitions and the statements, and proved them. It tested the claims that looked doubtful by
  enumeration on small partitions before stating them.
- An independent sub-agent checked the statements against the paper. It found no false statement, and asked for
  weaker conditions, for the bounds and the probabilities of Section 4.2 in the Challenge, and for
  corrections of docstrings. The main session made them.
- A second sub-agent recomputed the formulas of the paper for all class sizes of up to seven objects, checked the
  findings, listed further misprints, and searched the literature. It narrowed the findings E2 and E3.
- A third sub-agent checked the report, the README and the metadata against the paper, the Lean statements and the
  literature. It found a false sentence on the index with the exact maximum, claims stated more strongly than
  their evidence, and errors in the account of later work. A fourth compared the proofs with the arguments of the
  paper. It found no proof that replaces an argument of the paper, and claims that the routes marked as derived
  by the paper although it states them without an argument. The main session corrected both.
- The main session ran the audit of the axioms, the route check, Comparator, and Palomar's checks of the metadata
  and of the sources, and wrote the documents.

Figures, from the start, 2026-12-26 06:55 (UTC−08:00), to the commit that completes [`REPORT.md`](REPORT.md),
2026-12-26 08:15 (UTC−08:00), from the session transcript:

- elapsed time: 1.32 h;
- sub-agents: 6, at most 3 running at once, 0.7 h of work in all. One of the six did not work on this
  repository;
- sub-agents: 315 tool calls; tokens: 0.23M output, 1.59M input, 11M cache reads;
- main session: 309 tool calls; tokens: 0.46M output, 1.61M input, 42M cache reads;
- model calls: `claude-opus-5-6`, 186 by the main session and 70 by the sub-agents; `claude-haiku-5-5`, 4 by
  the sub-agent that read web pages.
