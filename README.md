# 2-edge-connected

Research on sub-two approximation guarantees for weighted 2-edge-connected spanning
subgraphs, initialized from the user's October 2026 working note.

The original LaTeX file is preserved in `notes/2ECSS_Special_Cases_Proofs.tex`.
`notes/source-provenance.json` records its exact hash and import date. The claim ledger
indexes 14 statements and their main dependencies; the six reported special cases are
summarized in `state.md`. **Agent-audited candidates still require human mathematical review.**
The general case x_e in [0,1/2] union {1} remains an open objective in this project.

## Start here

- `problem.md`: definitions, scope, and research objective.
- `state.md`: source-reported guarantees, uncovered regime, completed-round findings and next priorities.
- `claims/ledger.json`: stable claim IDs, source labels/lines, and audit status.
- `tasks/`: eight bounded research assignments.
- `runs/latest-handoff.json`: active automatic handoff pointer (local research history).
- `handoffs/latest.json`: tracked starting snapshot, used before an automatic handoff exists.
- `experiments/`: exact helpers for tiny multigraphs, using original edge IDs.
- `AGENTS.md`: mathematical conventions and reporting rules.

## Run with your ChatGPT login

Requirements: Python 3.11+, Git, Codex CLI, and a saved ChatGPT login. Research execution
runs locally through the sibling `tcs-harness` repository; GitHub Actions only runs
ordinary offline checks. No API keys or Codex authentication files belong in GitHub.

Clone the two repositories next to each other. This project pins the exact harness
commit in `harness-version.txt`; check out that commit in the harness repository.
If the scaffold pull requests have not been merged, use the scaffold research branch
first. The prepared local checkouts are already on those branches.

```sh
git clone git@github.com:luvogl/tcs-harness.git
git clone git@github.com:luvogl/2-edge-connected.git
```

From a regular Terminal window in this research repository, check the setup and preview
the round:

```sh
python3 tools/harness.py doctor
python3 tools/harness.py run --dry-run
```

Neither check consumes model usage. `doctor` verifies saved ChatGPT authentication and
tests local command execution by reading and writing a temporary probe. A dry run only
previews the plan. To start **one real research round** after `doctor` passes:

```sh
python3 tools/harness.py run
```

This consumes your ChatGPT/Codex subscription allowance. The launcher checks the pinned
harness commit. Override the sibling location with `TCS_HARNESS_PATH` if needed.
Commit your project inputs before running; workers receive independent copies of that
commit. No installation or OpenAI API account is needed.

`harness.toml` configures eight parallel researchers with a shared message board:

1. Audit the two-edge-cut pruning foundation.
2. Search bounded exact instances for cheap-tree obstructions in a small-unit-cost family.
3. Investigate unit-edge bridges and one possible residual-structure lemma.
4. Audit spanning-tree, matroid-intersection, and parity prerequisites.
5. Audit the capacitated two-arborescence ingredient.
6. Investigate repair of branching unit-edge structures.
7. Study unit bridges relying on external fractional coverage.
8. Challenge peer claims with exact counterexamples and proof audits.

They share findings and targeted questions during exploration. One discussion pass then
selects agents who own unresolved requests or whose claims depend on changed findings.
Selected agents receive relevant latest reports and an index to wider evidence; idle
follow-ups are skipped. A fresh verifier checks the evidence before the coordinator synthesizes it.

Each job has a 30-minute timeout. A complete round starts at most **18 Codex jobs**
(8 initial, up to 8 targeted discussion jobs, verifier, coordinator), with at most eight simultaneous jobs.
The configured model is `gpt-6.1-sol` with `xhigh` (extra-high) reasoning throughout.
You can choose other explicit settings your ChatGPT account supports. Usage/login errors
and reports marked `infrastructure_blocked` stop the round; there is no API fallback or
automatic retry.

On macOS, `sandbox-exec: sandbox_apply: Operation not permitted` means local command
execution could not start. This occurred when launching the harness inside a Codex
agent's restricted command environment. Run `doctor` and then `run` from a regular
Terminal window, keeping `workspace-write` protections enabled. The startup check now
stops before any model jobs when this happens. Start a new round after changing harness
code; the earlier attempt produced no substantive research and should not be reused.

The launcher prints a run ID immediately. From a second Terminal window, follow messages:

```sh
python3 tools/harness.py board --run-id RUN_ID --follow
python3 tools/harness.py board --run-id RUN_ID --agent branching-repair
```

The board is also saved as `runs/RUN_ID/board/board.md`. Posts are attributed and threaded,
with copied evidence and hashes. Agents read between work steps; messages do not interrupt
inference. Each job can post up to 30 messages. Corrections are replies, and failed-attempt
messages remain provisional. Only the controller writes shared history; agents keep their
own checkouts. Set `discussion_rounds = 0` to omit follow-up jobs and reduce a round to 10
jobs. Review the dry run before launching. Model-free reproduction is separately bounded to
16 checks and 300 seconds total, using Codex workspace execution protections.

Reports appear in `runs/<run-id>/summary.md` and the adjacent JSON files. Raw logs,
patches, and isolated worker checkouts stay under ignored `.runtime/`. The harness
does not automatically change the source note, claim ledger, or research state.

Inspect progress or explicitly retry an interrupted round:

```sh
python3 tools/harness.py status --run-id RUN_ID
python3 tools/harness.py run --resume RUN_ID
```

Resume requires unchanged project inputs/base commit and harness code; already valid
reports in intact stages are reused. If one communicating peer must retry, the whole
stage and its dependents rerun. Each new round freezes its input handoff, and resume keeps
that exact context even after another round finishes. Inspect the verifier and evidence
before explicitly promoting findings into the tracked state or ledger.
Record failed approaches and unresolved gaps as carefully as successful arguments.

## Prior evidence and verification

`automatic_handoff = true` is enabled. A successful round exports its complete evidence
and writes `runs/RUN_ID/handoff.json`, including coordinator findings, exact assumptions,
refuted routes, next questions, and the verifier's coverage/gaps. The controller marks it
**human_review_pending**, verifies its hashes, then atomically activates it through
`runs/latest-handoff.json`. The next ordinary `run` command uses it automatically.
No model call or Git commit is needed for this transfer. Source, state and ledger stay
unchanged, and O01 remains open until a reviewed result establishes otherwise.

The November 4 round `20261104T121124Z-19dbe9ad` is the initial automatic handoff for
this upgrade. The tracked `handoffs/latest.json` preserves November 3 as a starting
snapshot only. Workers receive the selected current handoff in `.harness-input/` so
later rounds can move past completed targets within their assigned research areas.

Generated handoffs and evidence bundles are local and are not pushed to GitHub. To move
machines, restore `runs/latest-handoff.json`, its referenced run's `handoff.json` and
`bundle/` at the same relative paths; retain earlier bundles for older provenance.
Doctor/run verify the selected bundle. A Git clone alone does not supply this history.

Questions now have owners and open/answered/resolved states; only the requester closes
an objection with an independent reply. Read acknowledgments, duplicate-post suppression,
versioned claims and stale-dependency flags are recorded by the controller. The verifier
must report proof/source/certificate/enumeration coverage for every latest claim, with
explicit gaps for checks it did not perform. Script success is separate from proof review.

```sh
python3 tools/harness.py progress --run-id RUN_ID
python3 tools/harness.py handoff --run-id RUN_ID  # offline backfill or publication retry
```

If export or activation fails, research jobs stay completed and the previous active
handoff is preserved. The command above retries publication without repeating research;
a new launch also recovers a completed round interrupted before handoff publication.
Failed or unfinished research is never activated. An older resumed round cannot replace
a newer handoff. Keep automatic findings pending review; tracked state changes remain
an explicit integration step. Start a new round after this harness upgrade; the existing
completed round can be handed off without resuming it under changed code.

## Offline checks

```sh
python3 tools/check_project.py
python3 -m unittest discover -s tests -v
```

These check source preservation, claim dependencies/labels, configuration inputs,
and the tiny exact-graph helpers. They use no Codex inference and do not certify theorems.
