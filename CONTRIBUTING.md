# Contributing

XuGo is a kernel, a proof session, and a library of mathematics written
through that session. What a change has to satisfy is written down and
mostly held by tests; this page says where.

## The checks

### Daily development

Choose the checks by what changed. Run from the module root, one heavy
suite at a time. Keep the complete output and check each exit status.

**Adding mathematics.** Run `go generate ./library/...` when adding or
changing registrations, then
[record the changed proofs](library/integrity/proof-linking.md#family-certificate-files).
On the assembled tree, run **Integrity** once.

```sh
sh library/integrity/prooflink.sh check >integrity.out 2>&1
```

Integrity checks lint, statement identity, dependencies and generated
files. It also replays every proved member's committed certificate
through the kernel. A missing or stale certificate fails the run.
For a pure addition, this completes the corpus checks. Skip the
engine suite. Renaming a constant or restating a theorem can break goals
written as text in engine tests. Follow the
[verification contract](library/chapter_constitution.md#verification-contract)
for those changes.

**Changing the engine or kernel.** Start with the tests for the code
you changed. Use the relevant command below and include affected
callers. For a single test, narrow the run with `-run` while iterating.

```sh
# Kernel
go test -count=1 -v ./core >core-test.out 2>&1
# Engine and CLI
go test -count=1 -v -p 1 -timeout 180m ./engine/... >engine-test.out 2>&1
```

Run Integrity to check the corpus against the changed code. A saved
certificate can pass even if a Go proof no longer builds. Check
[affected proofs from source](library/integrity/proof-linking.md#ci-source-check)
when changing proof construction. For a kernel change or a change to
a path shared by all proofs, run the full source check on the assembled
tree. A mixed change also needs the updated family files.

### GitHub CI

On pushes to `master` and on pull requests, [CI](.github/workflows/ci.yml)
runs three jobs in parallel.

| Job | Coverage |
|---|---|
| Format, build, vet, generated code | Formatting, module files, build, vet, file modes and protobuf generation |
| Tests | Integrity including kernel replay of all committed proof certificates, then the Go packages outside `library/integrity/`, including engine and kernel |
| Source check | Regenerate every proof certificate from Go and verify it against the stored proof |

The `Tests` job runs its two steps serially to avoid CPU contention.
A failed Integrity check still fails the job, and the other packages
can report their results. On pull requests, Integrity compares names
and claim text against the target branch's base commit.

The independent `Source check` job uses the recorded CNF inputs to
build every proof. It regenerates each certificate in memory and checks
the roots and assumptions against the stored proof. Neither prooflink
command writes family files.

To reproduce the main CI stages locally, run one heavy suite at a time.

```sh
# Format, build, vet, generated code
gofmt -l .                  # prints nothing
go mod tidy -diff           # prints nothing
go build -p 1 -ldflags='-s -w' ./... && go vet ./...
git ls-files -s | awk '$1 != "100644"'   # prints nothing

# Tests
sh library/integrity/prooflink.sh check
go test -count=1 -p 1 -timeout 180m $(go list ./... | grep -v /library/integrity/)

# Source check
sh library/integrity/prooflink.sh source-check
```

Both [prooflink commands](library/integrity/proof-linking.md) register
the whole corpus. Integrity omits most proof bodies and releases each
group's caches before starting the next. Source check links proof bodies
in batches and gives each family a fresh process. A direct
`go test -count=1 -v ./library/integrity/...` also includes certificate
replay. It links all proofs and leaves source regeneration opt-in.

### Test conventions

A lint that reads the chapter syntax trees joins the
[chapter checks](library/integrity/gates/chapter_checks_test.go). Give
it a top-level test so it can run by name. A visit may share a package's
trees, scopes and source with other checks. Keep only findings, counts
and the names needed for cross-package lookups between visits. Check
whole-corpus totals when the walk finishes.

The corpus-wide typed-statement check is `TestServedStatementSurface` in
`library/integrity/gates`: every member's final served text must read back
as the same closed statement under its family's scope. The command's
`TestAddGoal_ReadsServedStatementTyped` checks the query-to-add-goal path
on a fixed set of input forms; it does not enumerate the corpus.

A few tests go further and assert that a live search closes inside its
time ceiling, or that a read returns inside a latency bound. Their
verdict depends on the machine: they pass on the one the ceilings were
measured on and fail on a slower one, with no defect in the code. Such a
test opens with `wallclock.SkipOnSlowMachine(t)` (`utils/wallclock`) and
is skipped where `XUGO_SLOW_MACHINE=1`. CI sets it only in the `Tests`
job. Run `git grep SkipOnSlowMachine` to list these tests.

A test red at its ceiling is first a question about the code — work
done twice, a cost the change added — and the answer is to remove it,
the ceiling and every check kept. What is left is a cost to weigh: a
raised ceiling is a decision the change states and its review accepts,
never a way to make a test pass, and a ceiling that stays in CI's run
holds on CI's runner, which is several times slower than a development
machine. A test joins the skipped ones only when, after that, it fails
on a slow machine and passes there with its ceilings raised and
nothing else changed.

The engine's emitted-code tests queue the scratch members produced by the
selected tests. After their assertions pass, `TestMain` compiles them, each
in a scratch package of its own, and replays them in one process, each
member under a frontier the other queued members have no part in. The
registry holds one entry to a statement, so two queued members that state
one statement are replayed by processes apart. A compile or replay failure
fails the package. Selecting one of these tests with `-run` still compiles
and replays the member it emits.

The fourth line lists every tracked file that is not a plain one: a
built binary, or a script added with its executable bit. Nothing the
tree holds is executable; a script is run as `sh <file>` or
`bash <file>`, and `git update-index --chmod=-x <file>` clears the bit
of one already added.

CI also regenerates the protobuf code and compares (see "Generated
files").

For a quick check of one Go proof while editing, regenerate and verify
its certificate in memory. This direct check works before a program has
been saved. Use the [member recorder](library/integrity/proof-linking.md#family-certificate-files)
to update the family files after editing the proof.

```sh
XUGO_SOURCE_ONE=<family>.<Name> go test -v ./library/integrity/gates/ -run '^TestSourceCheck$' -count=1
```

The constitution's §"Verification contract" says which edits need a
wider scope than that.

## A chapter

`library/chapter_constitution.md` is the contract: what a chapter is,
how a statement is stated and a proof written, what a name is, and what
is verified. A chapter is reviewed against it. `library/proofs/README.md`
says how the chapters read.

A proof is found in a session and written down afterwards.
`engine/xugo-engine.md` has the session's commands, the playbook, and
the Go a chapter is written in. The pipeline that does both, a dialogue
that scopes a chapter and an agent that proves one statement, is
`.claude/skills/prove/SKILL.md` with `.claude/agents/xugo-prover.md`.

What a first contribution meets:

- **Cards.** A member may be stated before it is proved. It is then a
  card, served as an axiom, and `xugo query cards` (the index's cards
  page) lists the cards, frontier leaves first. Proving one is the smallest whole
  contribution: the proof lands under the card's name and key, and
  nothing that cites it changes.
- **Recorded refutations and dependencies.** A proof step that calls
  the refuter is recorded into its family's `.cnf.pb`, and so are the
  entries the member's proof reads, which are its dependencies: a
  proved member spells no `Deps`, and a definition's edges are read off
  its equation, its `Deps` naming only its own family's mints that Go
  must initialize first. Replay reads the record and never
  searches. A member is recorded when it lands and after each change
  to its proof. The run ends by replaying the member
  against the record it leaves, so a passing run is also its replay:

  ```sh
  XUGO_RECORD_FAMILY=<family>.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
  ```

  The same run checks and saves the strict proof in the sibling
  `<family>.proof.pb`, even for a keyless member. Include both files'
  changes in the landing. Check for a new untracked proof file.
  The row carries a digest of the member's source, and Integrity names
  a member whose source changed after its recording: record after the
  last edit. The run warns of a member whose build would not survive
  the source check's deadline on CI's runner (`WARNING: SLOW BUILD`).
  [Family certificate commands](library/integrity/proof-linking.md#family-certificate-files)
  cover backfill and kernel replay.

  The variable takes several members, separated by commas. One process
  records them in the order given, each as a run of its own would, and
  a member whose record fails stops neither the ones after it nor
  their writes.

  What the proof's text names is among what the record holds: the lint
  battery's `TestLintProofNamesRecordedDeps` refuses a member a step
  names, directly or through a local bound to a citation, that the
  replay recorded no read of.

  The header of `library/integrity/gates/record_family_test.go` and the
  manual's §"The recorder's two gates" say what the run writes and what
  it refuses to. The record names entries by their registered names, so
  an entry renamed in the source is carried into every blob with
  `go run ./library/cmd/rekey_family_blobs -rename-entries <old>=<new>`,
  an entry deleted from the source is taken out of every blob with
  `go run ./library/cmd/rekey_family_blobs -drop-entries <old>` (until it
  is, every reader of the dependency graph panics on the stale name,
  the recorder of any family among them), and a landing made in another
  tree is brought into this one with
  `go run ./library/cmd/merge_family_blobs -base <commit> -theirs <root>`,
  which merges both files without running a proof. Re-record surviving
  members whose kernel programs a rename, deletion or merge invalidates.
  A CNF blob also names each
  certificate by the key of its refute prop as the CNF conversion builds
  it, the row a replay finds the certificate by before it normalizes
  anything. A change to the CNF conversion or to its naming moves those
  keys, and the replay then finds every certificate by its normal form,
  as slowly as before the table: `go run ./library/cmd/rekey_family_blobs`,
  over every blob, writes the rows again and runs no proof.
- **Defects below the chapter.** A defect in the engine, or in the Go
  that `emit-section` renders, is a change of its own. It is fixed at
  its source and never patched around in a proof file.

## Generated files

Run `go generate ./library/...` once after the change that moves one,
before the gates. Every generator is idempotent — one with nothing to
write writes nothing — so there is nothing to decide about which to
run; apart from the protobuf code, each has a gate in the battery that
fails on a stale file and names the command.

| Generated | By |
|---|---|
| every family's `zz_*_gen.go`: the typed wrappers, the vocabulary, and the package's doc comment (the title line of the chapter's `README.md`) | `go generate ./library/proofs`, one run over every family |
| `library/authoring/zz_constructors_gen.go`, the scanned half of the bare names a proof file dot-imports, and their roster, `library/registry/aliasgen/zz_surface_gen.go` | `go generate ./library/authoring/` |
| `library/integrity/policy/policy_gen.go` | `go generate ./library/integrity/manifest` |
| `library/carddata/cards_gen.go`, the cards' display and typed statements | `go generate ./library/carddata` |
| the landmarks list in `site/landmarks.html` and `site/zh/landmarks.html`, between their `<!-- landmarks … -->` marks, from `site/landmarks.json` | `go generate ./library/landmarks` |
| a `*.pb.go` | `protoc`, by the command in its `.proto`'s header |
| `.agents/skills/prove/SKILL.md`, `.gemini/skills/prove/SKILL.md`: the /prove skill, for harnesses that look for a skill there | `mkdir -p .agents/skills/prove .gemini/skills/prove && cp .claude/skills/prove/SKILL.md .agents/skills/prove/SKILL.md && cp .claude/skills/prove/SKILL.md .gemini/skills/prove/SKILL.md`; the skill is edited under `.claude/` |
| `.agents/skills/narrate/`, `.gemini/skills/narrate/` | `cp -R .claude/skills/narrate .agents/skills/ && cp -R .claude/skills/narrate .gemini/skills/` from the edited skill under `.claude/` |

`go generate ./library/...` runs the first five; `TestLintSiteLandmarksCurrent` holds the landmarks pages to their list.
The family generator links the whole corpus, so `go generate
./library/proofs` runs only where every chapter compiles, and a chapter
that cites a wrapper not generated yet does not.
`go run ./library/cmd/gen_family_bootstrap -dir <domain>/<family>[,…]`
regenerates the named families from a build that links them alone:
what must compile is each family and what it imports, not what cites
it. It writes the files `go generate` writes, by the same code. `TestCardDataCurrent`
holds the card spellings to the current registry: membership, notation
and typed-print changes require regeneration even when names and keys
stay the same. The CLI and server read these texts without parsing or
normalizing the corpus's cards; new cards without a matching generated
row are read on demand until regeneration.

The corpus index renders no file. `xugo query` answers its views from
the registry, and `xugo browse` serves the same corpus to read in a
browser — the family graph, each theorem's page, a search — drawing a
page when it is asked for and writing nothing to disk. What a chapter can
break there is gated in the battery a family's checkpoint runs:
`TestFamilyGraphAcyclic` holds what the index refuses, a cycle in the
family graph, and `TestLintPageFormulas` a formula a page cannot
typeset — in a family's gloss or its README's introduction, which the
family graph sets, or in a member's description — which leaves the page
answering with an error.

The protobuf code is the one generated surface that needs a tool
besides Go. The header of a `*.pb.go` names the `protoc` and
`protoc-gen-go` versions that wrote it; CI installs those two,
regenerates, and fails on a difference. Install the plugin with
`go install google.golang.org/protobuf/cmd/protoc-gen-go@<version>`.

Write a comment in a `.proto` the way gofmt writes a doc comment: a
list item under `  - `, its continuation lines under four spaces, a
blank line between a list and the paragraph after it. A plugin built by
Go 1.26 rewrites any other form into that one and a plugin built by
Go 1.27 does not, so only the gofmt form generates the same bytes
whichever built the plugin.

## The kernel, the prover, the engine

Two rules hold in every package: a logical inconsistency
panics ("Soundness by panic"), and a comment says what the code beside
it does now ("Comments state the contract"). `core/` is the trusted
base; `core/README.md` describes it and how what it trusts is audited.

An unexported type is spelled `_Name`, and a value handed to reflection
is typed by a narrow named interface rather than `any`. Code written
before the rule does not all follow it yet; new and touched code does.

A `context.Context` is never nil (staticcheck's SA1012): a caller with
none passes `context.Background()`, a test `t.Context()`, and a callee
never tests one for nil. A function that tells two modes apart — a
search with a deadline and one without, a reader that polls and one
that does not — takes a named, typed parameter for the choice, never
a nil context standing for one of them.

### Soundness by panic

The project deviates from Go's error-handling idiom on purpose: a
logical inconsistency panics. A theorem object exists only because the
kernel built it, and any violation of a kernel or framework invariant
stops the program rather than propagating. Errors are returned only at
the edges, where input from outside is read.

### Comments state the contract 

A comment says what the code beside it does now. It carries no date,
no "landed" or "renamed from", no account of how an earlier version
was built, and no pointer into a working log or a plan: git holds the
history, and a comment that repeats it goes stale beside code that is
checked. The constitution says this of a chapter's proof files; the
kernel, the prover and the engine hold to the same rule. Nor does a
document or a comment quote a time measured on one machine: a cost is
said by its mechanism, a count or a ratio, and a test's own bound is its
contract.

A package has one doc comment, and its first sentence says what the
package is: "Package registry is the framework a chapter is written
in". That sentence is the line `go doc` opens on and the line
pkg.go.dev prints beside the package. Go joins every comment that
touches a `package` clause into the package's documentation, so
exactly one file carries it, and every other file's header stands a
blank line clear of its clause. A chapter's doc comment is not
written by hand: it is the title line of the chapter's `README.md`,
`# <name> — <gloss>`, which the family generator writes onto the
package. The gates check the count and the opening in every package
of the module; that the sentence is true of the package is held by
reading.

A shorthand label in a comment, a rule or stage number such as `S4`,
says whose label it is ("the manual's S4"). Its owner is a document
that lives long and changes slowly, and the label is kept only where
it recurs across many files. A label met a handful of times is
written out where it stands, as a proposition used once is expanded in
the proof and not named a lemma. A label a file's own header defines
already says whose it is.

### Changing the engine

An engine change is judged by whether the algorithm is right and
robust over time, not by whether today's recordings stay green.

**A red member.** After an engine change a member fails its replay for
one of three reasons, read from the failure's own text and checked
with a dry record (`XUGO_RECORD_DRY_RUN`) of one member of each
kind: its recording no longer matches — the change moved a leaf, and a
recorded key or plan misses — and it is recorded again; the change is
wrong, and the change is fixed; or its proof closed because the engine
could not do what it now does, and that step is respelled. A correct
change is never narrowed until the replay passes, nor are old
recordings kept by a retry rung, a second key or a mapping layer: a
re-record is paid once, a second path in every later reading of the
engine. A rule that turns one member green is a warning, and a switch
that serves only two conventions of the tree's own asks for the
layer's redesign or one convention's removal. What counts as one
statement is decided in one place, the normal form.

**The cause first.** A cause someone names — a brief, a knowledge-file
entry, another agent, your own first reading — is a hypothesis.
Reproduce the observation on the current tree, trace the decision that
failed, and run the control with the suspected cause taken out; only
then is it written down as the cause. A refusal says where a mechanism
stopped, not why. Where the engine contradicts the code as read, the
smallest pair of cases that separates the readings settles it, not
another reading. Before something is deleted as redundant, every
reader of it is listed.

**Measuring.** An instrument is first run where it must find nothing,
and a new test is first seen red with the change taken out. A new
mechanism is tried strictly: on its path it is the only route, and its
failure is reported with the call and its answer, never caught by a
fallback that would make the two outcomes look alike. The replay
reads recorded rows and runs no search, so it cannot see a change to a
search, a heuristic or the order of the ladder: such a change is sized
with the recorder, a dry record over the members it can reach. A path
that replaces another is first compared with it on the shapes the old
one took, losses as well as gains, and a fix is confirmed on the
spelling that first failed. The two arms of a comparison run on one
tree at one time, the base through `go test -overlay`; times are
compared as CPU time with the arms alternated, or as counts the
machine's load does not move — on a shared machine a wall-clock time
says only that a run finished. A sample is not scaled up to the
corpus, and a number handed on says what it selected and what it left
unmeasured.

**Its tests.** A test meets the code in the state the corpus puts it
in: a path that takes section certificates is tested on a promised
section (`core.Promise`), and a symbol of a fixture's `By` premise is a
constant, since a free one is closed by ∀ and the premise says more
than the test means. The engine's tests share one process — installed
bundles, scratch families — so a `-run` subset is no evidence about the
package, and a new test installs what it reads and is run alone once.
A test that needs a card takes one from the registry when it runs: a
card a test names is filled one day. A known gap is pinned by a test
that fails once the gap closes and says what to change then.

## Environment variables

Every variable the code reads is named `XUGO_…` and is listed here;
`TestLintEnvVarTable` in the battery fails on one the code reads and
this table lacks, on a row no code reads, and on a document that names
one outside the table. None is needed to build, to run the session, or
to pass the checks: unset, each leaves the default behaviour. The one
exception is `XUGO_SLOW_MACHINE`, which a slow machine sets to pass the
tests.

Verifying and recording (all read by tests under
`library/integrity/gates/` unless a place is named):

| Variable | Effect |
|---|---|
| `XUGO_SOURCE_ONE` | Select only the named members or families for `TestSourceCheck`, separated by commas or whitespace. A single member on a full link runs in the test process. A prooflink build or a larger selection uses one process per family. An unknown name or a simultaneous `XUGO_SOURCE_SCOPE` fails |
| `XUGO_SOURCE_SCOPE` | Check the named families (`<domain>/<family>`) or members (`<family>.<Name>`) and their direct consumers from source |
| `XUGO_REPLAY_ONE`, `XUGO_REPLAY_SCOPE` | Select just the named members or families, or include their direct consumers, respectively, for `certificates.sh`. Integrity always replays the whole corpus |
| `XUGO_CERT_MODE`, `XUGO_CERT_DIR`, `XUGO_CERT_PIN` | [Certificate tools](library/integrity/proof-linking.md#family-certificate-files) for family backfill and verification (`family-record`, `family-verify`) or a separate build audit (`source`, `record`, `verify`) |
| `XUGO_REPLAY_HISTORY` | Absolute path for [family scheduling samples](library/integrity/proof-linking.md#source-check-timings-and-order). Source check defaults to `data/replay-history.json`. An empty string disables history. Direct Go tests use it only when set |
| `XUGO_LINT_SCOPE` | the lint battery (`-run TestLint`) judges the families named and no other: a comma-separated list of family paths, a member's name standing for its family, as `XUGO_SOURCE_SCOPE` reads them. A lint of the chapters reads those families' proof files, members, blobs and READMEs; a gate of the module, the site or the corpus's layout is skipped, and says so. The battery over the whole corpus is the landing's |
| `XUGO_RECORD_FAMILY` | `TestRecordFamily` updates the named member in its family's `.cnf.pb` and `.proof.pb`. A comma-separated list of members is recorded in the order given, by one process |
| `XUGO_FAMILY_GC` | `TestRecordFamily` collects the named family's live CNF rows, prunes retired kernel programs and measures members missing a CNF record |
| `XUGO_RECORD_DRY_RUN` | `=1`, beside either of the two above or with `family-record` reports changes without writing either file. Unset or `=0` the run writes; a value that is no boolean stops it |
| `XUGO_GATE_BASE` | the git ref the gates that compare the tree against a commit read: the re-pointed-name report (`TestLintRepointedNames`) and the claim-text gate (`TestLintClaimTextIsData`, which refuses a claim text assembled from Go strings — a const, a local string, a helper or a builder spliced in — that the base does not have, and counts the ones it has); `HEAD` unset, and CI sets it to the base of the change |
| `XUGO_PASTE_KEYS` | `TestEntryKeyIsOwnKey` writes each missing or moved `Key` of the entries named — a family as `<domain>/<family>`, a member as `<family>.<Name>`, as `XUGO_SOURCE_SCOPE` reads them — into its entry's source and reports what it wrote; the run passes once every named key is written, and only reports (never writes) another entry's missing or moved key, which the gate's run without the variable fails on |
| `XUGO_RECORD_EMIT_CNF` | `=1`: the tests of `library/emit` re-record their own refutation fixture, `testdata/cnf_replay.gob` |
| `XUGO_EMIT_REPLAY` | `=1`: the emit-section tests of `engine` that call `replayEmittedInFamily` land the member they emit in its family through a build overlay — the member file and the family's blob with the member recorded, the tree untouched — and check it with `TestSourceCheck`; unset, those tests check the rendering alone. Scratch-member replays queued by `replayEmitted` always run |
| `XUGO_SLOW_MACHINE` | `=1`: the tests that open with `wallclock.SkipOnSlowMachine` are skipped (`utils/wallclock`): their verdict depends on the machine's speed. CI sets it for the `Tests` job only |

Diagnostics. Each prints or writes something and changes no verdict,
except the sweep, which edits proof files:

| Variable | Effect |
|---|---|
| `XUGO_DUMP_STEPS` | beside `XUGO_SOURCE_ONE`: prints the built member's proof tree, every node's step and goal |
| `XUGO_STEP_TIMES` | `=1` beside `XUGO_RECORD_FAMILY`: for every member recorded, `TestRecordFamily` lists the steps of its strict replay that held the most wall time — the five heaviest and every step above a twentieth of the build, each with its time and share, the verb and kind it ran as, the source line it is written at and the labels of the blocks enclosing it. Unset, the list follows a `SLOW BUILD` warning alone |
| `XUGO_RECURATE_PROBE` | `TestZZRecurateProbe` replays the one named member without recovering a panic, so a failing edit shows its full stack |
| `XUGO_REPLAY_TRACE` | beside `XUGO_RECURATE_PROBE`: every `Apply` and `Do` on a section the replay runs is logged with its goal; a step a closer runs inside one is not |
| `XUGO_WITNESS_PROBE_DEP` | `TestZZWitnessOrderProbe` prints the named member's statement, its installed form and a ground cite at distinguishable numerals: which stated slot fills which binder |
| `XUGO_CENSUS_OUT` | `TestStrictResolutionCensus` writes its full findings, as TSV, to the named path |
| `XUGO_ROUNDTRIP_OUT` | `TestStatementPrintRoundTrip` writes the statements that failed the round trip to the named path |
| `XUGO_SURFACE_SWEEP` | `TestSurfaceSweep` rewrites claim literals from minted variable spellings to surface ones, in the named family or `ALL` |
| `XUGO_EMIT_PROBE_OUT`, `XUGO_EMIT_PROBE_LEANRW_OUT`, `XUGO_EMIT_PROBE_AC_OUT` | three tests of `engine` write the family member they emit to the named file, for a replay of it through the harness |
| `XUGO_EMIT_PROBE_HYPVERBS` | `1`: the `engine` tests of the session moves twinning `Cite(Law.Read(h))`, `a.Conjuncts` and `a.Unfolded` write each member they emit into its family's package as `zz_probe_<name>.go`, for a replay of it through the harness; the files are the caller's to delete |
| `XUGO_SIGHTING_SESSION_STORE`, `XUGO_SIGHTING_CNF_STORE`, `XUGO_SIGHTING_SESSION`, `XUGO_SIGHTING_FAMILY` | `TestEmitSection_StoredSighting` resumes the named session from the named session store and CNF store and logs the member `emit-section` renders of its section 0 into the named family; the resume writes the lineage back, so name copies of a serve's stores |
| `XUGO_DEEPREWRITE_TRACE` | `count` or `trace`: `ext/prop` reports to stderr how often a deep rewrite fires |

The engine itself:

| Variable | Effect |
|---|---|
| `XUGO_TRACE_LOG` | the `xugo` command appends its operation traces to the named file; the `--trace-log` flag takes precedence |
| `XUGO_UNIFY_BUDGET` | the unifier's work budget, in poll units, on every unification; a caller's deadline cuts beside it (`ext/unify`; `DefaultUnifyBudget` unset). It decides which unifications succeed, so a recorded proof is replayed under the budget it was recorded under |
| `XUGO_UNIFY_WALLCLOCK` | `=1`: the unifier takes a wall-clock cap in place of that budget. Its result then depends on the machine's load; an experiment's switch, never a setting to record or replay under |

Set by the tests for the processes they start, and never by hand:

| Variable | Effect |
|---|---|
| `XUGO_SOURCE_FAMILY`, `XUGO_SOURCE_ENTRIES`, `XUGO_SOURCE_RESULTS` | `TestSourceCheck` hands each child process its family, the chunk of entries to replay and the file to report into |
| `XUGO_SOURCE_START` | the source scheduler stamps each child with its launch time, in Unix nanoseconds; the child reports the time from launch to its first replay as its process startup |
| `XUGO_TEST_READ_LATENCY_CHILD` | marks the fresh child process of the corpus gates' read-latency test |
| `XUGO_TEST_ENGINE_INIT_CHILD` | marks the fresh child process of the command's production-startup test |
| `XUGO_TEST_ENGINE_FREE_LINE` | the command line the child process of the `xugo` command's engine-free test runs `main` on |
| `XUGO_TEST_READ_INPUT_CHILD` | marks the child process of the `xugo` command's input-reading test |
| `XUGO_TEST_READINGS_CHILD` | marks the child process of `library/serve`'s test that reading a law through a projection builds no proof |
| `XUGO_TEST_FALLBACK_CHILD` | marks the child process of `library/serve`'s test that reading a record equation through the fallback builds no proof |
| `XUGO_TEST_SIMP_RESIDUAL_CHILD` | marks the child process of `library/serve`'s test that Simp's residual reads the record equations as statements |

## Versions

XuGo is at v0. A release is a tag `v0.MINOR.PATCH` on the default
branch, at a commit the checks pass. Between tags nothing is promised to
stay the same, the names of members and the shapes of the session's
RPCs included.
