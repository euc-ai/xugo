# Linking the corpus by family

## Integrity for corpus changes

For additions to the corpus, run **Integrity** from the module root
after recording changed proofs. For engine or kernel changes, also
run the [affected code tests](../../CONTRIBUTING.md#daily-development).
Integrity checks the whole corpus. It covers lint, the dependency graph,
statement identities, generated files and
[certificate replay](gates/certificates_test.go).

```sh
sh library/integrity/prooflink.sh check >integrity.out 2>&1
```

The kernel replays the committed programs for every proved member.
A missing program, a stale binding to the statement or CNF, an invalid
instruction or an impermissible assumption fails Integrity. Cards and
the postulate have no proof program. [Five successive processes](check-groups.sh)
release the other gates' caches before certificate replay. No separate
verification command is needed.

## CI source check

CI runs `Source check` on the whole corpus in parallel with `Tests`.
The latter runs Integrity first and then the other Go packages.

```sh
sh library/integrity/prooflink.sh source-check
```

It builds a coordinator with the whole registry, then links batches of
Go proof bodies. Each family gets a fresh process. The worker builds
every selected proof against its recorded CNF, checks the actual reads,
unfolds and capabilities and forces all sections and the final theorem.
It regenerates a proof program in memory and replays it through the
kernel. Each root and its assumptions must agree with the source,
including which door admitted each assumption. If a stored program has
different bytes, the worker checks it against those same roots. This
allows different derivations of the same result. Neither CI command
rewrites the family files. Use the [member recorder](#family-certificate-files)
to publish changes.

For a local source check, select individual members or families with
`XUGO_SOURCE_ONE`. Use `XUGO_SOURCE_SCOPE` to include direct consumers.
An explicit full-link Go test can check a new member before its program
has been saved. The prooflink command also requires the saved program.

```sh
XUGO_SOURCE_ONE=nat_arith.AddSym,list.AppendAssoc sh library/integrity/prooflink.sh source-check -parallel 2
XUGO_SOURCE_ONE=list.AppendAssoc go test -count=1 -v -run '^TestSourceCheck$' ./library/integrity/gates/
```

Ordinary `go test`, the authoring tools, the CLI and the generators keep
their full builds. A full link is the reference for comparing a worker.
The tree job serializes the command links because several commands import
the whole registry. The `Tests` job runs packages serially. In particular
the engine, the CLI, rekeying, index, proof data and visualization tests
still link the corpus. Some tests and authoring operations force proofs
outside the source check.

## What the compiler sees

[prooflink](../cmd/prooflink/main.go) walks the real sources without
importing any proof. Its [Go overlay](../internal/prooflink/overlay.go)
changes a supported `Build` field in place, preserving its import path,
file and line numbers. The declaration variant has the same typed
handles, registration order, headline parts, section constants, vocabulary,
abbreviations, service aliases and recorded data. Every definition door
runs. Source checks and generators read the checkout. The overlay and all
worker binaries live in scratch directories.

For `family.Theorem` and `family.Sections` with a function literal or
bare name, and `Law` with a function literal, the compiler checks the
original proof inside a constant-false branch. Its references still
participate in Go initialization order. The linker can discard the body
and its private helpers. Calls that construct a proof during registration,
other constructors and shared helpers keep their ordinary implementation.
In particular, a view's `Law` taking another entry stays intact.

Only the `xugo_declarations` build exposes the
[declaration constructors](../registry/declarations.go).
[Family.Add](../registry/registry.go) registers an omitted proof with
recorded dependencies and a builder that panics with its name and family.
It still rejects hand-written dependencies. Only cards and the postulate
have axiom semantics. Building an omitted proof fails the source check. Replaying its
stored program needs only the declaration.

[The check command](prooflink.sh) requests six full packages. The
elementarity bridge forces proofs in `peano`, `nat_arith` and `nat_order`.
The recorder tests rebuild members of `list`, `real_int` and
`module_homomorphism`. If a test
needs a new unbounded force, include its package there and measure the
link. Keep the force and its checks intact.

## How the source check links proofs

1. [The coordinator](gates/prooflink_test.go) checks family directories
   against the registry in both directions. A short-lived child recomputes
   the key of every stated proposition and builds the global capability
   [manifest](manifest/manifest.go), including graph and cycle checks.
   It saves the stated alpha keys in registration order in the inventory.
   Its policy digest must match the compiled policy. The child exits
   before the first worker link.
2. [The planner](../internal/prooflink/plan.go) assigns each selected
   family once, largest first. The weight is the byte size of the original
   Go files that will be restored. The target is 18 MiB of source per
   batch. A single larger family has its own batch. A worker reads every
   file of each assigned package from the checkout, restoring the original
   builders. Dependencies outside the batch keep their declaration builds.
3. Links run serially before the parallel family subtests. A batch with
   no matching family subtest never links. Every link is checked against
   the checkout and overlay input hashes. A new process recomputes the
   worker's manifest and reports its native registrations. The order,
   sources, names, keys, stated propositions' alpha keys, aliases,
   definitions, proof kinds, embedded family blobs and policy must agree.
   The omitted set must shrink by exactly the assigned proofs.
4. [The source harness](gates/source_check_test.go) starts a fresh process for
   each family, sharing the executable within a batch. The child checks
   the inventory digest against the parent’s verified digest and its own
   registrations before building a [statement index](gates/statement_index_test.go).
   Both the force boundary and certificate checks use the stated alpha
   keys to select candidates, loading their full propositions on demand
   for `AlphaEquals`. The force boundary excludes the member itself.
   A full link without an inventory reads all statements locally.
   The promises, recorded reads, unfolds, capability
   checks, kernel force, whistle and certificate checks run as in a full
   link. A worker inventory gives no credit for a proof. Every selected
   proof must report its assigned name and key, one start and one terminal
   verdict. A missing, duplicate, stale, unexpected or failed result, or
   a failed child, fails the run.

## Source check timings and order

The coordinator reports worker build and link time, inventory time and
each family's estimate, queue wait and elapsed child time. The child
reports launch through package initialization, statement lookup setup,
verified record decoding, bundle installation including graph setup, and
warm-up. For each proof it reports environment setup (including the
first access to the family's store), Build, identity checks, section
forces, final force and the record and assumption checks. These are
wall times. A full link includes record decoding in installation and
reads all statements. A prooflink child first checks the inventory,
including the hash of every original blob, then decodes just the three
edge tables for the graph. The inventory process decodes the complete
blobs. The proof still uses the complete store.

The source check keeps local timing samples in
`data/replay-history.json`. Set `XUGO_REPLAY_HISTORY` to an absolute
file path to choose a separate history, or to the empty string to
disable it. Direct Go tests opt in by setting the path. Keep histories
separate across machines and load conditions. The OS, architecture and
CPU count must match. A missing or incompatible file starts cold.
A successful run atomically replaces the file. Concurrent writers can
lose timing samples.

The cost of a family is the sum of the selected proofs' median times
over up to five recent samples, plus one median startup cost. Unknown
members use the family median, then 100 ms if the family is new.
Go filters the reporting subtests. The coordinator starts their
processes in descending cost order within the parallelism limit.
History affects only the order. The source-byte budget still sets
link batches, and members within a family run in registration order.

## Comparing edits

Use a clean, passing baseline. Keep the snapshot outside the source tree.

```sh
work=$(mktemp -d)
sh library/integrity/prooflink.sh snapshot "$work/base.json"
# Edit the checkout and refresh any generated inputs.
sh library/integrity/prooflink.sh plan "$work/base.json" "$work/plan.json"
sh library/integrity/prooflink.sh differential "$work/base.json" -parallel 2
```

Both snapshots need a buildable checkout, verified statement keys, a
valid complete graph and an up-to-date policy. The plan is advisory.
`Selected` maps current proof names to reasons, `Removed` names old
registrations and `Full` lists reasons for recommending every proof.
`Total` includes cards and the postulate. The source check
never reads a plan.

The [selector](../internal/replayplan/plan.go) compares two registries
and the source inputs tracked by prooflink. It isolates literal function
bodies of top-level `family.Add` registrations with a unique source site
and a `family.Theorem` or `family.Sections` builder. An isolated body
edit selects its owner. Changed statements also select direct callers
in either graph. Changed records, axiom status, capability roots and
denials propagate through both graphs including capability consumers.
A changed recording selects its whole family. Changes to shared source,
including generated Go, helpers, unrecognized registrations or definition
doors, can expand the plan to every proof. Source analysis cannot see
every run-time input, such as environment settings or effects of Go
initialization. CI runs both Integrity and the full source check.

Differential mode runs the ordinary reference selection. Each family
with selected proofs also gets a fresh child for that subset, using
the same verified worker. Both runs must pass. The comparison checks
coverage, keys and a diagnostic digest of the reads, opens, capabilities,
section and final statements and assumptions with their doors. A failed
reference proof outside the advice is reported as a missed failure.
`XUGO_SOURCE_ONE` and `XUGO_SOURCE_SCOPE` narrow the reference and the
comparison together for local experiments. Unset both for a corpus-wide
comparison.

## Local link measurements

The 703-family corpus at `9066959516` has 20,471 members. On macOS
arm64 the declaration build omitted 12,808 proof bodies. With the
default batch target the four worker inventories restored all of them,
each exactly once. The table shows peak linker RSS in decimal GB for
stripped gates binaries. The check link includes its six full packages.

| Binary | Assigned families | Bodies restored from the coordinator | Linker RSS |
| --- | ---: | ---: | ---: |
| Full reference | 703 | 12,808 | 5.09 GB |
| Integrity link | 6 | — | 2.45 GB |
| Coordinator | 0 | 0 | 2.41 GB |
| Worker 1 | 203 | 2,436 | 3.18 GB |
| Worker 2 | 88 | 3,407 | 3.24 GB |
| Worker 3 | 157 | 4,054 | 3.29 GB |
| Worker 4 | 255 | 2,911 | 2.97 GB |

Linking more variants costs build time and Go cache space. Changing
the build of a widely imported package can recompile many dependents.
The largest link and the aggregate peak of a Linux job are separate
measurements.

## Measuring a change

To tune batch size or select by Go subtest, use a scratch directory
outside the module. The overlay is specific to this checkout. Regenerate
it after editing Go sources, embedded inputs or module files.

```sh
work=$(mktemp -d)
go run ./library/cmd/prooflink -overlay "$work/base.json"
go test -c -ldflags='-s -w' -tags=xugo_declarations -overlay "$work/base.json" \
  -o "$work/gates.test" ./library/integrity/gates/
(cd library/integrity/gates && "$work/gates.test" -test.v -test.timeout=600m \
  -test.run='^TestSourceCheck$/^nat_num$/^nat_arith$' \
  -prooflink="$work/base.json" -prooflink-mib=18)
```

For a registry comparison run a full binary and a declaration binary
from the gates directory with `-test.v -test.run='^TestProofLinkInventory$'`
and a separate `-prooflink-inventory=<file>` for each. Compare the
reported digest. The full build must omit zero proofs.

Measure the Go link process separately from the test process, for
example by wrapping just the linker with `go test -c -toolexec`. Also
measure the Linux job's memory peak including children and disk use.
Source bytes are a proxy for cost. The complete declarations, embedded
blobs and statement index still grow with the corpus. If embedded blobs
dominate, measure the cost of separating recorded dependency tables
from certificate payloads.

## Family certificate files

A family owns two files. Its Go package embeds `<family>.cnf.pb` for
strict source builds. The sibling `<family>.proof.pb` holds a
deterministically encoded map of registered names to kernel programs.
The default member recorder updates both under the family directory lock.
Run from the module root and capture each command's complete log.

```sh
XUGO_RECORD_FAMILY=list.AppendAssoc go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
XUGO_REPLAY_ONE=list.AppendAssoc sh library/integrity/certificates.sh family-verify
```

For a family with current CNF, backfill from source
without running the live recorder. The selection can also name individual
members or several families. Omitting both replay selectors selects the
whole corpus. Use `XUGO_RECORD_DRY_RUN=1` to preview recording.

```sh
XUGO_REPLAY_ONE=datatypes/list sh library/integrity/certificates.sh family-record -parallel 12
XUGO_REPLAY_ONE=datatypes/list sh library/integrity/certificates.sh family-verify -parallel 12
```

- `family-record` compares a kernel round trip against every source
  root. Complete families are grouped into bounded batches. Each
  successful batch can be written before the next one starts. A changed
  on-disk CNF requires rebuilding. An unchanged companion is left alone.
- `family-verify` requires every selected proof. It checks the member
  name, statement key, row checksum and CNF binding, then replays the
  instructions and checks the final theorem and allowed assumptions.
  The binding covers the member's capabilities, dependencies, unfolds,
  row keys and the contents of the named plans and refutations.
  A definition with declared edges may have no CNF rows. Its program
  records that absence. Unrelated rows and exact-key lookup aliases can
  change independently.
- `TestLintFamilyProofs` checks the bindings of existing rows. The family GC removes retired rows. The blob
  merge includes proof-only edits and reports conflicts. Re-keying or
  renaming invalidates affected programs. Re-record the surviving
  members named by these tools. A damaged file should be restored
  from a known good copy before re-recording.

The files are replaced individually. The CNF is published last and a
failed CNF write rolls back the companion. After an interrupted write
the binding check rejects mismatched rows. A checked program establishes
its theorem under the registered assumptions. It supplies no evidence
that the current Go proof still builds. CI verifies the Go source. Use
the separate pinned audit below for build-specific evidence.

## Shared-process build audit

The full-link command below runs selected members in a bounded worker
pool with a common statement index, installed policy, warmed bundles and
read-only family stores. Each source build gets its own environment,
scope, dependency resolver and local caches. Any divergence whistle
fails the entire batch. The default limit is the same as for family
processes. Set `-parallel N` to choose it, or `-parallel 1` to check a
serial run. `XUGO_REPLAY_ONE` selects the named members or families.
`XUGO_REPLAY_SCOPE` adds their direct consumers. With neither set, every proved entry is
checked. A selection containing only axioms is refused.

```sh
sh library/integrity/certificates.sh source
sh library/integrity/certificates.sh record
# Set XUGO_CERT_PIN to the 64 hexadecimal digits printed by record.
XUGO_CERT_PIN="$digest" sh library/integrity/certificates.sh verify
```

- `source` runs Build, forces all sections and the final theorem, and
  checks identity, capabilities, dependencies, unfolds and assumptions.
- `record` also serializes the reachable primitive instructions and
  replays the resulting bytes. It compares every root and every
  assumption with its source by α-equivalence, including the door of
  each assumption. It publishes the audit manifest and prints its
  SHA-256 digest only after the selected batch succeeds.
- `verify` checks the manifest against the supplied digest. Each entry
  must be covered, with the recorded key, file digest, length and root
  count. Workers replay the instructions through the kernel, resolve
  dependencies against the current registry excluding self, check the
  final statement and check the assumptions of every root against the
  recorded dependency cone. Larger files start first. The proof files
  omit search, intermediate conclusions and unused branches.

The v1 encoder shares identical instructions across all roots of one
member. It uses the rule, ordered premise IDs and encoded arguments as
the key, so reconstructing the same subproof twice costs one instruction.
Two different proofs of the same statement can still have different
encodings. The encoder sorts simultaneous substitutions before assigning
term IDs, by variable name and then by type for term variables. Repeated
bindings for one variable retain their order because the kernel takes
the first match. The reader accepts v1 streams with repeated instructions
and unsorted substitutions. The audit still binds the exact build.

Keep the digest from a successful source audit separately from the
object store. Use a trusted build of this checkout with ordinary
compiler inputs. The digest binds the complete test executable and
the [source inventory](../internal/prooflink/plan.go) on disk. The
command checks the inputs again at the end. Changing the executable,
toolchain output, proof sources, embedded records or rule implementation
can invalidate the entire audit. Rerun record on the changed checkout.
A digest never replaces kernel verification. The run does rely on the
trusted audit for the fact that these exact files correspond to the
source, including section coverage and the Build's actual reads.

The store defaults to `data/proofcert`, or set `XUGO_CERT_DIR`.
Objects and manifests are addressed by digest and published by rename.
Retain the objects for pins still in use. Treat these as local build
artifacts, never accept a pin from an untrusted store. The proof files
depend on the linked definitions and trust frontier. Verifying a subset
assumes the dependencies outside it, exactly as in a targeted replay.
Use the [daily checks for the edit](../../CONTRIBUTING.md#daily-development).
