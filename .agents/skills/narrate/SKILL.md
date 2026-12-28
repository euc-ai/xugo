---
name: narrate
description: "Use /narrate to write the narrative of a XuGo theorem or landmark, the page the corpus browser shows in place of its proof graph. Compute the proof's data, draw the watershed with English titles and descriptions, and write each question and answer in English and Chinese. Check every claim against the statements. Also handles a requested part of this workflow."
---

# /narrate — tell the story of a XuGo proof

Given a member, write its narrative: the file
`site/narrative/<family>/<Name>.json`. The corpus browser shows a member
that has one on a page of its own, where every other member's page draws
its proof graph. A narrative has two parts of equal standing.

- The **watershed** is the proof's outline: about a hundred members
  drawn as streams that flow into the theorem, each stream with a title
  and a paragraph on what it gives the proof.
- The **questions and answers** take a reader from the statement to the
  ideas that make the proof work.

Write **every question and answer in both English and Chinese** in the
same file. Both pages share the English page title, stream titles and
descriptions. Keep mathematical identifiers as the corpus spells them.
By default complete all seven stages. A request for part of the work
narrows the scope. When adding or revising a question or answer, keep
both languages together.

A narrative tells the proof's **outline**, not how far the proof has
come. Which members are proved and which are cards changes from one week
to the next, and the page's sidebar says it of every member as the
corpus stands; a narrative that said it would have to be rewritten each
time. So ask no question about what remains to be proved, and write no
sentence that a member is, or is not yet, proved, or that nothing else
cites it.

Leave the proofs and the pages alone: a defect in what the page shows is
reported, not patched in the narrative.

[The narrative format](references/narrative-format.md) says what the
file holds, field by field.

## 1. Compute the proof's data

From the module root, flags before the member:

```sh
go run -buildvcs=true ./library/cmd/proof_data_gen \
  -o working_state/narrate/EtaleCohomologyOfCurve/proof_data.json EtaleCohomologyOfCurve
```

A registered name, full ID, own key or unique bare name works. Resolve
an ambiguous name from context, or ask which of the reported members is
meant. `working_state/` is not in the tree: the file is the writer's
working copy. The site computes the same data when it is written and
holds it beside the narrative, where the page sends a reader's own tools
to it; nothing here is committed.

The command follows **every direct citation** from the linked registry.
`proof_data.json` holds

- `nodes`: every member of the proof's DAG with its direct citations
  (`deps`), its closure, what it dominates and its immediate dominator.
  It is a list in ID order, and `deps`, `idom` and every member a
  discovery names are zero-based places in it;
- `members`: what each of those members says, by full ID — kind,
  statement, the names the statement abbreviates (`abbreviations`: a
  statement writes «Name» and the table says what each stands for),
  the type aliases the statement and that table spell (`type_aliases`:
  a binder typed `chart(A)` and the row says which type that is),
  gloss, reading, and for a card `card: true` with its note — and,
  beyond the DAG, the definitions their statements are written with. A
  member with no `card` field is proved;
- `statement_definitions`: the constants each statement mentions
  (`uses`) and the member that defines each (`constants`);
- what is read off the DAG to orient a reader: `largest_closures`,
  `most_dominated`, `regions`, `candidates`, `edge_preview`, and
  `discoveries`, each with the citations it turns on.

Check the summary the command prints: schema `xugo-proof-data/1`, root,
revision, the modified flag, the graph fingerprint, the counts, and
under `members` how many of the DAG's members are cards. A modified
build may hold work beyond the revision. The fingerprint names the
citation graph alone.

The file does not hold the analysis of every citation: that table is
nine tenths of the weight and is recomputed from `nodes`. Ask for the
citations of and by particular members when a question turns on them:

```sh
go run ./library/cmd/proof_data_gen -edges <id>,<id> \
  -input working_state/narrate/EtaleCohomologyOfCurve/proof_data.json
```

It prints each such citation with its analysis, the endpoints as places
in `nodes`, and beside them the `edge_guide` that says what each number
is. It is seldom needed: read the two statements first.

`-input` recomputes from a saved file, or from `{root, deps}` with full
IDs, and verifies the fingerprint where there is one. It keeps the texts
of a saved file; a graph alone has none.

## 2. Draw the outline

```sh
go run ./library/cmd/proof_data_gen \
  -outline site/narrative/scheme/etale/curve/curve_etale_cohomology/EtaleCohomologyOfCurve.json \
  -input working_state/narrate/EtaleCohomologyOfCurve/proof_data.json
```

This writes the watershed's members and edges into the narrative and
leaves its words alone. The outline is read off the DAG the same way for
every theorem (`library/proofdag/outline.go`):

- the **steps** are the members of largest closure, the statements that
  already stand on most of the proof;
- the **landmarks** are the largest pieces the steps reach through one
  door, read off the dominator tree;
- a member is linked to the nearest chosen members it stands on, and
  flows to the nearest of its users;
- the tree is cut into **streams** where large branches meet, the root's
  stream first, and the root then stands alone in the **root column**,
  listed before them.

`-steps`, `-landmarks` and `-streams` set the sizes (90, 18 and 8);
`-streams` is the most streams there may be, not how many there are;
the root column is not counted.
`-add` and `-drop` take full IDs, separated by commas, and are the
writer's corrections: add a member the telling needs and the outline
missed; drop one that has no part in the telling. Correct sparingly and
for a reason you can state: the outline should stay what the method
gives. A correction can move the cut as well, one member added bringing
a new stream. The narrative records the options it was drawn with, and a
later run that gives none redraws it the same way. A stream that still
ends at the same member keeps its title and description; a new stream is
titled by the member it ends at until you write its words.

Two corrections come up on most proofs. A general theorem applied to a
heavy instance has a small closure, being general, and is missed while
its technical lemmas get in: after the first draw, take the root and the
member each stream ends at, and where its gloss names the general
theorem it applies and that theorem is not on the watershed, add it. And
a foundation can enter as a landmark by the size of what it alone
carries, a lemma on square roots under a proof in geometry: drop it.

Send the command's output to a file. Its summary under `outline` says
how many members there are, where the cut fell, the landmarks, and each
stream with the member it ends at and the keys of its members, the one
of largest closure first; the narrative itself holds the edges alone.
That list is what stage 3 reads. `landmarks` lists fewer than were asked
for where fewer doors carry enough of the proof, and `triangles` counts
the citations kept beside a longer route. What the root's stream held
besides the root is the stream listed after the root column, ending at
the largest of its inflows. A stream is cut only where two inflows of five members or
more meet, so a stream that is one long chain stays whole whatever
`-streams` says: leave it, name its spine in its description and walk
it in an answer.

The figure draws nearest routes. A citation that a route through other
members of the watershed repeats is not drawn, so the root may cite a
member directly and the figure show that member flowing in through
another. Say in words what the theorem takes from where.

## 3. Read the proof

Read the root's statement and gloss first. Identify the objects, the
hypotheses, the outputs, the numerical constants, the maps and the
compatibility assertions. Then read stream by stream, from each stream's
end upward, in `members`: what each member states and what its gloss
says it is for.

Query the file with a short local script; do not load it whole into
context. A member's gloss and reading say what it is for, and its
statement is the check; a defining statement that runs to pages of
expanded term is read through its `reading`. For text beyond the file,
`./xugo query member`, `dossier` and `definition` take several names in
one call; send their output to a file, a dossier of a few members being
a hundred kilobytes.

The data looks down from the root. What lies beside or above it is
`./xugo query dependents`: of the root, who uses the theorem; of a
definition in its hypotheses, the theorems that conclude it, which say
whether the hypotheses are met anywhere. How one member reaches another
is `./xugo query between`.

Read the definitions of the terms that control an answer. For a
definition, let `d = statement_definitions`: `d.uses[id]` lists the
constants of a member's hypotheses and conclusion, `d.constants[name]`
is the defining member, and `members[that id]` its statement; continue
at `d.uses[that id]`, keeping a visited set. Check quantifiers,
normalizations, side conditions and which variables are fixed.

For a **card**, read what its statement promises and what its note
proposes: its listed inputs and the definitions it mentions do not
establish its conclusion. Tell such a step as the outline's, "the plan
derives", "is to show", and leave its standing to the sidebar.

`discoveries.items` are structural hypotheses, the recommended ones
first: a result two independent branches both cite, a result cited both
directly and through another, two heavy steps in a row. Each carries the
members to read and the citations it turns on, its kind and its
questions under `patterns`; a run of heavy steps has no `target`. They
are questions to put to the statements, not findings. Read the shared
results first: the runs of heavy steps (`cross_community_run`) are often
bookkeeping near the leaves.

## 4. Title and describe each stream

A stream's **title** names it in a few words: what the stream
establishes, in a reader's terms, not the name of the member it ends at.
Its **description** is a short paragraph, a hundred words at most, on
what the stream establishes and what that gives the whole proof: where
it flows, what would be missing without it, and what kind of mathematics
fills it. It heads a column 264 px wide; what does not fit belongs in an
answer. A reader who reads only the eight heads should come away with
the architecture.

The root column says what the theorem is and how the streams combine
in it. Name the few members a description turns on with a link,
`[words](xugo:<family>.<Name>)`: the page lights their rows. Say only
what the statements support; where a description rests on your reading
of a member's role, read that member's statement again first.

The cut leaves some members in a stream whose subject they do not share:
the tools one stream builds and others draw on. Name them in a closing
sentence rather than leave them unexplained.

## 5. Ask and answer

Put first the question whose answer shows why the theorem is worth a
reader's time. Draw the rest from two independent sources.

- **Statement and gloss.** Why a parameter has this value, where an
  assumption enters, why a degree cuts off, how two identifications
  respect a map. Follow the actual conclusion. On the curve, "why exactly
  2g?" starts with the rank in the statement.
- **Structure.** What each user takes from a shared result, how two
  branches meet its hypotheses, what changes across consecutive
  reductions. Start from the recommended discoveries and replace their
  template letters with mathematical questions once you have read the
  claims.

For each candidate, name the part of the conclusion it illuminates and
what would disconfirm it. Merge duplicates and drop coincidences. Let
the proof determine how many questions there are.

| Reader's question | What to inspect |
|---|---|
| What carries the proof? | `largest_closures`, `most_dominated`, the streams' sizes. Distinguish inherited size from exclusive reach. |
| Where does a quantity or identification enter? | The objects the gloss names, traced along `nodes[].deps`. Read definitions and small final steps even where the largest citation goes elsewhere. |
| What exactly does a hypothesis or conclusion mean? | `statement_definitions` from the member through the constants that matter, nested definitions included. |
| Where do branches meet? | `regions`, `shared_pairs`, `shared_multi`, `witnesses`, and the two uses at the meeting point. |
| Why is one result used twice? | The discovery's `edges`, or `-edges` for the member: the direct citation against the detour, and the claims at both ends. |
| How is a general theorem applied here? | Each hypothesis against the object that supplies it; the conclusion, maps and side conditions in this instance. |
| What is not assumed, and what is not claimed? | The `reading` of the root and of the definitions in its statement; `./xugo query dependents` for whether the hypotheses are met elsewhere in the corpus. |

Check every answer against the statements before it is written. A path
shows that one member reaches another, not which conclusion was used. A
structural ranking cannot establish mathematical necessity. Where two
branches merely repeat an instance, say so or drop the question. Keep
missing evidence explicit and narrow a claim the statements do not
carry.

An answer is short, direct prose, one or two hundred words in two or
three paragraphs: an example or an image a reader can hold, then what
the proof does, with the members it turns on linked. The example is
yours and not the corpus's: introduce it as an illustration and let it
assert nothing about what is proved. A link may name any unit, a
definition or a structure as well as a theorem. Include enough notation
and hypotheses to read the answer without opening the figure. Do not add
a closing question on where to ask more: the page says that itself,
beside every narrative.

## 6. Write the Chinese questions and answers

For each item of `qa`, keep the English `question` and `answer` and add
`zh` with its own `question` and `answer`. Write idiomatic mathematical
Chinese. A reader of either version should be able to follow the same
argument, with the same examples, hypotheses and qualifications. Keep
formulas and identifiers as written. Translate the words of each link
and keep its `xugo:` target so both versions open the same member.
The [file format](references/narrative-format.md#chinese) shows an example.

## 7. Check both pages

Compare each pair's mathematical claims, formulas and link targets.
Run the site's narrative gate to check the files.

```sh
go test -count=1 -v -run '^TestLintSiteNarratives$' ./library/integrity/gates/
```

The gate is part of Integrity. It reads every narrative under
`site/narrative/` against the corpus and checks the nodes, linked
members, edges and formulas. It also requires nonblank `zh.question`
and `zh.answer` in every item, even if the file omits `zh` throughout.
Look for the theorem's line in the log and check that its count of
questions in Chinese matches the English count. Start the browser
from the module root.

```sh
go build -o xugo ./engine/cmd/xugo/ && ./xugo browse
```

Open `member/<family>/<Name>` at the address it prints. Follow 中文
to `zh/member/<family>/<Name>` and EN back. Check the questions and
answers on both pages and read the shared English figure column by
column against your descriptions. Click a few linked phrases in each
language and compare the answers with the statements in the sidebar.

Report the narrative's path, the outline's options where you corrected
it and why, and any claim you could not carry to a statement.

**When the corpus moves on.** A narrative is written once and the corpus
keeps changing under it. The proof's data needs no care: the site
computes it from the corpus each time it is written. The narrative's own
watershed does: the check above refuses it when a member it names is
gone or renamed, or when an edge is one the corpus no longer holds, a
proof that no longer stands on what the figure says it does. Then draw
the outline again with the options the narrative records, stage 2's
command with a fresh `proof_data.json` and no sizes, and read the heads
and the answers against the new figure: a stream that ends at another
member has lost its words, and a sentence may name a route that is no
longer there. No check says that the outline is still the one the method
would draw: a proof reorganised without breaking an edge keeps its old
figure until someone redraws it.
