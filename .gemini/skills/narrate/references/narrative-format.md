# The narrative's file

A narrative is one UTF-8 JSON object at
`site/narrative/<family>/<Name>.json`, the narrative of the member
`<family>.<Name>`. The directory is the list of the members whose page
is a narrative. A file that holds a field not named here is refused.

```json
{
 "watershed": {
  "title": "…",
  "root": "EtaleCohomologyOfCurve",
  "direction": "premise_to_conclusion",
  "outline": {"steps": 90, "landmarks": 18, "streams": 8},
  "nodes": {"EtaleCohomologyOfCurve": "scheme/etale/curve/curve_etale_cohomology.EtaleCohomologyOfCurve", "…": "…"},
  "streams": [
   {"title": "…", "description": "…", "edges": [["KummerSequenceExact", "EtaleCohomologyOfCurve"]]}
  ]
 },
 "qa": [
  {"question": "…", "answer": "…", "zh": {"question": "…", "answer": "…"}}
 ]
}
```

## The watershed

`proof_data_gen -outline` writes `root`, `direction`, `outline`, `nodes`
and every stream's `edges`. The writer writes `title` and each stream's
`title` and `description`.

- `title` heads the page: the theorem in a reader's words.
- `root` is the key of the theorem the narrative is of.
- `nodes` maps a key to a member's full ID. A key is the member's bare
  name, or its family's last directory and its name where two members of
  the watershed share one. Keys are what edges name; prose names a
  member by its full ID.
- `outline` records the options the outline was drawn with, `steps`,
  `landmarks`, `streams`, and the IDs given to `add` and `drop`, so that
  a later run draws it the same way. A page does not read it.
- `streams` are in order, **the root column first**, whether or not it
  lists an edge: the outline puts the root there alone.
- An edge is `[premise, user]`: the user cites the premise, or stands on
  it through members the watershed leaves out. An edge is listed in the
  stream of the member it starts from, and a member's first edge there
  is its own flow, to the nearest of its users. Its further edges are
  its other nearest users, wherever they lie. A citation that a route
  through other members of the watershed repeats is not an edge, but in
  a triangle, where the cited member has those two users and no other.
- A stream's `title` is a few words; its `description` a short
  paragraph, a hundred words at most, on what the stream establishes and
  what that gives the whole proof. A
  stream the outline has just cut has no `description` yet, and its
  title is the key of the member it ends at.

The page draws a stream as a column, a member a row, premises flowing
down into the members that cite them, with the stream's title and
description at the column's head. A member's own flow is the line it
continues along; a further user in the same column is a dashed line, and
one in another column shows the member once more beside that user.

## Questions and answers

`qa` is an ordered list. Each entry holds an English `question` and
`answer` and the [Chinese pair](#chinese) in `zh`. Each question fits
on one line. While drafting the watershed, an empty list shows the
figure alone.

## Prose

A title, a description, a question and an answer are prose:

- paragraphs apart by a blank line (`\n\n` in the JSON string);
- `$…$` for a formula, on one line;
- backticks for code and for an identifier written as the corpus
  spells it;
- `**…**` for the rare word that must stand out;
- `[words](xugo:<family>.<Name>)` for words that name a member. A click
  on them brings the sidebar out on the member, whichever it is. Where
  the member is on the watershed the words are in its stream's colour
  and light its row while the pointer is on them; any other member's
  are in grey. Link the words that say what the member does, not its
  name. The words may hold a formula; they
  cannot hold `]`.

A formula is typeset by the pages' own reader
(`library/visualize/tex.go`), which knows letters, numbers, scripts,
groups, fractions, roots, fences, the common symbols and function names,
and a few type styles and accents, and no more: no environment, no
macro, no alignment. The commands it knows are its tables `texSymbols`,
`texAccents` and `texStyles`. Write `\operatorname{Re} s`, not `\Re s`;
give a style its braces, `\mathfrak{p}^j`; `\check` is not among the
accents, so Čech cohomology is named in words. A formula the reader does
not know is refused when the narrative is read, naming the formula.

## Chinese

Include a `zh` object in every item of `qa`. It holds the same question
and answer in Chinese. Both language versions use the same prose markup.

```json
{"question": "Why exactly $2g$?", "answer": "…",
 "zh": {"question": "为什么恰好是 $2g$？", "answer": "…"}}
```

The page at `zh/member/<family>/<Name>` reads each item's `zh.question`
and `zh.answer`. The two pages link to each other from the top bar and
share the English title and watershed, including the stream titles and
descriptions.

## What is checked

Integrity's gate `TestLintSiteNarratives` (`go test -run
TestLintSiteNarratives ./library/integrity/gates/`), and `xugo browse`
as it starts, read every narrative against the corpus and refuse one
where

- the file is not at its root's path, or holds an unknown field;
- a node, or a member a link names, is no unit of the corpus — a member
  renamed or moved since the narrative was written;
- an edge has an end that is no node, or runs to a member whose proof no
  longer stands on the member it runs from, directly or through others;
- a formula is one the pages do not typeset;
- some questions have a `zh` and others none.

`TestLintSiteNarratives` also requires a Chinese page for every narrative
with questions. Every item must have a `zh` object with nonblank
`question` and `answer` fields. A file with only English questions fails
this test even though `xugo browse` can display it. Check that the two
versions agree on the mathematics, formulas and link targets.
