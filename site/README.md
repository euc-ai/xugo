# The site

The pages published at <https://xugo.ai/> by
`.github/workflows/pages.yml`. They sit at the site's root, and the
corpus browser, `xugo browse --write`, is written under `corpus/` beside
them when the workflow runs. This file is not published.

- `index.html` is the front page: the root `README.md`'s tagline and
  opening, eight results the corpus reaches, and the README's
  questions, each folded. Its drawing of the building is read from
  `corpus/data/families.json` when the page opens, so it is that of
  the corpus published beside it, and each of its blocks links its
  family's page.
- `landmarks.html` lists the landmarks by subject, each row linking to
  the theorem's page in the corpus browser. The list is written into the
  page from `landmarks.json` (below). A row not proved outright, a
  card or a theorem standing on one, is marked on cards: a reader asks
  whether a theorem is proved, not which of the two it is. The mark is
  read from the row's family file under `corpus/data/family/` as its
  subject comes near the screen; the page holds no status of its own.
- `architecture.html` is the account of the design, "Carriers Are All
  You Need", and `practice.html` the account of how the work proceeds.
  Each is the one copy of its document: the tree holds no Markdown of
  either. A member or a family they name links to its page in the
  corpus browser.
- `style.css` is what the pages share. Its colours are the corpus
  browser's, but for the two of the building on the front page.
- `toc.js` is the contents column of `landmarks.html`,
  `architecture.html` and `practice.html`: folded above the text on a
  narrow screen, and marking the section being read as the page
  scrolls.

`zh/` holds the same pages in Chinese, one directory down, so their links
into the corpus read `../corpus/`. Every page links its counterpart in
the other language from its header and its footer: 中文 on an English
page, EN on a Chinese one. `zh/landmarks.html` says its opening in
Chinese and shows the same list as `landmarks.html`, the one written
from `landmarks.json`. The corpus browser is not translated.

The corpus browser's pages link back to the front page by `../`, so the
browser is written one directory under these pages.

A landmark's row, and a card on the front page, links the landmark's
page of its own in the corpus browser, `corpus/member/<family>/<Name>`,
which the workflow writes for every member `landmarks.json` names
(`xugo browse --write … --landmarks site`); so does a link to a landmark
from any other page, and every link the corpus browser writes to one,
from its search, a sidebar or a node. It is the member's page as
any member has it, with the row's words for its title and the sidebar
written into it, so that a search engine that runs no script reads the
theorem there.

`narrative/` holds the narratives: a theorem's proof told to a reader,
as a watershed of the proof's outline and questions with their answers.
The narrative of `<family>.<Name>` is `narrative/<family>/<Name>.json`,
in English, and a landmark that has one shows it on its page of its own,
where the other members' pages draw their proof graph; the directory is
the list of the landmarks moved to the new page. A narrative may give
its questions and answers again in Chinese, each beside the English one;
`corpus/zh/member/<family>/<Name>` then shows it with those, and the two
pages link each other. `xugo browse` reads the directory, this one
unless `--landmarks` names another, and refuses a narrative that names a
member the corpus does not have, or draws an edge the corpus no longer
holds. The directory is not published: the corpus browser holds each
narrative at `corpus/data/narrative/<family>/<Name>.json`, and beside it
`<Name>.proof_data.json`, the proof's data, which it computes from the
corpus as it is written: the file the page sends a reader's own tools
to. A narrative is written with the `/narrate` skill.

Every family has a page of its own in the corpus browser,
`corpus/family/<family>`, and every link to a family leads there, from
a block of the front page's building, a hand-written page, or the
corpus browser itself. It is the family graph with the family locked,
with its title, its description and its sidebar written into it: the
family's gloss, the opening of its README, the families it imports and
those importing it, and each of its units with its gloss and its
statement. A search engine that runs no script reads the family there,
and through its units the whole corpus, in as many pages as it has
families. The workflow then writes `sitemap.xml`, listing these pages,
the landmarks' pages, the corpus browser's front page and the
hand-written pages at the addresses the site serves them at, and
`robots.txt`, which names it. Neither is a file of the tree.

The pages are plain HTML, written by hand, but for the landmarks list,
which `go generate ./library/landmarks` writes into both landmarks pages
from `landmarks.json`, between the pages' `<!-- landmarks … -->` marks. The
front page marks what it says in the root `README.md`'s words, the
tagline, the opening and the folded questions, between
`<!-- from README.md -->` and `<!-- end README.md -->`; the README's
title is the page's own heading. `zh/index.html` marks what it quotes
from `README.zh-CN.md` the same way. `TestLintSiteQuotesReadme`
(`library/integrity/gates`) holds every marked span to its README word
for word, so a change to one is made to the other. A change to a page is
made to its counterpart in the other language by hand.

## Landmarks

A landmark is a theorem a reader looks up by name, the top of a
chapter's plan, or a bridge that says how a structure is read. A lemma
a definition gives in a line, a textbook exercise, or a step inside one
chapter's argument is not one. Neither is a result every reader takes a
body of mathematics to hold — induction, that ℝ is a field, that a
subgroup is a group on its own set — however many chapters cite it:
its row would say nothing. Nor is a result of the first years of an
undergraduate course: calculus, linear algebra, elementary number
theory and the first theorems on groups and rings are in the corpus and
not on the list. Keep a subject to the results that define it; the
chapter's README holds the rest. A subject's opening says what its rows
hold and how they are read, and names nothing the rows do not.

A row links to the member's page of its own,
`corpus/member/<family>/<Name>`, shows the id, and says what the
member is in a reader's words, which title that page. A landmark
stated ahead of its proof is listed on the same terms as one proved,
and its row stays when the proof lands: its mark goes with the corpus
published beside the page.
The subjects run roughly from the bottom of the tree up: the language
every chapter reads through, then the structures on carrier sets and
the chapters standing on them.

The list is `landmarks.json`, kept by hand: the subjects in order, each
with its anchor, its heading and its opening paragraph, and its rows, a
row a member's id and what it says, all in plain text. Edit it there and
run `go generate ./library/landmarks`, which writes it into
`landmarks.html` and `zh/landmarks.html`; never between a page's
marks. `TestLintSiteLandmarksCurrent` (`library/integrity/gates`) fails
on a page whose list is not the file's, and
`TestLintSiteLandmarksNameMembers` on a row whose member is no unit of
the corpus, which would have no page of its own. The file is not
published, and nothing in the index or a session reads it.

## Links

A link of these pages that stays on the site names a file the site
holds, at the address the site serves it at: `practice` for
`practice.html`, `corpus/` for `corpus/index.html`, `corpus/proof?m=…`
for the corpus browser's `proof.html`. The site answers `x.html` with
a redirect to `x`, so a link to `x.html` costs the reader a round trip
and tells a search engine two addresses for one page. The same holds
for a link to the site from elsewhere, the root READMEs' among them. A
link to a theorem's page names a theorem the corpus browser has a page
for: a unit's id, so for a member a door call registered with others,
the id of its unit, and for a landmark its page of its own. The
workflow checks these pages' links on all three counts before it
publishes. A member renamed or
retired since a page was written, or made a landmark, fails the run,
and the page is corrected here.

## Reading the site before it is published

```sh
go build -o xugo ./engine/cmd/xugo/
./xugo browse --write /tmp/xugo-site/corpus --landmarks site
cp -R site/. /tmp/xugo-site/ && rm -r /tmp/xugo-site/README.md /tmp/xugo-site/landmarks.json /tmp/xugo-site/narrative
```

Then serve `/tmp/xugo-site` with a static file server that answers `x`
from `x.html`, as the published site does, and takes the hundreds of
requests a search makes at once; `python3 -m http.server` alone does
neither, and these lines teach it both:

```sh
cd /tmp/xugo-site && python3 -c '
import http.server, os
class Handler(http.server.SimpleHTTPRequestHandler):
    def translate_path(self, path):
        file = super().translate_path(path)
        return file + ".html" if not os.path.exists(file) and os.path.exists(file + ".html") else file
class Server(http.server.ThreadingHTTPServer):
    request_queue_size = 1024
http.server.test(Handler, Server)'
```

The pages read their data with `fetch`, which a page opened as a file
cannot do.
