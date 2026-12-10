package visualize

// A family's own page is the family graph's page, index.html, written as
// a file of its own at family/<family>.html (FamilyPage) for every
// family, and opened on that family, locked. It is painted by the same
// script from the same files as the family graph; what it adds is
// written into the page itself, for a reader that runs no script, a
// search engine's among them: a title, a description, and the sidebar
// (familySide) — what the script writes of the family when it is locked,
// and of each of its units what its own page's sidebar opens with, its
// stratum, its gloss and its statement. A page whose script runs hides
// that sidebar and writes its own, so the page reads as the family graph
// with the family locked. Its base address is the site's directory, so
// its links, and the files its script asks for, are index.html's. A
// link to the family, from the sidebar written here or from a script's,
// leads to this page (familyLink, the script's familyPage), and the
// address of a page whose reader locks a family names that family's
// page.

import (
	"fmt"
	"html"
	"slices"
	"strings"

	"github.com/euc-ai/xugo/library/index"
)

// siteFamilyPageDir is the directory of the families' own pages.
const siteFamilyPageDir = "family/"

// FamilyPage is the path in the site of a family's own page: the
// family's path under family/. A family with no name is a defect of the
// caller, who reads families from the corpus.
func FamilyPage(family string) string {
	if family == "" {
		panic("visualize: a family's page is asked for with no family")
	}
	return siteFamilyPageDir + family + ".html"
}

// familyAt is the family a family's own page is at, and false for a
// path that is no such page.
func familyAt(path string) (string, bool) {
	if !strings.HasPrefix(path, siteFamilyPageDir) || !strings.HasSuffix(path, ".html") {
		return "", false
	}
	family := strings.TrimSuffix(strings.TrimPrefix(path, siteFamilyPageDir), ".html")
	return family, family != ""
}

// familyLink is the address of a family's own page relative to the
// site's directory, as the script's links write it (familyPage).
func familyLink(family string) string {
	return pathEscape(pageAddress(FamilyPage(family)))
}

// familyPage is the own page of a family.
func (s *Site) familyPage(f *index.Family) ([]byte, error) {
	laid, err := s.layout()
	if err != nil {
		return nil, err
	}
	said, err := s.family(f)
	if err != nil {
		return nil, err
	}
	i := slices.IndexFunc(laid.Nodes, func(n SiteFamilyNode) bool { return n.Family == f.Name })
	if i < 0 {
		panic(fmt.Sprintf("visualize: %s is not among the family graph's blocks", f.Name))
	}
	var imports, importers []string
	for _, e := range laid.Edges {
		switch f.Name {
		case e.S:
			imports = append(imports, e.T)
		case e.T:
			importers = append(importers, e.S)
		}
	}
	slices.Sort(imports)
	slices.Sort(importers)

	title := f.Name + " — XuGo family"
	if gloss := glossText(said.Gloss); gloss != "" {
		title = f.Name + ": " + gloss + " · XuGo"
	}
	description := glossText(said.Gloss)
	if k := slices.IndexFunc(said.Intro, func(b ReadmeBlock) bool { return b.Text != "" && !b.Code }); k >= 0 {
		description = glossText(said.Intro[k].Text)
	}
	head := fmt.Sprintf("<base href=\"%s\" />\n<title>%s</title>\n<meta name=\"description\" content=\"%s\" />",
		strings.Repeat("../", strings.Count(FamilyPage(f.Name), "/")), html.EscapeString(title), html.EscapeString(description))
	return s.filled(familyGraphTemplate, head, s.familySide(said, laid.Nodes[i], imports, importers)), nil
}

// familySide is the sidebar a family's own page is written with: the
// words the script writes for the family locked (the family graph's
// showSide), with the marks its stylesheet reads and every link
// relative to the site's directory; and, where the script names a
// family's units alone, each unit with its stratum, its gloss and what
// it states (statedHTML), as its own page's sidebar opens.
func (s *Site) familySide(said *SiteFamily, n SiteFamilyNode, imports, importers []string) string {
	var b strings.Builder
	cut := strings.LastIndex(said.Family, "/") + 1
	fmt.Fprintf(&b, `<div class="prerendered" data-family="%s">`, html.EscapeString(said.Family))
	full := ""
	if n.Proved+n.Postulates == n.Members {
		full = `<span class="status-tag">fully proved</span>`
	}
	fmt.Fprintf(&b, `<div><div class="side-path mono muted">%s</div><h1 class="side-name mono">%s%s</h1></div>`,
		html.EscapeString(said.Family[:cut]), html.EscapeString(said.Family[cut:]), full)
	if said.Gloss != "" {
		fmt.Fprintf(&b, `<div class="side-gloss">%s</div>`, glossHTML(said.Gloss))
	}
	if len(said.Intro) > 0 {
		fmt.Fprintf(&b, `<div class="readme">%s</div>`, readmeHTML(said.Intro))
	}
	postulates := ""
	if n.Postulates > 0 {
		postulates = ", " + plural(n.Postulates, "postulate", "postulates")
	}
	fmt.Fprintf(&b, "<div>%s%s, %s, %d on cards; height %d.</div>", plural(n.Definitions, "definition", "definitions"),
		postulates, plural(n.ProvedTheorems, "proved result", "proved results"), n.TheoremsOnCards, n.Height)
	b.WriteString(familyList("Imports", imports))
	b.WriteString(familyList("Imported by", importers))

	var definitions, theorems []SiteUnit
	for _, u := range said.Units {
		if u.Definition {
			definitions = append(definitions, u)
		} else {
			theorems = append(theorems, u)
		}
	}
	if len(definitions) > 0 {
		fmt.Fprintf(&b, `<div><div class="side-head">Definitions <span class="muted plain">· %d</span></div>`, len(definitions))
		b.WriteString(s.unitList(said.Family, definitions))
		b.WriteString("</div>")
	}
	if len(theorems) > 0 {
		count := func(status string) int {
			return len(slices.DeleteFunc(slices.Clone(theorems), func(u SiteUnit) bool { return u.Status != status }))
		}
		var strata []string
		if k := count("proved"); k > 0 {
			strata = append(strata, fmt.Sprintf("%d proved", k))
		}
		if k := count("postulate"); k > 0 {
			strata = append(strata, plural(k, "postulate", "postulates"))
		}
		if k := count("on_cards"); k > 0 {
			strata = append(strata, fmt.Sprintf("%d on cards", k))
		}
		if k := count("card"); k > 0 {
			strata = append(strata, plural(k, "card", "cards"))
		}
		fmt.Fprintf(&b, `<div><div class="side-head">Theorems <span class="muted plain">· %d`, len(theorems))
		if len(strata) > 0 {
			b.WriteString(": " + strings.Join(strata, ", "))
		}
		b.WriteString("</span></div>")
		b.WriteString(s.unitList(said.Family, theorems))
		b.WriteString("</div>")
	}
	b.WriteString("</div>")
	return b.String()
}

// familyList is a list of families under its heading, each a link to
// its own page, as the script's sidebar has it unfolded.
func familyList(head string, families []string) string {
	if len(families) == 0 {
		return fmt.Sprintf(`<div><div class="side-head">%s <span class="muted plain">· none</span></div></div>`, head)
	}
	var b strings.Builder
	fmt.Fprintf(&b, `<div><div class="side-head">%s <span class="muted plain">· %d</span></div><ul class="side-list mono">`, head, len(families))
	for _, f := range families {
		fmt.Fprintf(&b, `<li><a href="%s">%s</a></li>`, html.EscapeString(familyLink(f)), html.EscapeString(f))
	}
	b.WriteString("</ul></div>")
	return b.String()
}

// statusTags are the tags the script puts after a unit's name: proved,
// proved on cards, a card, a postulate. A definition is tagged only
// where it stands on a card.
var statusTags = map[string]string{
	"proved":    `<span class="status-tag">proved</span>`,
	"on_cards":  `<span class="status-tag on_cards">on cards</span>`,
	"card":      `<span class="status-tag card">card</span>`,
	"postulate": `<span class="status-tag">postulate</span>`,
}

// unitList is a family's units, each its name as a link to its page
// (Site.link), its tag, its gloss and what it states.
func (s *Site) unitList(family string, units []SiteUnit) string {
	var b strings.Builder
	b.WriteString(`<ul class="units">`)
	for _, u := range units {
		tag := statusTags[u.Status]
		if u.Definition && u.Status != "on_cards" {
			tag = ""
		}
		fmt.Fprintf(&b, `<li><div class="unit-name mono"><a href="%s">%s</a>%s</div>`,
			html.EscapeString(s.link(family+"."+u.Name)), html.EscapeString(u.Name), tag)
		if u.Gloss != "" {
			fmt.Fprintf(&b, `<div class="unit-gloss">%s</div>`, glossHTML(u.Gloss))
		}
		b.WriteString(statedHTML(u))
		b.WriteString("</li>")
	}
	b.WriteString("</ul>")
	return b.String()
}

// readmeHTML is a README's introduction as the script's readmeHtml sets
// it, block by block: a list, a code block, a formula set on its line,
// a paragraph.
func readmeHTML(blocks []ReadmeBlock) string {
	var b strings.Builder
	for _, block := range blocks {
		switch {
		case len(block.Items) > 0:
			tag := "ul"
			if block.Ordered {
				tag = "ol"
			}
			fmt.Fprintf(&b, "<%s>", tag)
			for _, item := range block.Items {
				fmt.Fprintf(&b, "<li>%s</li>", glossHTML(item))
			}
			fmt.Fprintf(&b, "</%s>", tag)
		case block.Code:
			fmt.Fprintf(&b, "<pre>%s</pre>", html.EscapeString(block.Text))
		case block.Formula != "":
			fmt.Fprintf(&b, `<div class="formula">%s</div>`, block.Formula)
		default:
			fmt.Fprintf(&b, "<p>%s</p>", glossHTML(block.Text))
		}
	}
	return b.String()
}
