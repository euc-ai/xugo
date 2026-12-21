package visualize

// A member's own page is the member's page, proof.html, written as a
// file of its own at member/<family>/<Name>.html (MemberPage), for the
// members a site is told to give one (Site.Own). The own page of a
// member with a narrative (Site.Narrate) is the narrative's page
// instead, written the same way. It is painted by the
// same script from the same files as every member's page; what it adds
// is written into the page itself, for a reader that runs no script, a
// search engine's among them: a title in a reader's words, a
// description, and the sidebar the script writes on opening — the
// member's statement, its gloss, its stratum, and what it uses and what
// uses it (ownSide). A page whose script runs hides that sidebar and
// writes its own, so the page reads as any member's page does. Its base
// address is the site's directory, so its links, and the files its
// script asks for, are proof.html's. A link to the member, from the
// sidebar written here or from the script's, leads to this page
// (Site.link, the script's pageOf).

import (
	"fmt"
	"html"
	"maps"
	"net/url"
	"regexp"
	"slices"
	"strings"
	"unicode/utf8"
)

// siteMemberDir is the directory of the members' own pages.
const siteMemberDir = "member/"

// MemberPage is the path in the site of the own page of the unit with
// this id, <family>.<Name>: its family's path and its name under
// member/. An id with no dot is a defect of the caller, who reads ids
// from the corpus.
func MemberPage(id string) string {
	dot := strings.LastIndex(id, ".")
	if dot <= 0 || dot == len(id)-1 {
		panic(fmt.Sprintf("visualize: %q is no unit id, <family>.<Name>", id))
	}
	return siteMemberDir + id[:dot] + "/" + id[dot+1:] + ".html"
}

// memberAt is the id a member's own page is at, and false for a path
// that is no such page.
func memberAt(path string) (string, bool) {
	if !strings.HasPrefix(path, siteMemberDir) || !strings.HasSuffix(path, ".html") {
		return "", false
	}
	rest := strings.TrimSuffix(strings.TrimPrefix(path, siteMemberDir), ".html")
	slash := strings.LastIndex(rest, "/")
	if slash <= 0 || slash == len(rest)-1 {
		return "", false
	}
	return rest[:slash] + "." + rest[slash+1:], true
}

// Own names the units whose own pages a site written holds, each by its
// id with the title a reader knows it by, an empty title leaving the
// unit's name. A site served answers any unit's own page; these alone
// are written, and titled. The ids are input: one that names no unit,
// or names a part of a door call, whose page is the call's, is an
// error.
func (s *Site) Own(titles map[string]string) error {
	for _, id := range slices.Sorted(maps.Keys(titles)) {
		u, err := s.fold.resolve(id)
		if err != nil {
			return err
		}
		if u != id {
			return fmt.Errorf("%s is drawn as %s: a page of its own is the unit's", id, u)
		}
	}
	s.own = maps.Clone(titles)
	return nil
}

// ownPage is the own page of the unit with this id (memberAt), or, for
// a tongue, the page of its narrative with its questions in that tongue
// (tongueAt), which is the same page set a directory deeper. A narrative's page names its tongue and links its other
// tongues' pages (narrativeTongueSlots).
func (s *Site) ownPage(id, tongue string) ([]byte, error) {
	family := s.fold.family(id)
	said, err := s.family(s.fold.byFamily[family])
	if err != nil {
		return nil, err
	}
	name := s.fold.name(id)
	i := slices.IndexFunc(said.Units, func(u SiteUnit) bool { return u.Name == name })
	if i < 0 {
		panic(fmt.Sprintf("visualize: %s is not among the units of its family's file", id))
	}
	unit := said.Units[i]
	heading := name
	title := name + " — XuGo proof graph"
	if unit.Definition {
		title = name + " — XuGo definition"
	}
	if s.own[id] != "" {
		heading = s.own[id]
		title = s.own[id] + " · XuGo"
	}
	description := glossText(unit.Gloss)
	if description == "" && len(unit.Members) > 0 {
		description = unit.Members[0].Text
	}
	at := MemberPage(id)
	told := s.told[id]
	if tongue != "" {
		at = TonguePage(id, tongue)
	}
	head := fmt.Sprintf("<base href=\"%s\" />\n<title>%s</title>\n<meta name=\"description\" content=\"%s\" />",
		strings.Repeat("../", strings.Count(at, "/")), html.EscapeString(title), html.EscapeString(description))
	if told == nil {
		return s.filled(proofGraphTemplate, head, s.ownSide(id, family, heading, unit)), nil
	}
	page := string(s.filled(narrativeTemplate, head, s.ownSide(id, family, heading, unit)))
	// The page's tongue, and a link to the narrative's page in each
	// other: the English page by narrativeEnglish, another by its
	// tongue's name.
	var others strings.Builder
	if tongue != "" {
		fmt.Fprintf(&others, `<a class="pill-btn" lang="en" href="%s">%s</a>`, html.EscapeString(pathEscape(pageAddress(MemberPage(id)))), narrativeEnglish)
	}
	for _, other := range told.tongues {
		if other != tongue {
			fmt.Fprintf(&others, `<a class="pill-btn" lang="%s" href="%s">%s</a>`, other, html.EscapeString(pathEscape(pageAddress(TonguePage(id, other)))), narrativeTongues[other])
		}
	}
	for _, slot := range [][2]string{{narrativeTongueSlot, tongue}, {narrativeTonguesSlot, others.String()}} {
		if strings.Count(page, slot[0]) != 1 {
			panic(fmt.Sprintf("visualize: the narrative's page holds %q %d times, not once", slot[0], strings.Count(page, slot[0])))
		}
		page = strings.Replace(page, slot[0], slot[1], 1)
	}
	return []byte(page), nil
}

// ownSide is the sidebar a member's own page is written with: the words
// the script writes for the page's unit on opening, with the marks its
// stylesheet reads, and every link relative to the site's directory.
func (s *Site) ownSide(id, family, heading string, unit SiteUnit) string {
	var b strings.Builder
	fmt.Fprintf(&b, `<div class="prerendered" data-member="%s">`, html.EscapeString(id))
	fmt.Fprintf(&b, `<h1>%s</h1>`, html.EscapeString(heading))
	fmt.Fprintf(&b, `<div class="side-path mono muted"><a href="%s">%s</a></div>`,
		html.EscapeString(familyLink(family)), html.EscapeString(family))
	fmt.Fprintf(&b, `<div class="side-name mono">%s</div>`, html.EscapeString(unit.Name))
	b.WriteString(statedHTML(unit))
	if unit.Gloss != "" {
		fmt.Fprintf(&b, `<div class="side-gloss">%s</div>`, glossHTML(unit.Gloss))
	}
	if said := standing(unit); said != "" {
		fmt.Fprintf(&b, "<div>%s</div>", html.EscapeString(said))
	}
	if !unit.Definition {
		b.WriteString(s.registryList("Uses", unit.Uses))
		b.WriteString(s.registryList("Used by", unit.UsedBy))
	}
	b.WriteString("</div>")
	return b.String()
}

// statedHTML is what a unit states, as the script's sidebar sets it out:
// each member's statement, under the member's name where the unit has
// several, with its abbreviations, its type aliases and its reading.
func statedHTML(unit SiteUnit) string {
	var b strings.Builder
	b.WriteString(`<div class="stated">`)
	for _, st := range unit.Members {
		b.WriteString("<div>")
		if len(unit.Members) > 1 {
			fmt.Fprintf(&b, `<div class="stated-member mono">%s</div>`, html.EscapeString(st.Member))
		}
		fmt.Fprintf(&b, `<div class="statement">%s</div>`, html.EscapeString(st.Text))
		if len(st.Abbreviations)+len(st.TypeAliases) > 0 {
			b.WriteString(`<ul class="abbreviations mono">`)
			for _, a := range st.Abbreviations {
				fmt.Fprintf(&b, "<li>«%s» = %s</li>", html.EscapeString(a.Name), html.EscapeString(a.Text))
			}
			for _, a := range st.TypeAliases {
				fmt.Fprintf(&b, "<li>%s = %s</li>", html.EscapeString(a.Alias), html.EscapeString(a.Type))
			}
			b.WriteString("</ul>")
		}
		if st.Reading != "" {
			fmt.Fprintf(&b, `<div class="reading"><div class="muted">Reading</div>%s</div>`, glossHTML(st.Reading))
		}
		b.WriteString("</div>")
	}
	b.WriteString("</div>")
	return b.String()
}

// registryList is a list of units under its heading, each a link to its
// page, as the script's sidebar has it unfolded.
func (s *Site) registryList(head string, ids []string) string {
	if len(ids) == 0 {
		return fmt.Sprintf(`<div><div class="side-head">%s <span class="muted plain">· none</span></div></div>`, head)
	}
	var b strings.Builder
	fmt.Fprintf(&b, `<div><div class="side-head">%s <span class="muted plain">· %d</span></div><ul class="side-list mono">`, head, len(ids))
	for _, id := range ids {
		fmt.Fprintf(&b, `<li><a href="%s">%s</a></li>`, html.EscapeString(s.link(id)), html.EscapeString(id))
	}
	b.WriteString("</ul></div>")
	return b.String()
}

// link is the address of a unit's page relative to the site's
// directory, as the script's links write it (pageOf): its page of its
// own where the site gives it one (owned), and proof.html naming it
// otherwise, each at its pageAddress.
func (s *Site) link(id string) string {
	if s.hasOwn(id) {
		return pathEscape(pageAddress(MemberPage(id)))
	}
	return pageAddress(siteProofPage) + "?m=" + pathEscape(id)
}

// pathEscape is a path with each of its segments escaped.
func pathEscape(path string) string {
	parts := strings.Split(path, "/")
	for i, p := range parts {
		parts[i] = url.PathEscape(p)
	}
	return strings.Join(parts, "/")
}

// standing is a unit's stratum in words: what the script's sidebar says
// of it, in a sentence. A definition proved outright says nothing.
func standing(u SiteUnit) string {
	results := plural(u.Theorems, "result", "results")
	switch u.Status {
	case "card":
		return "A card: stated, not yet proved."
	case "postulate":
		return "A postulate: assumed, not proved."
	case "on_cards":
		verb := "are cards"
		if u.Cards == 1 {
			verb = "is a card"
		}
		return fmt.Sprintf("On cards: %d of the %s it stands on %s.", u.Cards, results, verb)
	}
	switch {
	case u.Definition:
		return ""
	case u.Theorems == 1:
		return "Proved: it stands on 1 result in all, proved."
	case u.Theorems > 1:
		return fmt.Sprintf("Proved: it stands on %s in all, every one proved.", results)
	case len(u.Uses) > 0:
		return "Proved: it stands on no other result, only on definitions or postulates."
	}
	return "Proved: it stands on nothing."
}

// plural is a count with its noun.
func plural(n int, one, many string) string {
	if n == 1 {
		return fmt.Sprintf("%d %s", n, one)
	}
	return fmt.Sprintf("%d %s", n, many)
}

// A chapter's words about a member as the script reads them: a formula
// as MathML between mathOpen and mathClose (\x02, \x03), `code`, a
// link, **strong** and *emphasis*; and the places glossHTML holds a
// code span (\x00) and a formula (\x01) at while it marks the rest up.
var (
	glossFormula = regexp.MustCompile(`\x02([^\x03]*)\x03`)
	glossCode    = regexp.MustCompile("`([^`]+)`")
	glossLink    = regexp.MustCompile(`\[([^\]]+)\]\([^)\s]+\)`)
	glossStrong  = regexp.MustCompile(`\*\*([^*]+)\*\*`)
	glossEm      = regexp.MustCompile(`(^|[^*\w])\*([^*\s](?:[^*]*[^*\s])?)\*`)
	glossPlace   = regexp.MustCompile(`([\x00\x01])(\d+)[\x00\x01]`)
	markup       = regexp.MustCompile(`<[^>]*>`)
)

// glossHTML is a chapter's words marked up as the script's inlineHtml
// marks them, but for the places it lets a long name break: the formulas
// and the code set aside first, so that a mark inside one is no mark,
// the rest escaped, a link left as the words it is written on.
func glossHTML(s string) string {
	var formulas, codes []string
	s = glossFormula.ReplaceAllStringFunc(s, func(m string) string {
		formulas = append(formulas, glossFormula.FindStringSubmatch(m)[1])
		return fmt.Sprintf("\x01%d\x01", len(formulas)-1)
	})
	s = glossCode.ReplaceAllStringFunc(s, func(m string) string {
		codes = append(codes, glossCode.FindStringSubmatch(m)[1])
		return fmt.Sprintf("\x00%d\x00", len(codes)-1)
	})
	s = html.EscapeString(s)
	s = glossLink.ReplaceAllString(s, "$1")
	s = glossStrong.ReplaceAllString(s, "<strong>$1</strong>")
	s = emphasis(s)
	return glossPlace.ReplaceAllStringFunc(s, func(m string) string {
		at := glossPlace.FindStringSubmatch(m)
		var k int
		fmt.Sscan(at[2], &k)
		if at[1] == "\x00" {
			return "<code>" + html.EscapeString(codes[k]) + "</code>"
		}
		return formulas[k]
	})
}

// emphasis marks *emphasis* where the script does: a pair of single
// stars, not inside a word, not followed by a star or a word's letter.
func emphasis(s string) string {
	var b strings.Builder
	last := 0
	for _, m := range glossEm.FindAllStringSubmatchIndex(s, -1) {
		if m[1] < len(s) {
			if r, _ := utf8.DecodeRuneInString(s[m[1]:]); r == '*' || r == '_' || r < utf8.RuneSelf && (r >= '0' && r <= '9' || r|0x20 >= 'a' && r|0x20 <= 'z') {
				continue
			}
		}
		b.WriteString(s[last:m[0]])
		b.WriteString(s[m[2]:m[3]])
		b.WriteString("<em>" + s[m[4]:m[5]] + "</em>")
		last = m[1]
	}
	b.WriteString(s[last:])
	return b.String()
}

// glossText is a chapter's words as plain text, for a page's
// description: a formula as the characters it sets, code as its
// characters, a link as its words, no emphasis marks, one space between
// words.
func glossText(s string) string {
	s = glossFormula.ReplaceAllStringFunc(s, func(m string) string {
		return html.UnescapeString(markup.ReplaceAllString(glossFormula.FindStringSubmatch(m)[1], ""))
	})
	s = glossCode.ReplaceAllString(s, "$1")
	s = glossLink.ReplaceAllString(s, "$1")
	s = glossStrong.ReplaceAllString(s, "$1")
	s = glossEm.ReplaceAllString(s, "$1$2")
	return strings.Join(strings.Fields(s), " ")
}
