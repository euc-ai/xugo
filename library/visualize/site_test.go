package visualize

import (
	"encoding/json"
	"errors"
	"fmt"
	"html"
	"io"
	"maps"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/library/index"
)

// siteFile reads a file of the site into a value.
func siteFile(t *testing.T, s *Site, path string, into any) {
	t.Helper()
	data, err := s.File(path)
	require.NoError(t, err, path)
	require.NoError(t, json.Unmarshal(data, into), path)
}

// The site's two pages are their templates with the notice and what the
// pages share: they hold no graph, and ask for nothing outside the
// site.
func TestSitePages(t *testing.T) {
	c, _ := load(t)
	s := NewSite(c, "xugo browse --write")
	for _, path := range []string{siteFamiliesPage, siteProofPage} {
		data, err := s.File(path)
		require.NoError(t, err)
		page := string(data)
		require.True(t, strings.HasPrefix(page, "<!doctype html>\n<!-- Written by `xugo browse ‐‐write` from the proof registry (library/visualize). -->\n"), "%s: a comment holds no double hyphen", path)
		for _, slot := range []string{pageNoticeSlot, pageSharedSlot, siteOwnSlot, pageHeadSlot, pageSideSlot} {
			require.NotContains(t, page, slot)
		}
		require.Contains(t, page, "window.xugoSite = ", "%s holds what the pages share", path)
		require.Contains(t, page, "const OWN = new Set([]);", "%s: a site told of no own page names none", path)
		require.Contains(t, page, "fetch(path)", "%s reads the site's files", path)
		for _, outside := range []string{"<link", " src=", "@import", "url(http", `fetch("http`, `href="/`, `href="http`} {
			require.NotContains(t, page, outside, "%s asks for nothing outside the site, and by no address of its own", path)
		}
	}
	_, err := s.File("no/such/file")
	require.ErrorIs(t, err, ErrNoPage)
}

// The family graph's layout is the family graph without what is said of
// a family; a family's file says it, and says of each of its units, in
// the chapter's order, what a page drawing the unit reads: of a theorem
// with it, the units it cites and those citing it, read from the index's
// members (index.Member.Deps, Dependents), and of a definition neither.
func TestSiteFamilies(t *testing.T) {
	c, fold := load(t)
	s := NewSite(c, "xugo browse")
	g, err := Families(c)
	require.NoError(t, err)
	var layout SiteFamilies
	siteFile(t, s, siteFamilies, &layout)
	require.Equal(t, []any{g.Width, g.Height, g.Axis, g.Base, g.Step, g.Block, g.Layers}, []any{layout.Width, layout.Height, layout.Axis, layout.Base, layout.Step, layout.Block, layout.Layers})
	require.Equal(t, g.Edges, layout.Edges)
	require.Len(t, layout.Nodes, len(g.Nodes))
	for i, n := range g.Nodes {
		require.Equal(t, SiteFamilyNode{Family: n.Family, Height: n.Height, Members: n.Members, Proved: n.Proved,
			ProvedTheorems: n.ProvedTheorems, TheoremsOnCards: n.TheoremsOnCards, Definitions: len(n.Definitions),
			Postulates: n.Postulates, Cards: n.Cards, X: n.X, Y: n.Y, W: n.W}, layout.Nodes[i])
	}

	deps := map[string][]string{}
	unitDeps := func(u string) []string {
		if _, read := deps[u]; !read {
			deps[u] = fold.deps(u)
		}
		return deps[u]
	}
	units, citers, plans := 0, 0, 0
	for i, n := range g.Nodes {
		if i%23 != 0 {
			continue
		}
		f := fold.byFamily[n.Family]
		var said SiteFamily
		siteFile(t, s, siteFamilyDir+n.Family+".json", &said)
		require.Equal(t, n.Family, said.Family)
		require.Equal(t, n.Gloss, said.Gloss, n.Family)
		require.Equal(t, encode(n.Intro), encode(said.Intro), n.Family)
		var want []string
		listed := map[string]bool{}
		for _, m := range f.Members {
			if u := fold.of(m.ID); !listed[u] {
				listed[u] = true
				want = append(want, u)
			}
		}
		require.Len(t, said.Units, len(want), n.Family)
		theorems, definitions := 0, 0
		for j, unit := range said.Units {
			u := want[j]
			units++
			require.Equal(t, fold.name(u), unit.Name, u)
			require.Equal(t, n.Family+"."+unit.Name, u, "a unit's id is its family's name, a dot, and its own")
			require.Equal(t, !fold.theorem(u), unit.Definition, u)
			require.Equal(t, fold.status(u), unit.Status, u)
			under := [2]int{}
			for d := range closure(u, unitDeps) {
				if fold.result(d) {
					under[0]++
				}
				if fold.byDoor[d] == nil && fold.byID[d].Card {
					under[1]++
				}
			}
			require.Equal(t, under, [2]int{unit.Theorems, unit.Cards}, "%s: the results it stands on, and the cards among them", u)
			members := fold.members(u)
			gloss, err := c.Description(members[0])
			require.NoError(t, err)
			gloss, err = typeset(gloss)
			require.NoError(t, err)
			require.Equal(t, gloss, unit.Gloss, u)
			require.Len(t, unit.Members, len(members), u)
			var uses, usedBy []string
			if fold.theorem(u) {
				cited := func(of func(*index.Member) []string) []string {
					set := map[string]bool{}
					for _, m := range members {
						for _, id := range of(m) {
							if v := fold.of(id); v != u {
								set[v] = true
							}
						}
					}
					return slices.Sorted(maps.Keys(set))
				}
				uses = cited(func(m *index.Member) []string { return m.Deps })
				usedBy = cited(func(m *index.Member) []string { return m.Dependents })
			}
			require.Equal(t, uses, unit.Uses, "%s: the units it cites", u)
			require.Equal(t, usedBy, unit.UsedBy, "%s: the units citing it", u)
			citers += len(usedBy)
			// A card's plan is what it cites, each unit by its kind:
			// a door call's a definition's.
			var plan *SitePlan
			if fold.byDoor[u] == nil && members[0].Card {
				plan = &SitePlan{}
				for _, d := range uses {
					kind := "definition"
					if fold.byDoor[d] == nil {
						kind = fold.byID[d].Kind
					}
					switch kind {
					case "theorem", "card":
						plan.Results++
					case "postulate":
						plan.Postulates++
					default:
						plan.Definitions++
					}
				}
				plans++
			}
			require.Equal(t, plan, unit.Plan, "%s: what its plan cites", u)
			for k, m := range members {
				require.Equal(t, encode(SiteMember{Kind: m.Kind, Status: m.Status(), ProofStatement: stated(c, m)}), encode(unit.Members[k]), m.ID)
				if fold.theorem(m.ID) {
					theorems++
				}
			}
			if unit.Definition {
				definitions++
			}
		}
		require.Len(t, n.Theorems, theorems, "%s: its members that are theorems are the family graph's", n.Family)
		require.Len(t, n.Definitions, definitions, "%s: its units that are definitions are the family graph's", n.Family)
	}
	require.Greater(t, units, 200, "the sample holds units")
	require.Positive(t, citers, "no theorem of the sample is cited")
	require.Positive(t, plans, "the sample holds no card")

	_, err = s.File(siteFamilyDir + "no/such_family.json")
	require.ErrorIs(t, err, ErrNoPage)
}

// joined is a unit's graph read back from the site as a page reads it:
// its page's layout with what the families' files say of the units
// drawn.
func joined(t *testing.T, s *Site, page *SitePage) *ProofGraph {
	said := map[string]*SiteFamily{}
	family := func(name string) *SiteFamily {
		if said[name] == nil {
			said[name] = &SiteFamily{}
			siteFile(t, s, siteFamilyDir+name+".json", said[name])
		}
		return said[name]
	}
	unit := func(family *SiteFamily, name string) SiteUnit {
		for _, u := range family.Units {
			if u.Name == name {
				return u
			}
		}
		t.Fatalf("%s says nothing of %s", family.Family, name)
		return SiteUnit{}
	}
	cut := func(id string) (string, string) {
		at := strings.LastIndex(id, ".")
		return id[:at], id[at+1:]
	}
	own, name := cut(page.Target)
	g := &ProofGraph{Target: page.Target, Name: name}
	if page.Definition != nil {
		d := *page.Definition
		d.Families = make([]ProofFamilyUses, len(page.Definition.Families))
		for i, f := range page.Definition.Families {
			d.Families[i] = ProofFamilyUses{Family: f.Family, Count: f.Count}
			for _, user := range f.Users {
				require.Empty(t, user.Status, "a user's stratum is its family's file's to say")
				if status := unit(family(f.Family), user.Name).Status; status != "proved" {
					user.Status = status
				}
				d.Families[i].Users = append(d.Families[i].Users, user)
			}
		}
		g.Definition = &d
	}
	for _, laid := range page.Grains {
		grain := ProofGrain{Key: laid.Key, Allowance: laid.Allowance, Theorems: laid.Theorems, PerFamily: laid.PerFamily,
			Width: laid.Width, Height: laid.Height, Block: laid.Block, Axis: laid.Axis, Line: laid.Line,
			Columns: laid.Columns, Nodes: make([]ProofNode, len(laid.Nodes)), Edges: make([]ProofEdge, len(laid.Edges)), Groups: laid.Groups}
		for i, n := range laid.Nodes {
			column := laid.Columns[n.Column]
			node := ProofNode{Column: n.Column, X: column.X, Y: n.Y, W: column.W, Ambient: n.Ambient, Target: n.Target, Use: n.Use,
				Users: n.Users, Families: n.Families, Statements: []ProofStatement{}}
			switch n.Use {
			case useFamily:
				node.ID, node.Name, node.Family, node.Gloss = n.ID, familyTail(n.ID), n.ID, family(n.ID).Gloss
			case useMore:
				node.ID, node.Name = n.ID, fmt.Sprintf("%d more families", n.Families)
			default:
				node.ID = page.Units[n.Unit]
				of, name := cut(node.ID)
				facts := unit(family(of), name)
				node.Name, node.Family, node.Own, node.Definition = name, of, of == own, facts.Definition
				node.Status, node.Theorems, node.Cards, node.Gloss = facts.Status, facts.Theorems, facts.Cards, facts.Gloss
				for _, m := range facts.Members {
					node.Statements = append(node.Statements, m.ProofStatement)
				}
			}
			grain.Nodes[i] = node
		}
		for i, e := range laid.Edges {
			grain.Edges[i] = ProofEdge{S: grain.Nodes[e.S].ID, T: grain.Nodes[e.T].ID, Via: e.Via, Y1: e.Y1, Y2: e.Y2}
		}
		g.Grains = append(g.Grains, grain)
	}
	return g
}

// A unit's page holds its graph's layout, and the layout with what the
// families' files say of the units drawn is the unit's graph, a node's
// count of steps left out: a page says nothing a family's file says.
// A family's file of pages holds the page of each of its units under the
// unit's name, a door call's under the call's and none under a part's:
// the script reads a part's page as the call's, the unit the family's
// file lists the part under.
func TestSitePage(t *testing.T) {
	c, fold := load(t)
	s := NewSite(c, "xugo browse")
	targets := append(sample(c, fold, 211), mostCited(c, fold))
	definitions := 0
	for _, target := range targets {
		data := encode(s.unitPage(target))
		for _, said := range []string{`"statements"`, `"text"`, `"gloss"`, `"status"`, `"name":"` + fold.name(target) + `"`} {
			if said == `"name":"`+fold.name(target)+`"` && !fold.theorem(target) {
				continue // a definition's page names its users, and one may bear its name
			}
			require.NotContains(t, string(data), said, "%s's page says what a family's file says", target)
		}
		var page SitePage
		require.NoError(t, json.Unmarshal(data, &page))
		require.Equal(t, target, page.Target)
		require.IsIncreasing(t, append([]string{""}, page.Units...), target)

		want, err := Proof(c, target)
		require.NoError(t, err)
		if want.Definition != nil {
			definitions++
		}
		for gi := range want.Grains {
			for ni := range want.Grains[gi].Nodes {
				want.Grains[gi].Nodes[ni].Steps = 0
			}
		}
		require.JSONEq(t, string(encode(want)), string(encode(joined(t, s, &page))), target)
	}
	require.Greater(t, definitions, 3, "the sample holds definitions")

	door := c.Doors[0]
	var pages SiteProofs
	siteFile(t, s, siteProofDir+door.Family+".json", &pages)
	var said SiteFamily
	siteFile(t, s, siteFamilyDir+door.Family+".json", &said)
	require.Len(t, pages, len(said.Units))
	for _, u := range said.Units {
		require.Contains(t, pages, u.Name)
		require.JSONEq(t, string(encode(s.unitPage(door.Family+"."+u.Name))), string(encode(pages[u.Name])), u.Name)
	}
	call := fold.name(door.ID)
	require.Equal(t, door.ID, pages[call].Target)
	listed := said.Units[slices.IndexFunc(said.Units, func(u SiteUnit) bool { return u.Name == call })]
	parts := 0
	for _, m := range c.Members {
		if fold.of(m.ID) != door.ID || m.ID == door.ID {
			continue
		}
		part := strings.TrimPrefix(m.ID, door.Family+".")
		require.NotContains(t, pages, part, "a part of %s has no page of its own", door.ID)
		require.True(t, slices.ContainsFunc(listed.Members, func(st SiteMember) bool { return st.Member == part }), part)
		parts++
	}
	require.Positive(t, parts, "%s registered members of its own", door.ID)
	_, err := s.File(siteProofDir + "no_such_family.json")
	require.ErrorIs(t, err, ErrNoPage)
	require.ErrorContains(t, err, "names no family")
}

// counts counts, for every unit, what the cone of its own graph counts.
func TestSiteCounts(t *testing.T) {
	c, fold := load(t)
	under := fold.counts()
	require.Len(t, under, len(fold.units()))
	for _, u := range sample(c, fold, 401) {
		k := fold.cone(u)
		theorems, cards := k.under(k.index[u])
		require.Equal(t, [2]int{theorems, cards}, under[u], u)
	}
}

// A unit's own page is proof.html written for it: the same page but for
// its head, which says where the site's directory is, its title and its
// description, and its sidebar as written, which names the unit, states
// it, glosses it and links what it uses and what uses it. A site written
// holds the pages of the units it is told to, after its other files; a
// site served answers any unit's. A name that is no unit, or a part of a
// door call, has none.
func TestSiteOwnPages(t *testing.T) {
	c, fold := load(t)
	s := NewSite(c, "xugo browse --write")
	var theorem, definition string
	var said SiteUnit
	for _, f := range c.Families {
		family, err := s.family(f)
		require.NoError(t, err)
		for _, u := range family.Units {
			id := f.Name + "." + u.Name
			switch {
			case theorem == "" && !u.Definition && fold.byDoor[id] == nil && u.Gloss != "" && len(u.Uses) > 0 && len(u.UsedBy) > 0:
				theorem, said = id, u
			case definition == "" && u.Definition && fold.byDoor[id] == nil:
				definition = id
			}
		}
	}
	require.NotEmpty(t, theorem)
	require.NotEmpty(t, definition)

	require.Error(t, s.Own(map[string]string{"no_such_family.NoSuchMember": "nothing"}))
	part := c.Doors[0].Parts[0].Member
	require.Error(t, s.Own(map[string]string{part: "a part"}), "%s is drawn as its door call", part)
	require.Empty(t, s.own, "a refused list names no page")

	used := said.Uses[0]
	require.NotContains(t, []string{theorem, definition}, used)
	require.NoError(t, s.Own(map[string]string{theorem: `a theorem & its "words"`, definition: "", used: ""}))
	paths := s.Paths()
	own := []string{MemberPage(definition), MemberPage(theorem), MemberPage(used)}
	slices.Sort(own)
	require.Equal(t, own, paths[len(paths)-3:], "the own pages come last, in id order")
	for _, path := range own {
		id, ok := memberAt(path)
		require.True(t, ok, path)
		require.Equal(t, path, MemberPage(id))
	}

	// Every page names the units given a page of their own, for the
	// script's links to lead there.
	ids := []string{definition, theorem, used}
	slices.Sort(ids)
	for _, path := range append([]string{siteFamiliesPage, siteProofPage}, own...) {
		data, err := s.File(path)
		require.NoError(t, err, path)
		require.Contains(t, string(data), "const OWN = new Set("+string(encode(ids))+");", path)
	}

	generic, err := s.File(siteProofPage)
	require.NoError(t, err)
	require.Contains(t, string(generic), "<title>XuGo proof graph</title>")
	require.NotContains(t, string(generic), `<div class="prerendered"`)
	require.NotContains(t, string(generic), "<base ")

	data, err := s.File(MemberPage(theorem))
	require.NoError(t, err)
	page := string(data)
	depth := strings.Count(MemberPage(theorem), "/")
	require.Contains(t, page, `<base href="`+strings.Repeat("../", depth)+`" />`)
	require.Contains(t, page, "<title>a theorem &amp; its &#34;words&#34; · XuGo</title>")
	require.Contains(t, page, `<meta name="description" content="`+html.EscapeString(glossText(said.Gloss))+`" />`)
	require.NotEmpty(t, glossText(said.Gloss))
	require.Contains(t, page, `data-member="`+theorem+`"`)
	require.Contains(t, page, `<div class="statement">`+html.EscapeString(said.Members[0].Text)+`</div>`)
	// A unit with a page of its own is linked there, any other to
	// proof.html, each page at its path without ".html": used is one, a
	// unit citing the theorem the other.
	for _, id := range append(slices.Clone(said.Uses), said.UsedBy...) {
		link := "proof?m=" + pathEscape(id)
		if id == used || id == definition {
			link = pathEscape(strings.TrimSuffix(MemberPage(id), ".html"))
		}
		require.Equal(t, link, s.link(id), id)
		require.Contains(t, sideOf(page), `<a href="`+html.EscapeString(link)+`">`, "%s is linked", id)
	}
	require.NotEqual(t, used, said.UsedBy[0])
	require.Contains(t, sideOf(page), `<a href="`+html.EscapeString("proof?m="+pathEscape(said.UsedBy[0]))+`">`)
	require.Contains(t, sideOf(page), `<div class="side-path mono muted"><a href="`+html.EscapeString(familyLink(fold.family(theorem)))+`">`,
		"the family is linked to its own page")
	require.NotContains(t, sideOf(page), `.html"`, "a link names a page by its path without .html")
	// Outside its head and its sidebar the page is proof.html.
	head := page[strings.Index(page, "<base "):strings.Index(page, "<script>document.documentElement")]
	rest := strings.Replace(strings.Replace(page, head, "<title>XuGo proof graph</title>\n", 1), sideOf(page), "", 1)
	require.Equal(t, string(generic), rest)

	data, err = s.File(MemberPage(definition))
	require.NoError(t, err)
	require.Contains(t, string(data), "<title>"+fold.name(definition)+" — XuGo definition</title>", "an empty title leaves the name")
	require.NotContains(t, sideOf(string(data)), "side-head", "a definition's own page leaves what it is built from and who uses it to the drawing")

	// Served, any unit has its own page, titled by its name.
	other := sample(c, fold, 997)
	for _, u := range other {
		if fold.byDoor[u] == nil && strings.Contains(u, ".") {
			_, err := s.File(MemberPage(u))
			require.NoError(t, err, u)
		}
	}
	_, err = s.File(MemberPage(part))
	require.ErrorIs(t, err, ErrNoPage)
	_, err = s.File("member/no_such_family/NoSuchMember.html")
	require.ErrorIs(t, err, ErrNoPage)
	_, err = s.File("member/NoFamily.html")
	require.ErrorIs(t, err, ErrNoPage)
}

// A family's own page is index.html written for it: the same page but
// for its head, which says where the site's directory is, its title and
// its description, and its sidebar as written, which names the family,
// glosses it, opens its README, links the families it imports and those
// importing it, and lists its units, each linked to its page, glossed
// and stated. Every family has one, written and served; a path that
// names no family has none.
func TestSiteFamilyPages(t *testing.T) {
	c, _ := load(t)
	s := NewSite(c, "xugo browse --write")
	laid, err := s.layout()
	require.NoError(t, err)
	imports, importers := map[string][]string{}, map[string][]string{}
	for _, e := range laid.Edges {
		imports[e.S] = append(imports[e.S], e.T)
		importers[e.T] = append(importers[e.T], e.S)
	}
	var name string
	var said *SiteFamily
	for _, f := range c.Families {
		family, err := s.family(f)
		require.NoError(t, err)
		if len(imports[f.Name]) > 0 && len(importers[f.Name]) > 0 && family.Gloss != "" && len(family.Intro) > 0 &&
			slices.ContainsFunc(family.Units, func(u SiteUnit) bool { return u.Definition }) &&
			slices.ContainsFunc(family.Units, func(u SiteUnit) bool { return !u.Definition && u.Gloss != "" }) {
			name, said = f.Name, family
			break
		}
	}
	require.NotEmpty(t, name, "the corpus has a family with imports, importers, a gloss, a README, definitions and theorems")

	paths := s.Paths()
	for _, f := range c.Families {
		require.Contains(t, paths, FamilyPage(f.Name))
		at, ok := familyAt(FamilyPage(f.Name))
		require.True(t, ok, f.Name)
		require.Equal(t, f.Name, at)
	}

	data, err := s.File(FamilyPage(name))
	require.NoError(t, err)
	page := string(data)
	depth := strings.Count(FamilyPage(name), "/")
	require.Contains(t, page, `<base href="`+strings.Repeat("../", depth)+`" />`)
	require.Contains(t, page, "<title>"+html.EscapeString(name+": "+glossText(said.Gloss)+" · XuGo")+"</title>")
	k := slices.IndexFunc(said.Intro, func(b ReadmeBlock) bool { return b.Text != "" && !b.Code })
	require.GreaterOrEqual(t, k, 0, "%s's README opens with a paragraph", name)
	require.NotEmpty(t, glossText(said.Intro[k].Text))
	require.Contains(t, page, `<meta name="description" content="`+html.EscapeString(glossText(said.Intro[k].Text))+`" />`)
	side := sideOf(page)
	require.Contains(t, side, `<div class="prerendered" data-family="`+name+`">`)
	require.Contains(t, side, `<div class="side-gloss">`+glossHTML(said.Gloss)+`</div>`)
	require.Contains(t, side, `<div class="readme">`+readmeHTML(said.Intro)+`</div>`)
	for _, f := range append(slices.Clone(imports[name]), importers[name]...) {
		require.Contains(t, side, `<li><a href="`+html.EscapeString(familyLink(f))+`">`+f+`</a></li>`, "%s is linked", f)
	}
	for _, u := range said.Units {
		require.Contains(t, side, `<a href="`+html.EscapeString(s.link(name+"."+u.Name))+`">`+html.EscapeString(u.Name)+`</a>`, "%s is linked", u.Name)
		if u.Gloss != "" {
			require.Contains(t, side, `<div class="unit-gloss">`+glossHTML(u.Gloss)+`</div>`, u.Name)
		}
		for _, m := range u.Members {
			require.Contains(t, side, `<div class="statement">`+html.EscapeString(m.Text)+`</div>`, u.Name)
		}
	}
	require.NotContains(t, side, `.html"`, "a link names a page by its path without .html")
	require.Equal(t, "family/"+pathEscape(name), familyLink(name))

	// Outside its head and its sidebar the page is index.html.
	generic, err := s.File(siteFamiliesPage)
	require.NoError(t, err)
	require.NotContains(t, string(generic), `<div class="prerendered"`)
	require.NotContains(t, string(generic), "<base ")
	head := page[strings.Index(page, "<base "):strings.Index(page, "<script>document.documentElement")]
	rest := strings.Replace(strings.Replace(page, head, "<title>XuGo family graph</title>\n", 1), side, "", 1)
	require.Equal(t, string(generic), rest)

	_, err = s.File(FamilyPage("no_such_family"))
	require.ErrorIs(t, err, ErrNoPage)
	_, err = s.File(siteFamilyPageDir + ".html")
	require.ErrorIs(t, err, ErrNoPage)
}

// sideOf is the sidebar an own page, a member's or a family's, is
// written with: what the page's sidebar holds, up to the close of its
// body and of the sidebar.
func sideOf(page string) string {
	from := strings.Index(page, `<div class="prerendered"`)
	return page[from:strings.Index(page, "</div>\n  </aside>")]
}

// A chapter's words are marked up as the script marks them: a formula
// set as it is, code kept from the marks, a link as its words; and
// read as plain text, the marks gone.
func TestGlossMarkup(t *testing.T) {
	words := "the *open* map `f*g` of **two** [spaces](x.md) under \x02<math><mi>x</mi><mo>&lt;</mo></math>\x03, a*b"
	require.Equal(t,
		"the <em>open</em> map <code>f*g</code> of <strong>two</strong> spaces under <math><mi>x</mi><mo>&lt;</mo></math>, a*b",
		glossHTML(words))
	require.Equal(t, "the open map f*g of two spaces under x<, a*b", glossText(words))
	require.Equal(t, "&lt;b&gt; &amp; c", glossHTML("<b> & c"))
}

// The site served answers its files by their paths, "/" being the
// family graph's page and a page answered at its path without ".html"
// as well, and refuses what is no reading.
func TestSiteServed(t *testing.T) {
	c, fold := load(t)
	s := NewSite(c, "xugo browse")
	server := httptest.NewServer(s)
	defer server.Close()
	get := func(path string) (int, string, string) {
		answer, err := http.Get(server.URL + path)
		require.NoError(t, err)
		defer answer.Body.Close()
		body, err := io.ReadAll(answer.Body)
		require.NoError(t, err)
		require.Equal(t, "no-store", answer.Header.Get("Cache-Control"), path)
		return answer.StatusCode, answer.Header.Get("Content-Type"), string(body)
	}
	for path, file := range map[string]string{
		"/":           siteFamiliesPage,
		"/index.html": siteFamiliesPage,
		"/proof.html": siteProofPage,
		"/proof":      siteProofPage,
		"/" + strings.TrimSuffix(MemberPage(fold.units()[0]), ".html"): MemberPage(fold.units()[0]),
		"/" + familyLink(c.Families[0].Name):                           FamilyPage(c.Families[0].Name),
		"/" + siteFamilies:                                             siteFamilies,
		"/" + siteFamilyDir + c.Families[0].Name + ".json":             siteFamilyDir + c.Families[0].Name + ".json",
		"/" + siteProofDir + c.Families[0].Name + ".json":              siteProofDir + c.Families[0].Name + ".json",
	} {
		status, kind, body := get(path)
		require.Equal(t, http.StatusOK, status, path)
		want, err := s.File(file)
		require.NoError(t, err)
		require.Equal(t, string(want), body, path)
		if strings.HasSuffix(file, ".html") {
			require.Equal(t, "text/html; charset=utf-8", kind, path)
		} else {
			require.Equal(t, "application/json; charset=utf-8", kind, path)
		}
	}
	status, _, body := get("/" + siteProofDir + "no_such_family.json")
	require.Equal(t, http.StatusNotFound, status)
	require.Contains(t, body, "names no family")
	status, _, _ = get("/no/such/page")
	require.Equal(t, http.StatusNotFound, status)
	answer, err := http.Post(server.URL+"/", "text/plain", strings.NewReader("x"))
	require.NoError(t, err)
	answer.Body.Close()
	require.Equal(t, http.StatusMethodNotAllowed, answer.StatusCode)
}

// The site's paths name every family three times, its file, the pages
// of its units and its own page, and the family of every unit; a site
// written holds at each path the file the site answers there; it
// is written into an empty directory, and two paths a file system may
// take for one are refused.
func TestSiteWritten(t *testing.T) {
	c, fold := load(t)
	s := NewSite(c, "xugo browse --write")
	paths := s.Paths()
	seen := map[string]bool{}
	families, proofs, familyPages := 0, 0, 0
	for _, path := range paths {
		require.False(t, seen[strings.ToLower(path)], "%s is a path twice, the case of its letters aside", path)
		seen[strings.ToLower(path)] = true
		switch {
		case strings.HasPrefix(path, siteFamilyDir):
			require.NotNil(t, fold.byFamily[strings.TrimSuffix(strings.TrimPrefix(path, siteFamilyDir), ".json")], path)
			families++
		case strings.HasPrefix(path, siteProofDir):
			require.NotNil(t, fold.byFamily[strings.TrimSuffix(strings.TrimPrefix(path, siteProofDir), ".json")], path)
			proofs++
		case strings.HasPrefix(path, siteFamilyPageDir):
			name, ok := familyAt(path)
			require.True(t, ok, path)
			require.NotNil(t, fold.byFamily[name], path)
			familyPages++
		}
	}
	require.Equal(t, len(c.Families), families)
	require.Equal(t, len(c.Families), proofs)
	require.Equal(t, len(c.Families), familyPages)
	require.Len(t, paths, 3+families+proofs+familyPages)
	for _, m := range c.Members {
		require.True(t, seen[strings.ToLower(siteProofDir+fold.family(fold.of(m.ID))+".json")], "%s has no page", m.ID)
	}

	// A spread of the paths is written as the whole is.
	some := []string{siteFamiliesPage, siteProofPage, siteFamilies}
	for i, path := range paths[3:] {
		if i%397 == 0 {
			some = append(some, path)
		}
	}
	dir := filepath.Join(t.TempDir(), "site")
	size, err := s.write(dir, some)
	require.NoError(t, err)
	require.Equal(t, len(some), size.Files)
	bytes := int64(0)
	for _, path := range some {
		want, err := s.File(path)
		require.NoError(t, err)
		got, err := os.ReadFile(filepath.Join(dir, filepath.FromSlash(path)))
		require.NoError(t, err, path)
		require.Equal(t, string(want), string(got), path)
		bytes += int64(len(got))
	}
	require.Equal(t, bytes, size.Bytes)

	_, err = s.Write(dir)
	require.ErrorContains(t, err, "is not empty")
	_, err = s.write(t.TempDir(), []string{siteProofDir + "a/b.Name.json", siteProofDir + "a/b.name.json"})
	require.ErrorContains(t, err, "differ by the case of a letter alone")
	_, err = s.write(t.TempDir(), []string{"no/such/file"})
	require.True(t, errors.Is(err, ErrNoPage))
}
