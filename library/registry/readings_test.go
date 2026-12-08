package registry

import (
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/prover/proof"
)

// hypothesisOf is a structure law's hypothesis `S(comps)`: a fact of
// its structure at the law's own components.
func hypothesisOf(law *ProofEntry) core.Term {
	v := view()
	v.prepare()
	return v.shapes[law].hypothesis
}

// chain names the projections a fact was read through.
func chain(p Projected) []string {
	var out []string
	for _, e := range p.Through {
		out = append(out, e.Name)
	}
	return out
}

// A tower of three structures: a pointed magma projects to a magma
// (its operation), a magma projects to a point (its own distinguished
// element, a derived component), and each level states one law
// besides. The projections and the laws are registered with stub
// builds — a reading reads statements, never proofs — and the derived
// facts and statements are checked letter for letter.
func TestProjectedFromWalksTheProjections(t *testing.T) {
	fam := NewFamily("zz_readings_view", nil)
	stub := Bare(func(*proof.ProverEnv) (proof.Thm, *proof.Proof) { return nil, nil })
	magma := fam.DefineStructure(DefEntry{
		Name: "Magma", Const: "zz_rv_magma", Type: "(A → A → A) → A → bool",
		Equations: []string{"∀op:(A → A → A). ∀e:A. zz_rv_magma(op, e) ⇔ (∀x y:A. op(x, y) = op(x, y))"},
	})
	pointed := fam.DefineStructure(DefEntry{
		Name: "PointedMagma", Const: "zz_rv_pointed", Type: "(A → A → A) → A → bool",
		Equations: []string{"∀op:(A → A → A). ∀e:A. zz_rv_pointed(op, e) ⇔ zz_rv_magma(op, e) ∧ op(e, e) = e"},
	})
	point := fam.DefineStructure(DefEntry{
		Name: "Point", Const: "zz_rv_point", Type: "A → bool",
		Equations: []string{"∀e:A. zz_rv_point(e) ⇔ e = e"},
	})
	law := func(name string, statement dsl.Statement) *ProofEntry {
		headline, err := statement.Text()
		require.NoError(t, err)
		return fam.Add(ProofEntry{Name: name, Build: BuildSpec{Fn: stub.Fn, Headline: headline}})
	}
	// The magma: one law, and a projection to the point at a DERIVED
	// component, the operation at the element.
	idem := law("Idem", magma.Statement("∀x:A. op(x, x) = op(x, x)"))
	toPoint := law("ToPoint", magma.Statement("zz_rv_point(op(e, e))"))
	// The pointed magma: the projection to its magma, and one law.
	underlying := law("Underlying", pointed.Statement("zz_rv_magma(op, e)"))
	fixed := law("Fixed", pointed.Statement("op(e, e) = e"))
	// The point: one law, and a projection BACK to a pointed magma — a
	// cycle the walk must not follow into a structure it has visited.
	trivial := law("Trivial", point.Statement("e = e"))
	back := law("Back", point.Statement("zz_rv_pointed((λx:A. λy:A. e), e)"))
	// A law of the magma stated at a fixed type: not readable at a fact
	// whose components are at a letter.
	atNum := law("AtNum", dsl.Statement{Binders: "∀op:(num → num → num). ∀e:num. ∀x:num.", Hypotheses: []string{"zz_rv_magma(op, e)"}, Conclusion: "op(x, x) = op(x, x)"})

	var projections []string
	for _, p := range Projections() {
		if p.Law.Family() == fam {
			projections = append(projections, p.Law.Name+": "+p.From+" -> "+p.To)
		}
	}
	require.Equal(t, []string{
		"zz_readings_view.ToPoint: zz_rv_magma -> zz_rv_point",
		"zz_readings_view.Underlying: zz_rv_pointed -> zz_rv_magma",
		"zz_readings_view.Back: zz_rv_point -> zz_rv_pointed",
	}, projections, "a projection is a law whose body states another structure; Idem, Fixed, Trivial and AtNum are none")
	_, isProjection := ProjectionOf(fixed)
	require.False(t, isProjection)
	require.Equal(t, []*ProofEntry{idem, toPoint, atNum}, LawsOf("zz_rv_magma"), "the laws of a structure, in registration order")

	// From a pointed magma, breadth-first: its magma through Underlying,
	// then the point through ToPoint. Back states a pointed magma, which
	// the chain has visited, so the walk stops at it.
	from := ProjectedFrom(hypothesisOf(underlying))
	require.Len(t, from, 2)
	require.Equal(t, []string{"zz_readings_view.Underlying"}, chain(from[0]))
	require.Equal(t, "zz_rv_magma", from[0].Structure)
	require.Equal(t, "zz_rv_magma(op, e)", ext.PrintTerm(from[0].Fact.Conclusion()))
	require.Equal(t, 1, from[0].Fact.NumHyps(), "the fact stands under the root fact it was read from")
	require.Equal(t, "zz_rv_pointed(op, e)", ext.PrintTerm(from[0].Fact.Hyp(0)))
	require.Nil(t, from[0].Entry)
	require.Equal(t, []string{"zz_readings_view.Underlying", "zz_readings_view.ToPoint"}, chain(from[1]))
	require.Equal(t, "zz_rv_point", from[1].Structure)
	require.Equal(t, "zz_rv_point(op(e, e))", ext.PrintTerm(from[1].Fact.Conclusion()), "a derived component is the term it is")
	require.Equal(t, 2, from[1].Depth())

	// The laws of each structure are values at its fact: the body at
	// the fact's components, under the root fact.
	read, err := from[0].Read(idem)
	require.NoError(t, err)
	require.Equal(t, "⊢ ∀op.∀e.(zz_rv_pointed(op, e) ⇒ (∀x.(op(x, x) = op(x, x))))", prop.PrintProp(read.Statement),
		"the derived statement is the law's body at the projection's components, closed over the root fact's")
	require.Equal(t, []*ProofEntry{underlying}, read.Through)
	require.False(t, read.StandsOnCard())
	read, err = from[1].Read(trivial)
	require.NoError(t, err)
	require.Equal(t, "⊢ ∀op.∀e.(zz_rv_pointed(op, e) ⇒ (op(e, e) = op(e, e)))", prop.PrintProp(read.Statement), "the point's law at the derived component")
	require.Equal(t, 2, read.Depth())
	require.Same(t, underlying, read.Root())
	// A law stated at a type the fact's components do not fit is
	// refused, with the reading's refusal.
	_, err = from[0].Read(atNum)
	require.ErrorContains(t, err, "does not fit the binder")

	// From a point: the pointed magma at the trivial operation through
	// Back, then its magma through Underlying; ToPoint states a point,
	// which the chain has visited.
	viaBack := ProjectedFrom(hypothesisOf(back))
	require.Len(t, viaBack, 2)
	require.Equal(t, []string{"zz_readings_view.Back"}, chain(viaBack[0]))
	require.Equal(t, []string{"zz_readings_view.Back", "zz_readings_view.Underlying"}, chain(viaBack[1]))
	read, err = viaBack[0].Read(fixed)
	require.NoError(t, err)
	require.Equal(t, "⊢ ∀e.(zz_rv_point(e) ⇒ (e = e))", prop.PrintProp(read.Statement),
		"a derived component is substituted as the term it is, and the body handed over β-normal")

	// A term that states no structure, or a structure no projection
	// leaves, projects to nothing.
	x := ext.Var("x", core.TypeBool())
	require.Nil(t, ProjectedFrom(x.Eq(x)))
}

// A law whose type letter no component fixes is read with that letter
// kept apart from the instance's: the reading pins the components'
// letters and leaves the loose one a variable of the derived
// statement, renamed where the instance already carries it.
func TestReadingsLooseLetterStaysApart(t *testing.T) {
	fam := NewFamily("zz_readings_loose", nil)
	stub := Bare(func(*proof.ProverEnv) (proof.Thm, *proof.Proof) { return nil, nil })
	tagged := fam.DefineStructure(DefEntry{
		Name: "Tagged", Const: "zz_rl_tagged", Type: "A → B → bool",
		Equations: []string{"∀a:A. ∀b:B. zz_rl_tagged(a, b) ⇔ a = a ∧ b = b"},
	})
	one := fam.DefineStructure(DefEntry{
		Name: "One", Const: "zz_rl_one", Type: "A → bool",
		Equations: []string{"∀a:A. zz_rl_one(a) ⇔ a = a"},
	})
	law := func(name string, statement dsl.Statement) *ProofEntry {
		headline, err := statement.Text()
		require.NoError(t, err)
		return fam.Add(ProofEntry{Name: name, Build: BuildSpec{Fn: stub.Fn, Headline: headline}})
	}
	first := law("First", tagged.Statement("zz_rl_one(a)"))
	// The law's B is loose: no component of zz_rl_one carries it, and
	// the instance — the tagged pair — carries a B of its own.
	loose := law("Loose", one.Statement("∀f:(A → B). f(a) = f(a)"))
	from := ProjectedFrom(hypothesisOf(first))
	require.Len(t, from, 1)
	read, err := from[0].Read(loose)
	require.NoError(t, err)
	require.Equal(t, "⊢ ∀a.∀b.(zz_rl_tagged(a, b) ⇒ (∀f.(f(a) = f(a))))", prop.PrintProp(read.Statement))
	f := ext.MatchesFORALL(ext.MatchesFORALL(read.Statement.Conclusion()).Body())
	_, body, _ := ext.MatchesIMPLY(f.Body())
	var letters []string
	for _, v := range ext.MatchesFORALL(body).Var().Type().TypeVars() {
		letters = append(letters, string(v.Name()))
	}
	require.Equal(t, []string{"A", "C"}, letters,
		"the law's loose B is renamed away from the instance's B; the instance's A is the law's A")
}

// A fact two chains derive is listed once, at a shortest: a root
// projects to a group and, straight, to the group's monoid, and the
// group projects to that monoid too. Over several roots the same holds
// (EachFactOnce).
func TestProjectedFromListsAFactOnce(t *testing.T) {
	fam := NewFamily("zz_readings_once", nil)
	stub := Bare(func(*proof.ProverEnv) (proof.Thm, *proof.Proof) { return nil, nil })
	monoid := fam.DefineStructure(DefEntry{
		Name: "Monoid", Const: "zz_ro_monoid", Type: "(A → A → A) → A → bool",
		Equations: []string{"∀op:(A → A → A). ∀e:A. zz_ro_monoid(op, e) ⇔ (∀x:A. op(x, e) = x) ∧ (∀x:A. op(e, x) = x)"},
	})
	group := fam.DefineStructure(DefEntry{
		Name: "Group", Const: "zz_ro_group", Type: "(A → A → A) → A → bool",
		Equations: []string{"∀op:(A → A → A). ∀e:A. zz_ro_group(op, e) ⇔ zz_ro_monoid(op, e) ∧ (∀x:A. op(x, e) = x)"},
	})
	root := fam.DefineStructure(DefEntry{
		Name: "Root", Const: "zz_ro_root", Type: "(A → A → A) → A → bool",
		Equations: []string{"∀op:(A → A → A). ∀e:A. zz_ro_root(op, e) ⇔ zz_ro_group(op, e)"},
	})
	law := func(name string, statement dsl.Statement) *ProofEntry {
		headline, err := statement.Text()
		require.NoError(t, err)
		return fam.Add(ProofEntry{Name: name, Build: BuildSpec{Fn: stub.Fn, Headline: headline}})
	}
	toGroup := law("ToGroup", root.Statement("zz_ro_group(op, e)"))
	toMonoid := law("ToMonoid", group.Statement("zz_ro_monoid(op, e)"))
	law("Straight", root.Statement("zz_ro_monoid(op, e)"))
	law("LeftUnit", monoid.Statement("∀x:A. op(e, x) = x"))

	chains := func(projected []Projected) [][]string {
		var out [][]string
		for _, p := range projected {
			out = append(out, chain(p))
		}
		return out
	}
	fromRoot := ProjectedFrom(hypothesisOf(toGroup))
	require.Equal(t, [][]string{{"zz_readings_once.ToGroup"}, {"zz_readings_once.Straight"}}, chains(fromRoot),
		"the monoid through ToGroup and ToMonoid is the monoid Straight states")
	fromGroup := ProjectedFrom(hypothesisOf(toMonoid))
	require.Equal(t, [][]string{{"zz_readings_once.ToMonoid"}}, chains(fromGroup))
	require.Equal(t, [][]string{{"zz_readings_once.ToGroup"}, {"zz_readings_once.Straight"}}, chains(EachFactOnce(append(fromRoot, fromGroup...))),
		"the two roots' monoid is one fact, kept at the chain listed first among the shortest")
}

// An instance entry states a bare structure fact, and what the corpus's
// instance entries project to is derived once and kept: each fact
// names the entry its chain is read at and stands under no hypothesis,
// a law read at it states its body outright, and an entry registered
// later is read when the list is next asked for.
func TestProjectedFromInstances(t *testing.T) {
	fam := NewFamily("zz_readings_instances", nil)
	stub := Bare(func(*proof.ProverEnv) (proof.Thm, *proof.Proof) { return nil, nil })
	inner := fam.DefineStructure(DefEntry{
		Name: "Inner", Const: "zz_ri_inner", Type: "(A → A) → bool",
		Equations: []string{"∀f:(A → A). zz_ri_inner(f) ⇔ (∀x:A. f(x) = f(x))"},
	})
	outer := fam.DefineStructure(DefEntry{
		Name: "Outer", Const: "zz_ri_outer", Type: "(A → A) → bool",
		Equations: []string{"∀f:(A → A). zz_ri_outer(f) ⇔ zz_ri_inner(f)"},
	})
	fam.Define(DefEntry{Name: "Id", Const: "zz_ri_id", Type: "bool → bool", Equations: []string{"∀b:bool. zz_ri_id(b) ⇔ b"}})
	fam.Define(DefEntry{Name: "Not", Const: "zz_ri_not", Type: "bool → bool", Equations: []string{"∀b:bool. zz_ri_not(b) ⇔ ¬b"}})
	law := func(name string, statement dsl.Statement) *ProofEntry {
		headline, err := statement.Text()
		require.NoError(t, err)
		return fam.Add(ProofEntry{Name: name, Build: BuildSpec{Fn: stub.Fn, Headline: headline}})
	}
	toInner := law("ToInner", outer.Statement("zz_ri_inner(f)"))
	same := law("Same", inner.Statement("∀x:A. f(x) = f(x)"))
	instance := fam.Add(ProofEntry{Name: "IdOuter", Build: BuildSpec{Fn: stub.Fn, Headline: "zz_ri_outer(zz_ri_id)"}})

	at := func(entry *ProofEntry) []Projected {
		var out []Projected
		for _, p := range ProjectedFromInstances() {
			if p.Entry == entry {
				out = append(out, p)
			}
		}
		return out
	}
	projected := at(instance)
	require.Len(t, projected, 1)
	require.Equal(t, []*ProofEntry{toInner}, projected[0].Through)
	require.Equal(t, "zz_ri_inner(zz_ri_id)", ext.PrintTerm(projected[0].Fact.Conclusion()))
	require.Zero(t, projected[0].Fact.NumHyps(), "an entry's fact stands under no hypothesis")
	read, err := projected[0].Read(same)
	require.NoError(t, err)
	require.Equal(t, "⊢ ∀x.(zz_ri_id(x) ⇔ zz_ri_id(x))", prop.PrintProp(read.Statement), "the body outright: the entry states the root fact")
	require.Zero(t, read.Sequent().NumHyps())

	second := fam.Add(ProofEntry{Name: "NotOuter", Build: BuildSpec{Fn: stub.Fn, Headline: "zz_ri_outer(zz_ri_not)"}})
	require.Len(t, at(second), 1, "an entry registered later is read at the next ask")
	require.Len(t, at(instance), 1)
}

// The first-level door reads the laws of the structure a projection
// states and no chain further: the index lists them under the
// projection law, and `xugo query` reads the corpus once per question.
// What it serves is what the projection's own hypothesis projects to
// through it, statement for statement.
func TestReadableDirectlyThroughIsTheFirstLevel(t *testing.T) {
	fam := NewFamily("zz_readings_direct", nil)
	stub := Bare(func(*proof.ProverEnv) (proof.Thm, *proof.Proof) { return nil, nil })
	inner := fam.DefineStructure(DefEntry{
		Name: "Inner", Const: "zz_rd_inner", Type: "(A → A → A) → A → bool",
		Equations: []string{"∀op:(A → A → A). ∀e:A. zz_rd_inner(op, e) ⇔ op(e, e) = e"},
	})
	point := fam.DefineStructure(DefEntry{
		Name: "Point", Const: "zz_rd_point", Type: "A → bool",
		Equations: []string{"∀e:A. zz_rd_point(e) ⇔ e = e"},
	})
	left := fam.DefineStructure(DefEntry{
		Name: "Left", Const: "zz_rd_left", Type: "(A → A → A) → A → bool",
		Equations: []string{"∀op:(A → A → A). ∀e:A. zz_rd_left(op, e) ⇔ zz_rd_inner(op, e)"},
	})
	law := func(name string, statement dsl.Statement) *ProofEntry {
		headline, err := statement.Text()
		require.NoError(t, err)
		return fam.Add(ProofEntry{Name: name, Build: BuildSpec{Fn: stub.Fn, Headline: headline}})
	}
	fromLeft := law("FromLeft", left.Statement("zz_rd_inner(op, e)"))
	fixed := law("Fixed", inner.Statement("op(e, e) = e"))
	law("ToPoint", inner.Statement("zz_rd_point(op(e, e))"))
	law("Trivial", point.Statement("e = e"))

	names := func(readables []Readable) []string {
		var out []string
		for _, r := range readables {
			out = append(out, r.Law.Name)
		}
		return out
	}
	direct := ReadableDirectlyThrough(fromLeft)
	require.Equal(t, []string{"zz_readings_direct.Fixed", "zz_readings_direct.ToPoint"}, names(direct),
		"the inner structure's laws, its projection to the point among them; the point's law is a chain further")
	for _, r := range direct {
		require.Equal(t, []*ProofEntry{fromLeft}, r.Through)
	}
	require.Nil(t, ReadableDirectlyThrough(fixed), "a law that is no projection reads nothing")

	from := ProjectedFrom(hypothesisOf(fromLeft))
	require.Equal(t, []string{"zz_readings_direct.FromLeft"}, chain(from[0]))
	for _, r := range direct {
		whole, err := from[0].Read(r.Law)
		require.NoError(t, err)
		require.True(t, whole.Statement.AlphaEquals(r.Statement), "%s: the door derives the projected fact's reading", r.Law.Name)
		require.Equal(t, whole.BodyText(), r.BodyText(), "%s", r.Law.Name)
	}
}

// The view moves with what a reading reads and nothing else: an entry
// that is no structure law leaves it as it stands; a law of a
// structure replaces it, and so does a predicate becoming a structure
// with no entry registered, which makes a law read before it a
// projection.
func TestReadingsViewMovesWithWhatAReadingReads(t *testing.T) {
	fam := NewFamily("zz_readings_moves", nil)
	stub := Bare(func(*proof.ProverEnv) (proof.Thm, *proof.Proof) { return nil, nil })
	law := func(name string, statement dsl.Statement) *ProofEntry {
		headline, err := statement.Text()
		require.NoError(t, err)
		return fam.Add(ProofEntry{Name: name, Build: BuildSpec{Fn: stub.Fn, Headline: headline}})
	}
	fam.Define(DefEntry{
		Name: "Body", Const: "zz_rm_body", Type: "(B → B → B) → bool",
		Equations: []string{"∀op:(B → B → B). zz_rm_body(op) ⇔ (∀x y:B. op(x, y) = op(y, x))"},
	})
	magma := fam.DefineStructure(DefEntry{
		Name: "Magma", Const: "zz_rm_magma", Type: "(B → B → B) → bool",
		Equations: []string{"∀op:(B → B → B). zz_rm_magma(op) ⇔ (∀x:B. op(x, x) = op(x, x))"},
	})
	toBody := law("ToBody", magma.Statement("zz_rm_body(op)"))
	before := view()

	law("Plain", dsl.Statement{Binders: "∀a:bool.", Hypotheses: []string{"a"}, Conclusion: "a"})
	require.True(t, before == view(), "an entry that is no structure law leaves the view as it stands")

	law("Idem", magma.Statement("∀x:B. op(x, x) = op(x, x)"))
	withLaw := view()
	require.False(t, before == withLaw, "a law of a structure replaces it")
	_, isProjection := ProjectionOf(toBody)
	require.False(t, isProjection, "zz_rm_body is no structure yet")

	fam.StructureOf("zz_rm_body", "op:(B → B → B)")
	require.False(t, withLaw == view(), "a predicate becoming a structure replaces it")
	p, isProjection := ProjectionOf(toBody)
	require.True(t, isProjection, "the law read before is a projection now")
	require.Equal(t, "zz_rm_body", p.To)
}
