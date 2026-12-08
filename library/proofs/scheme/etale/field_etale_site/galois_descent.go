// galois_descent.go — a presheaf on the site is a sheaf exactly when it
// satisfies Galois descent: restriction identifies the sections over L
// with the invariants of the Galois group in the sections over L', for
// every Galois L' over L. A section over L' matches on pairs of arrows
// into L' that agree over L exactly when it is invariant; every arrow of
// the site is refined by the inclusion of its target in a Galois
// extension, and two arrows into one object have a common refinement.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// galoisSingletonCompatibility — for L' Galois over L, a section over L' is
// fixed by the Galois group exactly when it is compatible on the overlaps of
// the cover of L by L': its restrictions along two arrows into L' that agree
// over L are equal.
var galoisSingletonCompatibility = galoisSingletonCompatibilityThm{family.Add(registry.ProofEntry{
	Name: "galoisSingletonCompatibility", Key: "prop_7602cf6a237d1901",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K L L':set(A). " +
			"∀F:(set(A) → set(D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀x:D.",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"site_presheaf(field_etale_site(M, K), F, res)",
			"galois_over(M, L, L')",
			"x ∈ F(L')",
		},
		Conclusion: "x ∈ «invariants» ⇔ «matching»(x)",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "galoisAction", Text: "λσ:permutation(A). res(«automorphism»(σ))"},
			{Name: "invariants", Text: "group_invariants(galois_group(M, L, L'), F(L'), «galoisAction»)"},
			{Name: "same", Text: "λg:morphism_triple(set(A), A → A). λh:morphism_triple(set(A), A → A). " +
				"    g ∈ field_etale_site(M, K).morphisms ∧ " +
				"    h ∈ field_etale_site(M, K).morphisms ∧ " +
				"    field_etale_site(M, K).target(g) = L' ∧ " +
				"    field_etale_site(M, K).target(h) = L' ∧ " +
				"    field_etale_site(M, K).source(g) = field_etale_site(M, K).source(h) ∧ " +
				"    field_etale_site(M, K).compose(«iota», g) = field_etale_site(M, K).compose(«iota», h)"},
			{Name: "matching", Text: "λx:D. ∀g h:morphism_triple(set(A), A → A). " +
				"    «same»(g, h) ⇒ res(g, x) = res(h, x)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		F *Arrow[Set[A], Set[D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		x *Expr[D],
		lo, eo, le, presheaf, galois, section Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		laws := a.Conjuncts(
			a.Unfolded(presheaf, site.SitePresheafDef),
			"category",
			"restriction membership",
			"identity restriction",
			"composite restriction")
		iota := a.TermAs[fieldEtaleArrow]("«iota»")
		inc := a.Have(
			"the inclusion is an arrow from L' to L",
			"«iota» ∈ field_etale_site(M, K).morphisms ∧ field_etale_site(M, K).source(«iota») = L'",
			By(ambient, lo, eo, le, At(FieldEtaleInclusionArrow, M, K, L, LPrime)))
		a.Iff()
		a.Forward(
			"an invariant section matches across every pair of legs",
			func(b *Argument, invariant Fact) {
				fixed := b.Have(
					"every automorphism fixes the section",
					"∀q:permutation(A). q ∈ galois_group(M, L, L').carrier ⇒ res(«automorphism»(q), x) = x",
					BySets(b.Unfolded(invariant, group_module.GroupInvariantsDef)))
				g := b.FixAs[fieldEtaleArrow]("g")
				h := b.FixAs[fieldEtaleArrow]("h")
				both := b.Assume()
				q, compare := b.ObtainAs[Permutation[A]](
					"compare the two legs by an automorphism",
					"∃q:permutation(A). "+
						"    q ∈ galois_group(M, L, L').carrier ∧ h = field_etale_site(M, K).compose(«automorphism»(q), g)",
					By(
						ambient,
						lo,
						eo,
						le,
						galois,
						both,
						At(FieldEtaleEndpoints, M, K, g),
						At(FieldEtaleEndpoints, M, K, h),
						At(galoisCoverCompareLegs, M, K, L, LPrime, g, h)))
				aut := b.TermAs[fieldEtaleArrow]("«automorphism»(q)")
				end := b.Have(
					"the comparison is an endomorphism over L'",
					"«automorphism»(q) ∈ field_etale_site(M, K).morphisms ∧ "+
						"field_etale_site(M, K).source(«automorphism»(q)) = L' ∧ "+
						"field_etale_site(M, K).target(«automorphism»(q)) = L'",
					By(ambient, lo, eo, le, compare, At(GaloisCoverAutomorphismArrow, M, K, L, LPrime, q)))
				restrict := b.Have(
					"the second leg restricts by the first after acting by the comparison",
					"res(h, x) = res(g, res(«automorphism»(q), x))",
					By(both, compare, end, section, laws[3].At(g, aut, x)))
				b.Show(
					"the action is trivial on this section",
					By(Normalized, compare, restrict, fixed.At(q)))
			})
		a.Backward(
			"a matching section is fixed by every automorphism",
			func(b *Argument, matching Fact) {
				id := b.TermAs[fieldEtaleArrow]("field_etale_site(M, K).identity(L')")
				idData := b.Have(
					"the identity is an endomorphism over L'",
					"field_etale_site(M, K).identity(L') ∈ field_etale_site(M, K).morphisms ∧ "+
						"field_etale_site(M, K).source(field_etale_site(M, K).identity(L')) = L' ∧ "+
						"field_etale_site(M, K).target(field_etale_site(M, K).identity(L')) = L'",
					By(eo, category.IdentityMorphism.Read(laws[0]).AsFact().At(LPrime)))
				iotaUnit := b.Have(
					"composing the inclusion with the identity gives the inclusion",
					"field_etale_site(M, K).compose(«iota», field_etale_site(M, K).identity(L')) = «iota»",
					By(inc, category.RightUnit.Read(laws[0]).AsFact().At(iota)))
				unitRes := b.Have(
					"restriction along the identity fixes the section",
					"res(field_etale_site(M, K).identity(L'), x) = x",
					By(eo, section, laws[2].At(LPrime, x)))
				fixed := b.Have(
					"compare restriction along the identity and along each automorphism",
					"∀q:permutation(A). q ∈ galois_group(M, L, L').carrier ⇒ res(«automorphism»(q), x) = x",
					Derive(func(c *Argument) {
						q := c.FixAs[Permutation[A]]("q")
						member := c.Assume()
						aut := c.TermAs[fieldEtaleArrow]("«automorphism»(q)")
						end := c.Have(
							"the automorphism is an endomorphism of L' over L",
							"«automorphism»(q) ∈ field_etale_site(M, K).morphisms ∧ "+
								"field_etale_site(M, K).source(«automorphism»(q)) = L' ∧ "+
								"field_etale_site(M, K).target(«automorphism»(q)) = L' ∧ "+
								"field_etale_site(M, K).compose(«iota», «automorphism»(q)) = «iota»",
							By(
								ambient,
								lo,
								eo,
								le,
								member,
								At(GaloisCoverAutomorphismArrow, M, K, L, LPrime, q),
								At(galoisInclusionAutomorphism, M, K, L, LPrime, q)))
						c.Show(
							"matching on the two legs proves the fixed point equality",
							By(idData, iotaUnit, end, unitRes, matching.At(id, aut)))
					}))
				b.Show(
					"the section is in the carrier and is fixed pointwise",
					Simp(Fwd(group_module.GroupInvariantsDef)),
					Simp(
						Fwd(set_basic.SetMemberDef.Inst[D]()),
						Fwd(set_basic.SetComprehensionDef.Inst[D]()),
						Fwd(set_basic.ComprehensionSpecDef.Inst[D]())),
					Derive(func(c *Argument) {
						c.Take(x)
						c.Show(
							"the fixed section itself witnesses membership in the invariant set",
							BySets(section, fixed))
					}))
			})
	}),
})}

// FieldGaloisDescentForward — Galois descent for a sheaf of the field site: for
// L' Galois over L, restriction from L to L' is one-to-one, with image the
// sections over L' the Galois group fixes.
var FieldGaloisDescentForward = fieldGaloisDescentForwardThm{family.Add(registry.ProofEntry{
	Name: "FieldGaloisDescentForward", Key: "prop_2562f4b11b9da202",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K L L':set(A). " +
			"∀F:(set(A) → set(D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D).",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"galois_over(M, L, L')",
			"site_sheaf(field_etale_site(M, K), field_etale_coverage(M, K), F, res)",
		},
		Conclusion: "injective_on(F(L), res(«iota»)) ∧ image(res(«iota»), F(L)) = «invariants»",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "cover", Text: "{«iota»}"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "galoisAction", Text: "λσ:permutation(A). res(«automorphism»(σ))"},
			{Name: "invariants", Text: "group_invariants(galois_group(M, L, L'), F(L'), «galoisAction»)"},
			{Name: "same", Text: "λg:morphism_triple(set(A), A → A). λh:morphism_triple(set(A), A → A). " +
				"    g ∈ field_etale_site(M, K).morphisms ∧ " +
				"    h ∈ field_etale_site(M, K).morphisms ∧ " +
				"    field_etale_site(M, K).target(g) = L' ∧ " +
				"    field_etale_site(M, K).target(h) = L' ∧ " +
				"    field_etale_site(M, K).source(g) = field_etale_site(M, K).source(h) ∧ " +
				"    field_etale_site(M, K).compose(«iota», g) = field_etale_site(M, K).compose(«iota», h)"},
			{Name: "matching", Text: "λx:D. ∀g h:morphism_triple(set(A), A → A). " +
				"    «same»(g, h) ⇒ res(g, x) = res(h, x)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		F *Arrow[Set[A], Set[D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		lo, eo, le, galois, sheaf Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		iota := a.TermAs[fieldEtaleArrow]("«iota»")
		cover := a.TermAs[Set[fieldEtaleArrow]]("«cover»")
		inc := a.Have(
			"the inclusion is an arrow from L' to L",
			"«iota» ∈ field_etale_site(M, K).morphisms ∧ "+
				"field_etale_site(M, K).source(«iota») = L' ∧ "+
				"field_etale_site(M, K).target(«iota») = L",
			By(ambient, lo, eo, le, At(FieldEtaleInclusionArrow, M, K, L, LPrime)))
		covered := a.Have(
			"the singleton inclusion covers L",
			"«cover» ∈ field_etale_coverage(M, K)(L)",
			By(inc, At(FieldEtaleSingletonCover, M, K, L, iota)))
		sheafLaws := a.Conjuncts(
			a.Unfolded(sheaf, site.SiteSheafDef),
			"presheaf laws",
			"separation",
			"gluing")
		laws := a.Conjuncts(
			a.Unfolded(sheafLaws[0], site.SitePresheafDef),
			"category",
			"carrier preservation",
			"identity restriction",
			"composite restriction")
		a.Show(
			"the singleton sheaf condition gives injectivity and the invariant image",
			SplitConjAll(
				Case(
					"the restriction along the inclusion is injective",
					Simp(Fwd(functions.InjectiveOnDef)),
					Derive(func(b *Argument) {
						s := b.FixAs[D]("s")
						t := b.FixAs[D]("t")
						given := b.Assume()
						agree := b.Have(
							"the two sections agree on the singleton cover",
							"∀f:morphism_triple(set(A), A → A). f ∈ «cover» ⇒ res(f, s) = res(f, t)",
							BySets(given))
						b.Show(
							"the sheaf is separated on this cover",
							By(lo, covered, given, agree, sheafLaws[1].At(L, cover, s, t)))
					})),
				Case(
					"the image consists exactly of the invariant sections",
					Simp(Fwd(set_basic.Extension)),
					Derive(func(b *Argument) {
						x := b.FixAs[D]("x")
						b.Iff()
						b.Forward(
							"every restricted section is invariant",
							func(c *Argument, in Fact) {
								t, from := c.ObtainAs[D](
									"write the section as a restriction from L",
									"∃t:D. t ∈ F(L) ∧ x = res(«iota», t)",
									BySets(in))
								section := c.Have(
									"the restricted section lies in the carrier over L'",
									"x ∈ F(L')",
									By(inc, from, laws[1].At(iota, t)))
								match := c.Have(
									"the restriction matches on pairs of legs over the cover",
									"«matching»(x)",
									Derive(func(d *Argument) {
										g := d.FixAs[fieldEtaleArrow]("g")
										h := d.FixAs[fieldEtaleArrow]("h")
										same := d.Assume()
										d.Show(
											"both restrictions come from the same composite arrow",
											By(from, inc, same, laws[3].At(g, iota, t), laws[3].At(h, iota, t)))
									}))
								c.Show(
									"matching on this cover gives invariance",
									By(
										ambient,
										lo,
										eo,
										le,
										sheafLaws[0],
										galois,
										section,
										match,
										At(galoisSingletonCompatibility, M, K, L, LPrime, F, res, x)))
							})
						b.Backward(
							"every invariant section glues along the cover",
							func(c *Argument, invariant Fact) {
								section := c.Have(
									"an invariant section lies in the carrier over L'",
									"x ∈ F(L')",
									BySets(c.Unfolded(invariant, group_module.GroupInvariantsDef)))
								match := c.Have(
									"invariance gives matching along any two legs over the singleton",
									"«matching»(x)",
									By(
										ambient,
										lo,
										eo,
										le,
										sheafLaws[0],
										galois,
										section,
										invariant,
										At(galoisSingletonCompatibility, M, K, L, LPrime, F, res, x)))
								constant := c.TermAs[Fun[fieldEtaleArrow, D]]("λf:morphism_triple(set(A), A → A). x")
								local := c.Have(
									"the singleton family has the required section over its member",
									"∀f:morphism_triple(set(A), A → A). f ∈ «cover» ⇒ x ∈ F(field_etale_site(M, K).source(f))",
									Derive(func(d *Argument) {
										d.FixAs[fieldEtaleArrow]("f")
										member := d.Assume()
										eq := d.Have(
											"the member is the inclusion",
											"f = «iota»",
											BySets(member))
										source := d.Have(
											"the member has source L'",
											"field_etale_site(M, K).source(f) = L'",
											By(Normalized, eq, inc))
										d.Show(
											"the assigned section is over the source of the member",
											By(Normalized, source, section))
									}))
								compatible := c.Have(
									"the singleton family satisfies the matching condition of the sheaf",
									Statement{
										Binders: "∀f f' g g':morphism_triple(set(A), A → A).",
										Hypotheses: []string{
											"f ∈ «cover»",
											"f' ∈ «cover»",
											"g ∈ field_etale_site(M, K).morphisms",
											"g' ∈ field_etale_site(M, K).morphisms",
											"field_etale_site(M, K).target(g) = field_etale_site(M, K).source(f)",
											"field_etale_site(M, K).target(g') = field_etale_site(M, K).source(f')",
											"field_etale_site(M, K).source(g) = field_etale_site(M, K).source(g')",
											"field_etale_site(M, K).compose(f, g) = field_etale_site(M, K).compose(f', g')",
										},
										Conclusion: "res(g, x) = res(g', x)",
									},
									Derive(func(d *Argument) {
										d.FixAs[fieldEtaleArrow]("f")
										d.FixAs[fieldEtaleArrow]("f'")
										g := d.FixAs[fieldEtaleArrow]("g")
										h := d.FixAs[fieldEtaleArrow]("g'")
										facts := d.Assume()
										members := d.Have(
											"both chosen members are the inclusion",
											"f = «iota» ∧ f' = «iota»",
											BySets(facts))
										member := d.Conjuncts(
											members,
											"first inclusion",
											"second inclusion")
										fields := d.Conjuncts(
											facts,
											"first member",
											"second member",
											"first leg",
											"second leg",
											"first target",
											"second target",
											"common source",
											"equal composites")
										left := d.Have(
											"the first leg ends at L'",
											"field_etale_site(M, K).target(g) = L'",
											By(Normalized, fields[4], member[0], inc))
										right := d.Have(
											"the second leg ends at L'",
											"field_etale_site(M, K).target(g') = L'",
											By(Normalized, fields[5], member[1], inc))
										pathG := d.Have(
											"read the first composite as composition with the inclusion",
											"field_etale_site(M, K).compose(f, g) = field_etale_site(M, K).compose(«iota», g)",
											member[0].CongrArg(
												d.Term("λf:morphism_triple(set(A), A → A). field_etale_site(M, K).compose(f, g)")),
											Basic())
										pathH := d.Have(
											"read the second composite as composition with the inclusion",
											"field_etale_site(M, K).compose(f', g') = field_etale_site(M, K).compose(«iota», g')",
											member[1].CongrArg(
												d.Term("λf:morphism_triple(set(A), A → A). field_etale_site(M, K).compose(f, g')")),
											Basic())
										commute := d.Have(
											"both legs have the same composite with the inclusion",
											"field_etale_site(M, K).compose(«iota», g) = field_etale_site(M, K).compose(«iota», g')",
											By(fields[7], pathG, pathH))
										legs := d.Have(
											"the legs have equal composite into L and a common source",
											"«same»(g, g')",
											By(fields[2], fields[3], left, right, fields[6], commute))
										d.Show(
											"matching along the two legs gives the requested equality",
											By(legs, match.At(g, h)))
									}))
								t, glued := c.ObtainAs[D](
									"glue the matching singleton family to a section over L",
									"∃t:D. t ∈ F(L) ∧ (∀f:morphism_triple(set(A), A → A). f ∈ «cover» ⇒ res(f, t) = x)",
									By(lo, covered, local, compatible, sheafLaws[2].At(L, cover, constant)))
								data := c.Conjuncts(
									glued,
									"the section over L",
									"agreeing restrictions")
								eq := c.Have(
									"its restriction along the inclusion gives x",
									"res(«iota», t) = x",
									BySets(data[1].At(iota)))
								c.Show(
									"the glued section witnesses image membership",
									Simp(Fwd(set_basic.InImage)),
									Derive(func(d *Argument) {
										d.Take(t)
										d.Show(
											"the witness is in the source carrier and has the specified restriction",
											By(data[0], eq))
									}))
							})
					}))))
	}),
})}

// FieldEtaleGaloisArrowRefinement — every arrow f of the field site is refined
// by a finite Galois extension E of its target: an arrow h from E into the
// source of f composes with f to the inclusion of the target in E.
var FieldEtaleGaloisArrowRefinement = fieldEtaleGaloisArrowRefinementThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleGaloisArrowRefinement", Key: "prop_dd7444fcd05e3ceb",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K:set(A). ∀f:morphism_triple(set(A), A → A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"f ∈ field_etale_site(M, K).morphisms",
		},
		Conclusion: "∃E:set(A). ∃h:morphism_triple(set(A), A → A). " +
			"    E ∈ field_etale_site(M, K).objects ∧ " +
			"    f.target ⊆ E ∧ " +
			"    galois_over(M, f.target, E) ∧ " +
			"    h ∈ field_etale_site(M, K).morphisms ∧ " +
			"    h.source = E ∧ " +
			"    h.target = f.source ∧ " +
			"    field_etale_site(M, K).compose(f, h) = «incl»(E)",
		Abbrev: Abbrev{
			{Name: "incl", Text: "λT:set(A). field_etale_morphism(T, f.target, λa:A. a)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		f *Expr[fieldEtaleArrow],
		closed, base, arrow Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		U := a.TermAs[Set[A]]("f.target")
		V := a.TermAs[Set[A]]("f.source")
		x := a.TermAs[Fun[A, A]]("«inclusion of»(f.target)")
		ends := a.Have(
			"the source and target of f are field-site objects",
			"f.target ∈ field_etale_site(M, K).objects ∧ f.source ∈ field_etale_site(M, K).objects",
			By(arrow, FieldEtaleArrowIff.At(M, K, f)))
		xLift := a.Have(
			"the inclusion of the target into M is a lift",
			"«inclusion of»(f.target) ∈ field_etale_lifts(M, K)(f.target)",
			By(ends, FieldEtaleInclusionLift.Read(ambient).At(K, U)))
		y, lift := a.ObtainAs[Fun[A, A]](
			"extend the target inclusion across f",
			"∃y:(A → A). "+
				"    y ∈ field_etale_lifts(M, K)(f.source) ∧ field_etale_push(f, y) = «inclusion of»(f.target)",
			By(closed, base, arrow, xLift, FieldEtaleLiftAlongArrow.Read(ambient).At(K, f, x)))
		image := a.Have(
			"the image of the extension lift is an object",
			"image(y, f.source) ∈ field_etale_site(M, K).objects",
			By(base, ends, lift, FieldEtaleImageObject.Read(ambient).At(K, V, y)))
		E, over := a.ObtainAs[Set[A]](
			"choose a finite Galois object containing the target and the lifted source",
			"∃E:set(A). "+
				"    E ∈ field_etale_site(M, K).objects ∧ "+
				"    galois_over(M, K, E) ∧ "+
				"    f.target ⊆ E ∧ "+
				"    image(y, f.source) ⊆ E",
			By(
				closed,
				base,
				ends,
				image,
				FieldEtaleCommonOverfield.Read(ambient).At(K, U, a.TermAs[Set[A]]("image(y, f.source)"))))
		fields := a.Have(
			"the target and overfield are subfields extending K",
			"subfield(M, f.target) ∧ K ⊆ f.target ∧ subfield(M, E)",
			By(ends, over, FieldEtaleObjectIff.At(M, K, U), FieldEtaleObjectIff.At(M, K, E)))
		galois := a.Have(
			"the overfield is Galois over the target",
			"galois_over(M, f.target, E)",
			By(base, fields, over, galois_correspondence.GaloisTower.Read(ambient).At(K, U, E)))
		h := a.TermAs[fieldEtaleArrow]("field_etale_morphism(E, f.source, y)")
		inc := a.TermAs[fieldEtaleArrow]("«incl»(E)")
		path := a.TermAs[fieldEtaleArrow](
			"field_etale_site(M, K).compose(f, field_etale_morphism(E, f.source, y))")
		z := a.TermAs[Fun[A, A]]("«inclusion of»(E)")
		hData := a.Have(
			"the extended lift is induced by an arrow from the overfield",
			"field_etale_morphism(E, f.source, y) ∈ field_etale_site(M, K).morphisms ∧ "+
				"field_etale_morphism(E, f.source, y).source = E ∧ "+
				"field_etale_morphism(E, f.source, y).target = f.source ∧ "+
				"field_etale_push(field_etale_morphism(E, f.source, y), «inclusion of»(E)) = y",
			By(ends, over, lift, FieldEtaleLiftArrow.Read(ambient).At(K, V, E, y)))
		incImage := a.Have(
			"the inclusion lift takes its image into the overfield",
			"image(«inclusion of»(f.target), f.target) ⊆ E",
			BySets(over, functions.NormalizeOnIn))
		incMap := a.Have(
			"normalizing the inclusion on the target does not change its arrow",
			"field_etale_morphism(E, f.target, «inclusion of»(f.target)) = «incl»(E)",
			Simp(Fwd(FieldEtaleMorphismDef), Fwd(functions.NormalizeOnIdempotent)),
			Basic())
		incData := a.Have(
			"the inclusion is an arrow from the overfield to the target",
			"«incl»(E) ∈ field_etale_site(M, K).morphisms ∧ «incl»(E).source = E ∧ «incl»(E).target = f.target",
			By(
				ambient,
				ends,
				over,
				At(FieldEtaleInclusionArrow, M, K, U, E),
				At(FieldEtaleEndpoints, M, K, inc)))
		incPush := a.Have(
			"the inclusion arrow pushes the overfield's inclusion to the target inclusion",
			"field_etale_push(«incl»(E), «inclusion of»(E)) = «inclusion of»(f.target)",
			By(incMap, ends, over, xLift, incImage, FieldEtaleLiftArrow.Read(ambient).At(K, U, E, x)))
		zLift := a.Have(
			"the overfield inclusion is a lift",
			"«inclusion of»(E) ∈ field_etale_lifts(M, K)(E)",
			By(over, FieldEtaleInclusionLift.Read(ambient).At(K, E)))
		copre := a.Have(
			"field lifts form a covariant presheaf",
			"site_copresheaf(field_etale_site(M, K), field_etale_lifts(M, K), field_etale_push)",
			By(FieldEtaleCopresheaf.Read(ambient).At(K)))
		laws := a.Conjuncts(
			a.Unfolded(copre, site_points.SiteCopresheafDef),
			"category",
			"carrier law",
			"identity law",
			"composition law")
		composition := a.Have(
			"the composite goes from E to the target of f",
			"field_etale_site(M, K).compose(f, field_etale_morphism(E, f.source, y)) ∈ "+
				"field_etale_site(M, K).morphisms ∧ "+
				"field_etale_site(M, K).compose(f, field_etale_morphism(E, f.source, y)).source = E ∧ "+
				"field_etale_site(M, K).compose(f, field_etale_morphism(E, f.source, y)).target = f.target",
			By(
				arrow,
				hData,
				At(FieldEtaleEndpoints, M, K, f),
				At(FieldEtaleEndpoints, M, K, h),
				At(FieldEtaleEndpoints, M, K, path),
				category.CompositeMorphism.Read(laws[0]).AsFact().At(h, f)))
		push := a.Have(
			"the composite pushes the overfield inclusion to the target inclusion",
			"field_etale_push(field_etale_site(M, K).compose(f, field_etale_morphism(E, f.source, y)), "+
				"    «inclusion of»(E)) = "+
				"«inclusion of»(f.target)",
			By(
				arrow,
				hData,
				zLift,
				lift,
				At(FieldEtaleEndpoints, M, K, f),
				At(FieldEtaleEndpoints, M, K, h),
				laws[3].At(h, f, z)))
		eq := a.Have(
			"faithfulness identifies the composite with the inclusion",
			"field_etale_site(M, K).compose(f, field_etale_morphism(E, f.source, y)) = «incl»(E)",
			By(
				composition,
				incData,
				incPush,
				zLift,
				push,
				FieldEtalePushFaithful.Read(ambient).At(K, path, inc, z)))
		a.Take(E)
		a.Take(h)
		a.Show(
			"the arrow refines f to an inclusion into a finite Galois field",
			By(over, galois, hData, eq))
	}),
})}

// fieldEtaleSharedRefinement — two arrows f and g of the field site with a
// common target have a common refinement: arrows h and k out of one object with
// f ∘ h = g ∘ k.
var fieldEtaleSharedRefinement = fieldEtaleSharedRefinementThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleSharedRefinement", Key: "prop_aee82e7f28c063f",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K:set(A). ∀f g:morphism_triple(set(A), A → A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"f ∈ field_etale_site(M, K).morphisms",
			"g ∈ field_etale_site(M, K).morphisms",
			"field_etale_site(M, K).target(f) = field_etale_site(M, K).target(g)",
		},
		Conclusion: "∃h k:morphism_triple(set(A), A → A). " +
			"    h ∈ field_etale_site(M, K).morphisms ∧ " +
			"    k ∈ field_etale_site(M, K).morphisms ∧ " +
			"    field_etale_site(M, K).source(h) = field_etale_site(M, K).source(k) ∧ " +
			"    field_etale_site(M, K).target(h) = field_etale_site(M, K).source(f) ∧ " +
			"    field_etale_site(M, K).target(k) = field_etale_site(M, K).source(g) ∧ " +
			"    field_etale_site(M, K).compose(f, h) = field_etale_site(M, K).compose(g, k)",
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		f, g *Expr[fieldEtaleArrow],
		closed, base, fa, ga, same Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		U := a.TermAs[Set[A]]("field_etale_site(M, K).target(f)")
		V := a.TermAs[Set[A]]("field_etale_site(M, K).source(g)")
		S := a.TermAs[Set[fieldEtaleArrow]]("{f}")
		cover := a.Have(
			"the singleton containing f covers its target",
			"{f} ∈ field_etale_coverage(M, K)(field_etale_site(M, K).target(f))",
			By(fa, At(FieldEtaleSingletonCover, M, K, U, f)))
		target := a.Have(
			"the common target is an object",
			"field_etale_site(M, K).target(f) ∈ field_etale_site(M, K).objects",
			By(fa, At(FieldEtaleEndpoints, M, K, f), FieldEtaleArrowIff.At(M, K, f)))
		coverage := a.Have(
			"the field site has the pullback property for covers",
			"coverage(field_etale_site(M, K), field_etale_coverage(M, K))",
			By(ambient, closed, base, At(FieldEtaleCoverageOn, M, K)))
		laws := a.Conjuncts(
			a.Unfolded(coverage, site.CoverageDef),
			"category",
			"arrows of a cover",
			"identity cover",
			"pullback cover",
			"composition of covers")
		S2, data := a.ObtainAs[Set[fieldEtaleArrow]](
			"pull back the singleton cover along g",
			"∃S':set(morphism_triple(set(A), A → A)). "+
				"    S' ∈ field_etale_coverage(M, K)(field_etale_site(M, K).source(g)) ∧ "+
				"    (∀k:morphism_triple(set(A), A → A). "+
				"        k ∈ S' ⇒ "+
				"        ∃f' h:morphism_triple(set(A), A → A). "+
				"            f' ∈ {f} ∧ "+
				"            h ∈ field_etale_site(M, K).morphisms ∧ "+
				"            field_etale_site(M, K).source(h) = field_etale_site(M, K).source(k) ∧ "+
				"            field_etale_site(M, K).target(h) = field_etale_site(M, K).source(f') ∧ "+
				"            field_etale_site(M, K).compose(f', h) = field_etale_site(M, K).compose(g, k))",
			By(target, cover, ga, same, laws[3].At(U, S, g)))
		rules := a.Conjuncts(
			data,
			"the refinement cover",
			"the factorization property")
		k, member := a.ObtainAs[fieldEtaleArrow](
			"take one arrow from the nonempty refinement cover",
			"∃k:morphism_triple(set(A), A → A). k ∈ S'",
			By(rules[0], At(FieldEtaleCoverMembers, M, K, V, S2)))
		kArrow := a.Have(
			"the chosen arrow targets the source of g",
			"k ∈ field_etale_site(M, K).morphisms ∧ "+
				"field_etale_site(M, K).target(k) = field_etale_site(M, K).source(g)",
			By(rules[0], member, At(FieldEtaleCoverArrow, M, K, V, S2, k)))
		_, h, factor := a.Obtain2As[fieldEtaleArrow, fieldEtaleArrow](
			"factor the chosen refinement through f",
			"∃f' h:morphism_triple(set(A), A → A). "+
				"    f' ∈ {f} ∧ "+
				"    h ∈ field_etale_site(M, K).morphisms ∧ "+
				"    field_etale_site(M, K).source(h) = field_etale_site(M, K).source(k) ∧ "+
				"    field_etale_site(M, K).target(h) = field_etale_site(M, K).source(f') ∧ "+
				"    field_etale_site(M, K).compose(f', h) = field_etale_site(M, K).compose(g, k)",
			By(member, rules[1].At(k)))
		eq := a.Have(
			"the refined cover member is f",
			"f' = f",
			BySets(factor))
		a.Take(h)
		a.Take(k)
		a.Show(
			"the two legs agree over the common target",
			By(Normalized, kArrow, eq, factor))
	}),
})}

// FieldGaloisRestrictionsInjective — a presheaf of the field site whose
// restrictions along the Galois inclusions are one-to-one has every restriction
// one-to-one.
var FieldGaloisRestrictionsInjective = fieldGaloisRestrictionsInjectiveThm{family.Add(registry.ProofEntry{
	Name: "FieldGaloisRestrictionsInjective", Key: "prop_7cbd0e18b4cb230e",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀F:(set(A) → set(D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀f:morphism_triple(set(A), A → A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"site_presheaf(field_etale_site(M, K), F, res)",
			"«separated»",
			"f ∈ field_etale_site(M, K).morphisms",
		},
		Conclusion: "injective_on(F(field_etale_site(M, K).target(f)), res(f))",
		Abbrev: Abbrev{
			{Name: "separated", Text: "∀U V:set(A). " +
				"    U ∈ field_etale_site(M, K).objects ∧ " +
				"    V ∈ field_etale_site(M, K).objects ∧ " +
				"    U ⊆ V ∧ " +
				"    galois_over(M, U, V) ⇒ " +
				"    injective_on(F(U), res(field_etale_morphism(V, U, λx:A. x)))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		F *Arrow[Set[A], Set[D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		f *Expr[fieldEtaleArrow],
		closed, base, presheaf, separated, arrow Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		U := a.TermAs[Set[A]]("f.target")
		sourceTarget := At(FieldEtaleEndpoints, M, K, f)
		objects := a.Have(
			"the target of f is a site object",
			"f.target ∈ field_etale_site(M, K).objects",
			By(arrow, FieldEtaleArrowIff.At(M, K, f)))
		E, h, refine := a.Obtain2As[Set[A], fieldEtaleArrow](
			"refine f to a finite Galois inclusion",
			"∃E:set(A). ∃h:morphism_triple(set(A), A → A). "+
				"    E ∈ field_etale_site(M, K).objects ∧ "+
				"    f.target ⊆ E ∧ "+
				"    galois_over(M, f.target, E) ∧ "+
				"    h ∈ field_etale_site(M, K).morphisms ∧ "+
				"    h.source = E ∧ "+
				"    h.target = f.source ∧ "+
				"    field_etale_site(M, K).compose(f, h) = field_etale_morphism(E, f.target, λa:A. a)",
			By(ambient, closed, base, arrow, At(FieldEtaleGaloisArrowRefinement, M, K, f)))
		inj := a.Have(
			"restriction along the refining inclusion is injective",
			"injective_on(F(f.target), res(field_etale_morphism(E, f.target, λa:A. a)))",
			By(objects, refine, separated.At(U, E)))
		laws := a.Conjuncts(
			a.Unfolded(presheaf, site.SitePresheafDef),
			"category",
			"carrier preservation",
			"unit restriction",
			"composite restriction")
		a.Show(
			"equality after restriction to f implies equality after restriction to the inclusion",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				s := b.FixAs[D]("s")
				t := b.FixAs[D]("t")
				input := b.Assume()
				eq := b.Have(
					"the restrictions along the composite inclusion coincide",
					"res(field_etale_morphism(E, f.target, λa:A. a), s) = "+
						"res(field_etale_morphism(E, f.target, λa:A. a), t)",
					By(
						input,
						arrow,
						refine,
						sourceTarget,
						At(FieldEtaleEndpoints, M, K, h),
						laws[3].At(h, f, s),
						laws[3].At(h, f, t)))
				b.Show(
					"use injectivity along the Galois inclusion",
					inj.Simp(Fwd(functions.InjectiveOnDef)),
					By(input, sourceTarget, eq, inj))
			}))
	}),
})}

// fieldGaloisGluingOneArrow — under Galois descent along the inclusions, a
// family of sections compatible on a covering family of L has, at each member f
// of the cover, a section over L that restricts along f to the member of the
// family there.
var fieldGaloisGluingOneArrow = fieldGaloisGluingOneArrowThm{family.Add(registry.ProofEntry{
	Name: "fieldGaloisGluingOneArrow", Key: "prop_655ba607ec78a22d",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀F:(set(A) → set(D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀L:set(A). " +
			"∀S:set(morphism_triple(set(A), A → A)). " +
			"∀σ:(morphism_triple(set(A), A → A) → D). " +
			"∀f:morphism_triple(set(A), A → A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"site_presheaf(field_etale_site(M, K), F, res)",
			"«descent»",
			"L ∈ field_etale_site(M, K).objects",
			"S ∈ field_etale_coverage(M, K)(L)",
			"f ∈ S",
			"σ(f) ∈ F(field_etale_site(M, K).source(f))",
			"«compatible»(S, σ)",
		},
		Conclusion: "∃t:D. t ∈ F(L) ∧ res(f, t) = σ(f)",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "galoisAction", Text: "λσ:permutation(A). res(«automorphism»(σ))"},
			{Name: "invariants", Text: "group_invariants(galois_group(M, L, L'), F(L'), «galoisAction»)"},
			{Name: "same", Text: "λg:morphism_triple(set(A), A → A). λh:morphism_triple(set(A), A → A). " +
				"    g ∈ field_etale_site(M, K).morphisms ∧ " +
				"    h ∈ field_etale_site(M, K).morphisms ∧ " +
				"    field_etale_site(M, K).target(g) = L' ∧ " +
				"    field_etale_site(M, K).target(h) = L' ∧ " +
				"    field_etale_site(M, K).source(g) = field_etale_site(M, K).source(h) ∧ " +
				"    field_etale_site(M, K).compose(«iota», g) = field_etale_site(M, K).compose(«iota», h)"},
			{Name: "matching", Text: "λx:D. ∀g h:morphism_triple(set(A), A → A). " +
				"    «same»(g, h) ⇒ res(g, x) = res(h, x)"},
			{Name: "descent", Text: "∀U V:set(A). " +
				"    U ∈ field_etale_site(M, K).objects ∧ " +
				"    V ∈ field_etale_site(M, K).objects ∧ " +
				"    U ⊆ V ∧ " +
				"    galois_over(M, U, V) ⇒ " +
				"    injective_on(F(U), res(field_etale_morphism(V, U, λx:A. x))) ∧ " +
				"    image(res(field_etale_morphism(V, U, λx:A. x)), F(U)) = " +
				"    group_invariants(galois_group(M, U, V), " +
				"        F(V), " +
				"        λσ:permutation(A). res(field_etale_morphism(V, V, permutation_map(σ))))"},
			{Name: "compatible", Text: "λS:set(morphism_triple(set(A), A → A)). " +
				"λσ:(morphism_triple(set(A), A → A) → D). " +
				"∀f₁ f₂ g₁ g₂:morphism_triple(set(A), A → A). " +
				"    f₁ ∈ S ∧ " +
				"    f₂ ∈ S ∧ " +
				"    g₁ ∈ field_etale_site(M, K).morphisms ∧ " +
				"    g₂ ∈ field_etale_site(M, K).morphisms ∧ " +
				"    field_etale_site(M, K).target(g₁) = field_etale_site(M, K).source(f₁) ∧ " +
				"    field_etale_site(M, K).target(g₂) = field_etale_site(M, K).source(f₂) ∧ " +
				"    field_etale_site(M, K).source(g₁) = field_etale_site(M, K).source(g₂) ∧ " +
				"    field_etale_site(M, K).compose(f₁, g₁) = field_etale_site(M, K).compose(f₂, g₂) ⇒ " +
				"    res(g₁, σ(f₁)) = res(g₂, σ(f₂))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		F *Arrow[Set[A], Set[D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		L *Expr[Set[A]],
		S *Expr[Set[fieldEtaleArrow]],
		σ *Arrow[fieldEtaleArrow, D],
		f *Expr[fieldEtaleArrow],
		closed, base, presheaf, descent, lo, cover, member, section, compatible Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		fInfo := a.Have(
			"the chosen cover member targets L",
			"f ∈ field_etale_site(M, K).morphisms ∧ field_etale_site(M, K).target(f) = L ∧ f.target = L",
			By(cover, member, At(FieldEtaleCoverArrow, M, K, L, S, f), At(FieldEtaleEndpoints, M, K, f)))
		LPrime, k, refine := a.Obtain2As[Set[A], fieldEtaleArrow](
			"refine f by a finite Galois extension of L",
			"∃L':set(A). ∃k:morphism_triple(set(A), A → A). "+
				"    L' ∈ field_etale_site(M, K).objects ∧ "+
				"    L ⊆ L' ∧ "+
				"    galois_over(M, L, L') ∧ "+
				"    k ∈ field_etale_site(M, K).morphisms ∧ "+
				"    field_etale_site(M, K).source(k) = L' ∧ "+
				"    field_etale_site(M, K).target(k) = field_etale_site(M, K).source(f) ∧ "+
				"    field_etale_site(M, K).compose(f, k) = field_etale_morphism(L', L, λa:A. a)",
			By(
				ambient,
				closed,
				base,
				fInfo,
				At(FieldEtaleGaloisArrowRefinement, M, K, f),
				At(FieldEtaleEndpoints, M, K, f),
				FieldEtaleEndpoints))
		data := a.Conjuncts(
			refine,
			"overfield object",
			"inclusion of L",
			"Galois property",
			"refinement arrow",
			"refinement source",
			"refinement target",
			"composite inclusion")
		laws := a.Conjuncts(
			a.Unfolded(presheaf, site.SitePresheafDef),
			"category",
			"carrier preservation",
			"unit restriction",
			"composite restriction")
		x := a.TermAs[D]("res(k, σ(f))")
		xIn := a.Have(
			"the refined section lies in the carrier over L'",
			"res(k, σ(f)) ∈ F(L')",
			By(data[3], data[4], data[5], section, laws[1].At(k, σ.Apply(f))))
		match := a.Have(
			"the refined section is compatible along the singleton Galois inclusion",
			"«matching»(res(k, σ(f)))",
			Derive(func(b *Argument) {
				g := b.FixAs[fieldEtaleArrow]("g")
				h := b.FixAs[fieldEtaleArrow]("h")
				given := b.Conjuncts(
					b.Assume(),
					"g is an arrow",
					"h is an arrow",
					"g targets L'",
					"h targets L'",
					"common source",
					"same composite inclusion")
				kg := b.TermAs[fieldEtaleArrow]("field_etale_site(M, K).compose(k, g)")
				kh := b.TermAs[fieldEtaleArrow]("field_etale_site(M, K).compose(k, h)")
				left := b.Have(
					"compose k after g to get a leg over f",
					"field_etale_site(M, K).compose(k, g) ∈ field_etale_site(M, K).morphisms ∧ "+
						"field_etale_site(M, K).source(field_etale_site(M, K).compose(k, g)) = "+
						"field_etale_site(M, K).source(g) ∧ "+
						"field_etale_site(M, K).target(field_etale_site(M, K).compose(k, g)) = "+
						"field_etale_site(M, K).source(f)",
					By(
						given[0],
						given[2],
						data[3],
						data[4],
						data[5],
						category.CompositeMorphism.Read(laws[0]).AsFact().At(g, k)))
				right := b.Have(
					"compose k after h to get another leg over f",
					"field_etale_site(M, K).compose(k, h) ∈ field_etale_site(M, K).morphisms ∧ "+
						"field_etale_site(M, K).source(field_etale_site(M, K).compose(k, h)) = "+
						"field_etale_site(M, K).source(h) ∧ "+
						"field_etale_site(M, K).target(field_etale_site(M, K).compose(k, h)) = "+
						"field_etale_site(M, K).source(f)",
					By(
						given[1],
						given[3],
						data[3],
						data[4],
						data[5],
						category.CompositeMorphism.Read(laws[0]).AsFact().At(h, k)))
				assocG := b.Have(
					"composition associates on g, k and f",
					"field_etale_site(M, K).compose(f, field_etale_site(M, K).compose(k, g)) = "+
						"field_etale_site(M, K).compose(field_etale_site(M, K).compose(f, k), g)",
					By(
						given[0],
						given[2],
						data[3],
						data[4],
						data[5],
						fInfo,
						category.Assoc.Read(laws[0]).AsFact().At(g, k, f)))
				assocH := b.Have(
					"composition associates on h, k and f",
					"field_etale_site(M, K).compose(f, field_etale_site(M, K).compose(k, h)) = "+
						"field_etale_site(M, K).compose(field_etale_site(M, K).compose(f, k), h)",
					By(
						given[1],
						given[3],
						data[3],
						data[4],
						data[5],
						fInfo,
						category.Assoc.Read(laws[0]).AsFact().At(h, k, f)))
				pathG := b.Have(
					"composing the first leg with the refinement inclusion computes the same arrow",
					"field_etale_site(M, K).compose(field_etale_site(M, K).compose(f, k), g) = "+
						"field_etale_site(M, K).compose(«iota», g)",
					data[6].CongrArg(b.Term("λs:morphism_triple(set(A), A → A). field_etale_site(M, K).compose(s, g)")),
					Basic())
				pathH := b.Have(
					"composing the other leg with the refinement inclusion computes the same arrow",
					"field_etale_site(M, K).compose(field_etale_site(M, K).compose(f, k), h) = "+
						"field_etale_site(M, K).compose(«iota», h)",
					data[6].CongrArg(b.Term("λs:morphism_triple(set(A), A → A). field_etale_site(M, K).compose(s, h)")),
					Basic())
				square := b.Have(
					"the two composed legs agree over L",
					"field_etale_site(M, K).compose(f, field_etale_site(M, K).compose(k, g)) = "+
						"field_etale_site(M, K).compose(f, field_etale_site(M, K).compose(k, h))",
					By(assocG, assocH, pathG, pathH, given[5]))
				agree := b.Have(
					"compatibility of the original family identifies the two restrictions of its f-section",
					"res(field_etale_site(M, K).compose(k, g), σ(f)) = res(field_etale_site(M, K).compose(k, h), σ(f))",
					By(member, left, right, given[4], square, compatible.At(f, f, kg, kh)))
				leftRestriction := b.Have(
					"restriction at the first leg is the iterated restriction",
					"res(field_etale_site(M, K).compose(k, g), σ(f)) = res(g, res(k, σ(f)))",
					By(given[0], given[2], data[3], data[4], data[5], section, laws[3].At(g, k, σ.Apply(f))))
				rightRestriction := b.Have(
					"restriction at the other leg is the iterated restriction",
					"res(field_etale_site(M, K).compose(k, h), σ(f)) = res(h, res(k, σ(f)))",
					By(given[1], given[3], data[3], data[4], data[5], section, laws[3].At(h, k, σ.Apply(f))))
				b.Show(
					"functoriality reads the equal restrictions at the two singleton legs",
					By(leftRestriction, rightRestriction, agree))
			}))
		invariant := a.Have(
			"singleton compatibility gives a fixed section over L'",
			"res(k, σ(f)) ∈ «invariants»",
			By(
				ambient,
				lo,
				data[0],
				data[1],
				data[2],
				presheaf,
				xIn,
				match,
				At(galoisSingletonCompatibility, M, K, L, LPrime, F, res, x)))
		inImage := a.Have(
			"the invariant refined section lies in the image of restriction from L",
			"res(k, σ(f)) ∈ image(res(«iota»), F(L))",
			By(lo, data[0], data[1], data[2], invariant, descent.At(L, LPrime)))
		t, glued := a.ObtainAs[D](
			"take a preimage under the Galois inclusion",
			"∃t:D. t ∈ F(L) ∧ res(«iota», t) = res(k, σ(f))",
			BySets(inImage))
		got := a.Have(
			"the restriction of t to the member f is a section over its source",
			"res(f, t) ∈ F(field_etale_site(M, K).source(f))",
			By(fInfo, glued, laws[1].At(f, t)))
		agree := a.Have(
			"both sections on f coincide after restriction along k",
			"res(k, res(f, t)) = res(k, σ(f))",
			By(fInfo, data[3], data[5], data[6], glued, laws[3].At(k, f, t)))
		inj := a.Have(
			"restriction along the refinement arrow is injective",
			"injective_on(F(field_etale_site(M, K).target(k)), res(k))",
			By(
				ambient,
				closed,
				base,
				presheaf,
				descent,
				data[3],
				At(FieldGaloisRestrictionsInjective, M, K, F, res, k)))
		a.Take(t)
		a.Show(
			"the descended section has the specified restriction to f",
			inj.Simp(Fwd(functions.InjectiveOnDef)),
			By(glued, data[5], section, got, agree, inj))
	}),
})}

// fieldGaloisDescentBackward — a presheaf of the field site with Galois descent
// along every Galois inclusion is a sheaf.
var fieldGaloisDescentBackward = fieldGaloisDescentBackwardThm{family.Add(registry.ProofEntry{
	Name: "fieldGaloisDescentBackward", Key: "prop_a5026f6fe2412ca6",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀F:(set(A) → set(D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"site_presheaf(field_etale_site(M, K), F, res)",
			"«descent»",
		},
		Conclusion: "site_sheaf(field_etale_site(M, K), field_etale_coverage(M, K), F, res)",
		Abbrev: Abbrev{
			{Name: "descent", Text: "∀U V:set(A). " +
				"    U ∈ field_etale_site(M, K).objects ∧ " +
				"    V ∈ field_etale_site(M, K).objects ∧ " +
				"    U ⊆ V ∧ " +
				"    galois_over(M, U, V) ⇒ " +
				"    injective_on(F(U), res(field_etale_morphism(V, U, λx:A. x))) ∧ " +
				"    image(res(field_etale_morphism(V, U, λx:A. x)), F(U)) = " +
				"    group_invariants(galois_group(M, U, V), " +
				"        F(V), " +
				"        λσ:permutation(A). res(field_etale_morphism(V, V, permutation_map(σ))))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		F *Arrow[Set[A], Set[D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		closed, base, presheaf, descent Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		laws := a.Conjuncts(
			a.Unfolded(presheaf, site.SitePresheafDef),
			"category",
			"carrier preservation",
			"unit restriction",
			"composite restriction")
		injective := a.Have(
			"restriction along every arrow is injective",
			Statement{
				Binders: "∀f:morphism_triple(set(A), A → A).",
				Hypotheses: []string{
					"f ∈ field_etale_site(M, K).morphisms",
				},
				Conclusion: "injective_on(F(field_etale_site(M, K).target(f)), res(f))",
			},
			By(ambient, closed, base, presheaf, descent, At(FieldGaloisRestrictionsInjective, M, K, F, res)))
		a.Show(
			"the presheaf is separated and every matching family glues",
			Simp(Fwd(site.SiteSheafDef)),
			SplitConjAll(
				Case(
					"the sections form a presheaf",
					By(presheaf)),
				Case(
					"every cover separates",
					Derive(func(b *Argument) {
						U := b.FixAs[Set[A]]("U")
						S := b.FixAs[Set[fieldEtaleArrow]]("S")
						b.FixAs[D]("s")
						b.FixAs[D]("t")
						input := b.Conjuncts(
							b.Assume(),
							"covered object",
							"covering family",
							"first section",
							"second section",
							"agreement")
						f, member := b.ObtainAs[fieldEtaleArrow](
							"choose one member of the nonempty cover",
							"∃f:morphism_triple(set(A), A → A). f ∈ S",
							By(input[1], At(FieldEtaleCoverMembers, M, K, U, S)))
						arrow := b.Have(
							"the chosen arrow has target U",
							"f ∈ field_etale_site(M, K).morphisms ∧ field_etale_site(M, K).target(f) = U",
							By(input[1], member, At(FieldEtaleCoverArrow, M, K, U, S, f)))
						inj := b.Have(
							"restriction on the carrier over U is injective",
							"injective_on(F(U), res(f))",
							By(arrow, injective.At(f)))
						b.Show(
							"agreement at this one member proves equality",
							inj.Simp(Fwd(functions.InjectiveOnDef)),
							By(input[2], input[3], member, input[4].At(f), inj))
					})),
				Case(
					"any compatible family has a glued section",
					Derive(func(b *Argument) {
						U := b.FixAs[Set[A]]("U")
						S := b.FixAs[Set[fieldEtaleArrow]]("S")
						σ := b.FixAs[Fun[fieldEtaleArrow, D]]("σ")
						input := b.Conjuncts(
							b.Assume(),
							"covered object",
							"covering family",
							"sections over members",
							"compatibility")
						f, member := b.ObtainAs[fieldEtaleArrow](
							"choose one member of the nonempty cover",
							"∃f:morphism_triple(set(A), A → A). f ∈ S",
							By(input[1], At(FieldEtaleCoverMembers, M, K, U, S)))
						fData := b.Have(
							"the chosen member is an arrow into U",
							"f ∈ field_etale_site(M, K).morphisms ∧ field_etale_site(M, K).target(f) = U",
							By(input[1], member, At(FieldEtaleCoverArrow, M, K, U, S, f)))
						x, glued := b.ObtainAs[D](
							"descend the compatible family at the chosen member",
							"∃x:D. x ∈ F(U) ∧ res(f, x) = σ(f)",
							By(
								ambient,
								closed,
								base,
								presheaf,
								descent,
								input[0],
								input[1],
								member,
								input[2].At(f),
								input[3],
								At(fieldGaloisGluingOneArrow, M, K, F, res, U, S, σ, f)))
						b.Take(x)
						b.Show(
							"the descended section agrees over every member",
							SplitConjAll(
								Case(
									"it is a section over U",
									By(glued)),
								Case(
									"each other restriction agrees with the family",
									Derive(func(c *Argument) {
										g := c.FixAs[fieldEtaleArrow]("g")
										gMember := c.Assume()
										gData := c.Have(
											"the other member is an arrow into U",
											"g ∈ field_etale_site(M, K).morphisms ∧ field_etale_site(M, K).target(g) = U",
											By(input[1], gMember, At(FieldEtaleCoverArrow, M, K, U, S, g)))
										bothTargets := c.Have(
											"the two cover members share their target",
											"field_etale_site(M, K).target(f) = field_etale_site(M, K).target(g)",
											By(Normalized, fData, gData))
										h, k, span := c.Obtain2As[fieldEtaleArrow, fieldEtaleArrow](
											"take a common refinement of the two cover members",
											"∃h k:morphism_triple(set(A), A → A). "+
												"    h ∈ field_etale_site(M, K).morphisms ∧ "+
												"    k ∈ field_etale_site(M, K).morphisms ∧ "+
												"    field_etale_site(M, K).source(h) = field_etale_site(M, K).source(k) ∧ "+
												"    field_etale_site(M, K).target(h) = field_etale_site(M, K).source(f) ∧ "+
												"    field_etale_site(M, K).target(k) = field_etale_site(M, K).source(g) ∧ "+
												"    field_etale_site(M, K).compose(f, h) = field_etale_site(M, K).compose(g, k)",
											By(ambient, closed, base, fData, gData, bothTargets, At(fieldEtaleSharedRefinement, M, K, f, g)))
										first := c.Have(
											"restriction of the descended section at the first leg gives the compatible section",
											"res(field_etale_site(M, K).compose(f, h), x) = res(h, σ(f))",
											By(fData, span, glued, laws[3].At(h, f, x)))
										other := c.Have(
											"restriction at the other leg is the composite restriction",
											"res(field_etale_site(M, K).compose(g, k), x) = res(k, res(g, x))",
											By(gData, span, glued, laws[3].At(k, g, x)))
										given := c.Have(
											"the two given sections agree on the common refinement",
											"res(h, σ(f)) = res(k, σ(g))",
											By(member, gMember, span, input[3].At(f, g, h, k)))
										restrict := c.Have(
											"the other restriction agrees with the given section after k",
											"res(k, res(g, x)) = res(k, σ(g))",
											By(first, other, span, given))
										inj := c.Have(
											"k is injective on sections over the source of g",
											"injective_on(F(field_etale_site(M, K).source(g)), res(k))",
											By(span, injective.At(k)))
										value := c.Have(
											"the restriction to g is a section over its source",
											"res(g, x) ∈ F(field_etale_site(M, K).source(g))",
											By(gData, glued, laws[1].At(g, x)))
										c.Show(
											"injectivity gives equality before restriction along k",
											inj.Simp(Fwd(functions.InjectiveOnDef)),
											By(gMember, input[2].At(g), restrict, inj, value))
									}))))
					}))))
	}),
})}

// FieldSheafGaloisDescent — a presheaf of sets on the étale site of a field
// is a sheaf exactly when its sections satisfy Galois descent along every
// Galois extension among the objects.
var FieldSheafGaloisDescent = fieldSheafGaloisDescentThm{family.Add(registry.ProofEntry{
	Name: "FieldSheafGaloisDescent",
	Key:  "prop_887867fcea56036b",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀F:(set(A) → set(D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"site_presheaf(field_etale_site(M, K), F, res)",
		},
		Conclusion: "site_sheaf(field_etale_site(M, K), field_etale_coverage(M, K), F, res) ⇔ " +
			"(∀L L':set(A). " +
			"    L ∈ field_etale_site(M, K).objects ∧ " +
			"    L' ∈ field_etale_site(M, K).objects ∧ " +
			"    L ⊆ L' ∧ " +
			"    galois_over(M, L, L') ⇒ " +
			"    injective_on(F(L), res(field_etale_morphism(L', L, λx:A. x))) ∧ " +
			"    image(res(field_etale_morphism(L', L, λx:A. x)), F(L)) = " +
			"    group_invariants(galois_group(M, L, L'), " +
			"        F(L'), " +
			"        λσ:permutation(A). res(field_etale_morphism(L', L', permutation_map(σ)))))",
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		F *Arrow[Set[A], Set[D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		closed, base, presheaf Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		a.Iff()
		a.Forward(
			"a sheaf descends along every singleton Galois cover",
			func(b *Argument, sheaf Fact) {
				L := b.FixAs[Set[A]]("L")
				LPrime := b.FixAs[Set[A]]("L'")
				extensions := b.Assume()
				b.Show(
					"the singleton sheaf condition gives the invariant image",
					By(ambient, extensions, sheaf, At(FieldGaloisDescentForward, M, K, L, LPrime, F, res)))
			})
		a.Backward(
			"Galois descent glues sections along every cover",
			func(b *Argument, descent Fact) {
				b.Show(
					"the sheaf condition follows by Galois refinement and separation",
					By(ambient, closed, base, presheaf, descent, At(fieldGaloisDescentBackward, M, K, F, res)))
			})
	}),
	Reading: "Descent is asked only along inclusions of a field in a Galois extension of " +
		"it; a covering family is any nonempty family of embeddings, and the proof refines each " +
		"to such an inclusion. Both conditions are needed: injectivity is separatedness and the " +
		"image is gluing. At L' = L the condition is empty. The forward direction does not use " +
		"that M is algebraically closed. A presheaf of modules is a sheaf when its presheaf of " +
		"carriers is (site.ModuleSiteSheafDef), so this reads it at λU. F(U).carrier.",
})}
