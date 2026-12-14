// open_covers.go — covering families from families of open sets: the
// inclusions of the members of an open cover of U are a covering family of U,
// and an open set each of whose points has an open neighbourhood inside it with
// a property has a covering family whose sources all have it.

package open_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// An arrow of the open site: the inclusion of one open set in another.
type inclusion = category.MorphismTriple[Set[A], Bool]

// OpenCoverInclusions — the inclusions of the members of an open cover of an
// open set U are a covering family of U in the open site: each is a morphism
// into U (OpenSiteParts), and their sources are the members, whose union is U.
var OpenCoverInclusions = openCoverInclusionsThm{family.Add(registry.ProofEntry{
	Name: "OpenCoverInclusions",
	Key:  "prop_7a68f70fb065187e",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀U:set(A). ∀𝒮:set(set(A)).",
		Hypotheses: []string{"U ∈ T", "𝒮 ⊆ T", "⋃𝒮 = U"},
		Conclusion: "open_inclusions(U, 𝒮) ∈ open_site_coverage(T, U)",
	}, func(
		arg *Argument,
		T *Expr[Set[Set[A]]],
		U *Expr[Set[A]],
		_ *Expr[Set[Set[A]]],
		open, members, union Fact,
	) {
		site := OpenSiteParts.At(T)
		arrows := arg.Have(
			"the inclusion of each member is a morphism of the open site into U",
			Statement{
				Binders:    "∀V:set(A).",
				Hypotheses: []string{"V ∈ 𝒮"},
				Conclusion: "mk_morphism(V, U, ⊤) ∈ open_site(T).morphisms ∧ mk_morphism(V, U, ⊤).target = U",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("V")
				member := b.Assume()
				placed := b.Have(
					"a member is open and lies in the union U",
					"V ∈ T ∧ V ⊆ U",
					BySets(member, members, union))
				b.Show(
					"both ends are open and the source lies in the target",
					By(site, open, placed))
			}))
		sources := arg.Have(
			"the sources of the inclusions are the members",
			"image(λf:morphism_triple(set(A), bool). f.source, {mk_morphism(V, U, ⊤) | V:set(A) | V ∈ 𝒮}) = 𝒮",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				V := b.FixAs[Set[A]]("V")
				b.Iff()
				b.Forward(
					"the source of an inclusion of a member is that member",
					func(d *Argument, source Fact) {
						_, from := d.ObtainAs[inclusion](
							"V is the source of an inclusion f of a member",
							"∃f:morphism_triple(set(A), bool). V = f.source ∧ f ∈ {mk_morphism(V, U, ⊤) | V:set(A) | V ∈ 𝒮}",
							By(source, set_basic.InImage))
						at := d.Conjuncts(
							from,
							"V is the source of f",
							"f is the inclusion of a member")
						_, member := d.ObtainAs[Set[A]](
							"f is the inclusion of a member W",
							"∃W:set(A). f = mk_morphism(W, U, ⊤) ∧ W ∈ 𝒮",
							BySets(at[1]))
						inclusion := d.Conjuncts(
							member,
							"f is the inclusion of W",
							"W is a member")
						d.Show(
							"so V is W",
							By(Normalized, d.Simplified(at[0], Fwd(inclusion[0])), inclusion[1]))
					})
				b.Backward(
					"a member is the source of its inclusion",
					func(d *Argument, member Fact) {
						d.Do(Simp(Fwd(set_basic.InImage)))
						d.Take(d.TermAs[inclusion]("mk_morphism(V, U, ⊤)"))
						d.Show(
							"the inclusion of V has source V",
							By(member, At(category.TripleSourceDef, V, U, d.TermAs[Bool]("⊤"))))
					})
			}))
		into := arg.Have(
			"so every member of the family is a morphism into U",
			Statement{
				Binders:    "∀f:morphism_triple(set(A), bool).",
				Hypotheses: []string{"f ∈ {mk_morphism(V, U, ⊤) | V:set(A) | V ∈ 𝒮}"},
				Conclusion: "f ∈ open_site(T).morphisms ∧ f.target = U",
			},
			Derive(func(b *Argument) {
				b.FixAs[inclusion]("f")
				inFamily := b.Assume()
				V, member := b.ObtainAs[Set[A]](
					"f is the inclusion of a member V",
					"∃V:set(A). f = mk_morphism(V, U, ⊤) ∧ V ∈ 𝒮",
					BySets(inFamily))
				inclusion := b.Conjuncts(
					member,
					"f is the inclusion of V",
					"V is a member")
				b.Show(
					"the inclusion of a member",
					inclusion[0].Rw(),
					By(inclusion[1], arrows.At(V)))
			}))
		arg.Show(
			"morphisms into U whose sources cover U",
			Simp(Fwd(OpenInclusionsDef), Fwd(OpenSiteCoverageDef)),
			By(into, sources, union))
	}),
})}

// InclusionsCovering — if every point of an open set W has an open
// neighbourhood inside W with a property P, then W has a covering family in
// the open site whose sources all have P: the open sets inside W with P are an
// open cover of W, and their inclusions are a covering family
// (OpenCoverInclusions) whose sources are those sets.
var InclusionsCovering = inclusionsCoveringThm{family.Add(registry.ProofEntry{
	Name: "InclusionsCovering",
	Key:  "prop_a290c6915fd3e90c",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀W:set(A). ∀P:(set(A) → bool).",
		Hypotheses: []string{
			"W ∈ T",
			"∀x:A. x ∈ W ⇒ ∃B:set(A). B ∈ T ∧ x ∈ B ∧ B ⊆ W ∧ P(B)",
		},
		Conclusion: "∃S:set(morphism_triple(set(A), bool)). " +
			"    S ∈ open_site_coverage(T, W) ∧ (∀f:morphism_triple(set(A), bool). f ∈ S ⇒ P(f.source))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		W *Expr[Set[A]],
		P *Arrow[Set[A], Bool],
		open, local Fact,
	) {
		good, goodDef := a.LetAs[Set[Set[A]]]("𝒮", "{B:set(A) | B ∈ T ∧ B ⊆ W ∧ P(B)}")
		every := a.Have(
			"each point of W lies in an open set inside W with P",
			"∀x:A. x ∈ W ⇒ ∃B:set(A). B ∈ 𝒮 ∧ x ∈ B",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inW := b.Assume()
				B, around := b.ObtainAs[Set[A]](
					"an open neighbourhood B of x inside W with P",
					"∃B:set(A). B ∈ T ∧ x ∈ B ∧ B ⊆ W ∧ P(B)",
					By(inW, local.At(x)))
				b.Take(B)
				b.Show(
					"B is such a set",
					goodDef.Rw(),
					By(around))
			}))
		inside := a.Have(
			"those sets are open and lie in W",
			"𝒮 ⊆ T ∧ ⋃𝒮 ⊆ W",
			goodDef.Rw(),
			BySets())
		cover := a.Have(
			"so they are an open cover of W",
			"𝒮 ⊆ T ∧ ⋃𝒮 = W",
			BySets(inside, every))
		a.Take(a.TermAs[Set[inclusion]]("open_inclusions(W, 𝒮)"))
		a.Show(
			"the inclusions of those sets cover W, each with P at its source",
			SplitConj(
				Case(
					"they are a covering family of W",
					By(open, cover, OpenCoverInclusions.At(T, W, good))),
				Case(
					"the source of each is a set with P",
					Derive(func(b *Argument) {
						b.FixAs[inclusion]("f")
						inFamily := b.Simplified(b.Assume(), Fwd(OpenInclusionsDef))
						_, member := b.ObtainAs[Set[A]](
							"f is the inclusion of a set B with P",
							"∃B:set(A). f = mk_morphism(B, W, ⊤) ∧ B ∈ 𝒮",
							BySets(inFamily))
						parts := b.Conjuncts(
							member,
							"f is the inclusion of B",
							"B has P")
						b.Show(
							"the source of the inclusion of B is B",
							parts[0].Rw(),
							Simp(Fwd(category.TripleSourceDef)),
							By(b.Simplified(parts[1], Fwd(goodDef))))
					}))))
	}),
})}
