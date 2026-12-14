// topological_presheaf.go — a presheaf on the open site read as a presheaf
// on the topology, restricting from an open set to a smaller one along the
// inclusion of the one in the other.

package open_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/topology/presheaf"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// OpenSitePresheaf — a presheaf of sets on the open site of a topology is a
// presheaf on the topology, a section over U restricting to V ⊆ U along the
// inclusion of V in U: such an inclusion is a morphism of the site, the
// identity of U is the inclusion of U in itself, and two inclusions compose
// to the inclusion of the smallest set in the largest.
var OpenSitePresheaf = openSitePresheafThm{family.Add(registry.ProofEntry{
	Name: "OpenSitePresheaf",
	Key:  "prop_86af6a409b857721",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀F:(set(A) → set(D)). ∀res:(morphism_triple(set(A), bool) → D → D).",
		Hypotheses: []string{"is_topology(T)", "site_presheaf(open_site(T), F, res)"},
		Conclusion: "presheaf(T, F, λU:set(A). λV:set(A). res(«incl»(V, U)))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		F *Arrow2[Set[A], D, Bool],
		res *Arrow2[category.MorphismTriple[Set[A], Bool], D, D],
		topology topological_space.IsTopologyFact[on.T],
		sitePresheaf Fact,
	) {
		parts := OpenSiteParts.At(T)
		siteCategory := site.PresheafCategory.Read(sitePresheaf)
		a.Show(
			"restriction along the inclusions of open sets makes F a presheaf on T",
			presheaf.Presheaf.Intro(
				Case(
					"T is a topology",
					By(topology)),
				Case(
					"the inclusion of an open V in an open U is a morphism "+
						"of the site, so a section over U restricts to V",
					By(parts, site.PresheafRestricts.Read(sitePresheaf))),
				Case(
					"the identity of U is the inclusion of U in itself",
					By(category.IdentityMorphism.Read(siteCategory), site.PresheafIdentity.Read(sitePresheaf))),
				Case(
					"the inclusions of W in V and of V in U compose to the inclusion of W in U",
					Derive(func(b *Argument) {
						b.FixAs[Set[A]]("U")
						b.FixAs[Set[A]]("V")
						b.FixAs[Set[A]]("W")
						s := b.FixAs[D]("s")
						nested := b.Assume()
						inner := b.TermAs[category.MorphismTriple[Set[A], Bool]]("«incl»(W, V)")
						outer := b.TermAs[category.MorphismTriple[Set[A], Bool]]("«incl»(V, U)")
						b.Show(
							"restricting along the composite is restricting in two steps",
							By(
								nested,
								parts,
								At(category.CompositeMorphism.Read(siteCategory), inner, outer),
								At(site.PresheafCompose.Read(sitePresheaf), inner, outer, s)))
					}))))
	}),
})}
