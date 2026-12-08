// automorphism_covers.go — the transport along a chart automorphism of a
// biaffine base carries a covering family of an object to a covering
// family of its transport: the image of a finite family is finite, its
// members are morphisms into the transport, and a closed point of the
// transport is the transport of a closed point, reached by a member.

package curve_etale_automorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// AutomorphismTransportCoverImage — The transport along a chart automorphism of a biaffine base carries a covering family of an object to a covering family of its transport: a closed point of the transport is the transport of a closed point of the object, the image of a point of a member of the family, and the transport of that member carries the transport of that point to it.
var AutomorphismTransportCoverImage = automorphismTransportCoverImageThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismTransportCoverImage",
	Key:  "prop_41364418685eaf68",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). " +
			"∀t:A. " +
			"∀A₀ A₁ A₀₁:set(A). " +
			"∀p:permutation(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)).",
		Hypotheses: []string{
			"A₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), A₀₁), A₀, A₁, t, F.inv(t))",
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
			"U ∈ «site».objects",
			"S ∈ «covers»(U)",
		},
		Conclusion: "image(curve_etale_automorphism(F, p).map, S) ∈ " +
			"«covers»(curve_etale_automorphism(F, p).obj(U))",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			U *Expr[etaleChart],
			S *Expr[Set[etaleArrow]],
			baseIn, base, automorphism, object, covering Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("F")
			transportMap := a.TermAs[Fun[etaleArrow, etaleArrow]]("curve_etale_automorphism(F, p).map")
			pointImage := a.TermAs[Fun[Prod[Set[A], Set[A]], Prod[Set[A], Set[A]]]](
				"lattice_pair_image(permutation_map(p))")
			cover := a.Conjuncts(
				a.Have(
					"a covering family is finite, its members map into the object, and each "+
						"closed point of the object is the image of a closed point of a member",
					"finite(S) ∧ "+
						"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
						"    f ∈ S ⇒ f ∈ «site».morphisms ∧ f.target = U) ∧ "+
						"(∀P:prod(set(A), set(A)). "+
						"    P ∈ etale_chart_points(F, U) ⇒ "+
						"    (∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∃Q:prod(set(A), set(A)). "+
						"        f ∈ S ∧ Q ∈ etale_chart_points(F, f.source) ∧ etale_point_image(f, Q) = P))",
					By(
						a.Unfolded(covering, curve_etale_objects.CurveEtaleCoverageDef),
						At(curve_etale_objects.EtaleCategoryMorphismIff.Inst[A](), ambient, t, A0, A1),
						At(curve_etale_objects.EtaleCategoryObjectIff.Inst[A](), ambient, t, A0, A1))),
				"the family is finite",
				"its members are morphisms into the object",
				"it reaches every closed point of the object")
			transported := a.Have(
				"the transport of a morphism is a morphism from the "+
					"transport of its source to the transport of its target",
				"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
					"    f ∈ «site».morphisms ⇒ curve_etale_automorphism(F, p).map(f) ∈ «site».morphisms) ∧ "+
					"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
					"    curve_etale_automorphism(F, p).map(f).source = "+
					"    curve_etale_automorphism(F, p).obj(f.source) ∧ "+
					"    curve_etale_automorphism(F, p).map(f).target = curve_etale_automorphism(F, p).obj(f.target))",
				By(
					baseIn,
					base,
					automorphism,
					AutomorphismTransportInSite.Read(F).At(t, A0, A1, A01, p),
					At(TransportValues.Inst[A](), ambient, p),
					category.TripleSourceDef,
					category.TripleTargetDef))
			points := a.Have(
				"the closed points of the transport of an object are the transports of its closed points",
				Statement{
					Binders: "∀V:prod(set(A), prod(set(A), set(A))).",
					Hypotheses: []string{
						"V ∈ «site».objects",
					},
					Conclusion: "etale_chart_points(F, curve_etale_automorphism(F, p).obj(V)) = " +
						"image(lattice_pair_image(permutation_map(p)), etale_chart_points(F, V))",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[etaleChart]("V")
					member := b.Assume()
					b.Show(
						"the transport of chart data at this object",
						By(
							baseIn,
							base,
							automorphism,
							member,
							AutomorphismTransportChartData.Read(F).At(t, A0, A1, A01, p, V)))
				}))
			members := a.Have(
				"the transports of the members are morphisms into the transport of the object",
				Statement{
					Binders: "∀g:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
					Hypotheses: []string{
						"g ∈ image(curve_etale_automorphism(F, p).map, S)",
					},
					Conclusion: "g ∈ «site».morphisms ∧ g.target = curve_etale_automorphism(F, p).obj(U)",
				},
				BySets(cover[1], transported))
			reached := a.Have(
				"every closed point of the transport is the image of a closed point of a transported member",
				Statement{
					Binders: "∀P:prod(set(A), set(A)).",
					Hypotheses: []string{
						"P ∈ etale_chart_points(F, curve_etale_automorphism(F, p).obj(U))",
					},
					Conclusion: "∃g:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
						"∃Q:prod(set(A), set(A)). " +
						"    g ∈ image(curve_etale_automorphism(F, p).map, S) ∧ " +
						"    Q ∈ etale_chart_points(F, g.source) ∧ " +
						"    etale_point_image(g, Q) = P",
				},
				Derive(func(b *Argument) {
					P := b.FixAs[Prod[Set[A], Set[A]]]("P")
					member := b.Assume()
					_, below := b.ObtainAs[Prod[Set[A], Set[A]]](
						"the point is the transport of a closed point R of the object",
						"∃R:prod(set(A), set(A)). "+
							"    R ∈ etale_chart_points(F, U) ∧ P = lattice_pair_image(permutation_map(p), R)",
						By(
							Normalized,
							member,
							object,
							points,
							set_basic.InImage.At(
								pointImage, b.TermAs[Set[Prod[Set[A], Set[A]]]]("etale_chart_points(F, U)"), P)))
					f, Q, over := b.Obtain2As[etaleArrow, Prod[Set[A], Set[A]]](
						"R is the image of a closed point Q of a member f of the family",
						"∃f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). ∃Q:prod(set(A), set(A)). "+
							"    f ∈ S ∧ Q ∈ etale_chart_points(F, f.source) ∧ etale_point_image(f, Q) = R",
						By(cover[2], below))
					arrow := b.Have(
						"f is a morphism whose source is an object",
						"f ∈ «site».morphisms ∧ f.source ∈ «site».objects",
						By(
							cover[1],
							over,
							At(curve_etale_objects.EtaleCategoryMorphismIff.Inst[A](), ambient, t, A0, A1, f)))
					b.Show(
						"the transport of f carries the transport of Q to the transport of R, which is P",
						Witness(b.TermAs[etaleArrow]("curve_etale_automorphism(F, p).map(f)")),
						Witness(b.TermAs[Prod[Set[A], Set[A]]]("lattice_pair_image(permutation_map(p), Q)")),
						By(
							arrow,
							over,
							below,
							points,
							transported,
							set_basic.InImage.At(
								transportMap, S, b.TermAs[etaleArrow]("curve_etale_automorphism(F, p).map(f)")),
							set_basic.InImage.At(
								pointImage,
								b.TermAs[Set[Prod[Set[A], Set[A]]]]("etale_chart_points(F, f.source)"),
								b.TermAs[Prod[Set[A], Set[A]]]("lattice_pair_image(permutation_map(p), Q)")),
							AutomorphismTransportPointImage.Read(F).At(t, A0, A1, A01, p, f, Q),
							baseIn,
							base,
							automorphism))
				}))
			a.Show(
				"the image is a finite family of morphisms into the "+
					"transport that reaches each of its closed points",
				Unfold(curve_etale_objects.CurveEtaleCoverageDef),
				By(
					cover[0],
					members,
					reached,
					finite_set.FiniteImage.At(transportMap, S),
					At(curve_etale_objects.EtaleCategoryMorphismIff.Inst[A](), ambient, t, A0, A1),
					At(curve_etale_objects.EtaleCategoryObjectIff.Inst[A](), ambient, t, A0, A1)))
		}),
})}
