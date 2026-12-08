// automorphism_places.go — a chart automorphism of the base carries the
// geometric points of the étale site to geometric points, and the
// conjugate of a lift of a geometric point to an object is a lift of its
// image to the transport of the object.

package curve_etale_automorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaceImage — A chart automorphism carries a geometric point of the étale site over the base to a geometric point: the image of a valuation ring is a subring that holds each nonzero member of the field or its inverse, since the automorphism commutes with the inverse, and it holds the image of a base chart, the chart itself.
var PlaceImage = placeImageThm{family.Add(registry.ProofEntry{
	Name: "PlaceImage",
	Key:  "prop_aa95d31da34b6bfb",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀A₀ A₁ A₀₁ V:set(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
			"etale_place(F, A₀, A₁, V)",
		},
		Conclusion: "etale_place(F, A₀, A₁, image(permutation_map(p), V))",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			A0, A1, A01, V *Expr[Set[A]],
			p *Expr[Permutation[A]],
			automorphism, place Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("F")
			sigma := a.TermAs[Fun[A, A]]("permutation_map(p)")
			tau := a.TermAs[Fun[A, A]]("«τ»")
			kept := a.Have(
				"a chart automorphism is a ring automorphism of the field that keeps the base's charts",
				"ring_isomorphism(field_ring(F), field_ring(F), permutation_map(p)) ∧ "+
					"image(permutation_map(p), A₀) = A₀ ∧ "+
					"image(permutation_map(p), A₁) = A₁",
				By(
					automorphism,
					At(invertible_lattice_pair.ChartAutomorphismDef.Inst[A](), ambient, A0, A1, A01, sigma)))
			homs := a.Conjuncts(
				a.Have(
					"the automorphism and its inverse are ring homomorphisms of the field",
					"ring_homomorphism(field_ring(F), field_ring(F), permutation_map(p)) ∧ "+
						"ring_homomorphism(field_ring(F), field_ring(F), «τ»)",
					By(kept, ring_homomorphism.AutomorphismHomomorphisms.At(a.TermAs[RingOps[A]]("field_ring(F)"), p))),
				"the automorphism is a ring homomorphism",
				"its inverse is a ring homomorphism")
			valuation := a.Conjuncts(
				a.Unfolded(place, curve_etale_objects.EtalePlaceDef),
				"V is a subring of the field",
				"each nonzero member of the field or its inverse lies in V",
				"V holds one of the base's charts")
			subring := a.Have(
				"the image of V is a subring of the field",
				"subring(field_ring(F), image(permutation_map(p), V))",
				By(
					homs[0],
					valuation[0],
					ring_homomorphism.SubringImage.At(
						a.TermAs[RingOps[A]]("field_ring(F)"), a.TermAs[RingOps[A]]("field_ring(F)"), sigma, V)))
			either := a.Have(
				"a nonzero member of the field or its inverse lies in the image "+
					"of V: its preimage is nonzero, and the automorphism keeps inverses",
				Statement{
					Binders: "∀x:A.",
					Hypotheses: []string{
						"x ∈ F.carrier",
						"x ≠ F.zero",
					},
					Conclusion: "x ∈ image(permutation_map(p), V) ∨ F.inv(x) ∈ image(permutation_map(p), V)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					member := b.Assume()
					preimage := b.Have(
						"the preimage of x is a nonzero member of the field, the automorphism sending zero to zero",
						"«τ»(x) ∈ F.carrier ∧ «τ»(x) ≠ F.zero",
						By(
							Normalized,
							member,
							ring_homomorphism.MapIn.Read(homs[1]),
							ring_homomorphism.MapZero.Read(homs[0]),
							At(symmetric_group.MapInverseRight.Inst[A](), p, x)))
					commutes := b.Have(
						"the preimage of the inverse is the inverse of the preimage",
						"«τ»(F.inv(x)) = F.inv(«τ»(x))",
						By(
							F,
							member,
							homs[1],
							At(
								ring_homomorphism.FieldHomomorphismMapInv.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
								ambient,
								ambient,
								tau,
								x)))
					b.Show(
						"V holds the preimage or its inverse",
						By(
							preimage,
							commutes,
							valuation[1].At(b.TermAs[A]("«τ»(x)")),
							symmetric_group.PermutationImageMember.At(p, V, x),
							symmetric_group.PermutationImageMember.At(p, V, b.TermAs[A]("F.inv(x)"))))
				}))
			charts := a.Have(
				"the image of V holds the image of the base chart V holds, which is the chart",
				"A₀ ⊆ image(permutation_map(p), V) ∨ A₁ ⊆ image(permutation_map(p), V)",
				BySets(valuation[2], kept))
			a.Show(
				"the three conditions of a geometric point",
				Unfold(curve_etale_objects.EtalePlaceDef),
				By(subring, either, charts))
		}),
})}

// PlaceLiftImage — The conjugate of a lift of a geometric point to an object by a chart automorphism is a lift of the image of the point to the transport of the object: it is zero off the image of the function field, a ring homomorphism there, it fixes the base's charts, and it carries the image of the chart ring the lift carries into the valuation ring into the image of the valuation ring.
var PlaceLiftImage = placeLiftImageThm{family.Add(registry.ProofEntry{
	Name: "PlaceLiftImage",
	Key:  "prop_35128250cca99e8d",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). " +
			"∀t:A. " +
			"∀A₀ A₁ A₀₁ V:set(A). " +
			"∀p:permutation(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀ι:(A → A).",
		Hypotheses: []string{
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
			"U ∈ «site».objects",
			"ι ∈ etale_place_lifts(F, A₀, A₁, V, U)",
		},
		Conclusion: "permutation_map(p) ∘ ι ∘ «τ» ∈ " +
			"etale_place_lifts(F, A₀, A₁, image(permutation_map(p), V), curve_etale_automorphism(F, p).obj(U))",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01, V *Expr[Set[A]],
			p *Expr[Permutation[A]],
			U *Expr[etaleChart],
			ι *Arrow[A, A],
			automorphism, object, isLift Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("F")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
			sigma := a.TermAs[Fun[A, A]]("permutation_map(p)")
			kept := a.Have(
				"a chart automorphism is a ring automorphism of the field that keeps the base's charts",
				"ring_isomorphism(field_ring(F), field_ring(F), permutation_map(p)) ∧ "+
					"image(permutation_map(p), A₀) = A₀ ∧ "+
					"image(permutation_map(p), A₁) = A₁",
				By(
					automorphism,
					At(invertible_lattice_pair.ChartAutomorphismDef.Inst[A](), ambient, A0, A1, A01, sigma)))
			homs := a.Conjuncts(
				a.Have(
					"the automorphism and its inverse are ring homomorphisms of the field",
					"ring_homomorphism(field_ring(F), field_ring(F), permutation_map(p)) ∧ "+
						"ring_homomorphism(field_ring(F), field_ring(F), «τ»)",
					By(kept, ring_homomorphism.AutomorphismHomomorphisms.At(fieldRing, p))),
				"the automorphism is a ring homomorphism",
				"its inverse is a ring homomorphism")
			rings := a.Have(
				"the base's charts lie in the chart rings of the object, inside its "+
					"function field, and the function field and overlap ring lie in the field",
				"A₀ ⊆ fst(U) ∧ "+
					"A₁ ⊆ fst(snd(U)) ∧ "+
					"fst(U) ∪ fst(snd(U)) ⊆ etale_chart_field(F, U) ∧ "+
					"etale_chart_field(F, U) ⊆ F.carrier ∧ "+
					"snd(snd(U)) ⊆ F.carrier",
				By(
					object,
					curve_etale_objects.EtaleCategoryObjectIff.At(ambient, t, A0, A1, U),
					curve_etale_objects.EtaleChartPairRings.Read(F).At(t, A0, A1, U)))
			fieldImage := a.Have(
				"the function field of the transport is the image of the function field",
				"etale_chart_field(F, etale_chart_image(permutation_map(p), U)) = "+
					"image(permutation_map(p), etale_chart_field(F, U))",
				By(kept, rings, ChartFieldImage.Read(F).At(p, U)))
			lift := a.Conjuncts(
				a.Unfolded(isLift, curve_etale_objects.EtalePlaceLiftsDef),
				"the lift is zero off the function field of the object",
				"it is a ring homomorphism of the function field into the field",
				"it fixes the base's charts",
				"it carries a chart ring of the object into V")
			fieldOfU := a.TermAs[Set[A]]("etale_chart_field(F, U)")
			functionRing := a.Have(
				"the function field of the object is a subring of the field",
				"subring(field_ring(F), etale_chart_field(F, U))",
				By(
					rings,
					ring_homomorphism.Source.Read(lift[1]),
					comm_ring.SubringRingOn.Read(field.RingOn.Read(F)).At(fieldOfU)))
			restricted := a.Have(
				"restricted to it, the automorphism is an isomorphism onto its image",
				"ring_isomorphism(restrict_ring(field_ring(F), etale_chart_field(F, U)), "+
					"    restrict_ring(field_ring(F), image(permutation_map(p), etale_chart_field(F, U))), "+
					"    permutation_map(p))",
				By(
					kept,
					functionRing,
					ring_homomorphism.IsomorphismRestrict.At(fieldRing, fieldRing, sigma, fieldOfU)))
			undoes := a.Have(
				"the inverse permutation undoes it on the image",
				Statement{
					Binders: "∀y:A.",
					Hypotheses: []string{
						"y ∈ image(permutation_map(p), etale_chart_field(F, U))",
					},
					Conclusion: "«τ»(y) ∈ etale_chart_field(F, U) ∧ permutation_map(p, «τ»(y)) = y",
				},
				By(symmetric_group.PermutationImageMember, symmetric_group.MapInverseRight))
			homomorphism := a.Have(
				"the conjugate is a ring homomorphism of the function field of the transport into the field",
				"ring_homomorphism(restrict_ring(field_ring(F), "+
					"        etale_chart_field(F, etale_chart_image(permutation_map(p), U))), "+
					"    field_ring(F), "+
					"    permutation_map(p) ∘ ι ∘ «τ»)",
				By(
					restricted,
					undoes,
					lift[1],
					homs[0],
					fieldImage,
					ring_homomorphism.ConjugateHomomorphism.At(a.TermAs[RingOps[A]](
						"restrict_ring(field_ring(F), etale_chart_field(F, U))"), a.TermAs[RingOps[A]](
						"restrict_ring(field_ring(F), "+
							"    image(permutation_map(p), "+
							"        etale_chart_field(F, U)))"), fieldRing, fieldRing, sigma, a.TermAs[Fun[A, A]](
						"«τ»"), ι, sigma)))
			off := a.Have(
				"off the function field of the transport the conjugate is the automorphism at zero, which is zero",
				Statement{
					Binders: "∀x:A.",
					Hypotheses: []string{
						"x ∉ etale_chart_field(F, etale_chart_image(permutation_map(p), U))",
					},
					Conclusion: "permutation_map(p, ι(«τ»(x))) = F.zero",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					outside := b.Assume()
					b.Show(
						"the preimage of x lies off the function field of the object, where the lift is zero",
						By(
							outside,
							fieldImage,
							lift[0],
							ring_homomorphism.MapZero.Read(homs[0]),
							symmetric_group.PermutationImageMember.At(p, b.TermAs[Set[A]]("etale_chart_field(F, U)"), x),
							At(
								functions.NormalizeOnOut.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
								b.TermAs[Set[A]]("etale_chart_field(F, U)"),
								b.TermAs[A]("F.zero"),
								ι,
								b.TermAs[A]("«τ»(x)"))))
				}))
			normalized := a.Have(
				"so the conjugate is zero off the function field of the transport",
				"permutation_map(p) ∘ ι ∘ «τ» = "+
					"normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), U)), "+
					"    F.zero, "+
					"    permutation_map(p) ∘ ι ∘ «τ»)",
				By(off, functions.NormalizeOnDef, functions.ComposeApply))
			fixed := a.Have(
				"it fixes the base's charts, which the inverse keeps and the lift fixes",
				"∀x:A. x ∈ A₀ ∪ A₁ ⇒ (permutation_map(p) ∘ ι ∘ «τ»)(x) = x",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					member := b.Assume()
					back := b.Have(
						"the inverse keeps the base's charts",
						"«τ»(x) ∈ A₀ ∪ A₁",
						By(
							member,
							kept,
							symmetric_group.PermutationImageMember.At(p, A0, x),
							symmetric_group.PermutationImageMember.At(p, A1, x),
							set_basic.InUnion))
					b.Show(
						"where the lift fixes the preimage, which the automorphism carries back to x",
						By(
							back,
							lift[2].At(b.TermAs[A]("«τ»(x)")),
							At(symmetric_group.MapInverseRight.Inst[A](), p, x),
							functions.ComposeApply))
				}))
			centred := a.Have(
				"it carries the image of the chart ring the lift carries into V into the image of V",
				"image(permutation_map(p) ∘ ι ∘ «τ», image(permutation_map(p), fst(U))) ⊆ "+
					"image(permutation_map(p), V) ∨ "+
					"image(permutation_map(p) ∘ ι ∘ «τ», image(permutation_map(p), fst(snd(U)))) ⊆ "+
					"image(permutation_map(p), V)",
				BySets(lift[3], symmetric_group.MapInverse, functions.ComposeApply))
			a.Show(
				"the four conditions of a lift to the transport",
				Unfold(curve_etale_objects.EtalePlaceLiftsDef),
				By(
					At(TransportValues.Inst[A](), ambient, p, U),
					ChartImageComponents.At(sigma, U),
					fixed,
					normalized,
					centred,
					homomorphism))
		}),
})}
