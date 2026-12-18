// residue_galois.go — the Galois group of a residue field: a group of ring
// automorphisms stabilizing a maximal ideal reduces to the residue Galois
// group, onto it when residue automorphisms lift, with the inertia group as
// kernel and a Frobenius lift, unique when the kernel is trivial.

package decomposition_group

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// DecompositionReduction — a group G of ring automorphisms of R that
// stabilize a maximal ideal W and fix a subset B reduces to the Galois group
// of the residue field over the image k of B: each g induces on R/W an
// automorphism fixing k, a field automorphism over k, and choosing it for
// each g gives a homomorphism, both sides of d(gh) = d(g)d(h) acting on a
// residue as gh does.
var DecompositionReduction = decompositionReductionThm{family.Add(registry.ProofEntry{
	Name: "DecompositionReduction",
	Key:  "prop_a513bbea39034aa4",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀G:group_on(permutation(A)). ∀W B:set(A). ∀k:set(set(A)).",
		Hypotheses: []string{
			"ring_ideal(R, W)",
			"field_on(ideal_quotient_field(R, W))",
			"G.mul = permutation_compose",
			"B ⊆ R.carrier",
			"k = image(ideal_quotient_projection(R, W), B)",
			"∀g:permutation(A). " +
				"    g ∈ G.carrier ⇒ " +
				"    ring_isomorphism(R, R, permutation_map(g)) ∧ " +
				"    image(permutation_map(g), W) = W ∧ " +
				"    (∀x:A. x ∈ B ⇒ permutation_map(g, x) = x)",
		},
		Conclusion: "∃d:(permutation(A) → permutation(set(A))). " +
			"    group_homomorphism(G, «galois», d) ∧ " +
			"    (∀g:permutation(A). ∀y:A. " +
			"        g ∈ G.carrier ∧ y ∈ R.carrier ⇒ " +
			"        permutation_map(d(g), ideal_quotient_projection(R, W, y)) = " +
			"        ideal_quotient_projection(R, W, permutation_map(g, y)))",
		Abbrev: Abbrev{
			{Name: "galois", Text: "galois_group(ideal_quotient_field(R, W), " +
				"    k, " +
				"    ideal_quotient_field(R, W).carrier)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		G group.GroupFact[on.G],
		W, B *Expr[Set[A]],
		k *Expr[Set[Set[A]]],
		ideal, residueField, composition, inR, residuesOfB, stabilizing Fact,
	) {
		r := a.TermAs[RingOps[A]]("R")
		decomposition := a.TermAs[group.GroupOps[Permutation[A]]]("G")
		residueOps := a.TermAs[field.FieldOps[Set[A]]]("ideal_quotient_field(R, W)")
		fieldCarrier := a.TermAs[Set[Set[A]]]("ideal_quotient_field(R, W).carrier")
		galois := a.TermAs[group.GroupOps[Permutation[Set[A]]]]("«galois»")
		projection := a.TermAs[Fun[A, Set[A]]]("ideal_quotient_projection(R, W)")
		fieldRing := a.Have(
			"the residue field has the residue ring as its ring",
			"field_ring(ideal_quotient_field(R, W)) = ideal_quotient_ring(R, W)",
			By(quotient_ring.IdealQuotientFieldRing.At(r, W)))
		sameCarrier := a.Have(
			"the residue field and ring share their carrier",
			"ideal_quotient_field(R, W).carrier = ideal_quotient_ring(R, W).carrier",
			By(fieldRing, field.FieldRingDef.At(residueOps), module_record.RingCarrierDef))
		galoisGroup := a.Have(
			"the Galois group of the residue field over k is a group of its automorphisms over k",
			"group_on(«galois») ∧ "+
				"«galois».carrier = "+
				"field_automorphisms(ideal_quotient_field(R, W), k, ideal_quotient_field(R, W).carrier)",
			By(
				field_automorphism.GaloisGroupOn.Read(residueField).At(k, fieldCarrier),
				field_automorphism.GaloisGroupCarrier.At(residueOps, k, fieldCarrier)))
		onto := a.Have(
			"every residue is the reduction of an element of R",
			"image(ideal_quotient_projection(R, W), R.carrier) = ideal_quotient_field(R, W).carrier",
			By(ideal, sameCarrier, quotient_ring.IdealQuotientProjection.Read(R).At(W)))
		residuesIn := a.Have(
			"every reduction is a residue",
			"∀y:A. y ∈ R.carrier ⇒ ideal_quotient_projection(R, W, y) ∈ ideal_quotient_field(R, W).carrier",
			BySets(onto))
		bridge := field_automorphism.FieldAutomorphismsAsRingAutomorphisms.Read(residueField).At(k)
		induced := a.Have(
			"each g in G induces a field automorphism of the residue field over k",
			Statement{
				Binders:    "∀g:permutation(A).",
				Hypotheses: []string{"g ∈ G.carrier"},
				Conclusion: "∃p:permutation(set(A)). " +
					"    p ∈ «galois».carrier ∧ " +
					"    (∀y:A. " +
					"        y ∈ R.carrier ⇒ " +
					"        permutation_map(p, ideal_quotient_projection(R, W, y)) = " +
					"        ideal_quotient_projection(R, W, permutation_map(g, y)))",
			},
			Derive(func(b *Argument) {
				g := b.FixAs[Permutation[A]]("g")
				gFacts := b.Have(
					"g is an automorphism of R stabilizing W and fixing B",
					"ring_isomorphism(R, R, permutation_map(g)) ∧ "+
						"image(permutation_map(g), W) = W ∧ "+
						"(∀x:A. x ∈ B ⇒ permutation_map(g, x) = x)",
					By(b.Assume(), stabilizing.At(g)))
				_, vDef := b.LetAs[Fun[Set[A], Set[A]]](
					"v", "induced_map(λx:A. ideal_quotient_projection(R, W, permutation_map(g, x)))")
				vParts := b.Conjuncts(
					b.Have(
						"g induces an automorphism v of the residue ring",
						"ring_isomorphism(ideal_quotient_ring(R, W), ideal_quotient_ring(R, W), v) ∧ "+
							"(∀x:A. "+
							"    x ∈ R.carrier ⇒ "+
							"    v(ideal_quotient_projection(R, W, x)) = "+
							"    ideal_quotient_projection(R, W, permutation_map(g, x)))",
						By(
							Normalized,
							gFacts,
							ideal,
							vDef,
							quotient_ring.QuotientAutoIso.At(r, b.TermAs[Fun[A, A]]("permutation_map(g)"), W, W))),
					"v is an automorphism of the residue ring",
					"v sends the residue of x to that of g(x)")
				fixesB := b.Have(
					"v fixes the residues of B, which g fixes",
					"∀x:A. x ∈ B ⇒ v(ideal_quotient_projection(R, W, x)) = ideal_quotient_projection(R, W, x)",
					BySets(inR, gFacts, vParts[1]))
				fixesK := b.Have(
					"so v fixes k",
					"∀c:set(A). c ∈ k ⇒ v(c) = c",
					By(
						residuesOfB,
						fixesB,
						set_image.ForallInImage.At(projection, B, b.TermAs[Set[Set[A]]]("λc:set(A). v(c) = c"))))
				fieldIso := b.Have(
					"v is a ring automorphism of the residue field",
					"ring_isomorphism(field_ring(ideal_quotient_field(R, W)), "+
						"    field_ring(ideal_quotient_field(R, W)), "+
						"    v)",
					By(Normalized, fieldRing, vParts[0]))
				p, pFacts := b.ObtainAs[Permutation[Set[A]]](
					"so v agrees on the residue field with a field automorphism p over k",
					"∃p:permutation(set(A)). "+
						"    p ∈ "+
						"    field_automorphisms(ideal_quotient_field(R, W), k, ideal_quotient_field(R, W).carrier) ∧ "+
						"    (∀c:set(A). c ∈ ideal_quotient_field(R, W).carrier ⇒ permutation_map(p, c) = v(c))",
					By(fixesK, fieldIso, bridge))
				b.Take(p)
				b.Show(
					"p lies in the Galois group and acts on residues as g",
					By(galoisGroup, pFacts, vParts[1], residuesIn))
			}))
		d, dFacts := a.ObtainAs[Fun[Permutation[A], Permutation[Set[A]]]](
			"choose such an automorphism d(g) for each g in G",
			"∃d:(permutation(A) → permutation(set(A))). ∀g:permutation(A). "+
				"    g ∈ G.carrier ⇒ "+
				"    d(g) ∈ «galois».carrier ∧ "+
				"    (∀y:A. "+
				"        y ∈ R.carrier ⇒ "+
				"        permutation_map(d(g), ideal_quotient_projection(R, W, y)) = "+
				"        ideal_quotient_projection(R, W, permutation_map(g, y)))",
			By(induced))
		galoisProduct := a.Have(
			"the Galois group composes as maps",
			"«galois».mul = permutation_compose",
			Simp(
				Fwd(field_automorphism.GaloisGroupDef),
				Fwd(group.RestrictGroupDef),
				Fwd(symmetric_group.PermutationGroupDef),
				Fwd(group.GroupMulDef)),
			Basic())
		multiplicative := a.Have(
			"d(gh) = d(g)·d(h): both act on each residue as gh does",
			"∀g h:permutation(A). g ∈ G.carrier ∧ h ∈ G.carrier ⇒ d(G.mul(g, h)) = «galois».mul(d(g), d(h))",
			Derive(func(b *Argument) {
				g, h := b.FixAs[Permutation[A]]("g"), b.FixAs[Permutation[A]]("h")
				both := b.Assume()
				gh := b.TermAs[Permutation[A]]("G.mul(g, h)")
				product := b.Have(
					"gh lies in G",
					"G.mul(g, h) ∈ G.carrier",
					By(G, both, group.MulIn.At(decomposition, g, h)))
				images := b.Have(
					"d(g) and d(h) lie in the Galois group",
					"d(g) ∈ «galois».carrier ∧ d(h) ∈ «galois».carrier",
					By(both, dFacts.At(g), dFacts.At(h)))
				automorphisms := b.Have(
					"d(gh) and d(g)·d(h) are field automorphisms over k",
					"d(G.mul(g, h)) ∈ "+
						"field_automorphisms(ideal_quotient_field(R, W), k, ideal_quotient_field(R, W).carrier) ∧ "+
						"«galois».mul(d(g), d(h)) ∈ "+
						"field_automorphisms(ideal_quotient_field(R, W), k, ideal_quotient_field(R, W).carrier)",
					By(
						galoisGroup,
						product,
						images,
						dFacts.At(gh),
						group.MulIn.At(
							galois, b.TermAs[Permutation[Set[A]]]("d(g)"), b.TermAs[Permutation[Set[A]]]("d(h)"))))
				onResidues := b.Have(
					"they agree on the residue of each y in R",
					Statement{
						Binders:    "∀y:A.",
						Hypotheses: []string{"y ∈ R.carrier"},
						Conclusion: "permutation_map(d(G.mul(g, h)), ideal_quotient_projection(R, W, y)) = " +
							"permutation_map(«galois».mul(d(g), d(h)), ideal_quotient_projection(R, W, y))",
					},
					Derive(func(c *Argument) {
						y := c.FixAs[A]("y")
						yIn := c.Assume()
						hy := c.Have(
							"h(y) lies in R",
							"permutation_map(h, y) ∈ R.carrier",
							By(
								both,
								stabilizing.At(h),
								yIn,
								ring_homomorphism.RingIsomorphismDef.At(r, r, c.TermAs[Fun[A, A]]("permutation_map(h)")),
								set_image.FunInImage.At(
									c.TermAs[Fun[A, A]]("permutation_map(h)"), c.TermAs[Set[A]]("R.carrier"), y)))
						composite := c.Have(
							"gh acts as g after h",
							"permutation_map(G.mul(g, h), y) = permutation_map(g, permutation_map(h, y))",
							By(Normalized, composition, symmetric_group.MapCompose.At(g, h, y)))
						compositeResidue := c.Have(
							"d(g)·d(h) acts as d(g) after d(h)",
							"permutation_map(«galois».mul(d(g), d(h)), ideal_quotient_projection(R, W, y)) = "+
								"permutation_map(d(g), permutation_map(d(h), ideal_quotient_projection(R, W, y)))",
							By(
								galoisProduct,
								symmetric_group.MapCompose.At(
									c.TermAs[Permutation[Set[A]]]("d(g)"),
									c.TermAs[Permutation[Set[A]]]("d(h)"),
									c.TermAs[Set[A]]("ideal_quotient_projection(R, W, y)"))))
						c.Show(
							"both send the residue of y to that of g(h(y))",
							By(composite, compositeResidue, yIn, hy, product, both, dFacts.At(gh), dFacts.At(g), dFacts.At(h)))
					}))
				onField := b.Have(
					"so they agree on the whole residue field",
					Statement{
						Binders:    "∀x:set(A).",
						Hypotheses: []string{"x ∈ ideal_quotient_field(R, W).carrier"},
						Conclusion: "permutation_map(d(G.mul(g, h)), x) = permutation_map(«galois».mul(d(g), d(h)), x)",
					},
					By(
						onResidues,
						onto,
						set_image.ForallInImage.At(
							projection,
							b.TermAs[Set[A]]("R.carrier"),
							b.TermAs[Set[Set[A]]]("λx:set(A). "+
								"    permutation_map(d(G.mul(g, h)), x) = permutation_map(«galois».mul(d(g), d(h)), x)"))))
				b.Show(
					"automorphisms over k agreeing on the residue field are equal",
					By(automorphisms, onField, bridge))
			}))
		a.Take(d)
		a.Show(
			"d is a homomorphism into the Galois group acting on residues as each g does",
			By(
				G,
				galoisGroup,
				dFacts,
				multiplicative,
				group_homomorphism.GroupHomomorphism.At(decomposition, galois, d)))
	}),
})}

// DecompositionReductionOnto — when every automorphism of the residue ring
// fixing the residues of B is induced by some g in G, the reduction d of G
// maps onto the Galois group of the residue field over k: an automorphism h
// over k is a ring automorphism of the residue ring fixing those residues,
// so it is induced by some g, and d(g), acting on residues as g does, agrees
// with h on the residue field and so is h.
var DecompositionReductionOnto = decompositionReductionOntoThm{family.Add(registry.ProofEntry{
	Name: "DecompositionReductionOnto",
	Key:  "prop_81607b05b73c8e13",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀G:group_ops(permutation(A)). " +
			"∀W B:set(A). " +
			"∀k:set(set(A)). " +
			"∀d:(permutation(A) → permutation(set(A))).",
		Hypotheses: []string{
			"ring_ideal(R, W)",
			"field_on(ideal_quotient_field(R, W))",
			"k = image(ideal_quotient_projection(R, W), B)",
			"group_homomorphism(G, «galois», d)",
			"∀g:permutation(A). ∀y:A. " +
				"    g ∈ G.carrier ∧ y ∈ R.carrier ⇒ " +
				"    permutation_map(d(g), ideal_quotient_projection(R, W, y)) = " +
				"    ideal_quotient_projection(R, W, permutation_map(g, y))",
			"∀u:(set(A) → set(A)). " +
				"    ring_isomorphism(ideal_quotient_ring(R, W), ideal_quotient_ring(R, W), u) ∧ " +
				"    (∀x:A. " +
				"        x ∈ B ⇒ u(ideal_quotient_projection(R, W, x)) = ideal_quotient_projection(R, W, x)) ⇒ " +
				"    ∃g:permutation(A). " +
				"        g ∈ G.carrier ∧ " +
				"        (∀y:A. " +
				"            y ∈ R.carrier ⇒ " +
				"            u(ideal_quotient_projection(R, W, y)) = " +
				"            ideal_quotient_projection(R, W, permutation_map(g, y)))",
		},
		Conclusion: "image(d, G.carrier) = «galois».carrier",
		Abbrev: Abbrev{
			{Name: "galois", Text: "galois_group(ideal_quotient_field(R, W), " +
				"    k, " +
				"    ideal_quotient_field(R, W).carrier)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		G *Expr[group.GroupOps[Permutation[A]]],
		W, B *Expr[Set[A]],
		k *Expr[Set[Set[A]]],
		d *Arrow[Permutation[A], Permutation[Set[A]]],
		ideal, residueField, residuesOfB, hom, reduces, lifts Fact,
	) {
		r := a.TermAs[RingOps[A]]("R")
		residueOps := a.TermAs[field.FieldOps[Set[A]]]("ideal_quotient_field(R, W)")
		fieldCarrier := a.TermAs[Set[Set[A]]]("ideal_quotient_field(R, W).carrier")
		galois := a.TermAs[group.GroupOps[Permutation[Set[A]]]]("«galois»")
		projection := a.TermAs[Fun[A, Set[A]]]("ideal_quotient_projection(R, W)")
		bridge := field_automorphism.FieldAutomorphismsAsRingAutomorphisms.Read(residueField).At(k)
		fieldRing := a.Have(
			"the residue field has the residue ring as its ring",
			"field_ring(ideal_quotient_field(R, W)) = ideal_quotient_ring(R, W)",
			By(quotient_ring.IdealQuotientFieldRing.At(r, W)))
		sameCarrier := a.Have(
			"the residue field and ring share their carrier",
			"ideal_quotient_field(R, W).carrier = ideal_quotient_ring(R, W).carrier",
			By(fieldRing, field.FieldRingDef.At(residueOps), module_record.RingCarrierDef))
		onto := a.Have(
			"every residue is the reduction of an element of R",
			"image(ideal_quotient_projection(R, W), R.carrier) = ideal_quotient_field(R, W).carrier",
			By(ideal, sameCarrier, quotient_ring.IdealQuotientProjection.Read(R).At(W)))
		galoisCarrier := a.Have(
			"the Galois group consists of the field automorphisms over k",
			"«galois».carrier = "+
				"field_automorphisms(ideal_quotient_field(R, W), k, ideal_quotient_field(R, W).carrier)",
			By(field_automorphism.GaloisGroupCarrier.At(residueOps, k, fieldCarrier)))
		into := a.Have(
			"d maps G into the Galois group",
			"image(d, G.carrier) ⊆ «galois».carrier",
			By(
				hom,
				At(
					group_homomorphism.MapIn.Inst(
						TypeBinder.BindA[Permutation[A]](), TypeBinder.BindB[Permutation[Set[A]]]()),
					G,
					galois,
					d),
				set_image.ImageSubsetIff.At(
					d,
					a.TermAs[Set[Permutation[A]]]("G.carrier"),
					a.TermAs[Set[Permutation[Set[A]]]]("«galois».carrier"))))
		covers := a.Have(
			"every h in the Galois group is d(g) for some g in G",
			"∀h:permutation(set(A)). h ∈ «galois».carrier ⇒ ∃g:permutation(A). g ∈ G.carrier ∧ d(g) = h",
			Derive(func(b *Argument) {
				b.FixAs[Permutation[Set[A]]]("h")
				automorphism := b.Have(
					"h is a field automorphism over k",
					"h ∈ field_automorphisms(ideal_quotient_field(R, W), k, ideal_quotient_field(R, W).carrier)",
					By(b.Assume(), galoisCarrier))
				ringAutomorphism := b.Have(
					"h is a ring automorphism of the residue ring fixing k",
					"ring_isomorphism(ideal_quotient_ring(R, W), ideal_quotient_ring(R, W), permutation_map(h)) ∧ "+
						"(∀x:set(A). x ∈ k ⇒ permutation_map(h, x) = x)",
					By(automorphism, fieldRing, bridge))
				fixesB := b.Have(
					"so it fixes the residues of B",
					Statement{
						Binders:    "∀x:A.",
						Hypotheses: []string{"x ∈ B"},
						Conclusion: "permutation_map(h, ideal_quotient_projection(R, W, x)) = " +
							"ideal_quotient_projection(R, W, x)",
					},
					By(
						residuesOfB,
						ringAutomorphism,
						set_image.ForallInImage.At(
							projection, B, b.TermAs[Set[Set[A]]]("λc:set(A). permutation_map(h, c) = c"))))
				g, gFacts := b.ObtainAs[Permutation[A]](
					"so some g in G induces h",
					"∃g:permutation(A). "+
						"    g ∈ G.carrier ∧ "+
						"    (∀y:A. "+
						"        y ∈ R.carrier ⇒ "+
						"        permutation_map(h, ideal_quotient_projection(R, W, y)) = "+
						"        ideal_quotient_projection(R, W, permutation_map(g, y)))",
					By(ringAutomorphism, fixesB, lifts.At(b.TermAs[Fun[Set[A], Set[A]]]("permutation_map(h)"))))
				gParts := b.Conjuncts(
					gFacts,
					"g lies in G",
					"g induces h on residues")
				reduced := b.Have(
					"d(g) is a field automorphism over k",
					"d(g) ∈ field_automorphisms(ideal_quotient_field(R, W), k, ideal_quotient_field(R, W).carrier)",
					By(gParts[0], hom, galoisCarrier, group_homomorphism.MapIn.At(G, galois, d, g)))
				onResidues := b.Have(
					"d(g) and h agree on the residue of each y in R",
					Statement{
						Binders:    "∀y:A.",
						Hypotheses: []string{"y ∈ R.carrier"},
						Conclusion: "permutation_map(d(g), ideal_quotient_projection(R, W, y)) = " +
							"permutation_map(h, ideal_quotient_projection(R, W, y))",
					},
					By(Normalized, gParts[0], reduces, gParts[1]))
				onField := b.Have(
					"so on the whole residue field",
					Statement{
						Binders:    "∀x:set(A).",
						Hypotheses: []string{"x ∈ ideal_quotient_field(R, W).carrier"},
						Conclusion: "permutation_map(d(g), x) = permutation_map(h, x)",
					},
					By(
						onResidues,
						onto,
						set_image.ForallInImage.At(
							projection,
							b.TermAs[Set[A]]("R.carrier"),
							b.TermAs[Set[Set[A]]]("λx:set(A). permutation_map(d(g), x) = permutation_map(h, x)"))))
				b.Take(g)
				b.Show(
					"g lies in G and d(g) = h",
					By(gParts[0], reduced, automorphism, onField, bridge))
			}))
		a.Show(
			"the image of d is the Galois group",
			BySets(
				into,
				covers,
				set_order.SubsetAntisym.At(
					a.TermAs[Set[Permutation[Set[A]]]]("image(d, G.carrier)"),
					a.TermAs[Set[Permutation[Set[A]]]]("«galois».carrier"))))
	}),
})}

// InertiaOrderAndFrobenius — let a finite group G of order e·f reduce onto
// the Galois group, of order f, of a residue field over k. The kernel of the
// reduction, the inertia group of the elements acting trivially modulo W,
// has order e; an element of G reduces to arithmetic Frobenius exactly when
// it raises each element to the power |k| modulo W, so such a Frobenius lift
// exists, and at e = 1, the reduction being one to one, it is unique.
var InertiaOrderAndFrobenius = inertiaOrderAndFrobeniusThm{family.Add(registry.ProofEntry{
	Name: "InertiaOrderAndFrobenius",
	Key:  "prop_d0095ac374d8a721",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀G:group_ops(permutation(A)). " +
			"∀W:set(A). " +
			"∀k:set(set(A)). " +
			"∀d:(permutation(A) → permutation(set(A))). " +
			"∀p:permutation(set(A)). " +
			"∀e f:num.",
		Hypotheses: []string{
			"ring_ideal(R, W)",
			"field_on(ideal_quotient_field(R, W))",
			"group_homomorphism(G, «galois», d)",
			"image(d, G.carrier) = «galois».carrier",
			"finite(G.carrier)",
			"card(G.carrier) = e * f",
			"card(«galois».carrier) = f",
			"p ∈ «galois».carrier",
			"∀x:set(A). " +
				"    x ∈ ideal_quotient_field(R, W).carrier ⇒ " +
				"    permutation_map(p, x) = " +
				"    monoid_pow(ideal_quotient_field(R, W).mul, ideal_quotient_field(R, W).one, x, card(k))",
			"∀g:permutation(A). ∀y:A. " +
				"    g ∈ G.carrier ∧ y ∈ R.carrier ⇒ " +
				"    permutation_map(g, y) ∈ R.carrier ∧ " +
				"    permutation_map(d(g), ideal_quotient_projection(R, W, y)) = " +
				"    ideal_quotient_projection(R, W, permutation_map(g, y))",
		},
		Conclusion: "card({g:permutation(A) | " +
			"        g ∈ G.carrier ∧ (∀y:A. y ∈ R.carrier ⇒ permutation_map(g, y) - y ∈ W)}) = " +
			"e ∧ " +
			"(∃g:permutation(A). " +
			"    g ∈ G.carrier ∧ " +
			"    (∀y:A. y ∈ R.carrier ⇒ permutation_map(g, y) - monoid_pow(R.mul, R.one, y, card(k)) ∈ W) ∧ " +
			"    (e = 1 ⇒ " +
			"        ∀h:permutation(A). " +
			"            h ∈ G.carrier ∧ " +
			"            (∀y:A. " +
			"                y ∈ R.carrier ⇒ " +
			"                permutation_map(h, y) - monoid_pow(R.mul, R.one, y, card(k)) ∈ W) ⇒ " +
			"            h = g))",
		Abbrev: Abbrev{
			{Name: "galois", Text: "galois_group(ideal_quotient_field(R, W), " +
				"    k, " +
				"    ideal_quotient_field(R, W).carrier)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// An automorphism p in the Galois group is the reduction of g exactly
		// when it acts on residues as g does: the reduction of g does, and two
		// automorphisms over k agreeing on every residue are equal.
		reductionDetermines := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀G:group_ops(permutation(A)). " +
				"∀W:set(A). " +
				"∀k:set(set(A)). " +
				"∀d:(permutation(A) → permutation(set(A))). " +
				"∀g:permutation(A). " +
				"∀p:permutation(set(A)).",
			Hypotheses: []string{
				"ring_ideal(R, W)",
				"field_on(ideal_quotient_field(R, W))",
				"group_homomorphism(G, " +
					"    galois_group(ideal_quotient_field(R, W), k, ideal_quotient_field(R, W).carrier), " +
					"    d)",
				"g ∈ G.carrier",
				"p ∈ galois_group(ideal_quotient_field(R, W), k, ideal_quotient_field(R, W).carrier).carrier",
				"∀y:A. " +
					"    y ∈ R.carrier ⇒ " +
					"    permutation_map(d(g), ideal_quotient_projection(R, W, y)) = " +
					"    ideal_quotient_projection(R, W, permutation_map(g, y))",
			},
			Conclusion: "d(g) = p ⇔ " +
				"∀y:A. " +
				"    y ∈ R.carrier ⇒ " +
				"    permutation_map(p, ideal_quotient_projection(R, W, y)) = " +
				"    ideal_quotient_projection(R, W, permutation_map(g, y))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			G *Expr[group.GroupOps[Permutation[A]]],
			W *Expr[Set[A]],
			k *Expr[Set[Set[A]]],
			d *Arrow[Permutation[A], Permutation[Set[A]]],
			g *Expr[Permutation[A]],
			p *Expr[Permutation[Set[A]]],
			ideal, residueField, hom, gIn, pIn, reduces Fact,
		) {
			r := a.TermAs[RingOps[A]]("R")
			residueOps := a.TermAs[field.FieldOps[Set[A]]]("ideal_quotient_field(R, W)")
			fieldCarrier := a.TermAs[Set[Set[A]]]("ideal_quotient_field(R, W).carrier")
			galois := a.TermAs[group.GroupOps[Permutation[Set[A]]]](
				"galois_group(ideal_quotient_field(R, W), k, ideal_quotient_field(R, W).carrier)")
			fieldRing := a.Have(
				"the residue field has the residue ring as its ring",
				"field_ring(ideal_quotient_field(R, W)) = ideal_quotient_ring(R, W)",
				By(quotient_ring.IdealQuotientFieldRing.At(r, W)))
			sameCarrier := a.Have(
				"the residue field and ring share their carrier",
				"ideal_quotient_field(R, W).carrier = ideal_quotient_ring(R, W).carrier",
				By(fieldRing, field.FieldRingDef.At(residueOps), module_record.RingCarrierDef))
			onto := a.Have(
				"every residue is the reduction of an element of R",
				"image(ideal_quotient_projection(R, W), R.carrier) = ideal_quotient_field(R, W).carrier",
				By(ideal, sameCarrier, quotient_ring.IdealQuotientProjection.Read(R).At(W)))
			automorphisms := a.Have(
				"d(g) and p are field automorphisms over k",
				"d(g) ∈ field_automorphisms(ideal_quotient_field(R, W), k, ideal_quotient_field(R, W).carrier) ∧ "+
					"p ∈ field_automorphisms(ideal_quotient_field(R, W), k, ideal_quotient_field(R, W).carrier)",
				By(
					gIn,
					pIn,
					hom,
					field_automorphism.GaloisGroupCarrier.At(residueOps, k, fieldCarrier),
					group_homomorphism.MapIn.At(G, galois, d, g)))
			a.Iff()
			a.Forward(
				"if d(g) = p, then p acts on residues as g",
				func(b *Argument, equal Fact) {
					b.Show(
						"d(g) acts on residues as g",
						By(Normalized, reduces, equal))
				})
			a.Backward(
				"if p acts on residues as g, it agrees with d(g) on the residue field, so equals it",
				func(b *Argument, agrees Fact) {
					onResidues := b.Have(
						"d(g) and p agree on the residue of each y in R",
						Statement{
							Binders:    "∀y:A.",
							Hypotheses: []string{"y ∈ R.carrier"},
							Conclusion: "permutation_map(d(g), ideal_quotient_projection(R, W, y)) = " +
								"permutation_map(p, ideal_quotient_projection(R, W, y))",
						},
						By(Normalized, agrees, reduces))
					onField := b.Have(
						"so on the whole residue field",
						Statement{
							Binders:    "∀x:set(A).",
							Hypotheses: []string{"x ∈ ideal_quotient_field(R, W).carrier"},
							Conclusion: "permutation_map(d(g), x) = permutation_map(p, x)",
						},
						By(
							onResidues,
							onto,
							set_image.ForallInImage.At(
								b.TermAs[Fun[A, Set[A]]]("ideal_quotient_projection(R, W)"),
								b.TermAs[Set[A]]("R.carrier"),
								b.TermAs[Set[Set[A]]]("λx:set(A). permutation_map(d(g), x) = permutation_map(p, x)"))))
					b.Show(
						"automorphisms over k agreeing on the residue field are equal",
						By(
							automorphisms,
							onField,
							field_automorphism.FieldAutomorphismsAsRingAutomorphisms.Read(residueField).At(k)))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			G *Expr[group.GroupOps[Permutation[A]]],
			W *Expr[Set[A]],
			k *Expr[Set[Set[A]]],
			d *Arrow[Permutation[A], Permutation[Set[A]]],
			p *Expr[Permutation[Set[A]]],
			e, f *Expr[Nat],
			ideal, residueField, hom, onto, finiteG, orderG, orderGalois, frobenius, frobeniusPower, reduces Fact,
		) {
			r := a.TermAs[RingOps[A]]("R")
			residueOps := a.TermAs[field.FieldOps[Set[A]]]("ideal_quotient_field(R, W)")
			galois := a.TermAs[group.GroupOps[Permutation[Set[A]]]]("«galois»")
			galoisOne := a.TermAs[Permutation[Set[A]]]("«galois».one")
			fieldRing := a.Have(
				"the residue field has the residue ring as its ring",
				"field_ring(ideal_quotient_field(R, W)) = ideal_quotient_ring(R, W)",
				By(quotient_ring.IdealQuotientFieldRing.At(r, W)))
			operations := a.Have(
				"the residue field and ring share carrier, product and unit",
				"ideal_quotient_field(R, W).carrier = ideal_quotient_ring(R, W).carrier ∧ "+
					"ideal_quotient_field(R, W).mul = ideal_quotient_ring(R, W).mul ∧ "+
					"ideal_quotient_field(R, W).one = ideal_quotient_ring(R, W).one",
				By(
					fieldRing,
					field.FieldRingDef.At(residueOps),
					module_record.RingCarrierDef,
					module_record.RingMulDef,
					module_record.RingOneDef))
			reduction := a.Have(
				"reduction modulo W is a ring homomorphism",
				"ring_homomorphism(R, ideal_quotient_ring(R, W), ideal_quotient_projection(R, W))",
				By(ideal, quotient_ring.IdealQuotientProjection.Read(R).At(W)))
			galoisGroup := a.Have(
				"the Galois group is a group",
				"group_on(«galois»)",
				By(hom, group_homomorphism.Target.At(G, galois, d)))
			identityIn := a.Have(
				"its unit lies in it",
				"«galois».one ∈ «galois».carrier",
				By(galoisGroup, group.OneIn.At(galois)))
			identity := a.Have(
				"its unit is the identity permutation",
				"«galois».one = permutation_identity",
				Simp(
					Fwd(field_automorphism.GaloisGroupDef),
					Fwd(group.RestrictGroupDef),
					Fwd(symmetric_group.PermutationGroupDef),
					Fwd(group.GroupOneDef)),
				Basic())
			kernelOrder := a.Have(
				"the kernel of d has order e, and d is one to one at e = 1",
				"card(group_kernel(«galois».one, G.carrier, d)) = e ∧ (e = 1 ⇒ injective_on(G.carrier, d))",
				By(
					hom,
					finiteG,
					onto,
					orderG,
					orderGalois,
					quotient_group.SurjectionKernelOrder.At(G, galois, d, e, f)))
			sameResidue := a.Have(
				"two elements of R have one residue exactly when their difference lies in W",
				Statement{
					Binders:    "∀a b:A.",
					Hypotheses: []string{"a ∈ R.carrier", "b ∈ R.carrier"},
					Conclusion: "ideal_quotient_projection(R, W, a) = ideal_quotient_projection(R, W, b) ⇔ a - b ∈ W",
				},
				Derive(func(b *Argument) {
					x, y := b.FixAs[A]("a"), b.FixAs[A]("b")
					both := b.Conjuncts(
						b.Assume(),
						"a lies in R",
						"b lies in R")
					b.Show(
						"residues are cosets of W",
						By(
							Normalized,
							ideal,
							quotient_ring.CosetEqIff.Read(R).At(W, b.MemberOf[on.R](x, both[0]), b.MemberOf[on.R](y, both[1])),
							quotient_ring.IdealQuotientProjectionDef.At(r, W, x),
							quotient_ring.IdealQuotientProjectionDef.At(r, W, y)))
				}))
			inKernel := a.Have(
				"g reduces to the identity exactly when it acts trivially modulo W",
				Statement{
					Binders:    "∀g:permutation(A).",
					Hypotheses: []string{"g ∈ G.carrier"},
					Conclusion: "d(g) = «galois».one ⇔ ∀y:A. y ∈ R.carrier ⇒ permutation_map(g, y) - y ∈ W",
				},
				Derive(func(b *Argument) {
					g := b.FixAs[Permutation[A]]("g")
					gIn := b.Assume()
					residueAction := b.Have(
						"d(g) acts on residues as g",
						Statement{
							Binders:    "∀y:A.",
							Hypotheses: []string{"y ∈ R.carrier"},
							Conclusion: "permutation_map(d(g), ideal_quotient_projection(R, W, y)) = " +
								"ideal_quotient_projection(R, W, permutation_map(g, y))",
						},
						By(gIn, reduces))
					determined := b.Have(
						"d(g) is the identity exactly when the identity acts on residues as g",
						"d(g) = «galois».one ⇔ "+
							"∀y:A. "+
							"    y ∈ R.carrier ⇒ "+
							"    permutation_map(«galois».one, ideal_quotient_projection(R, W, y)) = "+
							"    ideal_quotient_projection(R, W, permutation_map(g, y))",
						By(
							ideal,
							residueField,
							hom,
							gIn,
							identityIn,
							R,
							residueAction,
							At(reductionDetermines, r, G, W, k, d, g, galoisOne)))
					trivially := b.Have(
						"the identity acts on residues as g exactly when g(y) − y lies in W",
						Statement{
							Binders:    "∀y:A.",
							Hypotheses: []string{"y ∈ R.carrier"},
							Conclusion: "permutation_map(«galois».one, ideal_quotient_projection(R, W, y)) = " +
								"ideal_quotient_projection(R, W, permutation_map(g, y)) ⇔ " +
								"permutation_map(g, y) - y ∈ W",
						},
						By(gIn, reduces, sameResidue, identity, symmetric_group.MapIdentity))
					b.Show(
						"so d(g) is the identity exactly when g acts trivially modulo W",
						By(trivially, determined))
				}))
			inertia := a.Have(
				"the kernel of d is the inertia group",
				"group_kernel(«galois».one, G.carrier, d) = "+
					"{g:permutation(A) | g ∈ G.carrier ∧ (∀y:A. y ∈ R.carrier ⇒ permutation_map(g, y) - y ∈ W)}",
				BySets(
					inKernel,
					At(
						group_homomorphism.InKernel.Inst(
							TypeBinder.BindA[Permutation[A]](), TypeBinder.BindB[Permutation[Set[A]]]()),
						galoisOne,
						a.TermAs[Set[Permutation[A]]]("G.carrier"),
						d)))
			powersIn := a.Have(
				"R holds the powers of its elements",
				"∀y:A. y ∈ R.carrier ⇒ monoid_pow(R.mul, R.one, y, card(k)) ∈ R.carrier",
				Derive(func(b *Argument) {
					y := b.FixAs[A]("y")
					yIn := b.Assume()
					b.Show(
						"R is closed under powers",
						By(comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(R)).At(
							b.MemberOf[on.R](y, yIn), b.TermAs[Nat]("card(k)"))))
				}))
			frobeniusResidue := a.Have(
				"the residue of y^|k| is Frobenius applied to the residue of y",
				Statement{
					Binders:    "∀y:A.",
					Hypotheses: []string{"y ∈ R.carrier"},
					Conclusion: "ideal_quotient_projection(R, W, monoid_pow(R.mul, R.one, y, card(k))) = " +
						"permutation_map(p, ideal_quotient_projection(R, W, y))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[A]("y")
					yIn := b.Assume()
					residue := b.TermAs[Set[A]]("ideal_quotient_projection(R, W, y)")
					b.Show(
						"reduction keeps powers",
						By(
							yIn,
							operations,
							ring_homomorphism.MapIn.Read(reduction).AsFact().At(y),
							frobeniusPower.At(residue),
							ring_homomorphism.RingMapPower.Read(reduction).AsFact().At(b.TermAs[Nat]("card(k)"), y)))
				}))
			isFrobenius := a.Have(
				"g reduces to Frobenius exactly when g(y) − y^|k| lies in W for every y in R",
				Statement{
					Binders:    "∀g:permutation(A).",
					Hypotheses: []string{"g ∈ G.carrier"},
					Conclusion: "d(g) = p ⇔ " +
						"∀y:A. y ∈ R.carrier ⇒ permutation_map(g, y) - monoid_pow(R.mul, R.one, y, card(k)) ∈ W",
				},
				Derive(func(b *Argument) {
					g := b.FixAs[Permutation[A]]("g")
					gIn := b.Assume()
					residueAction := b.Have(
						"d(g) acts on residues as g",
						Statement{
							Binders:    "∀y:A.",
							Hypotheses: []string{"y ∈ R.carrier"},
							Conclusion: "permutation_map(d(g), ideal_quotient_projection(R, W, y)) = " +
								"ideal_quotient_projection(R, W, permutation_map(g, y))",
						},
						By(gIn, reduces))
					determined := b.Have(
						"d(g) is Frobenius exactly when Frobenius acts on residues as g",
						"d(g) = p ⇔ "+
							"∀y:A. "+
							"    y ∈ R.carrier ⇒ "+
							"    permutation_map(p, ideal_quotient_projection(R, W, y)) = "+
							"    ideal_quotient_projection(R, W, permutation_map(g, y))",
						By(
							ideal,
							residueField,
							hom,
							gIn,
							frobenius,
							R,
							residueAction,
							At(reductionDetermines, r, G, W, k, d, g, p)))
					congruence := b.Have(
						"Frobenius acts on the residue of y as g exactly when g(y) ≡ y^|k| modulo W",
						Statement{
							Binders:    "∀y:A.",
							Hypotheses: []string{"y ∈ R.carrier"},
							Conclusion: "permutation_map(p, ideal_quotient_projection(R, W, y)) = " +
								"ideal_quotient_projection(R, W, permutation_map(g, y)) ⇔ " +
								"permutation_map(g, y) - monoid_pow(R.mul, R.one, y, card(k)) ∈ W",
						},
						Derive(func(c *Argument) {
							y := c.FixAs[A]("y")
							yIn := c.Assume()
							inR := c.Have(
								"g(y) and y^|k| lie in R",
								"permutation_map(g, y) ∈ R.carrier ∧ monoid_pow(R.mul, R.one, y, card(k)) ∈ R.carrier",
								By(gIn, yIn, reduces.At(g, y), powersIn.At(y)))
							c.Show(
								"the residue of y^|k| is Frobenius of that of y",
								By(
									inR,
									yIn,
									frobeniusResidue.At(y),
									sameResidue.At(
										c.TermAs[A]("permutation_map(g, y)"), c.TermAs[A]("monoid_pow(R.mul, R.one, y, card(k))"))))
						}))
					b.Show(
						"so d(g) is Frobenius exactly when g lifts it",
						By(determined, congruence))
				}))
			g, reducesToFrobenius := a.ObtainAs[Permutation[A]](
				"d is onto, so some g in G reduces to Frobenius",
				"∃g:permutation(A). g ∈ G.carrier ∧ d(g) = p",
				BySets(frobenius, onto))
			lift := a.Have(
				"g raises each element to the power |k| modulo W",
				"∀y:A. y ∈ R.carrier ⇒ permutation_map(g, y) - monoid_pow(R.mul, R.one, y, card(k)) ∈ W",
				By(reducesToFrobenius, isFrobenius.At(g)))
			unique := a.Have(
				"at e = 1 the reduction is one to one, so any other "+
					"Frobenius lift h, reducing to Frobenius too, is g",
				"e = 1 ⇒ "+
					"∀h:permutation(A). "+
					"    h ∈ G.carrier ∧ "+
					"    (∀y:A. y ∈ R.carrier ⇒ permutation_map(h, y) - monoid_pow(R.mul, R.one, y, card(k)) ∈ W) ⇒ "+
					"    h = g",
				Derive(func(b *Argument) {
					unramified := b.Assume()
					h := b.FixAs[Permutation[A]]("h")
					hLifts := b.Assume()
					b.Show(
						"d(h) = p = d(g), and d is one to one",
						By(
							unramified,
							kernelOrder,
							reducesToFrobenius,
							hLifts,
							isFrobenius.At(h),
							functions.InjectiveOnDef.At(a.TermAs[Set[Permutation[A]]]("G.carrier"), d)))
				}))
			a.Show(
				"the inertia group has order e, and Frobenius lifts, uniquely at e = 1",
				By(inertia, kernelOrder, reducesToFrobenius, lift, unique))
		})
	}),
})}
