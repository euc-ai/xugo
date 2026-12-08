// extension.go — finite colength over a subfield passes up a ring extension
// finitely generated as a module.

package ideal_colength

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteColengthUpFiniteExtension — finite colength over k passes up a ring P
// spanned over its subring S by finitely many E: for an ideal I of P, if
// S/(S ∩ I) is finite-dimensional over k, so is P/I. Finitely many T in S
// span S modulo S ∩ I, so a member s of S is y + z with y in the k-span of T
// and z in S ∩ I. P is spanned over k by the products s·e, and s·e = e·y + e·z
// lies in the k-span of the finitely many products e·t plus I.
var FiniteColengthUpFiniteExtension = finiteColengthUpFiniteExtensionThm{family.Add(registry.ProofEntry{
	Name: "FiniteColengthUpFiniteExtension",
	Key:  "prop_c88ca64c5565fa5f",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k S P I E:set(A).",
		Hypotheses: []string{
			"subfield(L, k)",
			"subring(field_ring(L), S)",
			"k ⊆ S",
			"subring(field_ring(L), P)",
			"S ⊆ P",
			"finite(E)",
			"module_span(«R», «V», E) = P",
			"ring_ideal(restrict_ring(field_ring(L), P), I)",
			"«finiteQuotient»(S, S ∩ I)",
		},
		Conclusion: "«finiteQuotient»(P, I)",
		Abbrev: Abbrev{
			{Name: "products", Text: "{e * t | e:A, t:A | e ∈ E ∧ t ∈ T}"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], k, S, P, I, E *Expr[Set[A]], h Fact) {
		g := a.Conjuncts(
			h,
			"k is a subfield",
			"S is a subring",
			"k lies in S",
			"P is a subring",
			"S lies in P",
			"E is finite",
			"E spans P over S",
			"I is an ideal of P",
			"S/(S ∩ I) is finite-dimensional over k")
		subfieldK, subringS, kInS, subringP, sInP, finiteE, spanE, idealI, finiteS :=
			g[0], g[1], g[2], g[3], g[4], g[5], g[6], g[7], g[8]
		fieldRing := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
		ringS := a.TermAs[module_record.RingOps[A]]("restrict_ring(field_ring(L), S)")
		ringP := a.TermAs[module_record.RingOps[A]]("restrict_ring(field_ring(L), P)")
		scalars := a.TermAs[module_record.RingOps[A]]("restrict_ring(field_ring(L), k)")
		vectors := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))")
		vectorsS := a.TermAs[module_record.ModuleOps[A, A]](
			"restrict_module(regular_module(field_ring(L)), S)")
		inv := a.TermAs[Fun[A, A]]("L.inv")
		addition := a.TermAs[Op[A]]("L.add")
		SI := a.TermAs[Set[A]]("S ∩ I")

		// L is a vector space over k with S, P, I and S ∩ I subspaces.
		contraction := a.Have(
			"S ∩ I is an ideal of S",
			"ring_ideal(restrict_ring(field_ring(L), S), S ∩ I)",
			By(subringS, sInP, idealI, ring_ideal.IdealContraction.At(fieldRing, S, P, I)))
		spaces := a.Conjuncts(
			a.Have(
				"L is a vector space over k, and S, P, I and S ∩ I are subspaces",
				"module_on(restrict_ring(field_ring(L), k), «V») ∧ "+
					"ring_subfield(restrict_ring(field_ring(L), k), L.inv, k) ∧ "+
					"submodule(restrict_ring(field_ring(L), k), «V», S) ∧ "+
					"submodule(restrict_ring(field_ring(L), k), «V», P) ∧ "+
					"submodule(restrict_ring(field_ring(L), k), «V», I) ∧ "+
					"submodule(restrict_ring(field_ring(L), k), «V», S ∩ I)",
				BySets(
					subfieldK,
					subringS,
					subringP,
					kInS,
					sInP,
					idealI,
					contraction,
					field.SubfieldSubring.Read(L).At(k),
					module.RegularModuleOverSubring.Read(field.RingOn.Read(L)).At(k),
					field.SubfieldRingSubfield.Read(L).At(k, k),
					fractional_ideal.SubringSubmodule.Read(L).At(k, S),
					fractional_ideal.SubringSubmodule.Read(L).At(k, P),
					fractional_ideal.IntegralIdealFractional.Read(L).At(P, I),
					fractional_ideal.IntegralIdealFractional.Read(L).At(S, SI),
					submodule.SubmoduleRestrictScalars.At(ringP, vectors, I, scalars),
					submodule.SubmoduleRestrictScalars.At(ringS, vectors, SI, scalars))),
			"L is a vector space over k",
			"k is a field",
			"S is a subspace",
			"P is a subspace",
			"I is a subspace",
			"S ∩ I is a subspace")
		moduleK := spaces[0]

		// Finitely many members T of S span S modulo S ∩ I.
		T, lift := a.UnpackAs[Set[A]](
			GroupPremises(
				spaces[1],
				spaces[2],
				spaces[5],
				finiteS,
				a.Have(
					"S ∩ I lies in S",
					"S ∩ I ⊆ S",
					BySets()),
				module_dimension.QuotientComplementLift.Read(moduleK).At(inv, S, SI)),
			"T")
		complement := a.Conjuncts(
			lift,
			"T is finite",
			"T lies in S",
			"T is independent",
			"S lies in the span of T plus S ∩ I",
			"the span of T meets S ∩ I only in zero",
			"T has as many members as S/(S ∩ I) has dimensions")
		spanT := a.TermAs[Set[A]]("module_span(restrict_ring(field_ring(L), k), «V», T)")
		products := a.TermAs[Set[A]]("«products»")
		spanProducts := a.TermAs[Set[A]]("module_span(restrict_ring(field_ring(L), k), «V», «products»)")
		sum := a.TermAs[Set[A]](
			"set_mul(L.add, module_span(restrict_ring(field_ring(L), k), «V», «products»), I)")

		// P is spanned over k by the products s·e.
		eInP := a.Have(
			"E lies in P, so in L",
			"E ⊆ P ∧ E ⊆ L.carrier",
			BySets(
				spanE,
				subringP,
				submodule.SubsetSpan.At(ringS, vectors, E),
				comm_ring.SubringSubset.At(fieldRing, P)))
		spanned := a.Have(
			"P is spanned over k by the products of members of S and of E",
			"module_span(restrict_ring(field_ring(L), k), «V», {s * e | s:A, e:A | s ∈ S ∧ e ∈ E}) = P",
			By(
				subfieldK,
				kInS,
				subringS,
				eInP,
				spanE,
				a.Have(
					"S spans itself over k",
					"module_span(restrict_ring(field_ring(L), k), restrict_module(«V», S), S) = S",
					BySets(
						spaces[2],
						submodule.SubmoduleRestrict.At(scalars, vectors, S, S),
						submodule.SpanOfSubmodule.At(scalars, vectorsS, S))),
				field.SubfieldSubring.Read(L).At(k),
				fractional_ideal.SubringTowerSpan.Read(L).At(k, S, P, S, E)))

		tInL := a.Have(
			"T lies in L",
			"T ⊆ «V».carrier",
			Simp(Fwd(module_record.RegularModuleDef)),
			BySets(complement[1], subringS, comm_ring.SubringSubset.At(fieldRing, S)))
		tInP := a.Have(
			"T lies in P",
			"T ⊆ P",
			BySets(complement[1], sInP))
		// The products e·t lie in L and span a subspace over k.
		productSpace := a.Have(
			"the span of the products e·t is a subspace over k",
			"submodule(restrict_ring(field_ring(L), k), "+
				"    «V», "+
				"    module_span(restrict_ring(field_ring(L), k), «V», «products»))",
			By(
				spaces[0],
				a.Have(
					"the products e·t lie in L",
					"«products» ⊆ L.carrier",
					BySets(
						eInP,
						complement[1],
						subringS,
						comm_ring.SubringSubset.At(fieldRing, S),
						comm_ring.MulIn.Read(field.RingOn.Read(L)))),
				submodule.SpanSubmodule.At(scalars, vectors, products)))

		// Each product s·e lies in the span of the products e·t plus I.
		reach := a.Have(
			"each product s·e lies in the span of the products e·t plus I",
			Statement{
				Binders:    "∀s e:A.",
				Hypotheses: []string{"s ∈ S", "e ∈ E"},
				Conclusion: "s * e ∈ " +
					"set_mul(L.add, module_span(restrict_ring(field_ring(L), k), «V», «products»), I)",
			},
			Derive(func(d *Argument) {
				s := d.FixAs[A]("s")
				e := d.FixAs[A]("e")
				given := d.Conjuncts(
					d.Assume(),
					"s lies in S",
					"e lies in E")
				sInSum := d.Have(
					"s lies in the span of T plus S ∩ I",
					"s ∈ set_mul(L.add, module_span(restrict_ring(field_ring(L), k), «V», T), S ∩ I)",
					BySets(given[0], complement[3]))
				_, _, split := d.Unpack2As[A, A](d.Have(
					"so s is a member y of the span of T plus a member z of S ∩ I",
					"∃y z:A. y ∈ module_span(restrict_ring(field_ring(L), k), «V», T) ∧ z ∈ S ∩ I ∧ s = y + z",
					By(sInSum, quotient_group.InSetMul.At(addition, spanT, SI, s))), "y", "z")
				parts := d.Conjuncts(
					split,
					"y lies in the span of T",
					"z lies in S ∩ I",
					"s is their sum")
				eInL := d.Have(
					"e lies in L",
					"e ∈ L.carrier",
					BySets(given[1], eInP))
				em := d.MemberOf[on.L](e, eInL)
				hom := d.Have(
					"multiplication by e is k-linear",
					"module_homomorphism(restrict_ring(field_ring(L), k), «V», «V», L.mul(e))",
					By(subfieldK, field.SubfieldSubring.Read(L).At(k), field_extension.ScaleLinear.Read(L).At(k, em)))
				scaled := d.Have(
					"so it carries the span of T into the span of the products e·t",
					"image(L.mul(e), module_span(restrict_ring(field_ring(L), k), «V», T)) ⊆ "+
						"module_span(restrict_ring(field_ring(L), k), «V», «products»)",
					By(
						tInL,
						hom,
						productSpace,
						d.Have(
							"it carries each member t of T to the product e·t",
							"image(L.mul(e), T) ⊆ module_span(restrict_ring(field_ring(L), k), «V», «products»)",
							BySets(
								d.Have(
									"the images e·t are products",
									"image(L.mul(e), T) ⊆ «products»",
									BySets(given[1])),
								submodule.SubsetSpan.At(scalars, vectors, products))),
						linear_independence.HomSpanInSubmodule.At(
							scalars, vectors, vectors, d.TermAs[Fun[A, A]]("L.mul(e)"), T, spanProducts)))
				members := d.Have(
					"y and z lie in L, and e·y lies in the span of the products",
					"y ∈ L.carrier ∧ "+
						"z ∈ L.carrier ∧ "+
						"e * y ∈ module_span(restrict_ring(field_ring(L), k), «V», «products»)",
					BySets(
						parts[0],
						parts[1],
						scaled,
						spaces[3],
						subringP,
						sInP,
						tInP,
						comm_ring.SubringSubset.At(fieldRing, P),
						submodule.SpanLeast.At(scalars, vectors, T, P),
						set_image.FunInImage.At(d.TermAs[Fun[A, A]]("L.mul(e)"), spanT, d.TermAs[A]("y"))))
				zeInI := d.Have(
					"e·z lies in I, z lying in I and e in P",
					"e * z ∈ I",
					BySets(parts[1], eInP, given[1], idealI, ring_ideal.IdealMul.At(ringP, I, e, d.TermAs[A]("z"))))
				regrouped := d.Have(
					"s·e is e·y + e·z",
					"s * e = e * y + e * z",
					ByArith(L, parts[2], members, eInL))
				d.Show(
					"so s·e lies in the span of the products plus I",
					By(
						members,
						zeInI,
						regrouped,
						quotient_group.InSetMul.At(addition, spanProducts, I, d.TermAs[A]("s * e"))))
			}))
		sumSpace := a.Have(
			"the span of the products plus I is a subspace over k",
			"submodule(restrict_ring(field_ring(L), k), "+
				"    «V», "+
				"    set_mul(L.add, module_span(restrict_ring(field_ring(L), k), «V», «products»), I))",
			By(
				spaces[0],
				spaces[4],
				productSpace,
				submodule.SubmoduleSum.At(scalars, vectors, spanProducts, I)))
		inSum := a.Have(
			"so P lies in the span of the products e·t plus I",
			"P ⊆ set_mul(L.add, module_span(restrict_ring(field_ring(L), k), «V», «products»), I)",
			BySets(
				spanned,
				sumSpace,
				a.Have(
					"the products s·e lie in it",
					"{s * e | s:A, e:A | s ∈ S ∧ e ∈ E} ⊆ "+
						"set_mul(L.add, module_span(restrict_ring(field_ring(L), k), «V», «products»), I)",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(b *Argument) {
						b.FixAs[A]("x")
						s, e, product := b.Unpack2As[A, A](b.Assume(), "s", "e")
						b.Show(
							"x is a product s·e",
							By(product, reach.At(s, e)))
					})),
				submodule.SpanLeast.At(
					scalars, vectors, a.TermAs[Set[A]]("{s * e | s:A, e:A | s ∈ S ∧ e ∈ E}"), sum)))
		finiteProducts := a.Have(
			"there are finitely many products e·t",
			"finite(«products»)",
			By(
				finiteE,
				complement[0],
				finite_set.FiniteProductDependent.At(
					a.TermAs[Fun2[A, A, A]]("λe:A. λt:A. e * t"), E, a.TermAs[Fun2[A, A, Bool]]("λe:A. T"))))
		productsInP := a.Have(
			"and they lie in P",
			"«products» ⊆ P",
			BySets(tInP, eInP, subringP, comm_ring.SubringMul))
		a.Show(
			"so the finitely many classes of the products span P/I over k",
			By(
				spaces[1],
				spaces[3],
				spaces[4],
				finiteProducts,
				productsInP,
				inSum,
				idealI,
				ring_ideal.IdealSubset.At(ringP, I),
				module_dimension.QuotientSpannedFinite.Read(moduleK).At(inv, P, I, products)))
	}),
})}
