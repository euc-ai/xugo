package cone_translation

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeGatheredRestriction — the context C gathered at u is, through truncations, a simultaneous
// integral restriction of the reference context of its variables beside its summed bodies, all at
// u. The two are contexts (ConeReferenceContext, ConeSumContext), and so is their product, ν being
// the logarithm of an absolute value (cone_product.ConeProductContext). Every leg of both stands at
// u, so it is one map at u: for the level N of the target take the level N + 1 of the source, and
// read a choice t of the labels of C's body at an assignment e, truncated at N, as its lift, the
// letters of t's owner on the taps and t after them, which has the same coefficient in the
// product's truncated body (ConeReferenceSumLift); the lift does not depend on e, so the renaming
// serves every assignment at once (SimultaneousRestrictionOneSite). Gathered at u, C has its own
// bodies and every leg at u.
var ConeGatheredRestriction = coneGatheredRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ConeGatheredRestriction",
	Key:  "prop_97af1c965df513bf",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀u:(num → real).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"u ∈ vec_plane",
		},
		Conclusion: "truncation_restriction(K, " +
			"    ν, " +
			"    {u}, " +
			"    cone_assignments(«product»), " +
			"    λx:(num → num). cone_place(C, λj:num. u).body(x), " +
			"    cone_place(C, λj:num. u).site, " +
			"    λx:(num → num). «product».body(x), " +
			"    «product».site)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		u *Arrow[Nat, Real],
		logAbs ultrametric_log_abs.UltrametricLogAbsFact[on.K],
		context cone_context.ConeContextFact[on.K],
		inPlane Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(logAbs)
		oneIntegral := a.Have(
			"one is integral, its ν being zero",
			"ν(K.one) ≤ &0",
			ByArith(ultrametric_log_abs.LogAbsOne.Read(logAbs)))
		reference := a.Have(
			"the reference is a context",
			"cone_context_on(K, ν, «reference»)",
			By(
				logAbs,
				inPlane,
				cone_context.ConeAlphabets.Read(context),
				At(
					ConeReferenceContext,
					K,
					ν,
					a.TermAs[Fun2[Nat, Nat, Bool]]("C.alphabet"),
					a.TermAs[Fun[Nat, Prod[Real, Real]]]("C.sector"),
					u,
					a.TermAs[Nat]("C.arity"))))
		summed := a.Have(
			"and so are the summed bodies gathered at u",
			"cone_context_on(K, ν, cone_sum(K, C, u))",
			By(isField, context, inPlane, At(ConeSumContext, K, ν, C, u)))
		product := a.Have(
			"so the product is a context",
			"cone_context_on(K, ν, «product»)",
			By(
				logAbs,
				reference,
				summed,
				At(
					cone_product.ConeProductContext,
					K,
					ν,
					a.TermAs[ConeContext[A]]("«reference»"),
					a.TermAs[ConeContext[A]]("cone_sum(K, C, u)"))))
		sameAssignments := a.Have(
			"with the assignments of C",
			"cone_assignments(«product») = cone_assignments(C)",
			By(At(ConeReferenceSumAssignments, K, C, u)))
		legs := a.Have(
			"its legs are the taps followed by the legs of C",
			"«product».legs = C.arity + C.legs",
			By(cone_product.ConeProductDef, ConeReferenceDef, ConeSumDef))
		site := a.Have(
			"all standing at u",
			"«product».site = (λj:num. u)",
			Simp(Fwd(cone_product.ConeProductDef), Fwd(ConeReferenceDef), Fwd(ConeSumDef)),
			Funext(),
			ByArith())
		unplaced := a.Have(
			"for the level N of the target the level N + 1 of the source, through one map at u",
			"truncation_restriction(K, "+
				"    ν, "+
				"    {u}, "+
				"    cone_assignments(«product»), "+
				"    λx:(num → num). C.body(x), "+
				"    λj:num. u, "+
				"    λx:(num → num). «product».body(x), "+
				"    «product».site)",
			site.Rw(),
			Simp(Fwd(truncation_restriction.TruncationRestrictionDef)),
			Derive(func(b *Argument) {
				N := b.FixAs[Nat]("N")
				b.Take(b.TermAs[Nat]("N + 1"))
				onLegs := b.Have(
					"truncated, the bodies of C are tensors on its legs, and the product's on the taps and the legs",
					Statement{
						Binders:    "∀e:(num → num).",
						Hypotheses: []string{"e ∈ cone_assignments(«product»)"},
						Conclusion: "site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncated»(N, e)) ∧ " +
							"site_tensor_on(field_ring(K), {j:num | j < C.arity + C.legs}, «source»(N, e))",
					},
					Derive(func(c *Argument) {
						e := c.FixAs[Fun[Nat, Nat]]("e")
						inE := c.Assume()
						c.Show(
							"a truncated body of a context is a tensor on its legs",
							By(
								inE,
								sameAssignments,
								legs,
								context,
								product,
								At(cone_context.ConeTruncateOnLegs, K, ν, C, N, e),
								At(
									cone_context.ConeTruncateOnLegs,
									K,
									ν,
									c.TermAs[ConeContext[A]]("«product»"),
									c.TermAs[Nat]("N + 1"),
									e)))
					}))
				format := b.Have(
					"each family carries one format",
					Statement{
						Binders:    "∀d e:(num → num).",
						Hypotheses: []string{"d ∈ cone_assignments(«product») ∧ e ∈ cone_assignments(«product»)"},
						Conclusion: "«truncated»(N, d).labels = «truncated»(N, e).labels ∧ " +
							"«source»(N, d).labels = «source»(N, e).labels",
					},
					Derive(func(c *Argument) {
						d := c.FixAs[Fun[Nat, Nat]]("d")
						e := c.FixAs[Fun[Nat, Nat]]("e")
						both := c.Conjuncts(
							c.Assume(),
							"d is an assignment",
							"and so is e")
						inD, inE := both[0], both[1]
						sameBodies := c.Conjuncts(
							c.Have(
								"the bodies of C at d and e carry the same labels, and so do the product's",
								"C.body(d).labels = C.body(e).labels ∧ «product».body(d).labels = «product».body(e).labels",
								By(
									inD,
									inE,
									sameAssignments,
									cone_context.ConeOneFormat.Read(context).At(d, e),
									cone_context.ConeOneFormat,
									product)),
							"C's bodies at d and e carry the same labels",
							"and so do the product's")[0]
						c.Show(
							"the labels of a truncation are read off the labels of the body",
							Simp(Fwd(tensor_family.SiteTruncateDef), Fwd(site_tensor.SiteLabelsDef)),
							sameBodies.Rw(),
							Basic())
					}))
				lifts := b.Have(
					"every choice of the labels of C's truncated body "+
						"lifts to a choice of the product's with its coefficient",
					Statement{
						Binders: "∀e:(num → num). ∀t:(num → num → num).",
						Hypotheses: []string{
							"e ∈ cone_assignments(«product»)",
							"t ∈ indexed_functions({j:num | j < C.legs}, λi:num. λk:num. 0, «truncated»(N, e).labels)",
						},
						Conclusion: "«lifted»(«owner»(N, t), t) ∈ " +
							"indexed_functions({j:num | j < C.arity + C.legs}, λi:num. λk:num. 0, «source»(N, e).labels) ∧ " +
							"«truncated»(N, e).coeff(t) = «source»(N, e).coeff(«lifted»(«owner»(N, t), t))",
					},
					Derive(func(c *Argument) {
						e := c.FixAs[Fun[Nat, Nat]]("e")
						t := c.FixAs[Op[Nat]]("t")
						given := c.Conjuncts(
							c.Assume(),
							"e is an assignment of the product",
							"t is a choice of the labels of C's truncated body at e")
						inProduct, isChoice := given[0], given[1]
						inC := c.Have(
							"so e is an assignment of C",
							"e ∈ cone_assignments(C)",
							By(inProduct, sameAssignments))
						c.Show(
							"the lift through the owner of t",
							By(logAbs, context, inPlane, inC, isChoice, At(ConeReferenceSumLift, K, ν, C, u, N, e, t)))
					}))
				b.Show(
					"one renaming of the labels at u serves every assignment",
					By(
						isField,
						oneIntegral,
						onLegs,
						format,
						lifts,
						At(
							simultaneous_restriction.SimultaneousRestrictionOneSite,
							K,
							ν,
							u,
							b.TermAs[Fun[Nat, Fun[Nat, Real]]]("λj:num. u"),
							b.TermAs[Set[Nat]]("{j:num | j < C.legs}"),
							b.TermAs[Set[Nat]]("{j:num | j < C.arity + C.legs}"),
							b.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(«product»)"),
							b.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λe:(num → num). «truncated»(N, e)"),
							b.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λe:(num → num). «source»(N, e)"),
							b.TermAs[Fun[Op[Nat], Op[Nat]]]("λt:(num → num → num). «lifted»(«owner»(N, t), t)"))))
			}))
		a.Show(
			"gathered at u, C has its own bodies and every leg at u",
			By(unplaced, cone_context.ConePlaceDef))
	}),
})}

// ConeGatheredBound — gathered at a point u of the plane, the context C has cone value at most the
// width of {u} weighed by its variables plus the cone value of its summed bodies gathered at the
// origin. Gathered at u, C is a restriction of the reference of its variables beside its summed
// bodies (ConeGatheredRestriction), so its cone value is at most theirs
// (cone_restriction.ConeValueRestriction); that is the sum of the two (cone_product.ConeValueProduct),
// the reference's being the width of {u} (ConeReferenceValue) and the summed bodies' the same at u
// as at the origin (ConeSumValueInvariant).
var ConeGatheredBound = coneGatheredBoundThm{family.Add(registry.ProofEntry{
	Name: "ConeGatheredBound",
	Key:  "prop_8ba0bc70a3f654ef",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀u:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"u ∈ vec_plane",
		},
		Conclusion: "cone_value(K, p, cone_place(C, λj:num. u)) ≤ " +
			"cone_width(C, {u}) + cone_value(K, p, cone_sum(K, C, λk:num. &0))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		u *Arrow[Nat, Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context cone_context.ConeContextFact[on.K],
		inPlane Fact,
	) {
		logAbs := tensor_functional.TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(logAbs)
		gathered := a.TermAs[Fun2[Nat, Nat, Real]]("λj:num. u")
		reference := a.Have(
			"the reference is a context whose cone value is the width of {u}",
			"cone_context_on(K, ν, «reference») ∧ cone_value(K, p, «reference») = cone_width(C, {u})",
			By(
				functional,
				inPlane,
				cone_context.ConeAlphabets.Read(context),
				At(
					ConeReferenceValue,
					K,
					ν,
					p,
					a.TermAs[Fun2[Nat, Nat, Bool]]("C.alphabet"),
					a.TermAs[Fun[Nat, Prod[Real, Real]]]("C.sector"),
					u,
					a.TermAs[Nat]("C.arity")),
				At(ConeWidthDef, C, a.TermAs[Set[Fun[Nat, Real]]]("{u}"))))
		summed := a.Have(
			"the summed bodies gathered at u are a context",
			"cone_context_on(K, ν, cone_sum(K, C, u))",
			By(isField, context, inPlane, At(ConeSumContext, K, ν, C, u)))
		product := a.Have(
			"so the product is a context, of the sum of the two cone values",
			"cone_context_on(K, ν, «product») ∧ "+
				"cone_value(K, p, «product») = cone_value(K, p, «reference») + cone_value(K, p, cone_sum(K, C, u))",
			By(
				functional,
				reference,
				summed,
				At(
					cone_product.ConeValueProduct,
					K,
					ν,
					p,
					a.TermAs[ConeContext[A]]("«reference»"),
					a.TermAs[ConeContext[A]]("cone_sum(K, C, u)"))))
		restricted := a.Have(
			"gathered at u, C is a restriction of the product through truncations",
			"truncation_restriction(K, "+
				"    ν, "+
				"    {u}, "+
				"    cone_assignments(«product»), "+
				"    λx:(num → num). cone_place(C, λj:num. u).body(x), "+
				"    cone_place(C, λj:num. u).site, "+
				"    λx:(num → num). «product».body(x), "+
				"    «product».site)",
			By(logAbs, context, inPlane, At(ConeGatheredRestriction, K, ν, C, u)))
		placed := a.Have(
			"gathered at u, C is a context",
			"cone_context_on(K, ν, cone_place(C, λj:num. u))",
			By(context, inPlane, At(cone_context.ConePlaceContext, K, ν, C, gathered)))
		sameVariables := a.Have(
			"with the variables, alphabets and sectors of the product",
			"cone_place(C, λj:num. u).arity = «product».arity ∧ "+
				"(∀i:num. "+
				"    i < «product».arity ⇒ "+
				"    cone_place(C, λj:num. u).alphabet(i) = «product».alphabet(i) ∧ "+
				"    cone_place(C, λj:num. u).sector(i) = «product».sector(i))",
			ByArith(cone_context.ConePlaceDef, cone_product.ConeProductDef, ConeReferenceDef, ConeSumDef))
		atU := a.Have(
			"the one site u lies in the plane",
			"{u} ⊆ vec_plane",
			BySets(inPlane))
		lower := a.Have(
			"so its cone value is at most the product's",
			"cone_value(K, p, cone_place(C, λj:num. u)) ≤ cone_value(K, p, «product»)",
			By(
				functional,
				product,
				placed,
				sameVariables,
				atU,
				restricted,
				At(
					cone_restriction.ConeValueRestriction,
					K,
					ν,
					p,
					a.TermAs[ConeContext[A]]("«product»"),
					a.TermAs[ConeContext[A]]("cone_place(C, λj:num. u)"),
					a.TermAs[Set[Fun[Nat, Real]]]("{u}"))))
		moved := a.Have(
			"the summed bodies have the same cone value at u as at the origin",
			"cone_value(K, p, cone_sum(K, C, u)) = cone_value(K, p, cone_sum(K, C, λk:num. &0))",
			By(functional, context, inPlane, At(ConeSumValueInvariant, K, ν, p, C, u)))
		a.Show(
			"so the placed cone value is at most the width of {u} plus the summed bodies' at the origin",
			ByArith(lower, product, reference, moved))
	}),
})}
