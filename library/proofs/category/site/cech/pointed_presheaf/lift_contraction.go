// lift_contraction.go — the contraction of the Čech complex of a presheaf of
// functions on the sets of a covariant functor. Prepending to each lift tuple
// a lift of its common image, chosen once in each fibre, reads a cochain of
// degree n + 1 as one of degree n; its differential telescopes back to the
// cocycle, so the complex is exact in positive degrees, and with finitely
// many components and finite fibres the contraction keeps finite support.

package pointed_presheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// liftDifferentialAt evaluates the differential at a lifted
// overlap tuple as the signed sum on its faces of the lift tuple.
var liftDifferentialAt = liftDifferentialAtThm{family.Add(registry.ProofEntry{
	Name: "liftDifferentialAt",
	Key:  "prop_11e3fdec3fbe2831",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀F:(A → module_ops(B, Z → D)). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(M, M)) → Z → D). " +
			"∀v:((num → prod(M, Z)) → D). " +
			"∀t:prod(num, num → prod(M, M)). " +
			"∀x:Z.",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, «pullback»)",
			"t ∈ overlap_tuples(C, S, n + 1)",
			"x ∈ P(overlap_source(C, t))",
			"α ∈ site_cech_terms(C, F, «pullback», S, n)",
			"∀u:prod(num, num → prod(M, M)). ∀z:Z. " +
				"    u ∈ overlap_tuples(C, S, n) ∧ z ∈ P(overlap_source(C, u)) ⇒ " +
				"    α(u, z) = v(component_lift_tuple(a, u, z))",
			"F(overlap_source(C, t)).zero(x) = N(x).zero",
			"∀s u:(Z → D). F(overlap_source(C, t)).add(s, u, x) = N(x).add(s(x), u(x))",
			"∀r:B. ∀s:(Z → D). F(overlap_source(C, t)).smul(r, s, x) = N(x).smul(r, s(x))",
		},
		Conclusion: "site_cech_complex(R, C, F, «pullback», S).d(n, α, t, x) = " +
			"module_sum(N(x).add, N(x).zero, «indices», «lift summands»)",
		Abbrev: Abbrev{
			{Name: "indices", Text: "0 .. n + 1"},
			{Name: "summands", Text: "λj:num. " +
				"    F(overlap_source(C, t)).smul(alternating_sign(R.one, R.neg, j), α(overlap_delete(t, j)))"},
			{Name: "lift summands", Text: "λj:num. " +
				"    N(x).smul(alternating_sign(R.one, R.neg, j), " +
				"        v(tuple_take(n + 1, tuple_delete(j, component_lift_tuple(a, t, x)))))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		N *Arrow[Z, ModuleOps[B, D]],
		F *Arrow[A, ModuleOps[B, Fun[Z, D]]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		α *Arrow[overlapTuple, Fun[Z, D]],
		v *Arrow[Fun[Nat, Prod[M, Z]], D],
		t *Expr[overlapTuple],
		x *Expr[Z],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the module presheaf",
			"the tuple",
			"the lift",
			"the natural cochain",
			"the cochain formula at lift tuples",
			"evaluation of zero",
			"evaluation of sums",
			"evaluation of scalar products")
		modulePresheaf, tuple, lift, naturalCochain, cochainFormulaLift, evaluationZero, evaluationSums, evaluationScalarProducts :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6],
			hypotheses[7]
		ring := site.ModulePresheafRing.Read(modulePresheaf)
		sets := site.ModulePresheafSets.Read(modulePresheaf).AsFact()
		modules := site.ModulePresheafModule.Read(modulePresheaf).AsFact()
		cat := b.Have(
			"the presheaf base is a category",
			"category(C)",
			By(
				sets,
				site.SitePresheafDef.At(
					C,
					b.TermAs[Fun2[A, Fun[Z, D], Bool]]("λW:A. F(W).carrier"),
					b.TermAs[Fun2[M, Fun[Z, D], Fun[Z, D]]]("«pullback»"))))
		next := b.TermAs[Nat]("n + 1")
		W := b.TermAs[A]("overlap_source(C, t)")
		source := b.Have(
			"the sections over the source form a module",
			"module_on(R, F(overlap_source(C, t)))",
			By(cat, tuple, cech_complex.OverlapSourceObject.At(C, S, next, t), modules.At(W)))
		summands := b.TermAs[Fun[Nat, Fun[Z, D]]]("«summands»")
		index := b.TermAs[Set[Nat]]("«indices»")
		finite := b.Have(
			"there are finitely many faces",
			"finite(«indices»)",
			By(num_segment.Finite.At(b.Ctx().Nat(0), next)))
		faceLaws := b.Have(
			"the values on faces are sections over the source",
			"∀j:num. α(overlap_delete(t, j)) ∈ F(overlap_source(C, t)).carrier",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Show(
					"a face is a tuple of the previous degree over the same source",
					By(
						tuple,
						naturalCochain,
						cech_complex.OverlapFaceTuple.At(C, S, n, j, t),
						cech_complex.InSiteCechTerms.At(
							C, F, c.TermAs[Fun2[M, Fun[Z, D], Fun[Z, D]]]("«pullback»"), S, n, α)))
			}))
		in := b.Have(
			"the summands are sections over the source",
			"∀j:num. j ∈ «indices» ⇒ «summands»(j) ∈ F(overlap_source(C, t)).carrier",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Assume()
				sign := c.TermAs[B]("alternating_sign(R.one, R.neg, j)")
				value := c.TermAs[Fun[Z, D]]("α(overlap_delete(t, j))")
				c.Show(
					"the signed face is a scalar multiple of a section",
					By(
						ring,
						faceLaws.At(j),
						comm_ring.AlternatingSignIn.At(R, j),
						module.SmulIn.Read(source).AsFact().At(sign, value)))
			}))
		read := b.Have(
			"evaluation of each signed face is the lift summand",
			"∀j:num. j ∈ «indices» ⇒ «summands»(j, x) = «lift summands»(j)",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Assume()
				face := c.TermAs[overlapTuple]("overlap_delete(t, j)")
				value := c.TermAs[Fun[Z, D]]("α(overlap_delete(t, j))")
				sign := c.TermAs[B]("alternating_sign(R.one, R.neg, j)")
				c.Show(
					"apply the coefficient formula after deleting the same entry",
					By(
						tuple,
						lift,
						cochainFormulaLift.At(face, x),
						evaluationScalarProducts.At(sign, value),
						cech_complex.OverlapFaceTuple.At(C, S, n, j, t),
						componentLiftTupleDelete.At(C, a, S, n, j, t, x)))
			}))
		eval := b.TermAs[Fun[Fun[Z, D], D]]("λs:(Z → D). s(x)")
		add := b.TermAs[Fun2[D, D, D]]("N(x).add")
		zero := b.TermAs[D]("N(x).zero")
		evaluated := b.Have(
			"evaluation takes the differential sum to the sum of evaluated terms",
			"(module_sum(F(overlap_source(C, t)).add, F(overlap_source(C, t)).zero, «indices», «summands»))( "+
				"    x) = "+
				"module_sum(N(x).add, N(x).zero, «indices», λj:num. «summands»(j, x))",
			By(
				finite,
				in,
				evaluationZero,
				evaluationSums,
				finite_sum.ModuleSumMonoidHomomorphism.Read(module.AddMonoidOn.Read(source)).
					At(add, zero, eval, index, summands)))
		compare := b.Have(
			"the sum of evaluated terms is the face sum of the lift tuple",
			"module_sum(N(x).add, N(x).zero, «indices», λj:num. «summands»(j, x)) = "+
				"module_sum(N(x).add, N(x).zero, «indices», «lift summands»)",
			By(
				read,
				finite_sum.ModuleSumCongruence.At(add, zero, index,
					b.TermAs[Fun[Nat, D]]("λj:num. «summands»(j, x)"), b.TermAs[Fun[Nat, D]]("«lift summands»"))))
		b.Show(
			"the Čech differential reads the face sum of the lift tuple",
			Simp(
				Fwd(cech_complex.SiteCechComplexDef),
				Fwd(chain_complex.ComplexDifferentialDef),
				Fwd(cech_complex.SiteCechDifferentialDef),
				Fwd(tuple)),
			By(evaluated, compare))
	}),
})}

// contractionAt evaluates a primitive obtained by prepending
// one chosen lift in each fibre.
var contractionAt = contractionAtThm{family.Add(registry.ProofEntry{
	Name: "contractionAt",
	Key:  "prop_37a779d34c81acb2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀F:(A → module_ops(B, Z → D)). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀K L:set(prod(num, num → prod(M, M))). " +
			"∀ρ:(Z → prod(M, Z)). " +
			"∀α β:(prod(num, num → prod(M, M)) → Z → D). " +
			"∀t:prod(num, num → prod(M, M)). " +
			"∀x:Z.",
		Hypotheses: []string{
			"site_copresheaf(C, P, a)", "S ⊆ C.morphisms", "module_site_presheaf(R, C, F, «pullback»)",
			"∀W:A. ∀z:Z. W ∈ C.objects ∧ z ∈ P(W) ⇒ module_on(R, N(z))",
			"∀f:M. ∀z:Z. f ∈ C.morphisms ∧ z ∈ P(C.source(f)) ⇒ N(a(f, z)) = N(z)",
			"∀W:A. ∀z:Z. " +
				"    z ∈ P(W) ⇒ " +
				"    F(W).zero(z) = N(z).zero ∧ " +
				"    (∀u v:(Z → D). F(W).add(u, v, z) = N(z).add(u(z), v(z))) ∧ " +
				"    (∀r:B. ∀u:(Z → D). F(W).smul(r, u, z) = N(z).smul(r, u(z)))",
			"overlap_fibre_decomposition(C, P, a, S, n + 1, K)",
			"overlap_fibre_decomposition(C, P, a, S, (n + 1) + 1, L)",
			"∀w:Z. " +
				"    (∃v:prod(M, Z). fst(v) ∈ S ∧ snd(v) ∈ P(C.source(fst(v))) ∧ a(fst(v), snd(v)) = w) ⇒ " +
				"    fst(ρ(w)) ∈ S ∧ snd(ρ(w)) ∈ P(C.source(fst(ρ(w)))) ∧ a(fst(ρ(w)), snd(ρ(w))) = w",
			"α ∈ cocycles(«complex», n + 1)", "β ∈ site_cech_terms(C, F, «pullback», S, n)",
			"∀u:prod(num, num → prod(M, M)). ∀z:Z. " +
				"    u ∈ overlap_tuples(C, S, n) ∧ z ∈ P(overlap_source(C, u)) ⇒ " +
				"    β(u, z) = «primitive»(component_lift_tuple(a, u, z))",
			"t ∈ overlap_tuples(C, S, n + 1)", "x ∈ P(overlap_source(C, t))",
			"∀W:A. F(W).carrier ⊆ indexed_product_module(P(W), N).carrier",
		},
		Conclusion: "«complex».d(n, β, t, x) = α(t, x)",
		Abbrev: Abbrev{
			{Name: "complex", Text: "site_cech_complex(R, C, F, «pullback», S)"},
			{Name: "prepend", Text: "λy:(num → prod(M, Z)). family_cons(ρ(«common image»(y)), y)"},
			{Name: "eval", Text: "lift_evaluation(C, P, a, K, α)"},
			{Name: "primitive", Text: "λy:(num → prod(M, Z)). «eval»(«prepend»(y))"},
			{Name: "extended", Text: "«prepend»(component_lift_tuple(a, t, x))"},
			{Name: "big values", Text: "λj:num. «eval»(tuple_take((n + 1) + 1, tuple_delete(j, «extended»)))"},
			{Name: "small values", Text: "λj:num. " +
				"    «primitive»(tuple_take(n + 1, tuple_delete(j, component_lift_tuple(a, t, x))))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		N *Arrow[Z, ModuleOps[B, D]],
		F *Arrow[A, ModuleOps[B, Fun[Z, D]]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		K, L *Expr[Set[overlapTuple]],
		ρ *Arrow[Z, Prod[M, Z]],
		α, β *Arrow[overlapTuple, Fun[Z, D]],
		t *Expr[overlapTuple],
		x *Expr[Z],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the copresheaf",
			"the family arrows",
			"the module presheaf",
			"the coefficient modules",
			"pushforward preserves coefficients",
			"the coordinate operations",
			"the degree n plus one decomposition",
			"the degree n plus two decomposition",
			"the choices in each fibre",
			"the cocycle",
			"the candidate primitive",
			"the formula for the candidate",
			"the tuple",
			"the lift",
			"the carriers lie in the full products")
		copresheaf, familyArrows, modulePresheaf, coefficientModules, pushforwardPreservesCoefficients, coordinateOperations, degreeNPlus, degreeNPlus2, choicesEachFibre, cocycle, candidatePrimitive, formulaCandidate, tuple, lift2, carriersLieFull :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6],
			hypotheses[7],
			hypotheses[8],
			hypotheses[9],
			hypotheses[10],
			hypotheses[11],
			hypotheses[12],
			hypotheses[13],
			hypotheses[14]
		Q := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, Fun[Z, D]]]]("«complex»")
		next := b.TermAs[Nat]("n + 1")
		after := b.TermAs[Nat]("(n + 1) + 1")
		W := b.TermAs[A]("overlap_source(C, t)")
		y := b.TermAs[Fun[Nat, Prod[M, Z]]]("component_lift_tuple(a, t, x)")
		yPlus := b.TermAs[Fun[Nat, Prod[M, Z]]]("«extended»")
		chosen := b.TermAs[Prod[M, Z]]("ρ(«common image»(component_lift_tuple(a, t, x)))")
		valid := b.Have(
			"the tuple and its lift give valid lift tuple",
			"component_lift_tuple(a, t, x) ∈ lift_tuples(C, P, a, S, n + 1)",
			By(copresheaf, familyArrows, tuple, lift2, componentLiftTupleIn.At(C, P, a, S, next, t, x)))
		rows := b.Have(
			"the lift tuple are compatible and padded",
			"(∀j:num. "+
				"    j ≤ n + 1 ⇒ "+
				"    fst(component_lift_tuple(a, t, x, j)) ∈ S ∧ "+
				"    snd(component_lift_tuple(a, t, x, j)) ∈ "+
				"    P(C.source(fst(component_lift_tuple(a, t, x, j)))) ∧ "+
				"    a(fst(component_lift_tuple(a, t, x, j)), snd(component_lift_tuple(a, t, x, j))) = "+
				"    «common image»(component_lift_tuple(a, t, x))) ∧ "+
				"(∀j:num. n + 1 < j ⇒ component_lift_tuple(a, t, x, j) = junk)",
			Derive(func(c *Argument) {
				c.Show(
					"unfold the lift tuple",
					BySets(c.Simplified(valid, Fwd(liftTuplesDef))))
			}))
		row := b.Conjuncts(
			rows,
			"the active entries",
			"padding past the last entry")
		extends := b.Have(
			"the prepended tuple is valid over the same image",
			"«extended» ∈ lift_tuples(C, P, a, S, (n + 1) + 1) ∧ "+
				"«common image»(«extended») = «common image»(component_lift_tuple(a, t, x))",
			By(valid, choicesEachFibre, liftTupleChoosePrepend.At(C, P, a, S, next, ρ, y)))
		extended := b.Conjuncts(
			extends,
			"the larger lift tuple",
			"its common image")
		cc, z, lift := b.Obtain2As[overlapTuple, Z](
			"choose a lifted overlap component for the larger lift tuple",
			"∃c:prod(num, num → prod(M, M)). ∃z:Z. "+
				"    c ∈ L ∧ z ∈ P(overlap_source(C, c)) ∧ component_lift_tuple(a, c, z) = «extended»",
			By(degreeNPlus2, extended[0], componentOfLiftTuple.At(C, P, a, S, after, L, yPlus)))
		decomp := b.Have(
			"the family decomposes the overlap tuples",
			"overlap_decomposition(C, S, (n + 1) + 1, L)",
			By(degreeNPlus2, OverlapFibreDecompositionDef.At(C, P, a, S, after, L)))
		parts := b.Conjuncts(
			b.Unfolded(decomp, cech_complex.OverlapDecompositionDef),
			"the components are overlap tuples",
			"factorization")
		larger := b.Have(
			"the chosen component is an overlap tuple of the larger degree",
			"c ∈ overlap_tuples(C, S, (n + 1) + 1)",
			BySets(lift, parts[0]))
		cocy := b.Have(
			"the cocycle has degree n plus one and its differential is zero",
			"α ∈ site_cech_terms(C, F, «pullback», S, n + 1) ∧ «complex».d(n + 1, α) = «complex».zero",
			BySets(cocycle, cochain_complex.CocyclesDef.At(Q, next)))
		closed := b.Conjuncts(
			cocy,
			"the degree-n-plus-one cochain",
			"zero differential")
		term := closed[0]
		αReads := b.Have(
			"the evaluation reads α on every lift tuple of degree n plus one",
			Statement{
				Binders: "∀u:prod(num, num → prod(M, M)). ∀w:Z.",
				Hypotheses: []string{
					"u ∈ overlap_tuples(C, S, n + 1)",
					"w ∈ P(overlap_source(C, u))",
				},
				Conclusion: "α(u, w) = «eval»(component_lift_tuple(a, u, w))",
			},
			Derive(func(c *Argument) {
				u, zz := c.FixAs[overlapTuple]("u"), c.FixAs[Z]("w")
				c.Show(
					"evaluate on the given representative",
					By(
						c.Assume(),
						copresheaf,
						familyArrows,
						degreeNPlus,
						term,
						liftEvaluationAt.At(C, P, a, N, F, S, next, K, α, u, zz)))
			}))
		atComponent := b.Have(
			"the differential at the larger lift tuple is its alternating face sum",
			"«complex».d(n + 1, α, c, z) = "+
				"module_sum(N(z).add, "+
				"    N(z).zero, "+
				"    0 .. (n + 1) + 1, "+
				"    λj:num. N(z).smul(alternating_sign(R.one, R.neg, j), «big values»(j)))",
			By(
				modulePresheaf,
				coordinateOperations.At(b.TermAs[A]("overlap_source(C, c)"), z),
				αReads,
				term,
				larger,
				lift,
				liftDifferentialAt.At(R, C, P, a, N, F, S, next, α,
					b.TermAs[Fun[Fun[Nat, Prod[M, Z]], D]]("«eval»"), cc, z)))
		sameCoef := b.Have(
			"the coefficient records at z and x coincide",
			"N(z) = N(x)",
			By(
				copresheaf,
				familyArrows,
				pushforwardPreservesCoefficients,
				tuple,
				lift2,
				extended[1],
				lift,
				larger,
				liftTupleCoefficient.At(C, P, a, N, S, after, cc, z),
				liftTupleCoefficient.At(C, P, a, N, S, next, t, x)))
		zeroRec := b.Have(
			"the zero cochain evaluates to the coefficient zero at the larger lift",
			"«complex».zero(c, z) = N(z).zero",
			Simp(
				Fwd(cech_complex.SiteCechComplexDef),
				Fwd(chain_complex.ComplexZeroDef),
				Fwd(function_module.IndexedProductModuleDef),
				Fwd(module_record.ModZeroDef)),
			By(lift, coordinateOperations.At(b.TermAs[A]("overlap_source(C, c)"), z)))
		full := b.Have(
			"the larger alternating face sum vanishes",
			"module_sum(N(x).add, "+
				"    N(x).zero, "+
				"    0 .. (n + 1) + 1, "+
				"    λj:num. N(x).smul(alternating_sign(R.one, R.neg, j), «big values»(j))) = "+
				"N(x).zero",
			By(closed[1], atComponent, sameCoef, zeroRec))
		cancel := b.Have(
			"the faces of the prepended tuple are the original tuple and its prepended faces",
			"tuple_take((n + 1) + 1, tuple_delete(0, «extended»)) = component_lift_tuple(a, t, x) ∧ "+
				"(∀j:num. "+
				"    tuple_take((n + 1) + 1, tuple_delete(j + 1, «extended»)) = "+
				"    family_cons(ρ(«common image»(component_lift_tuple(a, t, x))), "+
				"        tuple_take(n + 1, tuple_delete(j, component_lift_tuple(a, t, x)))))",
			By(row[1], liftTupleDeletePrepended.At(next, chosen, y)))
		faces := b.Conjuncts(
			cancel,
			"deleting zero recovers the original tuple",
			"deleting later entries commutes with prepending")
		shifted := b.Have(
			"the shifted values are the primitive on the original faces",
			"∀j:num. j ≤ n + 1 ⇒ «big values»(j + 1) = «small values»(j)",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Assume()
				c.Show(
					"the choice of lift is unchanged on faces with the same image",
					By(valid, faces[1].At(j), liftTupleDeleteIn.At(C, P, a, S, n, j, y)))
			}))
		// The value and cancellation steps below use the face of the lift tuple
		// representatives, whose common image is the original base.
		values := b.Have(
			"the values in the larger face sum belong to N(x)",
			"∀j:num. j ≤ (n + 1) + 1 ⇒ «big values»(j) ∈ N(x).carrier",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Assume()
				face := c.TermAs[overlapTuple]("overlap_delete(c, j)")
				coord := c.Have(
					"the larger face reads its overlap representative",
					"component_lift_tuple(a, overlap_delete(c, j), z) = "+
						"tuple_take((n + 1) + 1, tuple_delete(j, «extended»))",
					By(lift, larger, componentLiftTupleDelete.At(C, a, S, next, j, cc, z)))
				Wc := c.TermAs[A]("overlap_source(C, c)")
				fits := c.Have(
					"the face is a tuple over the same object",
					"overlap_delete(c, j) ∈ overlap_tuples(C, S, n + 1) ∧ "+
						"overlap_source(C, overlap_delete(c, j)) = overlap_source(C, c)",
					By(larger, cech_complex.OverlapFaceTuple.At(C, S, next, j, cc)))
				section := c.Have(
					"the face cochain lies in the full product over c",
					"α(overlap_delete(c, j)) ∈ indexed_product_module(P(overlap_source(C, c)), N).carrier",
					BySets(
						term,
						fits,
						carriersLieFull.At(Wc),
						cech_complex.InSiteCechTerms.At(C, F,
							c.TermAs[Fun2[M, Fun[Z, D], Fun[Z, D]]]("«pullback»"), S, next, α)))
				read := c.Have(
					"the value is a coefficient at z",
					"α(overlap_delete(c, j), z) ∈ N(z).carrier",
					By(
						section,
						lift,
						pointwiseFunctionMembership.At(c.TermAs[Set[Z]]("P(overlap_source(C, c))"), N,
							c.TermAs[Fun[Z, D]]("α(overlap_delete(c, j))"))))
				c.Show(
					"the face of the lift tuple has this value in the common coefficient module",
					By(fits, lift, coord, sameCoef, read, αReads.At(face, z)))
			}))
		coef := b.Have(
			"N(x) is a module",
			"module_on(R, N(x))",
			By(
				copresheaf,
				tuple,
				lift2,
				coefficientModules.At(W, x),
				site_points.SiteCopresheafDef.At(C, P, a),
				cech_complex.OverlapSourceObject.At(C, S, next, t)))
		result := b.Have(
			"the primitive's face sum equals the smaller lift value",
			"module_sum(N(x).add, "+
				"    N(x).zero, "+
				"    0 .. n + 1, "+
				"    λj:num. N(x).smul(alternating_sign(R.one, R.neg, j), «small values»(j))) = "+
				"«eval»(component_lift_tuple(a, t, x))",
			By(
				coef,
				full,
				shifted,
				values,
				faces[0],
				module.AlternatingSumFirstTerm.Read(coef).AsFact().At(next,
					b.TermAs[Fun[Nat, D]]("«big values»"), b.TermAs[Fun[Nat, D]]("«small values»"))))
		b.Show(
			"evaluate the primitive's differential and use the cancellation",
			By(
				modulePresheaf,
				coordinateOperations.At(W, x),
				candidatePrimitive,
				formulaCandidate,
				tuple,
				lift2,
				αReads.At(t, x),
				result,
				liftDifferentialAt.At(R, C, P, a, N, F, S, n, β,
					b.TermAs[Fun[Fun[Nat, Prod[M, Z]], D]]("«primitive»"), t, x)))
	}),
})}

// prependSupportFinite bounds the support of a component primitive
// using injectivity of prepending on the encoded lifts.
var prependSupportFinite = prependSupportFiniteThm{family.Add(registry.ProofEntry{
	Name: "prependSupportFinite",
	Key:  "prop_13ad5f7ee741e461",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀K:set(prod(num, num → prod(M, M))). " +
			"∀c:prod(num, num → prod(M, M)). " +
			"∀ρ:(Z → prod(M, Z)). " +
			"∀v:((num → prod(M, Z)) → D).",
		Hypotheses: []string{
			"site_copresheaf(C, P, a)",
			"S ⊆ C.morphisms",
			"overlap_fibre_decomposition(C, P, a, S, n, K)",
			"c ∈ K",
			"∀f:M. ∀z:Z. f ∈ C.morphisms ∧ z ∈ P(C.source(f)) ⇒ N(a(f, z)) = N(z)",
			"∀w:Z. " +
				"    (∃v:prod(M, Z). fst(v) ∈ S ∧ snd(v) ∈ P(C.source(fst(v))) ∧ a(fst(v), snd(v)) = w) ⇒ " +
				"    fst(ρ(w)) ∈ S ∧ snd(ρ(w)) ∈ P(C.source(fst(ρ(w)))) ∧ a(fst(ρ(w)), snd(ρ(w))) = w",
			"finite(«tuple support»)",
		},
		Conclusion: "finite(«component support»)",
		Abbrev: Abbrev{
			{Name: "encoded", Text: "λz:Z. component_lift_tuple(a, c, z)"},
			{Name: "prepend", Text: "λz:Z. family_cons(ρ(«common image»(«encoded»(z))), «encoded»(z))"},
			{Name: "tuple support", Text: "{y:num → prod(M, Z) | " +
				"    y ∈ lift_tuples(C, P, a, S, n + 1) ∧ v(y) ≠ N(«common image»(y)).zero}"},
			{Name: "component support", Text: "{z:Z | " +
				"    z ∈ P(overlap_source(C, c)) ∧ v(«prepend»(z)) ≠ N(z).zero}"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		N *Arrow[Z, ModuleOps[B, D]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		K *Expr[Set[overlapTuple]],
		c *Expr[overlapTuple],
		ρ *Arrow[Z, Prod[M, Z]],
		v *Arrow[Fun[Nat, Prod[M, Z]], D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the copresheaf",
			"the cover arrows",
			"the fibre decomposition",
			"the component",
			"pushforward preserves the coefficients",
			"a choice of lifts",
			"finite support on lift tuples")
		copresheaf, coverArrows, fibreDecomposition, component, pushforwardPreservesCoefficients, choiceLifts, finiteSupportLift :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6]
		decomp := b.Have(
			"the family decomposes the overlap tuples",
			"overlap_decomposition(C, S, n, K)",
			By(fibreDecomposition, OverlapFibreDecompositionDef.At(C, P, a, S, n, K)))
		parts := b.Conjuncts(
			b.Unfolded(decomp, cech_complex.OverlapDecompositionDef),
			"the components are overlap tuples",
			"factorization")
		valid := b.Have(
			"the component is an overlap tuple of degree n",
			"c ∈ overlap_tuples(C, S, n)",
			BySets(component, parts[0]))
		toPointed := b.Have(
			"each lifted component gives a lift tuple",
			"∀z:Z. z ∈ P(overlap_source(C, c)) ⇒ «encoded»(z) ∈ lift_tuples(C, P, a, S, n)",
			Derive(func(d *Argument) {
				z := d.FixAs[Z]("z")
				d.Show(
					"encode the lifted component",
					By(d.Assume(), copresheaf, coverArrows, valid, componentLiftTupleIn.At(C, P, a, S, n, c, z)))
			}))
		prepend := b.TermAs[Fun[Z, Fun[Nat, Prod[M, Z]]]]("«prepend»")
		support := b.TermAs[Set[Fun[Nat, Prod[M, Z]]]]("«tuple support»")
		source := b.TermAs[Set[Z]]("«component support»")
		extend := b.Have(
			"the prepended tuple is valid over the original common image",
			Statement{
				Binders: "∀z:Z.",
				Hypotheses: []string{
					"z ∈ P(overlap_source(C, c))",
				},
				Conclusion: "«prepend»(z) ∈ lift_tuples(C, P, a, S, n + 1) ∧ " +
					"«common image»(«prepend»(z)) = «common image»(«encoded»(z))",
			},
			Derive(func(d *Argument) {
				z := d.FixAs[Z]("z")
				active := d.Assume()
				y := d.TermAs[Fun[Nat, Prod[M, Z]]]("«encoded»(z)")
				pointed := d.Have(
					"the encoded tuple is valid",
					"«encoded»(z) ∈ lift_tuples(C, P, a, S, n)",
					By(active, toPointed.At(z)))
				d.Show(
					"prepend the representative selected for the common image",
					BySets(pointed, choiceLifts, liftTupleChoosePrepend.At(C, P, a, S, n, ρ, y)))
			}))
		injectivity := b.Have(
			"prepending is injective on the supported component lifts",
			"injective_on(«component support», «prepend»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(d *Argument) {
				z, zPrime := d.FixAs[Z]("z"), d.FixAs[Z]("z'")
				in := d.Assume()
				y, yPrime :=
					d.TermAs[Fun[Nat, Prod[M, Z]]]("«encoded»(z)"), d.TermAs[Fun[Nat, Prod[M, Z]]]("«encoded»(z')")
				left, right :=
					d.TermAs[Prod[M, Z]]("ρ(«common image»(«encoded»(z)))"),
					d.TermAs[Prod[M, Z]]("ρ(«common image»(«encoded»(z')))")
				coords := d.Have(
					"the encoded tuples are valid",
					"«encoded»(z) ∈ lift_tuples(C, P, a, S, n) ∧ «encoded»(z') ∈ lift_tuples(C, P, a, S, n)",
					BySets(in, toPointed.At(z), toPointed.At(zPrime)))
				valid := d.Conjuncts(
					coords,
					"the encoding of z",
					"the encoding of z prime")
				tail := d.Have(
					"both tuples are padded",
					"(∀j:num. n < j ⇒ «encoded»(z, j) = junk) ∧ (∀j:num. n < j ⇒ «encoded»(z', j) = junk)",
					Derive(func(e *Argument) {
						e.Show(
							"unfold the padding clauses",
							BySets(e.Simplified(valid[0], Fwd(liftTuplesDef)), e.Simplified(valid[1], Fwd(liftTuplesDef))))
					}))
				same := d.Have(
					"the encodings agree by deleting the prepended entry",
					"«encoded»(z) = «encoded»(z')",
					By(
						in,
						tail,
						liftTupleDeletePrepended.At(n, left, y),
						liftTupleDeletePrepended.At(n, right, yPrime)))
				_, _, unique := d.Obtain2As[overlapTuple, Z](
					"take the unique component lift of the first encoding",
					"∃c':prod(num, num → prod(M, M)). ∃z'':Z. "+
						"    c' ∈ K ∧ "+
						"    z'' ∈ P(overlap_source(C, c')) ∧ "+
						"    component_lift_tuple(a, c', z'') = «encoded»(z) ∧ "+
						"    (∀q:prod(num, num → prod(M, M)). ∀w:Z. "+
						"        q ∈ K ∧ w ∈ P(overlap_source(C, q)) ∧ component_lift_tuple(a, q, w) = «encoded»(z) ⇒ "+
						"        q = c' ∧ w = z'')",
					By(fibreDecomposition, valid[0], componentOfLiftTuple.At(C, P, a, S, n, K, y)))
				u := d.Conjuncts(
					unique,
					"the chosen component",
					"the chosen lift",
					"its coordinates",
					"uniqueness")
				d.Show(
					"both lifts are the unique lift of the common encoding",
					BySets(in, same, component, u[3].At(c, z), u[3].At(c, zPrime)))
			}))
		mapped := b.Have(
			"the component support maps into the finite support on lift tuples",
			"image(«prepend», «component support») ⊆ «tuple support»",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(d *Argument) {
				y := d.FixAs[Fun[Nat, Prod[M, Z]]]("y")
				z, pre := d.ObtainAs[Z](
					"take a supported lift mapping to y",
					"∃z:Z. z ∈ «component support» ∧ «prepend»(z) = y",
					By(d.Assume(), set_basic.InImage.At(prepend, source, y)))
				d.Show(
					"the prepended tuple has the same coefficient and a nonzero value",
					BySets(
						pre,
						extend.At(z),
						copresheaf,
						coverArrows,
						pushforwardPreservesCoefficients,
						valid,
						liftTupleCoefficient.At(C, P, a, N, S, n, c, z)))
			}))
		finite := b.Have(
			"the image of the lift support is finite",
			"finite(image(«prepend», «component support»))",
			By(
				finiteSupportLift,
				mapped,
				finite_set.FiniteSubset.At(
					b.TermAs[Set[Fun[Nat, Prod[M, Z]]]]("image(«prepend», «component support»)"), support)))
		b.Show(
			"an injective map into a finite support has finite source",
			By(finite, injectivity, finite_set.FiniteImageInjEq.At(prepend, source)))
	}),
})}

// contractionComponents — for 0 < n the contraction of a cochain of
// degree n gives, over each component of degree n − 1, a function on the
// lifts that is a section of the full product: at a lift z over the component
// it is the cochain read at the lift tuple of z with a chosen lift of the
// common image prepended, a value in N(z).
var contractionComponents = contractionComponentsThm{family.Add(registry.ProofEntry{
	Name: "contractionComponents",
	Key:  "prop_448d6394aa956af8",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀F:(A → module_ops(B, Z → D)). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀H K:set(prod(num, num → prod(M, M))). " +
			"∀α:(prod(num, num → prod(M, M)) → Z → D). " +
			"∀ρ:(Z → prod(M, Z)). " +
			"∀c:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"0 < n",
			"site_copresheaf(C, P, a)",
			"S ⊆ C.morphisms",
			"∀f:M. ∀z:Z. f ∈ C.morphisms ∧ z ∈ P(C.source(f)) ⇒ N(a(f, z)) = N(z)",
			"overlap_fibre_decomposition(C, P, a, S, n - 1, H)",
			"overlap_fibre_decomposition(C, P, a, S, n, K)",
			"α ∈ site_cech_terms(C, F, copresheaf_pullback(C, P, a, N), S, n)",
			"∀w:Z. " +
				"    (∃v:prod(M, Z). fst(v) ∈ S ∧ snd(v) ∈ P(C.source(fst(v))) ∧ a(fst(v), snd(v)) = w) ⇒ " +
				"    fst(ρ(w)) ∈ S ∧ snd(ρ(w)) ∈ P(C.source(fst(ρ(w)))) ∧ a(fst(ρ(w)), snd(ρ(w))) = w",
			"∀W:A. F(W).carrier ⊆ indexed_product_module(P(W), N).carrier",
			"c ∈ H",
		},
		Conclusion: "«component»(c) ∈ indexed_product_module(P(overlap_source(C, c)), N).carrier",
		Abbrev: Abbrev{
			{Name: "primitive", Text: "λy:(num → prod(M, Z)). " +
				"    lift_evaluation(C, P, a, K, α, family_cons(ρ(«common image»(y)), y))"},
			{Name: "component", Text: "λc:prod(num, num → prod(M, M)). λz:Z. " +
				"    COND(z ∈ P(overlap_source(C, c)), «primitive»(component_lift_tuple(a, c, z)), N(z).zero)"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		N *Arrow[Z, ModuleOps[B, D]],
		F *Arrow[A, ModuleOps[B, Fun[Z, D]]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		H, K *Expr[Set[overlapTuple]],
		α *Arrow[overlapTuple, Fun[Z, D]],
		ρ *Arrow[Z, Prod[M, Z]],
		c *Expr[overlapTuple],
		positive, copresheaf, inMorphisms, coefficients, lower, upper, cochain, chooses, products, component Fact,
	) {
		previous := b.TermAs[Nat]("n - 1")
		shift := b.Have(
			"a positive degree is one more than its predecessor",
			"(n - 1) + 1 = n",
			ByArith(positive))
		decomposition := b.Have(
			"the components of degree n − 1 decompose the tuples of degree n − 1",
			"overlap_decomposition(C, S, n - 1, H)",
			By(lower, OverlapFibreDecompositionDef.At(C, P, a, S, previous, H)))
		tuple := b.Have(
			"c is a tuple of degree n − 1",
			"c ∈ overlap_tuples(C, S, n - 1)",
			BySets(component, b.Unfolded(decomposition, cech_complex.OverlapDecompositionDef)))
		b.Show(
			"its values are coefficients over the lifts and zero elsewhere",
			Simp(Fwd(pointwiseFunctionMembership)),
			SplitConj(
				Case(
					"at a lift z the value lies in N(z)",
					Derive(func(d *Argument) {
						z := d.FixAs[Z]("z")
						lift := d.Assume()
						y := d.TermAs[Fun[Nat, Prod[M, Z]]]("component_lift_tuple(a, c, z)")
						valid := d.Have(
							"the lift tuple of z lies over one image",
							"component_lift_tuple(a, c, z) ∈ lift_tuples(C, P, a, S, n - 1)",
							By(copresheaf, inMorphisms, tuple, lift, componentLiftTupleIn.At(C, P, a, S, previous, c, z)))
						d.Show(
							"the cochain read at the prepended tuple lies in the coefficient of the common image, N(z)",
							Simp(Fwd(lift)),
							By(
								copresheaf,
								inMorphisms,
								coefficients,
								upper,
								cochain,
								products,
								d.Have(
									"prepending the chosen lift of the common image gives a lift tuple of degree n over it",
									"family_cons(ρ(«common image»(component_lift_tuple(a, c, z))), component_lift_tuple(a, c, z)) ∈ "+
										"lift_tuples(C, P, a, S, n) ∧ "+
										"«common image»(family_cons(ρ(«common image»(component_lift_tuple(a, c, z))), "+
										"        component_lift_tuple(a, c, z))) = "+
										"«common image»(component_lift_tuple(a, c, z))",
									By(valid, chooses, shift, liftTupleChoosePrepend.At(C, P, a, S, previous, ρ, y))),
								d.Have(
									"the coefficient of the common image is N(z)",
									"N(«common image»(component_lift_tuple(a, c, z))) = N(z)",
									By(
										copresheaf,
										inMorphisms,
										coefficients,
										tuple,
										lift,
										liftTupleCoefficient.At(C, P, a, N, S, previous, c, z))),
								liftEvaluationValue.At(C, P, a, N, F, S, n, K, α,
									d.TermAs[Fun[Nat, Prod[M, Z]]](
										"family_cons(ρ(«common image»(component_lift_tuple(a, c, z))), component_lift_tuple(a, c, z))"))))
					})),
				Case(
					"off the lifts the value is zero",
					Derive(func(d *Argument) {
						d.FixAs[Z]("z")
						off := d.Assume()
						d.Show(
							"the component is zero there",
							Simp(Fwd(off)),
							Basic())
					})),
			))
	}),
})}

// contractionFiniteSupport — the contraction keeps finite support: for 0 < n,
// when the components of degree n are finitely many and the cochain takes
// finitely supported functions, the contracted function over each component
// of degree n − 1 has finite support, so it is a section of the
// finite-support presheaf.
var contractionFiniteSupport = contractionFiniteSupportThm{family.Add(registry.ProofEntry{
	Name: "contractionFiniteSupport",
	Key:  "prop_adb19a5a7a8249b5",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀H K:set(prod(num, num → prod(M, M))). " +
			"∀α:(prod(num, num → prod(M, M)) → Z → D). " +
			"∀ρ:(Z → prod(M, Z)). " +
			"∀c:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"0 < n",
			"site_copresheaf(C, P, a)",
			"S ⊆ C.morphisms",
			"∀f:M. ∀z:Z. f ∈ C.morphisms ∧ z ∈ P(C.source(f)) ⇒ N(a(f, z)) = N(z)",
			"overlap_fibre_decomposition(C, P, a, S, n - 1, H)",
			"overlap_fibre_decomposition(C, P, a, S, n, K)",
			"finite(K)",
			"α ∈ site_cech_terms(C, «finite products», copresheaf_pullback(C, P, a, N), S, n)",
			"∀w:Z. " +
				"    (∃v:prod(M, Z). fst(v) ∈ S ∧ snd(v) ∈ P(C.source(fst(v))) ∧ a(fst(v), snd(v)) = w) ⇒ " +
				"    fst(ρ(w)) ∈ S ∧ snd(ρ(w)) ∈ P(C.source(fst(ρ(w)))) ∧ a(fst(ρ(w)), snd(ρ(w))) = w",
			"c ∈ H",
		},
		Conclusion: "«component»(c) ∈ «finite products»(overlap_source(C, c)).carrier",
		Abbrev: Abbrev{
			{Name: "eval", Text: "lift_evaluation(C, P, a, K, α)"},
			{Name: "primitive", Text: "λy:(num → prod(M, Z)). «eval»(family_cons(ρ(«common image»(y)), y))"},
			{Name: "component", Text: "λc:prod(num, num → prod(M, M)). λz:Z. " +
				"    COND(z ∈ P(overlap_source(C, c)), «primitive»(component_lift_tuple(a, c, z)), N(z).zero)"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		N *Arrow[Z, ModuleOps[B, D]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		H, K *Expr[Set[overlapTuple]],
		α *Arrow[overlapTuple, Fun[Z, D]],
		ρ *Arrow[Z, Prod[M, Z]],
		c *Expr[overlapTuple],
		positive, copresheaf, inMorphisms, coefficients, lower, upper, finiteComponents, cochain, chooses, component Fact,
	) {
		previous := b.TermAs[Nat]("n - 1")
		finiteSections := b.TermAs[Fun[A, ModuleOps[B, Fun[Z, D]]]]("«finite products»")
		pull := b.TermAs[Fun2[M, Fun[Z, D], Fun[Z, D]]]("copresheaf_pullback(C, P, a, N)")
		upperDecomposition := b.Have(
			"the components of degree n decompose the tuples of degree n",
			"overlap_decomposition(C, S, n, K)",
			By(upper, OverlapFibreDecompositionDef.At(C, P, a, S, n, K)))
		full := b.Have(
			"the component is a section of the full product",
			"«component»(c) ∈ «products»(overlap_source(C, c)).carrier",
			By(
				positive,
				copresheaf,
				inMorphisms,
				coefficients,
				lower,
				upper,
				cochain,
				chooses,
				component,
				b.Have(
					"finitely supported functions are functions of the product",
					"∀W:A. «finite products»(W).carrier ⊆ «products»(W).carrier",
					Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
					BySets()),
				contractionComponents.At(C, P, a, N, finiteSections, S, n, H, K, α, ρ, c)))
		upperSupport := b.Have(
			"the cochain has finite support over each component of degree n",
			"∀q:prod(num, num → prod(M, M)). q ∈ K ⇒ finite(«support»(overlap_source(C, q), α(q)))",
			Derive(func(e *Argument) {
				e.FixAs[overlapTuple]("q")
				qIn := e.Assume()
				e.Show(
					"a finitely supported section has finite support",
					BySets(e.Simplified(
						e.Have(
							"α(q) is a finitely supported section",
							"α(q) ∈ «finite products»(overlap_source(C, q)).carrier",
							By(
								cochain,
								e.Have(
									"q is a tuple of degree n",
									"q ∈ overlap_tuples(C, S, n)",
									BySets(qIn, e.Unfolded(upperDecomposition, cech_complex.OverlapDecompositionDef))),
								cech_complex.InSiteCechTerms.At(C, finiteSections, pull, S, n, α))),
						Fwd(module_record.RestrictModuleDef),
						Fwd(module_record.ModCarrierDef))))
			}))
		finite := b.Have(
			"the contracted values over c are nonzero at finitely many lifts",
			"finite( "+
				"    {z:Z | z ∈ P(overlap_source(C, c)) ∧ «primitive»(component_lift_tuple(a, c, z)) ≠ N(z).zero})",
			By(
				copresheaf,
				inMorphisms,
				lower,
				component,
				coefficients,
				chooses,
				b.Have(
					"the cochain read at lift tuples of degree (n − 1) + 1 = n is nonzero at finitely many of them",
					"finite({y:num → prod(M, Z) | "+
						"        y ∈ lift_tuples(C, P, a, S, (n - 1) + 1) ∧ «eval»(y) ≠ N(«common image»(y)).zero})",
					Simp(Fwd(b.Have(
						"a positive degree is one more than its predecessor",
						"(n - 1) + 1 = n",
						ByArith(positive)))),
					By(
						copresheaf,
						inMorphisms,
						upper,
						finiteComponents,
						cochain,
						coefficients,
						upperSupport,
						liftEvaluationFinite.At(C, P, a, N, finiteSections, S, n, K, α))),
				prependSupportFinite.At(
					C, P, a, N, S, previous, H, c, ρ, b.TermAs[Fun[Fun[Nat, Prod[M, Z]], D]]("«eval»"))))
		supported := b.Have(
			"so the component has finite support",
			"finite(«support»(overlap_source(C, c), «component»(c)))",
			Simp(Fwd(b.Have(
				"off the lifts the component is zero, so its support is that of the contracted values",
				"«support»(overlap_source(C, c), «component»(c)) = "+
					"{z:Z | z ∈ P(overlap_source(C, c)) ∧ «primitive»(component_lift_tuple(a, c, z)) ≠ N(z).zero}",
				BySets()))),
			By(finite))
		b.Show(
			"a section of the full product with finite support is a finitely supported section",
			Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
			BySets(supported, full))
	}),
})}

// contractionPrimitive — on a presheaf F of submodules of the product
// presheaf that the contraction preserves, every cocycle of positive degree n
// is a coboundary. The contraction prepends to each lift tuple a lift of its
// common image chosen once in each fibre; over a component of degree n − 1 it
// gives a section of F, which extends to a cochain β of degree n − 1, and the
// alternating sum telescopes: d(β) = α (contractionAt).
var contractionPrimitive = contractionPrimitiveThm{family.Add(registry.ProofEntry{
	Name: "contractionPrimitive",
	Key:  "prop_46aa0a699f86a21d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀F:(A → module_ops(B, Z → D)). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀H K L:set(prod(num, num → prod(M, M))).",
		Hypotheses: []string{
			"0 < n",
			"site_copresheaf(C, P, a)",
			"S ⊆ C.morphisms",
			"∀W:A. ∀z:Z. W ∈ C.objects ∧ z ∈ P(W) ⇒ module_on(R, N(z))",
			"∀f:M. ∀z:Z. f ∈ C.morphisms ∧ z ∈ P(C.source(f)) ⇒ N(a(f, z)) = N(z)",
			"module_site_presheaf(R, C, F, «pullback»)",
			"∀W:A. ∃T:set(Z → D). T ⊆ «products»(W).carrier ∧ F(W) = restrict_module(«products»(W), T)",
			"overlap_fibre_decomposition(C, P, a, S, n - 1, H)",
			"overlap_fibre_decomposition(C, P, a, S, n, K)",
			"overlap_fibre_decomposition(C, P, a, S, n + 1, L)",
			"∀ρ:(Z → prod(M, Z)). ∀α:(prod(num, num → prod(M, M)) → Z → D). ∀c:prod(num, num → prod(M, M)). " +
				"    «chooses lifts»(ρ) ∧ α ∈ site_cech_terms(C, F, «pullback», S, n) ∧ c ∈ H ⇒ " +
				"    «component»(ρ, α, c) ∈ F(overlap_source(C, c)).carrier",
		},
		Conclusion: "cocycles(«complex», n) = coboundaries(«complex», n)",
		Abbrev: Abbrev{
			{Name: "complex", Text: "site_cech_complex(R, C, F, «pullback», S)"},
			{Name: "chooses lifts", Text: "λρ:(Z → prod(M, Z)). ∀w:Z. " +
				"    (∃v:prod(M, Z). fst(v) ∈ S ∧ snd(v) ∈ P(C.source(fst(v))) ∧ a(fst(v), snd(v)) = w) ⇒ " +
				"    fst(ρ(w)) ∈ S ∧ snd(ρ(w)) ∈ P(C.source(fst(ρ(w)))) ∧ a(fst(ρ(w)), snd(ρ(w))) = w"},
			{Name: "contraction", Text: "λρ:(Z → prod(M, Z)). " +
				"λα:(prod(num, num → prod(M, M)) → Z → D). " +
				"λy:(num → prod(M, Z)). " +
				"    lift_evaluation(C, P, a, K, α, family_cons(ρ(«common image»(y)), y))"},
			{Name: "component", Text: "λρ:(Z → prod(M, Z)). " +
				"λα:(prod(num, num → prod(M, M)) → Z → D). " +
				"λc:prod(num, num → prod(M, M)). " +
				"λz:Z. " +
				"    COND(z ∈ P(overlap_source(C, c)), " +
				"        «contraction»(ρ, α, component_lift_tuple(a, c, z)), " +
				"        N(z).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		N *Arrow[Z, ModuleOps[B, D]],
		F *Arrow[A, ModuleOps[B, Fun[Z, D]]],
		S *Expr[Set[M]],
		setup Fact,
		n *Expr[Nat],
		positive Fact,
		H, K, L *Expr[Set[overlapTuple]],
	) {
		data := b.Conjuncts(
			setup,
			"P is a copresheaf",
			"S consists of arrows",
			"the coefficient modules",
			"pushforward keeps the coefficients",
			"F is a presheaf of modules",
			"F is a presheaf of submodules of the product")
		copresheaf, inMorphisms, modules, coefficients, presheaf, submodules :=
			data[0], data[1], data[2], data[3], data[4], data[5]
		m, predecessor := b.ObtainAs[Nat](
			"write the positive degree n as m + 1",
			"∃m:num. n = m + 1",
			Derive(func(c *Argument) {
				c.Take(c.TermAs[Nat]("n - 1"))
				c.Show(
					"a positive number is one more than its predecessor",
					ByArith(positive))
			}))
		b.Do(Simp(
			Fwd(predecessor),
			Fwd(b.Have(
				"the predecessor of m + 1 is m",
				"(m + 1) - 1 = m",
				ByArith()))))
		degrees := b.Conjuncts(
			b.Assume(),
			"components of degree m",
			"components of degree m + 1",
			"components of degree m + 2",
			"the contraction preserves F")
		lower, middle, upper, preserved := degrees[0], degrees[1], degrees[2], degrees[3]
		next := b.TermAs[Nat]("m + 1")
		res := b.TermAs[Fun2[M, Fun[Z, D], Fun[Z, D]]]("«pullback»")
		Q := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, Fun[Z, D]]]]("«complex»")
		complex := b.Have(
			"the Čech cochains form a complex",
			"cochain_complex(R, «complex»)",
			By(inMorphisms, presheaf, cech_complex.SiteCechComplex.At(R, C, F, res, S)))
		submodule := b.Have(
			"F is a presheaf of submodules of the product, computed coordinate by coordinate",
			"(∀W:A. F(W).carrier ⊆ «products»(W).carrier) ∧ "+
				"(∀W:A. ∀z:Z. "+
				"    z ∈ P(W) ⇒ "+
				"    F(W).zero(z) = N(z).zero ∧ "+
				"    (∀u v:(Z → D). F(W).add(u, v, z) = N(z).add(u(z), v(z))) ∧ "+
				"    (∀r:B. ∀u:(Z → D). F(W).smul(r, u, z) = N(z).smul(r, u(z))))",
			SplitConj(
				Case(
					"the sections of F are functions of the product",
					Derive(func(c *Argument) {
						W := c.FixAs[A]("W")
						_, restricted := c.ObtainAs[Set[Fun[Z, D]]](
							"F(W) restricts the product to a set of its functions",
							"∃T:set(Z → D). T ⊆ «products»(W).carrier ∧ F(W) = restrict_module(«products»(W), T)",
							By(submodules.At(W)))
						parts := c.Conjuncts(
							restricted,
							"the set lies in the product",
							"F(W) is the restriction")
						c.Show(
							"the restricted carrier is that set",
							parts[1].Rw(),
							Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
							By(parts[0]))
					})),
				Case(
					"F computes its operations coordinate by coordinate",
					Derive(func(c *Argument) {
						W := c.FixAs[A]("W")
						z := c.FixAs[Z]("z")
						active := c.Assume()
						T, restricted := c.ObtainAs[Set[Fun[Z, D]]](
							"F(W) restricts the product to a set of its functions",
							"∃T:set(Z → D). T ⊆ «products»(W).carrier ∧ F(W) = restrict_module(«products»(W), T)",
							By(submodules.At(W)))
						parts := c.Conjuncts(
							restricted,
							"the set lies in the product",
							"F(W) is the restriction")
						c.Show(
							"a restriction of the product keeps its coordinatewise operations",
							parts[1].Rw(),
							By(active, function_module.RestrictedProductOperations.At(c.TermAs[Set[Z]]("P(W)"), N, T, z)))
					}))))
		coefficient := b.Conjuncts(
			submodule,
			"the sections of F are functions of the product",
			"F computes its operations coordinate by coordinate")
		inProducts, coordinatewise := coefficient[0], coefficient[1]
		cocycles := b.Have(
			"every cocycle of degree m + 1 is a coboundary",
			"cocycles(«complex», m + 1) ⊆ coboundaries(«complex», m + 1)",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(c *Argument) {
				α := c.FixAs[Fun[overlapTuple, Fun[Z, D]]]("α")
				closed := c.Assume()
				cochain := c.Have(
					"a cocycle is a cochain of degree m + 1",
					"α ∈ site_cech_terms(C, F, «pullback», S, m + 1)",
					Derive(func(d *Argument) {
						d.Show(
							"a cocycle lies in the terms of its degree",
							BySets(d.Simplified(
								closed,
								Fwd(cochain_complex.CocyclesDef),
								Fwd(cech_complex.SiteCechComplexDef),
								Fwd(chain_complex.ComplexTermsDef))))
					}))
				ρ, chooses := c.ObtainAs[Fun[Z, Prod[M, Z]]](
					"choose a lift in each fibre of the cover",
					"∃ρ:(Z → prod(M, Z)). ∀w:Z. "+
						"    (∃v:prod(M, Z). fst(v) ∈ S ∧ snd(v) ∈ P(C.source(fst(v))) ∧ a(fst(v), snd(v)) = w) ⇒ "+
						"    fst(ρ(w)) ∈ S ∧ snd(ρ(w)) ∈ P(C.source(fst(ρ(w)))) ∧ a(fst(ρ(w)), snd(ρ(w))) = w",
					Derive(func(d *Argument) {
						d.Take(d.TermAs[Fun[Z, Prod[M, Z]]](
							"λw:Z. εv:prod(M, Z). fst(v) ∈ S ∧ snd(v) ∈ P(C.source(fst(v))) ∧ a(fst(v), snd(v)) = w"))
						d.FixAs[Z]("w")
						d.Show(
							"the choice returns a lift where one exists",
							By(d.Assume()))
					}))
				β, primitive := c.ObtainAs[Fun[overlapTuple, Fun[Z, D]]](
					"the contraction over the components extends to a cochain of degree m",
					"∃β:(prod(num, num → prod(M, M)) → Z → D). "+
						"    β ∈ site_cech_terms(C, F, «pullback», S, m) ∧ "+
						"    (∀t:prod(num, num → prod(M, M)). ∀x:Z. "+
						"        t ∈ overlap_tuples(C, S, m) ∧ x ∈ P(overlap_source(C, t)) ⇒ "+
						"        β(t, x) = "+
						"        lift_evaluation(C, "+
						"            P, "+
						"            a, "+
						"            K, "+
						"            α, "+
						"            family_cons(ρ(«common image»(component_lift_tuple(a, t, x))), "+
						"                component_lift_tuple(a, t, x))))",
					By(
						copresheaf,
						inMorphisms,
						site.ModulePresheafSets.Read(presheaf),
						lower,
						OverlapFibreDecompositionDef.At(C, P, a, S, m, H),
						preserved,
						chooses,
						cochain,
						cochainFromLiftValues.At(C, P, a, N, F, S, m, H,
							c.TermAs[Fun[Fun[Nat, Prod[M, Z]], D]]("«contraction»(ρ, α)"))))
				parts := c.Conjuncts(
					primitive,
					"β is a cochain of degree m",
					"β is the contraction at the tuples")
				dβ := c.TermAs[Fun[overlapTuple, Fun[Z, D]]]("«complex».d(m, β)")
				differential := c.Have(
					"the differential of β is a cochain of degree m + 1",
					"«complex».d(m, β) ∈ site_cech_terms(C, F, «pullback», S, m + 1)",
					Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexDifferentialDef)),
					By(inMorphisms, presheaf, parts[0], cech_complex.CechDifferentialCochain.At(R, C, F, res, S, m, β)))
				telescopes := c.Have(
					"the differential of the contraction is the cocycle",
					"«complex».d(m, β) = α",
					Funext(),
					Derive(func(d *Argument) {
						t := d.FixAs[overlapTuple]("t")
						x := d.FixAs[Z]("x")
						dLaws := cech_complex.InSiteCechTerms.At(C, F, res, S, next, dβ)
						αLaws := cech_complex.InSiteCechTerms.At(C, F, res, S, next, α)
						d.Cases(d.Term("t ∈ overlap_tuples(C, S, m + 1)"))
						d.When(
							"a tuple of degree m + 1",
							func(e *Argument, tuple Fact) {
								W := e.TermAs[A]("overlap_source(C, t)")
								e.Cases(e.Term("x ∈ P(overlap_source(C, t))"))
								e.When(
									"at a lift the alternating sum telescopes",
									func(f *Argument, lift Fact) {
										f.Show(
											"the pointed contraction recovers α",
											By(
												copresheaf,
												inMorphisms,
												modules,
												coefficients,
												presheaf,
												middle,
												upper,
												inProducts,
												coordinatewise,
												chooses,
												closed,
												parts[0],
												parts[1],
												tuple,
												lift,
												contractionAt.At(R, C, P, a, N, F, S, m, K, L, ρ, α, β, t, x)))
									})
								e.Otherwise(
									"off the lifts both are zero",
									func(f *Argument, off Fact) {
										product := f.TermAs[Set[Z]]("P(overlap_source(C, t))")
										f.Show(
											"both sections are functions of the product",
											By(
												off,
												f.Have(
													"both sections are functions of the product over t",
													"«complex».d(m, β, t) ∈ «products»(overlap_source(C, t)).carrier ∧ "+
														"α(t) ∈ «products»(overlap_source(C, t)).carrier",
													BySets(tuple, differential, cochain, dLaws, αLaws, inProducts.At(W))),
												pointwiseFunctionMembership.At(product, N, f.TermAs[Fun[Z, D]]("«complex».d(m, β, t)")),
												pointwiseFunctionMembership.At(product, N, f.TermAs[Fun[Z, D]]("α(t)"))))
									})
							})
						d.Otherwise(
							"off the tuples both are zero",
							func(e *Argument, off Fact) {
								e.Show(
									"both cochains vanish off the tuples of degree m + 1",
									By(off, differential, cochain, dLaws, αLaws))
							})
					}))
				c.Show(
					"so α is the differential of a cochain of degree m",
					BySets(
						c.Have(
							"the coboundaries are the image of the differential",
							"coboundaries(«complex», m + 1) = image(«complex».d(m), «complex».terms(m))",
							By(complex, cochain_complex.CoboundariesSucc.At(R, Q, m))),
						c.Have(
							"β lies in the terms of degree m",
							"β ∈ «complex».terms(m)",
							Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
							By(parts[0])),
						telescopes))
			}))
		b.Show(
			"cocycles and coboundaries coincide",
			BySets(
				cocycles,
				b.Have(
					"every coboundary is a cocycle",
					"coboundaries(«complex», m + 1) ⊆ cocycles(«complex», m + 1)",
					By(complex, cochain_complex.CoboundariesSubsetCocycles.At(R, Q, next)))))
	}),
})}

// PointedPresheafCechAcyclic — the presheaf of functions on the sets of a
// covariant functor P, with values in modules N constant along P, has no
// Čech cohomology in positive degrees on a family of arrows whose tuples
// have fibre decompositions; nor has its presheaf of finitely supported
// functions, when the decompositions are finite and the fibres of P are.
var PointedPresheafCechAcyclic = pointedPresheafCechAcyclicThm{family.Add(registry.ProofEntry{
	Name: "PointedPresheafCechAcyclic",
	Key:  "prop_8285da5b55298da7",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀S:set(M).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"site_copresheaf(C, P, a)",
			"S ⊆ C.morphisms",
			"∀W:A. ∀x:Z. W ∈ C.objects ∧ x ∈ P(W) ⇒ module_on(R, N(x))",
			"∀f:M. ∀x:Z. f ∈ C.morphisms ∧ x ∈ P(C.source(f)) ⇒ N(a(f, x)) = N(x)",
			"∀n:num. ∃K:set(prod(num, num → prod(M, M))). overlap_fibre_decomposition(C, P, a, S, n, K)",
		},
		Conclusion: "(∀n:num. 0 < n ⇒ cocycles(«cechAll», n) = coboundaries(«cechAll», n)) ∧ " +
			"((∀n:num. ∃K:set(prod(num, num → prod(M, M))). " +
			"        finite(K) ∧ overlap_fibre_decomposition(C, P, a, S, n, K)) ∧ " +
			"    (∀f:M. ∀x:Z. " +
			"        f ∈ C.morphisms ∧ x ∈ P(C.target(f)) ⇒ " +
			"        finite({y:Z | y ∈ P(C.source(f)) ∧ a(f, y) = x})) ⇒ " +
			"    (∀n:num. 0 < n ⇒ cocycles(«cechFinite», n) = coboundaries(«cechFinite», n)))",
		Abbrev: Abbrev{
			{Name: "cechAll", Text: "site_cech_complex(R, C, «products», «pullback», S)"},
			{Name: "cechFinite", Text: "site_cech_complex(R, C, «finite products», «pullback», S)"},
			{Name: "chooses lifts", Text: "λρ:(Z → prod(M, Z)). ∀w:Z. " +
				"    (∃v:prod(M, Z). fst(v) ∈ S ∧ snd(v) ∈ P(C.source(fst(v))) ∧ a(fst(v), snd(v)) = w) ⇒ " +
				"    fst(ρ(w)) ∈ S ∧ snd(ρ(w)) ∈ P(C.source(fst(ρ(w)))) ∧ a(fst(ρ(w)), snd(ρ(w))) = w"},
			{Name: "component", Text: "λρ:(Z → prod(M, Z)). " +
				"λα:(prod(num, num → prod(M, M)) → Z → D). " +
				"λc:prod(num, num → prod(M, M)). " +
				"λz:Z. " +
				"    COND(z ∈ P(overlap_source(C, c)), " +
				"        lift_evaluation(C, " +
				"            P, " +
				"            a, " +
				"            K, " +
				"            α, " +
				"            family_cons(ρ(«common image»(component_lift_tuple(a, c, z))), " +
				"                component_lift_tuple(a, c, z))), " +
				"        N(z).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		N *Arrow[Z, ModuleOps[B, D]],
		S *Expr[Set[M]],
		ring, copresheaf, inMorphisms, modules, coefficients, decompositions Fact,
	) {
		products := b.TermAs[Fun[A, ModuleOps[B, Fun[Z, D]]]]("«products»")
		finiteFunctions := b.TermAs[Fun[A, ModuleOps[B, Fun[Z, D]]]]("«finite products»")
		full := b.Have(
			"the products are exact in positive degrees: the contraction preserves them",
			"∀n:num. 0 < n ⇒ cocycles(«cechAll», n) = coboundaries(«cechAll», n)",
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				positive := c.Assume()
				H, lower := c.ObtainAs[Set[overlapTuple]](
					"components of degree n − 1",
					"∃H:set(prod(num, num → prod(M, M))). overlap_fibre_decomposition(C, P, a, S, n - 1, H)",
					By(decompositions.At(c.TermAs[Nat]("n - 1"))))
				K, middle := c.ObtainAs[Set[overlapTuple]](
					"components of degree n",
					"∃K:set(prod(num, num → prod(M, M))). overlap_fibre_decomposition(C, P, a, S, n, K)",
					By(decompositions.At(n)))
				L, upper := c.ObtainAs[Set[overlapTuple]](
					"components of degree n + 1",
					"∃L:set(prod(num, num → prod(M, M))). overlap_fibre_decomposition(C, P, a, S, n + 1, L)",
					By(decompositions.At(c.TermAs[Nat]("n + 1"))))
				preserved := c.Have(
					"the contraction of a cochain of the products is a section of the products over each component",
					Statement{
						Binders: "∀ρ:(Z → prod(M, Z)). " +
							"∀α:(prod(num, num → prod(M, M)) → Z → D). " +
							"∀c:prod(num, num → prod(M, M)).",
						Hypotheses: []string{
							"«chooses lifts»(ρ)",
							"α ∈ site_cech_terms(C, «products», «pullback», S, n)",
							"c ∈ H",
						},
						Conclusion: "«component»(ρ, α, c) ∈ «products»(overlap_source(C, c)).carrier",
					},
					Derive(func(d *Argument) {
						ρ := d.FixAs[Fun[Z, Prod[M, Z]]]("ρ")
						α := d.FixAs[Fun[overlapTuple, Fun[Z, D]]]("α")
						component := d.FixAs[overlapTuple]("c")
						d.Show(
							"over each component the contraction gives a function of the product",
							By(
								d.Assume(),
								positive,
								copresheaf,
								inMorphisms,
								coefficients,
								lower,
								middle,
								d.Have(
									"the product's functions are its functions",
									"∀W:A. «products»(W).carrier ⊆ «products»(W).carrier",
									BySets()),
								contractionComponents.At(C, P, a, N, products, S, n, H, K, α, ρ, component)))
					}))
				c.Show(
					"the contraction makes a cocycle of degree n a coboundary",
					By(
						positive,
						copresheaf,
						inMorphisms,
						modules,
						coefficients,
						lower,
						middle,
						upper,
						preserved,
						c.Have(
							"the functions on the lifts are a presheaf of modules",
							"module_site_presheaf(R, C, «products», «pullback»)",
							By(ring, copresheaf, modules, coefficients, CopresheafFunctionPresheaf.At(R, C, P, a, N))),
						c.Have(
							"each product is the restriction of itself to all its functions",
							"∀W:A. ∃T:set(Z → D). "+
								"    T ⊆ «products»(W).carrier ∧ «products»(W) = restrict_module(«products»(W), T)",
							Derive(func(d *Argument) {
								d.FixAs[A]("W")
								d.Take(d.TermAs[Set[Fun[Z, D]]]("«products»(W).carrier"))
								d.Show(
									"restricting to the whole carrier changes nothing",
									By(
										d.Have(
											"the carrier lies in itself",
											"«products»(W).carrier ⊆ «products»(W).carrier",
											BySets()),
										module_record.RestrictModuleCarrier.At(d.TermAs[ModuleOps[B, Fun[Z, D]]]("«products»(W)"))))
							})),
						contractionPrimitive.At(R, C, P, a, N, products, S, n, H, K, L)))
			}))
		finitelySupported := b.Have(
			"so are the finitely supported functions, a subcomplex the contraction preserves",
			Statement{
				Hypotheses: []string{
					"(∀n:num. ∃K:set(prod(num, num → prod(M, M))). " +
						"    finite(K) ∧ overlap_fibre_decomposition(C, P, a, S, n, K)) ∧ " +
						"(∀f:M. ∀x:Z. " +
						"    f ∈ C.morphisms ∧ x ∈ P(C.target(f)) ⇒ finite({y:Z | y ∈ P(C.source(f)) ∧ a(f, y) = x}))",
				},
				Conclusion: "∀n:num. 0 < n ⇒ cocycles(«cechFinite», n) = coboundaries(«cechFinite», n)",
			},
			Derive(func(c *Argument) {
				finiteness := c.Conjuncts(
					c.Assume(),
					"finitely many components in each degree",
					"finite fibres")
				presheaf := c.Have(
					"the finitely supported functions are a presheaf of modules",
					"module_site_presheaf(R, C, «finite products», «pullback»)",
					By(
						ring,
						copresheaf,
						modules,
						coefficients,
						finiteness[1],
						FiniteCopresheafFunctionPresheaf.At(R, C, P, a, N)))
				submodules := c.Have(
					"each is the restriction of the product to its finitely supported functions",
					"∀W:A. ∃T:set(Z → D). "+
						"    T ⊆ «products»(W).carrier ∧ «finite products»(W) = restrict_module(«products»(W), T)",
					Derive(func(d *Argument) {
						d.FixAs[A]("W")
						d.Take(d.TermAs[Set[Fun[Z, D]]](
							"{s:Z → D | s ∈ «products»(W).carrier ∧ finite({x:Z | x ∈ P(W) ∧ s(x) ≠ N(x).zero})}"))
						d.Show(
							"a finitely supported function is a function of the product",
							BySets())
					}))
				n := c.FixAs[Nat]("n")
				positive := c.Assume()
				H, lower := c.ObtainAs[Set[overlapTuple]](
					"components of degree n − 1",
					"∃H:set(prod(num, num → prod(M, M))). overlap_fibre_decomposition(C, P, a, S, n - 1, H)",
					By(decompositions.At(c.TermAs[Nat]("n - 1"))))
				K, middle := c.ObtainAs[Set[overlapTuple]](
					"finitely many components of degree n",
					"∃K:set(prod(num, num → prod(M, M))). finite(K) ∧ overlap_fibre_decomposition(C, P, a, S, n, K)",
					By(finiteness[0].At(n)))
				counted := c.Conjuncts(
					middle,
					"they are finitely many",
					"they decompose the tuples of degree n")
				L, upper := c.ObtainAs[Set[overlapTuple]](
					"components of degree n + 1",
					"∃L:set(prod(num, num → prod(M, M))). overlap_fibre_decomposition(C, P, a, S, n + 1, L)",
					By(decompositions.At(c.TermAs[Nat]("n + 1"))))
				preserved := c.Have(
					"the contraction keeps finite support",
					Statement{
						Binders: "∀ρ:(Z → prod(M, Z)). " +
							"∀α:(prod(num, num → prod(M, M)) → Z → D). " +
							"∀c:prod(num, num → prod(M, M)).",
						Hypotheses: []string{
							"«chooses lifts»(ρ)",
							"α ∈ site_cech_terms(C, «finite products», «pullback», S, n)",
							"c ∈ H",
						},
						Conclusion: "«component»(ρ, α, c) ∈ «finite products»(overlap_source(C, c)).carrier",
					},
					Derive(func(d *Argument) {
						ρ := d.FixAs[Fun[Z, Prod[M, Z]]]("ρ")
						α := d.FixAs[Fun[overlapTuple, Fun[Z, D]]]("α")
						component := d.FixAs[overlapTuple]("c")
						d.Show(
							"the contracted functions of finite support have finite support",
							By(
								d.Assume(),
								positive,
								copresheaf,
								inMorphisms,
								coefficients,
								lower,
								counted[0],
								counted[1],
								contractionFiniteSupport.At(C, P, a, N, S, n, H, K, α, ρ, component)))
					}))
				c.Show(
					"the contraction makes a cocycle of degree n a coboundary",
					By(
						positive,
						copresheaf,
						inMorphisms,
						modules,
						coefficients,
						presheaf,
						submodules,
						lower,
						counted[1],
						upper,
						preserved,
						contractionPrimitive.At(R, C, P, a, N, finiteFunctions, S, n, H, K, L)))
			}))
		b.Show(
			"the products and their finitely supported functions",
			By(full, finitelySupported))
	}),
	Reading: "S need not belong to a coverage, nor its members reach every point: the contraction " +
		"runs on the sets P, not on a section of the family. Over each point w in the image of a lift " +
		"into S one such lift ρ(w) is chosen, and the contraction reads a cochain at a lift tuple with " +
		"ρ of its common image prepended, h(α)(y) = α(ρ(base y) :: y); the alternating sum telescopes, " +
		"so d(h(α)) = α for a cocycle α. With finitely many components and finite fibres h keeps " +
		"finite support: the finitely supported functions are a subcomplex the contraction preserves.",
})}
