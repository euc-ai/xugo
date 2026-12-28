// no_variables.go — the cone value of a context with no variable.

package cone_value

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeValueNoVariables — the one assignment of a context with no variable is
// λi. 0, and no rear point carries a letter, so the tensor of its rear taps is
// the unit. From the level N on every level is a level of the context, its
// truncated term a nonzero tensor on the legs, so the tensor with rear taps of
// a truncation is its term times the unit, a nonzero tensor on the sites of the
// legs and the origin; the functional adds on that product and prices the unit
// at zero, and the rear reference is an empty sum, so the value of the level is
// the functional at its term, at every radius. These values converge to the
// value of the context at each radius, which is therefore one number, the limit
// at +∞ the cone value chooses. With finitely many labels on every leg each
// truncated term is the term.
var ConeValueNoVariables = coneValueNoVariablesThm{family.Add(registry.ProofEntry{
	Name: "ConeValueNoVariables",
	Key:  "prop_2761b4cb6f0b354f",
	Reading: "The cone value of a context with no variable is the limit, as the level grows, " +
		"of the values of the functional at its one term truncated at the level; where every leg " +
		"of the term has finitely many labels it is the value of the functional at the term.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"C.arity = 0",
		},
		Conclusion: "(λn:num. p(cone_term(K, cone_truncate(K, n, C), λi:num. 0))) ⟶ " +
			"cone_value(K, p, C) ∧ " +
			"((∀j:num. finite(C.body(λi:num. 0).labels(j))) ⇒ " +
			"    cone_value(K, p, C) = p(cone_term(K, C, λi:num. 0)))",
		Abbrev: Abbrev{
			{Name: "sites", Text: "{C.site(j) | j | j < C.legs} ∪ {λk:num. &0}"},
			{Name: "grouped", Text: "λn:num. λx:(num → num). " +
				"    site_group(field_ring(K), «truncated»(n, x), C.site)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context cone_context.ConeContextFact[on.K],
		noVariables Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		ring := field.RingOn.Read(isField)
		assignment := a.TermAs[Fun[Nat, Nat]]("λi:num. 0")
		sites := a.TermAs[Set[Fun[Nat, Real]]]("«sites»")
		unit := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_unit(field_ring(K))")

		// The one assignment, its rear taps, and the levels where its term is a
		// nonzero tensor on the legs.
		one := a.Have(
			"a context with no variable has the one assignment λi. 0",
			"cone_assignments(C) = {λi:num. 0}",
			Simp(Fwd(cone_context.ConeAssignmentsDef)),
			BySets(
				noVariables,
				nat_order.LessThanZeroClause,
				indexed_functions.IndexedFunctionsDef.At(
					a.TermAs[Set[Nat]]("{i:num | i < C.arity}"),
					assignment,
					a.TermAs[Fun[Nat, Set[Nat]]]("C.alphabet"))))
		assigned := a.Have(
			"λi. 0 is an assignment",
			"(λi:num. 0) ∈ cone_assignments(C)",
			BySets(one))
		N, level := a.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(context), "N")
		silent := a.Have(
			"with no variable no rear point carries a letter: every rear word is the empty pack",
			"∀r:real. ∀y:(num → num). cone_rear_word(C, r, y) = λd:(num → real). λk:num. 0",
			Simp(Fwd(ConeRearWordDef)),
			By(noVariables, nat_order.LessThanZeroClause, index_placement.LabelPackZero))
		unitTaps := a.Have(
			"so the basis tensor of the rear taps is the unit",
			"∀r:real. ∀x:(num → num). "+
				"    site_word(field_ring(K), "+
				"        λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}, "+
				"        cone_rear_word(C, r, x)) = "+
				"    site_unit(field_ring(K))",
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				x := b.FixAs[Fun[Nat, Nat]]("x")
				labels := b.Have(
					"at every site the rear taps of the one assignment are the one empty label",
					"(λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}) = "+
						"(λd:(num → real). {λk:num. 0})",
					Funext(),
					BySets(silent, one))
				b.Show(
					"and a basis tensor with the one empty label at every site is the unit",
					By(silent.At(r, x), labels, site_tensor.SiteWordDef, site_tensor.SiteUnitDef))
			}))
		termIs := a.Have(
			"the term of a truncation is the truncated body grouped at the sites",
			"∀n:num. cone_term(K, cone_truncate(K, n, C), λi:num. 0) = «grouped»(n, λi:num. 0)",
			Simp(
				Fwd(cone_context.ConeTermDef),
				Fwd(cone_context.ConeTruncateDef),
				Fwd(cone_context.ConeBodyDef),
				Fwd(cone_context.ConeSiteDef)),
			Basic())

		// The sites of the legs and the origin: finitely many, in the plane,
		// and the unit is a tensor on them that p prices at zero.
		finiteSites := a.Have(
			"the sites are finitely many",
			"finite(«sites»)",
			By(
				set_image.SimpleImageGen.At(
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"),
					a.TermAs[Fun[Nat, Bool]]("λj:num. j < C.legs")),
				finite_set.FiniteImage.At(
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"),
					a.TermAs[Set[Nat]]("{j:num | j < C.legs}")),
				num_segment.FiniteBelowStrict,
				finite_set.FiniteUnion,
				finite_set.FiniteSing))
		nonempty := a.Have(
			"and the origin is one of them",
			"«sites» ≠ ∅",
			BySets())
		legSites := a.Have(
			"the legs stand in the plane, so their sites lie in it",
			"{C.site(j) | j | j < C.legs} ⊆ vec_plane",
			BySets(cone_context.ConeLegsInPlane.Read(context)))
		inPlane := a.Have(
			"so all the sites lie in the plane, the origin with them",
			"«sites» ⊆ vec_plane",
			BySets(legSites, euclidean.OriginInPlane))
		legsInSites := a.Have(
			"the sites of the legs are sites",
			"image(C.site, {j:num | j < C.legs}) ⊆ «sites»",
			BySets())
		unitOn := a.Have(
			"the unit is a tensor on the sites",
			"site_tensor_on(field_ring(K), «sites», site_unit(field_ring(K)))",
			ByStructure(ring, finiteSites))
		unitPrice := a.Have(
			"p prices the unit at zero",
			"p(site_unit⟨A:A, B:num → real⟩(field_ring(K))) = &0",
			By(
				finiteSites,
				nonempty,
				inPlane,
				tensor_functional.TensorFunctionalDiagonal.Read(functional).At(sites)))

		levelValue := a.Have(
			"from N on, the value of a level at any radius is p at its term",
			Statement{
				Binders:    "∀n:num. ∀r:real.",
				Hypotheses: []string{"N ≤ n"},
				Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, C), r) = " +
					"p(cone_term(K, cone_truncate(K, n, C), λi:num. 0))",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				r := b.FixAs[Real]("r")
				later := b.Assume()
				term := b.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«grouped»(n, λi:num. 0)")
				atLevel := b.Have(
					"n, at least N, is a level of C",
					"cone_level(K, C, n)",
					By(level.At(n), later))
				termOn := b.Conjuncts(
					b.Have(
						"the term at level n is a nonzero tensor on the sites",
						"site_tensor_on(field_ring(K), «sites», «grouped»(n, λi:num. 0)) ∧ "+
							"site_nonzero(field_ring(K), «grouped»(n, λi:num. 0))",
						By(
							b.Unfolded(atLevel, cone_context.ConeLevelDef).At(assignment),
							assigned,
							finiteSites,
							legsInSites,
							index_placement.GroupOn.Read(ring).At(
								b.TermAs[Set[Nat]]("{j:num | j < C.legs}"),
								b.TermAs[SiteTensor[A, Nat]]("«truncated»(n, λi:num. 0)"),
								b.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site")),
							site_tensor.OnMono,
							index_placement.GroupSiteNonzero)),
					"on the sites",
					"nonzero")
				coefficients := b.Have(
					"its product with the unit is a tensor on the sites, so every coefficient of it lies in K",
					"∀y:((num → real) → num → num). "+
						"    site_product(field_ring(K), «grouped»(n, λi:num. 0), site_unit(field_ring(K))).coeff(y) ∈ "+
						"    field_ring(K).carrier",
					By(termOn[0], unitOn, site_tensor.ProductOn.Read(ring), site_tensor.OnCoeffIn.Read(ring)))
				summed := b.Have(
					"with one assignment and the unit for its rear "+
						"taps, the tensor with rear taps is a sum of one term",
					"cone_backed(K, cone_truncate(K, n, C), r) = "+
						"site_family_sum(field_ring(K), "+
						"    {λi:num. 0}, "+
						"    λx:(num → num). site_product(field_ring(K), «grouped»(n, x), site_unit(field_ring(K))))",
					By(unitTaps, one, ConeBackedTruncation))
				backed := b.Have(
					"that term, the term at level n times the unit",
					"cone_backed(K, cone_truncate(K, n, C), r) = "+
						"site_product(field_ring(K), «grouped»(n, λi:num. 0), site_unit(field_ring(K)))",
					By(
						summed,
						coefficients,
						tensor_family.SiteFamilySumSingle.Read(ring).At(
							assignment,
							b.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
								"λx:(num → num). site_product(field_ring(K), «grouped»(n, x), site_unit(field_ring(K)))"))))
				product := b.Have(
					"p adds on the product of two nonzero tensors on the sites",
					"p(site_product(field_ring(K), «grouped»(n, λi:num. 0), site_unit(field_ring(K)))) = "+
						"p(«grouped»(n, λi:num. 0)) + p(site_unit(field_ring(K)))",
					By(
						tensor_functional.TensorFunctionalProduct.Read(functional).At(sites, term, unit),
						inPlane,
						nonempty,
						termOn[0],
						termOn[1],
						unitOn,
						site_tensor.UnitNonzero.At[A, Fun[Nat, Real]](a.TermAs[RingOps[A]]("field_ring(K)")),
						field.OneNotZeroOn.Read(isField)))
				noReference := b.Have(
					"with no variable the rear reference is an empty sum",
					"cone_rear_reference(C, r) = &0",
					Simp(Fwd(ConeRearReferenceDef), Fwd(noVariables)),
					By(real_sum.BelowClauses))
				b.Show(
					"the rear reference is zero and the unit is priced at zero",
					ByArith(
						ConeBackedValueTruncation.At(K, p, C, n, r),
						backed,
						product,
						unitPrice,
						termIs.At(n),
						noReference))
			}))
		rearLimit := a.Have(
			"so at every radius the values of p at the truncated terms converge to the value of C",
			"∀r:real. "+
				"    (λn:num. p(cone_term(K, cone_truncate(K, n, C), λi:num. 0))) ⟶ cone_rear_value(K, p, C, r)",
			Derive(func(b *Argument) {
				b.FixAs[Real]("r")
				b.Show(
					"the values of the levels converge to it and agree with those of p from N on",
					By(
						functional,
						context,
						levelValue,
						ConeTruncationLevels.At(K, ν, p, C),
						real_sequences.LimitEventuallyEqual.At(
							b.TermAs[Fun[Nat, Real]]("λn:num. cone_backed_value(K, p, cone_truncate(K, n, C), r)"),
							b.TermAs[Fun[Nat, Real]]("λn:num. p(cone_term(K, cone_truncate(K, n, C), λi:num. 0))"),
							b.TermAs[Real]("cone_rear_value(K, p, C, r)"),
							N)))
			}))

		// The value of C at a radius is one number, the cone value.
		flat := a.Have(
			"so the value of C at a radius is one number, whatever the radius",
			"∀r:real. cone_rear_value(K, p, C, r) = cone_rear_value(K, p, C, &0)",
			By(rearLimit, real_sequences.LimitUnique))
		atInfinity := a.Have(
			"a function constant on the reals tends at +∞ to its value",
			"(λr:real. cone_rear_value(K, p, C, r)) ⟶ cone_rear_value(K, p, C, &0) (at +∞)",
			Unfold(real_function_limits.RealLimitAtPosInfinityDef),
			Derive(func(b *Argument) {
				b.FixAs[Real]("ε")
				positive := b.Assume()
				b.Take(b.TermAs[Real]("&0"))
				x := b.FixAs[Real]("x")
				b.Assume()
				b.Show(
					"the value at x is the value at 0, at distance zero from it",
					ByArith(flat.At(x), positive))
			}))
		value := a.Have(
			"so the cone value, the limit at +∞ the definition chooses, is that number",
			"cone_value(K, p, C) = cone_rear_value(K, p, C, &0)",
			By(ConeValueDef, atInfinity, real_function_limits.LimitAtPosInfinityUnique))
		converges := a.Have(
			"the values of p at the truncated terms converge to the cone value",
			"(λn:num. p(cone_term(K, cone_truncate(K, n, C), λi:num. 0))) ⟶ cone_value(K, p, C)",
			By(rearLimit.At(a.TermAs[Real]("&0")), value))
		atTerm := a.Have(
			"with finitely many labels on every leg every truncated "+
				"term is the term, so the cone value is p at it",
			Statement{
				Hypotheses: []string{"∀j:num. finite(C.body(λi:num. 0).labels(j))"},
				Conclusion: "cone_value(K, p, C) = p(cone_term(K, C, λi:num. 0))",
			},
			Derive(func(b *Argument) {
				finiteLegs := b.Assume()
				same := b.Have(
					"truncating a body with no infinite leg changes nothing",
					"∀n:num. cone_term(K, cone_truncate(K, n, C), λi:num. 0) = cone_term(K, C, λi:num. 0)",
					By(finiteLegs, termIs, tensor_family.SiteTruncateFinite, cone_context.ConeTermDef))
				b.Show(
					"so the values of p at the levels are one number, which is their limit",
					By(
						converges,
						same,
						real_sequences.LimitConst.At(b.TermAs[Real]("p(cone_term(K, C, λi:num. 0))")),
						real_sequences.LimitUnique))
			}))
		a.Show(
			"the limit, and with finitely many labels on every leg the value at the term",
			By(converges, atTerm))
	}),
})}

// ConeUnitContext — with no variable, no leg and the unit tensor for body, the data of a context
// form a context, whatever alphabets, sectors and sites they carry: the unit has the one label
// λk. 0 at every index, so it is its own truncation at every level and a nonzero tensor on no
// leg, and its one nonzero coefficient, one, decays at any rate from ν(one), the decay summing
// over no leg; a constant body with these properties is a context (ConeConstantContext).
var ConeUnitContext = coneUnitContextThm{family.Add(registry.ProofEntry{
	Name: "ConeUnitContext",
	Key:  "prop_85830756670b8e23",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:(num → set(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀z:(num → num → real).",
		Hypotheses: []string{"field_on(K)"},
		Conclusion: "cone_context_on(K, " +
			"    ν, " +
			"    cone_context_of(0, X, I, 0, z, λx:(num → num). site_unit(field_ring(K))))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X *Arrow2[Nat, Nat, Bool],
		I *Arrow[Nat, Prod[Real, Real]],
		z *Arrow2[Nat, Nat, Real],
		isField field.FieldFact[on.K],
	) {
		ring := field.RingOn.Read(isField)
		unitLabels := a.Have(
			"the unit carries the one label λk. 0 at every index",
			"∀j:num. finite(site_unit⟨A:A, B:num⟩(field_ring(K)).labels(j))",
			By(
				site_tensor.SiteUnitDef,
				site_tensor.SiteLabelsDef,
				finite_set.FiniteSing.At(a.TermAs[Fun[Nat, Nat]]("λk:num. 0"))))
		truncated := a.Have(
			"so every truncation of the unit is the unit",
			"∀l:num. site_truncate(field_ring(K), l, site_unit(field_ring(K))) = site_unit(field_ring(K))",
			By(unitLabels, tensor_family.SiteTruncateFinite))
		unitOn := a.Have(
			"the unit is a nonzero tensor on no leg",
			"site_tensor_on(field_ring(K), {j:num | j < 0}, site_unit⟨A:A, B:num⟩(field_ring(K))) ∧ "+
				"site_nonzero(field_ring(K), site_unit⟨A:A, B:num⟩(field_ring(K)))",
			By(
				site_tensor.UnitOn.Read(ring),
				site_tensor.UnitNonzero,
				field.OneNotZeroOn.Read(isField),
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("0"))))
		levels := a.Have(
			"every level is a level of the unit",
			"∃N:num. ∀l:num. "+
				"    N ≤ l ⇒ "+
				"    site_tensor_on(field_ring(K), "+
				"        {j:num | j < 0}, "+
				"        site_truncate(field_ring(K), l, site_unit(field_ring(K)))) ∧ "+
				"    site_nonzero(field_ring(K), site_truncate(field_ring(K), l, site_unit(field_ring(K))))",
			Witness(a.TermAs[Nat]("0")),
			By(truncated, unitOn))
		decay := a.Have(
			"the one nonzero coefficient of the unit is one, of ν(one) at any rate of decay",
			"∃e M:real. "+
				"    &0 < e ∧ "+
				"    (∀y:(num → num → num). "+
				"        site_unit(field_ring(K)).coeff(y) ≠ K.zero ⇒ "+
				"        (∀j:num. ¬finite(site_unit(field_ring(K)).labels(j)) ⇒ y(j) = number_label(y(j, 0))) ∧ "+
				"        ν(site_unit(field_ring(K)).coeff(y)) ≤ "+
				"        M - e * Σ_{j<0} COND(finite(site_unit(field_ring(K)).labels(j)), &0, &y(j, 0)))",
			Witness(a.TermAs[Real]("&1")),
			Witness(a.TermAs[Real]("ν(K.one)")),
			SplitConj(
				Case(
					"the rate one is positive",
					ByArith()),
				Case(
					"a nonzero coefficient of the unit is one, and the decay sums no index",
					Derive(func(c *Argument) {
						c.FixAs[Fun2[Nat, Nat, Nat]]("y")
						nonzero := c.Assume()
						one := c.Have(
							"a nonzero coefficient of the unit is one",
							"site_unit(field_ring(K)).coeff(y) = K.one",
							By(nonzero, site_tensor.SiteUnitDef, site_tensor.SiteCoeffDef, field.FieldRingDef))
						nothing := c.Have(
							"the sum over no leg is zero",
							"Σ_{j<0} COND(finite(site_unit(field_ring(K)).labels(j)), &0, &y(j, 0)) = &0",
							By(real_sum.BelowClauses.At(c.TermAs[Fun[Nat, Real]](
								"λj:num. COND(finite(site_unit⟨A:A, B:num⟩(field_ring(K)).labels(j)), &0, &y(j, 0))"))))
						c.Show(
							"no leg is infinite, and ν(one) bounds ν(one)",
							ByArith(unitLabels, one, nothing))
					}))))
		noLegs := a.Have(
			"there is no leg to place",
			"∀j:num. j < 0 ⇒ z(j) ∈ vec_plane",
			ByArith())
		finiteLegs := a.Have(
			"no index of the unit is infinite",
			"∀j:num. ¬finite(site_unit⟨A:A, B:num⟩(field_ring(K)).labels(j)) ⇒ j < 0",
			By(unitLabels))
		a.Show(
			"a constant body with these properties makes a context",
			By(
				noLegs,
				finiteLegs,
				levels,
				decay,
				At(
					ConeConstantContext,
					K,
					ν,
					X,
					I,
					a.TermAs[Nat]("0"),
					z,
					a.TermAs[SiteTensor[A, Nat]]("site_unit(field_ring(K))"))))
	}),
})}

// ConeUnitValue — the context with no variable, no leg and the unit tensor for body has cone value
// zero: it is a context (ConeUnitContext) with no variable whose body has finitely many labels at
// every index, so its cone value is the functional at its one term (ConeValueNoVariables), the
// unit grouped at no site, which is the unit, and a tensor functional prices the unit at zero.
var ConeUnitValue = coneUnitValueThm{family.Add(registry.ProofEntry{
	Name: "ConeUnitValue",
	Key:  "prop_223440df4be85fd2",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:(num → set(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀z:(num → num → real).",
		Hypotheses: []string{"tensor_functional(K, ν, p)"},
		Conclusion: "cone_context_on(K, ν, «unit») ∧ cone_value(K, p, «unit») = &0",
		Abbrev: Abbrev{
			{Name: "unit", Text: "cone_context_of(0, X, I, 0, z, λx:(num → num). site_unit(field_ring(K)))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Arrow2[Nat, Nat, Bool],
		I *Arrow[Nat, Prod[Real, Real]],
		z *Arrow2[Nat, Nat, Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		origin := a.TermAs[Fun[Nat, Real]]("λk:num. &0")
		context := a.Have(
			"it is a context",
			"cone_context_on(K, ν, «unit»)",
			By(isField, At(ConeUnitContext, K, ν, X, I, z)))
		unitLabels := a.Have(
			"the unit carries the one label λk. 0 at every index",
			"∀j:num. finite(site_unit⟨A:A, B:num⟩(field_ring(K)).labels(j))",
			By(
				site_tensor.SiteUnitDef,
				site_tensor.SiteLabelsDef,
				finite_set.FiniteSing.At(a.TermAs[Fun[Nat, Nat]]("λk:num. 0"))))
		term := a.Have(
			"so it has no variable, a body with finitely many "+
				"labels at every index, and the unit for its one term",
			"«unit».arity = 0 ∧ "+
				"(∀j:num. finite(«unit».body(λi:num. 0).labels(j))) ∧ "+
				"cone_term(K, «unit», λi:num. 0) = site_unit(field_ring(K))",
			By(
				unitLabels,
				cone_context.ConeTermDef,
				index_placement.GroupUnit,
				cone_context.ConeBodyDef,
				cone_context.ConeSiteDef,
				cone_context.ConeArityDef))
		singleton := a.Have(
			"the origin alone is a finite nonempty set of the plane",
			"finite({λk:num. &0}) ∧ {λk:num. &0} ≠ ∅ ∧ {λk:num. &0} ⊆ vec_plane",
			BySets(euclidean.OriginInPlane, finite_set.FiniteSing.At(origin)))
		unitValue := a.Have(
			"a tensor functional prices the unit at zero",
			"p(site_unit⟨A:A, B:num → real⟩(field_ring(K))) = &0",
			By(
				functional,
				singleton,
				tensor_functional.TensorFunctionalDiagonal.At(
					K, ν, p, a.TermAs[Set[Fun[Nat, Real]]]("{λk:num. &0}"))))
		a.Show(
			"a context with no variable is valued at its term, the unit",
			By(
				context,
				term,
				unitValue,
				functional,
				ConeValueNoVariables.At(K, ν, p, a.TermAs[ConeContext[A]]("«unit»"))))
	}),
})}

// ConeConstantContext — a context with no variable whose body is one fixed tensor T on m legs is a
// context when the legs stand in the plane, the infinite legs of T are among them, T truncated at
// every level from some level on is a nonzero tensor on the legs, and the coefficients of T decay
// along its infinite legs. With no variable the one assignment is λi. 0, which the empty set of legs
// separates from itself, the bodies, all T, have one format, and every other clause of a context is
// a clause about T. The alphabets X and the sectors I are those of no variable: the context carries
// them and nothing reads them.
var ConeConstantContext = coneConstantContextThm{family.Add(registry.ProofEntry{
	Name: "ConeConstantContext",
	Key:  "prop_a3ac214ad3cd7cb8",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:(num → set(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀m:num. " +
			"∀z:(num → num → real). " +
			"∀T:site_tensor(A, num).",
		Hypotheses: []string{
			"∀j:num. j < m ⇒ z(j) ∈ vec_plane",
			"∀j:num. ¬finite(T.labels(j)) ⇒ j < m",
			"∃N:num. ∀n:num. " +
				"    N ≤ n ⇒ " +
				"    site_tensor_on(field_ring(K), {j:num | j < m}, site_truncate(field_ring(K), n, T)) ∧ " +
				"    site_nonzero(field_ring(K), site_truncate(field_ring(K), n, T))",
			"∃e M:real. " +
				"    &0 < e ∧ " +
				"    (∀y:(num → num → num). " +
				"        T.coeff(y) ≠ K.zero ⇒ " +
				"        (∀j:num. ¬finite(T.labels(j)) ⇒ y(j) = number_label(y(j, 0))) ∧ " +
				"        ν(T.coeff(y)) ≤ M - e * Σ_{j<m} COND(finite(T.labels(j)), &0, &y(j, 0)))",
		},
		Conclusion: "cone_context_on(K, ν, cone_context_of(0, X, I, m, z, λx:(num → num). T))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X *Arrow2[Nat, Nat, Bool],
		I *Arrow[Nat, Prod[Real, Real]],
		m *Expr[Nat],
		z *Arrow2[Nat, Nat, Real],
		T *Expr[SiteTensor[A, Nat]],
		sites, infinite, levels, decay Fact,
	) {
		none := a.Have(
			"no number lies below zero",
			"∀i:num. ¬(i < 0)",
			ByArith())
		noVariables := a.Have(
			"so the set of the variables is empty",
			"{i:num | i < 0} = ∅",
			Simp(Fwd(set_basic.Extension)),
			BySets(none))
		assignment := a.Have(
			"with no variable the one assignment is λi. 0",
			"cone_assignments(cone_context_of(0, X, I, m, z, λx:(num → num). T)) = {λi:num. 0}",
			Simp(
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef)),
			noVariables.Rw(),
			By(indexed_functions.IndexedFunctionsEmpty))
		a.Show(
			"each clause of a context is a clause about the one "+
				"tensor T, the bodies all being T and so of one format",
			Unfold(cone_context.ConeContextOn),
			SplitConjAll(
				Case(
					"there is no variable to give an alphabet and a sector",
					ByArith()),
				Case(
					"the legs stand in the plane",
					By(sites)),
				Case(
					"an infinite leg of T is a leg",
					By(infinite)),
				Case(
					"from some level on T truncated there is a nonzero tensor on the legs",
					Derive(func(b *Argument) {
						N, eventually := b.UnpackAs[Nat](levels, "N")
						b.Take(N)
						b.FixAs[Nat]("n")
						above := b.Assume()
						b.Show(
							"the truncation of T at n",
							Simp(Fwd(cone_context.ConeLevelDef), Fwd(cone_context.ConeBodyDef), Fwd(cone_context.ConeLegsDef)),
							By(eventually, above))
					})),
				Case(
					"the empty set of legs separates the one assignment from itself",
					Derive(func(b *Argument) {
						b.Take(b.TermAs[Set[Nat]]("∅"))
						b.Take(b.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("λj:num. λx:(num → num). λk:num. 0"))
						b.Show(
							"two assignments are both λi. 0",
							Simp(Fwd(cone_context.ConeSeparatingDef)),
							BySets(assignment))
					})),
				Case(
					"the coefficients of T decay along its infinite legs",
					Derive(func(b *Argument) {
						e, M, decays := b.Unpack2As[Real, Real](decay, "e", "M")
						b.Take(e)
						b.Take(M)
						b.Show(
							"at the rate e from M",
							Simp(Fwd(cone_context.ConeDecaysDef)),
							By(decays))
					}))))
	}),
})}
