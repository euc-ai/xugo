// divisor_class_map.go — the class of a divisor of the geometric curve: the
// divisors of degree zero, the integral combinations of closed points whose
// coefficients sum to zero, form a submodule of all divisors, and the map
// taking a divisor to the class of its pair is a homomorphism from them onto
// the classes of degree zero, sending the divisor of a function to the unit
// and the difference of two points to the class of their difference.

package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// divisorMapPoint is a point of the curve, a pair of subsets of the field;
// divisorMapDivisor an integer coefficient at each point; divisorMapClass a
// class of pairs.
type (
	divisorMapPoint   = Prod[Set[A], Set[A]]
	divisorMapDivisor = Fun[divisorMapPoint, Int]
	divisorMapClass   = Set[divisorMapPoint]
)

// GeometricDivisorClassMap — On the geometric curve the divisors of degree zero form a submodule of the divisors, and the class of a divisor's pair is a homomorphism from them onto the classes of degree zero, taking the divisor of a nonzero function to the unit and the difference of two closed points to the class of their difference.
var GeometricDivisorClassMap = geometricDivisorClassMapThm{family.Add(registry.ProofEntry{
	Name: "GeometricDivisorClassMap",
	Key:  "prop_9c7df67ac36eb027",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "submodule(int_ring, «divisors», «degreeZero») ∧ " +
			"group_homomorphism(module_additive_group(restrict_module(«divisors», «degreeZero»)), " +
			"    «geometricPicZero», " +
			"    «divisorClass») ∧ " +
			"image(«divisorClass», «degreeZero») = «geometricPicZero».carrier ∧ " +
			"(∀f:A. " +
			"    f ∈ «geometricField» ∧ f ≠ X.ambient.zero ⇒ " +
			"    «principalDivisor»(f) ∈ «degreeZero» ∧ " +
			"    «divisorClass»(«principalDivisor»(f)) = «geometricPicZero».one) ∧ " +
			"(∀P Q:prod(set(A), set(A)). " +
			"    «geometricClosedPoint»(P) ∧ «geometricClosedPoint»(Q) ⇒ " +
			"    «pointDifference»(P, Q) ∈ «degreeZero» ∧ " +
			"    «divisorClass»(«pointDifference»(P, Q)) = " +
			"    curve_point_class(«geometricRing», «geometricChart0», «geometricChart1», Q, P))",
		Abbrev: Abbrev{
			// The divisors: integer coefficients on the closed points, finitely many nonzero.
			{Name: "divisors", Text: "free_module_record(int_ring, " +
				"    {P:prod(set(A), set(A)) | «geometricClosedPoint»(P)})"},
			{Name: "degreeZero", Text: "{D:(prod(set(A), set(A)) → int) | " +
				"    D ∈ «divisors».carrier ∧ curve_divisor_degree(D) = int_of_num(0)}"},
			{Name: "divisorClass", Text: "λD:(prod(set(A), set(A)) → int). " +
				"    «geometricClass»(«geometricDivisorPair»(D))"},
			{Name: "delta", Text: "λP:prod(set(A), set(A)). λS:prod(set(A), set(A)). " +
				"    COND(S = P, int_of_num(1), int_of_num(0))"},
			{Name: "pointDifference", Text: "λP:prod(set(A), set(A)). " +
				"λQ:prod(set(A), set(A)). " +
				"λS:prod(set(A), set(A)). " +
				"    «delta»(P, S) - «delta»(Q, S)"},
			{Name: "regular", Text: "biaffine_regular_point(«geometricRing», " +
				"    algebraic_elements(X.ambient, X.constants), " +
				"    «geometricChart0», " +
				"    «geometricChart1», " +
				"    «geometricOverlap»)"},
		},
	}, func(
		a *Argument,
		x Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		t := curveX.Coordinate
		closed, sub, curve := curveX.Closed, curveX.Subfield, curveX.Smooth
		ak := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		chart0, chart1, overlap :=
			a.TermAs[Set[A]]("«geometricChart0»"),
			a.TermAs[Set[A]]("«geometricChart1»"),
			a.TermAs[Set[A]]("«geometricOverlap»")
		geom := a.TermAs[RingOps[A]]("«geometricRing»")
		ints := a.TermAs[RingOps[Int]]("int_ring")
		T, tDef := a.LetAs[Set[divisorMapPoint]](
			"T", "{P:prod(set(A), set(A)) | «geometricClosedPoint»(P)}")
		V, vDef := a.LetAs[module_record.ModuleOps[Int, divisorMapDivisor]](
			"V", "free_module_record(int_ring, T)")
		V0, v0Def := a.LetAs[Set[divisorMapDivisor]](
			"V₀", "{D:(prod(set(A), set(A)) → int) | D ∈ V.carrier ∧ curve_divisor_degree(D) = int_of_num(0)}")
		psi, psiDef := a.LetAs[Fun[divisorMapDivisor, divisorMapClass]]("ψ", "«divisorClass»")
		G, gDef := a.LetAs[group.GroupOps[divisorMapClass]]("G", "«geometricPicZero»")
		data := readGeometricCurve(a, x)
		overLine, fieldG, ringG, overlapIn, biaffine :=
			data.line, data.field, data.ring, data.overlapInField, data.biaffine
		closedRegular := data.regularPoints(a).regular
		regular := a.Have(
			"so the points of T are the regular points",
			"∀P:prod(set(A), set(A)). P ∈ T ⇔ «regular»(P)",
			Derive(func(b *Argument) {
				b.FixAs[divisorMapPoint]("P")
				b.Show(
					"read membership in T",
					Simp(Fwd(tDef)),
					BySets(closedRegular))
			}))
		groupFields := a.Have(
			"the product, unit and carrier of the classes of degree zero",
			"G.mul = curve_class_mul(«geometricRing», «geometricChart0», «geometricChart1») ∧ "+
				"G.one = «geometricClass»(«geometricStructurePair») ∧ "+
				"G.carrier = "+
				"curve_pic_zero(«geometricRing», "+
				"    algebraic_elements(X.ambient, X.constants), "+
				"    «geometricChart0», "+
				"    «geometricChart1», "+
				"    «geometricOverlap»)",
			Simp(Fwd(gDef), Fwd(curve_degree.CurvePicZeroGroupDef)),
			Basic())
		moduleV := a.Have(
			"the divisors form a free module over the integers",
			"module_on(int_ring, V)",
			By(Normalized, vDef, int_real_lift.CommRingOn, free_module.FreeModuleOn.At(ints, T)))
		members := a.Have(
			"the free module consists exactly of the geometric divisors",
			"∀D:(prod(set(A), set(A)) → int). D ∈ V.carrier ⇔ «geometricDivisor»(D)",
			Derive(func(b *Argument) {
				b.FixAs[divisorMapDivisor]("D")
				b.Show(
					"finite support on T is finite support at regular points",
					Simp(
						Fwd(vDef),
						Fwd(free_module.FreeModuleRecordDef),
						Fwd(function_module.FiniteSuppDef),
						Fwd(function_module.FiniteSupportDef),
						Fwd(int_real_lift.IntRingDef),
						Fwd(curve_degree.CurveDivisorDef)),
					BySets(regular))
			}))
		inV0 := a.Have(
			"a divisor of degree zero is a divisor whose degree is zero",
			"∀D:(prod(set(A), set(A)) → int). D ∈ V₀ ⇔ D ∈ V.carrier ∧ curve_divisor_degree(D) = int_of_num(0)",
			Simp(Fwd(v0Def)),
			BySets())
		pairs := a.Have(
			"each divisor gives an invertible pair of the same degree",
			Statement{
				Binders:    "∀D:(prod(set(A), set(A)) → int).",
				Hypotheses: []string{"D ∈ V.carrier"},
				Conclusion: "«geometricInvertible»(«geometricDivisorPair»(D)) ∧ " +
					"«geometricDegree»(«geometricDivisorPair»(D)) = curve_divisor_degree(D)",
			},
			Derive(func(b *Argument) {
				D := b.FixAs[divisorMapDivisor]("D")
				inV := b.Assume()
				b.Show(
					"apply the two divisor-to-lattice laws",
					By(
						overLine,
						fieldG,
						ringG,
						inV,
						members.At(D),
						curve_degree.DivisorLatticeInvertible.Read(fieldG).At(ak, chart0, chart1, overlap, t, D),
						curve_degree.DivisorLatticeDegree.Read(fieldG).At(ak, chart0, chart1, overlap, t, D)))
			}))
		pointwise := a.Have(
			"addition of divisors adds their coefficients",
			"∀D E:(prod(set(A), set(A)) → int). V.add(D, E) = (λP:prod(set(A), set(A)). D(P) + E(P))",
			Simp(
				Fwd(vDef),
				Fwd(free_module.FreeModuleRecordDef),
				Fwd(function_module.FunAddDef),
				Fwd(int_real_lift.IntRingDef)),
			Basic())
		additive := a.Have(
			"addition of divisors adds degrees and multiplies classes",
			Statement{
				Binders:    "∀D E:(prod(set(A), set(A)) → int).",
				Hypotheses: []string{"D ∈ V.carrier", "E ∈ V.carrier"},
				Conclusion: "V.add(D, E) ∈ V.carrier ∧ " +
					"curve_divisor_degree(V.add(D, E)) = curve_divisor_degree(D) + curve_divisor_degree(E) ∧ " +
					"ψ(V.add(D, E)) = G.mul(ψ(D), ψ(E))",
			},
			Derive(func(b *Argument) {
				D, E := b.FixAs[divisorMapDivisor]("D"), b.FixAs[divisorMapDivisor]("E")
				given := b.Assume()
				sum := b.TermAs[divisorMapDivisor]("V.add(D, E)")
				pd, pe :=
					b.TermAs[divisorMapPoint]("«geometricDivisorPair»(D)"),
					b.TermAs[divisorMapPoint]("«geometricDivisorPair»(E)")
				product := b.Have(
					"the pair of the sum is the product of the pairs",
					"«geometricDivisor»(V.add(D, E)) ∧ "+
						"«geometricDivisorPair»(V.add(D, E)) = "+
						"«geometricPairProduct»(«geometricDivisorPair»(D), «geometricDivisorPair»(E))",
					By(
						overLine,
						fieldG,
						ringG,
						given,
						members.At(D),
						members.At(E),
						pointwise.At(D, E),
						curve_degree.DivisorLatticeAdd.Read(fieldG).At(ak, chart0, chart1, overlap, t, D, E)))
				inV := b.Have(
					"the sum is again a divisor",
					"V.add(D, E) ∈ V.carrier",
					By(product, members.At(sum)))
				degrees := b.Have(
					"the degree of the product is the sum of the degrees",
					"curve_divisor_degree(V.add(D, E)) = curve_divisor_degree(D) + curve_divisor_degree(E)",
					By(
						overLine,
						fieldG,
						ringG,
						given,
						product,
						inV,
						pairs.At(D),
						pairs.At(E),
						pairs.At(sum),
						curve_degree.DegreeAdditive.Read(fieldG).At(ak, chart0, chart1, overlap, t, pd, pe)))
				classes := b.Have(
					"the class of the product is the product of the classes",
					"ψ(V.add(D, E)) = G.mul(ψ(D), ψ(E))",
					By(
						overLine,
						fieldG,
						ringG,
						overlapIn,
						biaffine,
						given,
						pairs.At(D),
						pairs.At(E),
						product,
						groupFields,
						psiDef,
						curve_degree.PairClassMul.Read(fieldG).At(chart0, chart1, overlap, t, pd, pe)))
				b.Show(
					"collect membership and the two additive laws",
					By(inV, degrees, classes))
			}))
		into := a.Have(
			"a divisor of degree zero has its class among the classes of degree zero",
			"∀D:(prod(set(A), set(A)) → int). D ∈ V₀ ⇒ ψ(D) ∈ G.carrier",
			Derive(func(b *Argument) {
				D := b.FixAs[divisorMapDivisor]("D")
				given := b.Assume()
				representative := b.Have(
					"its pair, invertible of degree zero, represents the class",
					"∃J:prod(set(A), set(A)). "+
						"    «geometricInvertible»(J) ∧ «geometricDegree»(J) = int_of_num(0) ∧ ψ(D) = «geometricClass»(J)",
					Derive(func(c *Argument) {
						c.Take(c.TermAs[divisorMapPoint]("«geometricDivisorPair»(D)"))
						c.Show(
							"the pair of the divisor",
							By(given, inV0.At(D), pairs.At(D), psiDef))
					}))
				b.Show(
					"which is what a class of degree zero is",
					By(
						overLine,
						fieldG,
						ringG,
						representative,
						groupFields,
						curve_degree.InPicZero.Read(fieldG).At(
							ak, chart0, chart1, overlap, t, b.TermAs[divisorMapClass]("ψ(D)"))))
			}))
		additiveGroup := a.TermAs[group.GroupOps[divisorMapDivisor]]("module_additive_group(V)")
		fields := a.Have(
			"the additive group of divisors uses the operations of the module",
			"module_additive_group(V).carrier = V.carrier ∧ "+
				"module_additive_group(V).one = V.zero ∧ "+
				"module_additive_group(V).mul = V.add ∧ "+
				"module_additive_group(V).inv = V.neg",
			Simp(Fwd(module_record.ModuleAdditiveGroupDef)),
			Basic())
		groupV := a.Have(
			"the divisors form a group under addition",
			"group_on(module_additive_group(V))",
			By(moduleV, module.AddGroupOn.At(ints, V)))
		zero := a.TermAs[divisorMapDivisor]("V.zero")
		zeroIn := a.Have(
			"the zero divisor is a divisor that adding it to itself leaves unchanged",
			"V.zero ∈ V.carrier ∧ V.add(V.zero, V.zero) = V.zero",
			By(fields, groupV, group.OneIn.At(additiveGroup), group.LeftIdentityOn.At(additiveGroup, zero)))
		zeroDegree := a.Have(
			"so its degree is zero",
			"curve_divisor_degree(V.zero) = int_of_num(0)",
			ByArith(zeroIn, additive.At(zero, zero)))
		sums := a.Have(
			"a sum of divisors of degree zero has degree zero",
			"∀D E:(prod(set(A), set(A)) → int). D ∈ V₀ ∧ E ∈ V₀ ⇒ V.add(D, E) ∈ V₀",
			Derive(func(b *Argument) {
				D, E := b.FixAs[divisorMapDivisor]("D"), b.FixAs[divisorMapDivisor]("E")
				given := b.Assume()
				b.Show(
					"degrees add",
					ByArith(
						given,
						inV0.At(D),
						inV0.At(E),
						inV0.At(b.TermAs[divisorMapDivisor]("V.add(D, E)")),
						additive.At(D, E)))
			}))
		negatives := a.Have(
			"the negative of a divisor of degree zero has degree zero",
			"∀D:(prod(set(A), set(A)) → int). D ∈ V₀ ⇒ V.neg(D) ∈ V₀",
			Derive(func(b *Argument) {
				D := b.FixAs[divisorMapDivisor]("D")
				given := b.Assume()
				negative := b.TermAs[divisorMapDivisor]("V.neg(D)")
				opposite := b.Have(
					"a divisor and its negative cancel",
					"V.neg(D) ∈ V.carrier ∧ V.add(V.neg(D), D) = V.zero",
					By(
						fields,
						groupV,
						given,
						inV0.At(D),
						group.InvIn.At(additiveGroup, D),
						group.LeftInverseOn.At(additiveGroup, D)))
				b.Show(
					"its degree is minus the degree of D",
					ByArith(opposite, zeroDegree, given, inV0.At(D), inV0.At(negative), additive.At(negative, D)))
			}))
		subgroupV0 := a.Have(
			"the divisors of degree zero form a subgroup of the divisors",
			"subgroup(module_additive_group(V), V₀)",
			BySets(inV0, fields, zeroIn, zeroDegree, sums, negatives, group.SubgroupDef.At(additiveGroup, V0)))
		submoduleV0 := a.Have(
			"so, the scalars being the integers, a submodule",
			"submodule(int_ring, V, V₀)",
			By(moduleV, subgroupV0, int_lattice.IntSubgroupSubmodule.At(V, V0)))
		degreeZeroModule := a.TermAs[module_record.ModuleOps[Int, divisorMapDivisor]](
			"restrict_module(V, V₀)")
		source := a.TermAs[group.GroupOps[divisorMapDivisor]](
			"module_additive_group(restrict_module(V, V₀))")
		sourceGroup := a.Have(
			"the divisors of degree zero form a group under addition",
			"group_on(module_additive_group(restrict_module(V, V₀)))",
			By(
				moduleV,
				submoduleV0,
				submodule.SubmoduleModuleOn.At(ints, V, V0),
				module.AddGroupOn.At(ints, degreeZeroModule)))
		sourceFields := a.Have(
			"that group adds divisors of degree zero",
			"module_additive_group(restrict_module(V, V₀)).carrier = V₀ ∧ "+
				"module_additive_group(restrict_module(V, V₀)).mul = V.add",
			Simp(Fwd(module_record.ModuleAdditiveGroupDef), Fwd(module_record.RestrictModuleDef)),
			Basic())
		targetGroup := a.Have(
			"the classes of degree zero form a group",
			"group_on(G)",
			By(
				Normalized,
				gDef,
				closed,
				sub,
				curve,
				GeometricPicZeroGroup.Read(x),
				abelian_group.GroupOn.At(G)))
		multiplies := a.Have(
			"the class of a sum of divisors of degree zero is the product of their classes",
			"∀D E:(prod(set(A), set(A)) → int). D ∈ V₀ ∧ E ∈ V₀ ⇒ ψ(V.add(D, E)) = G.mul(ψ(D), ψ(E))",
			Derive(func(b *Argument) {
				D, E := b.FixAs[divisorMapDivisor]("D"), b.FixAs[divisorMapDivisor]("E")
				given := b.Assume()
				b.Show(
					"both are divisors",
					By(given, inV0.At(D), inV0.At(E), additive.At(D, E)))
			}))
		hom := a.Have(
			"so the class map is a homomorphism on the divisors of degree zero",
			"group_homomorphism(module_additive_group(restrict_module(V, V₀)), G, ψ)",
			By(
				sourceGroup,
				targetGroup,
				sourceFields,
				into,
				multiplies,
				group_homomorphism.GroupHomomorphism.At(source, G, psi)))
		onto := a.Have(
			"every class of degree zero is the class of a divisor of degree zero",
			"∀C:set(prod(set(A), set(A))). C ∈ G.carrier ⇒ ∃D:(prod(set(A), set(A)) → int). D ∈ V₀ ∧ ψ(D) = C",
			Derive(func(b *Argument) {
				C := b.FixAs[divisorMapClass]("C")
				member := b.Assume()
				J, representative := b.ObtainAs[divisorMapPoint](
					"choose an invertible pair of degree zero representing C",
					"∃J:prod(set(A), set(A)). "+
						"    «geometricInvertible»(J) ∧ «geometricDegree»(J) = int_of_num(0) ∧ C = «geometricClass»(J)",
					By(
						member,
						groupFields,
						overLine,
						fieldG,
						ringG,
						curve_degree.InPicZero.Read(fieldG).At(ak, chart0, chart1, overlap, t, C)))
				unique := b.Have(
					"the pair is the pair of exactly one divisor",
					"∃!D:(prod(set(A), set(A)) → int). «geometricDivisor»(D) ∧ «geometricDivisorPair»(D) = J",
					By(closed, sub, curve, representative, GeometricDivisorClasses.Read(x)))
				D, choice := b.UnpackAs[divisorMapDivisor](unique, "D")
				represented := b.Have(
					"that divisor gives the pair",
					"«geometricDivisor»(D) ∧ «geometricDivisorPair»(D) = J",
					By(choice.At(D)))
				b.Take(D)
				b.Show(
					"it has degree zero and the class C",
					By(represented, representative, inV0.At(D), members.At(D), pairs.At(D), psiDef))
				_ = J
			}))
		image := a.Have(
			"so the classes of degree zero are the classes of the divisors of degree zero",
			"image(ψ, V₀) = G.carrier",
			BySets(into, onto))
		restrictedField := data.operations
		structure := a.TermAs[divisorMapPoint]("«geometricStructurePair»")
		structureInvertible := a.Have(
			"the structure pair is invertible",
			"«geometricInvertible»(«geometricStructurePair»)",
			By(
				fieldG,
				ringG,
				overlapIn,
				biaffine,
				invertible_lattice_pair.StructurePairInvertible.Read(fieldG).At(chart0, chart1, overlap, t)))
		functions := a.Have(
			"the divisor of a nonzero function has the pair of the multiples of its inverse",
			Statement{
				Binders:    "∀f:A.",
				Hypotheses: []string{"f ∈ «geometricField»", "f ≠ X.ambient.zero"},
				Conclusion: "«geometricDivisor»(«principalDivisor»(f)) ∧ " +
					"«geometricDivisorPair»(«principalDivisor»(f)) = " +
					"lattice_pair_scale(X.ambient.mul, X.ambient.inv(f), «geometricStructurePair»)",
			},
			By(GeometricDivisorClasses.Read(x)))
		principal := a.Have(
			"the divisor of a nonzero function has degree zero and the unit class",
			Statement{
				Binders:    "∀f:A.",
				Hypotheses: []string{"f ∈ «geometricField»", "f ≠ X.ambient.zero"},
				Conclusion: "«principalDivisor»(f) ∈ V₀ ∧ ψ(«principalDivisor»(f)) = G.one",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[A]("f")
				given := b.Assume()
				inverse := b.TermAs[A]("X.ambient.inv(f)")
				D := b.TermAs[divisorMapDivisor]("«principalDivisor»(f)")
				scaled := b.Have(
					"its pair is the multiples of the inverse of f",
					"«geometricDivisor»(«principalDivisor»(f)) ∧ "+
						"«geometricDivisorPair»(«principalDivisor»(f)) = "+
						"lattice_pair_scale(X.ambient.mul, X.ambient.inv(f), «geometricStructurePair»)",
					By(given, functions.At(f)))
				nonzero := b.Have(
					"the inverse is a nonzero geometric function",
					"X.ambient.inv(f) ∈ «geometricField» ∧ X.ambient.inv(f) ≠ X.ambient.zero",
					By(
						given,
						restrictedField,
						fieldG,
						field.InvIn.Read(fieldG).AsFact().At(f),
						field.InvEqZeroOn.Read(fieldG).AsFact().At(f)))
				inV := b.Have(
					"the divisor of f is a divisor",
					"«principalDivisor»(f) ∈ V.carrier",
					By(scaled, members.At(D)))
				degree := b.Have(
					"its degree is zero",
					"curve_divisor_degree(«principalDivisor»(f)) = int_of_num(0)",
					By(
						overLine,
						fieldG,
						ringG,
						restrictedField,
						scaled,
						nonzero,
						curve_degree.PrincipalDivisorDegree.Read(fieldG).AsFact().At(
							ak, chart0, chart1, overlap, t, D, inverse)))
				multiple := b.Have(
					"its pair is a nonzero multiple of the structure pair",
					"∃z:A. "+
						"    z ∈ «geometricField» ∧ "+
						"    z ≠ X.ambient.zero ∧ "+
						"    «geometricDivisorPair»(«principalDivisor»(f)) = "+
						"    lattice_pair_scale(X.ambient.mul, z, «geometricStructurePair»)",
					Derive(func(c *Argument) {
						c.Take(inverse)
						c.Show(
							"the inverse of f",
							By(nonzero, scaled))
					}))
				same := b.Have(
					"so it has the class of the structure pair, the unit",
					"ψ(«principalDivisor»(f)) = G.one",
					By(
						overlapIn,
						biaffine,
						fieldG,
						ringG,
						restrictedField,
						structureInvertible,
						inV,
						pairs.At(D),
						multiple,
						groupFields,
						psiDef,
						curve_degree.PairClassEqIff.Read(fieldG).At(
							chart0,
							chart1,
							overlap,
							t,
							structure,
							b.TermAs[divisorMapPoint]("«geometricDivisorPair»(«principalDivisor»(f))"))))
				b.Show(
					"a divisor of degree zero with the unit class",
					By(inV, degree, same, inV0.At(D)))
			}))
		differences := a.Have(
			"the difference of two point divisors has degree "+
				"zero and the class of the difference of the points",
			Statement{
				Binders:    "∀P Q:prod(set(A), set(A)).",
				Hypotheses: []string{"«geometricClosedPoint»(P)", "«geometricClosedPoint»(Q)"},
				Conclusion: "«pointDifference»(P, Q) ∈ V₀ ∧ " +
					"ψ(«pointDifference»(P, Q)) = " +
					"curve_point_class(«geometricRing», «geometricChart0», «geometricChart1», Q, P)",
			},
			Derive(func(b *Argument) {
				P, Q := b.FixAs[divisorMapPoint]("P"), b.FixAs[divisorMapPoint]("Q")
				given := b.Assume()
				points := b.Have(
					"both points are regular",
					"«regular»(P) ∧ «regular»(Q)",
					By(given, closedRegular.At(P), closedRegular.At(Q)))
				positive, negative :=
					b.TermAs[divisorMapDivisor]("«delta»(P)"),
					b.TermAs[divisorMapDivisor]("λC:prod(set(A), set(A)). COND(C = Q, -int_of_num(1), int_of_num(0))")
				D := b.TermAs[divisorMapDivisor]("«pointDifference»(P, Q)")
				inverse := b.TermAs[divisorMapPoint](
					"lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», P)")
				invertible := b.Have(
					"P and its inverse are invertible pairs",
					"«geometricInvertible»(P) ∧ "+
						"«geometricInvertible»( "+
						"    lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», P))",
					By(
						points,
						fieldG,
						ringG,
						overlapIn,
						biaffine,
						lattice_pair_twist.BiaffineRegularPointDef.At(geom, ak, chart0, chart1, overlap, P),
						invertible_lattice_pair.InvertibleLatticeInverse.Read(fieldG).At(chart0, chart1, overlap, t, P)))
				commute := b.Have(
					"the inverse pair commutes with the structure pair",
					"«geometricPairProduct»( "+
						"    lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», P), "+
						"    «geometricStructurePair») = "+
						"«geometricPairProduct»(«geometricStructurePair», "+
						"    lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», P))",
					By(
						fieldG,
						ringG,
						structureInvertible,
						invertible,
						invertible_lattice_pair.InvertibleChartsInField.Read(fieldG).At(chart0, chart1, overlap, structure),
						invertible_lattice_pair.InvertibleChartsInField.Read(fieldG).At(chart0, chart1, overlap, inverse),
						invertible_lattice_pair.MulComm.Read(fieldG).At(chart0, chart1, inverse, structure)))
				twist := b.Have(
					"twisting the structure pair at P gives the inverse of P",
					"lattice_pair_twist(«geometricRing», "+
						"    «geometricChart0», "+
						"    «geometricChart1», "+
						"    «geometricStructurePair», "+
						"    P) = "+
						"lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», P)",
					By(
						fieldG,
						ringG,
						overlapIn,
						biaffine,
						invertible,
						commute,
						lattice_pair_twist.LatticePairTwistDef.At(geom, chart0, chart1, structure, P),
						invertible_lattice_pair.InvertibleLatticePairDef.At(geom, chart0, chart1, overlap, inverse),
						invertible_lattice_pair.MulOne.Read(fieldG).At(chart0, chart1, overlap, t, inverse)))
				first := b.Have(
					"the divisor of P has degree one and the inverse of P as its pair",
					"«geometricDivisor»(«delta»(P)) ∧ "+
						"curve_divisor_degree(«delta»(P)) = int_of_num(1) ∧ "+
						"«geometricDivisorPair»(«delta»(P)) = "+
						"lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», P)",
					By(
						overLine,
						fieldG,
						ringG,
						points,
						twist,
						curve_degree.DivisorLatticePoint.Read(fieldG).At(
							ak, chart0, chart1, overlap, t, P, b.TermAs[Int]("int_of_num(1)"))))
				last := b.Have(
					"minus the divisor of Q has degree minus one and Q as its pair",
					"«geometricDivisor»(λC:prod(set(A), set(A)). COND(C = Q, -int_of_num(1), int_of_num(0))) ∧ "+
						"curve_divisor_degree(λC:prod(set(A), set(A)). COND(C = Q, -int_of_num(1), int_of_num(0))) = "+
						"-int_of_num(1) ∧ "+
						"«geometricDivisorPair»(λC:prod(set(A), set(A)). COND(C = Q, -int_of_num(1), int_of_num(0))) = Q",
					By(
						overLine,
						fieldG,
						ringG,
						points,
						curve_degree.DivisorLatticePoint.Read(fieldG).At(
							ak, chart0, chart1, overlap, t, Q, b.TermAs[Int]("-int_of_num(1)"))))
				equal := b.Have(
					"the difference is the sum of the two",
					"«pointDifference»(P, Q) = "+
						"(λC:prod(set(A), set(A)). «delta»(P, C) + COND(C = Q, -int_of_num(1), int_of_num(0)))",
					Funext(),
					ByArith())
				product := b.Have(
					"so its pair is Q twisted at P",
					"«geometricDivisor»(«pointDifference»(P, Q)) ∧ "+
						"«geometricDivisorPair»(«pointDifference»(P, Q)) = "+
						"lattice_pair_twist(«geometricRing», «geometricChart0», «geometricChart1», Q, P)",
					By(
						overLine,
						fieldG,
						ringG,
						first,
						last,
						equal,
						curve_degree.DivisorLatticeAdd.Read(fieldG).At(ak, chart0, chart1, overlap, t, positive, negative),
						lattice_pair_twist.LatticePairTwistDef.At(geom, chart0, chart1, Q, P)))
				inV := b.Have(
					"the three are divisors",
					"«delta»(P) ∈ V.carrier ∧ "+
						"(λC:prod(set(A), set(A)). COND(C = Q, -int_of_num(1), int_of_num(0))) ∈ V.carrier ∧ "+
						"«pointDifference»(P, Q) ∈ V.carrier",
					By(first, last, product, members.At(positive), members.At(negative), members.At(D)))
				sum := b.Have(
					"the module adds the two to the difference",
					"V.add(«delta»(P), λC:prod(set(A), set(A)). COND(C = Q, -int_of_num(1), int_of_num(0))) = "+
						"«pointDifference»(P, Q)",
					By(equal, pointwise.At(positive, negative)))
				degrees := b.Have(
					"the degree of the difference adds the two degrees",
					"curve_divisor_degree(«pointDifference»(P, Q)) = "+
						"curve_divisor_degree(«delta»(P)) + "+
						"curve_divisor_degree(λC:prod(set(A), set(A)). COND(C = Q, -int_of_num(1), int_of_num(0)))",
					By(inV, sum, additive.At(positive, negative)))
				degree := b.Have(
					"so it is zero",
					"curve_divisor_degree(«pointDifference»(P, Q)) = int_of_num(0)",
					ByArith(degrees, first, last))
				b.Show(
					"read the class of the twist as the class of the difference of the points",
					By(
						inV,
						degree,
						product,
						psiDef,
						inV0.At(D),
						curve_degree.CurvePointClassDef.At(geom, chart0, chart1, Q, P)))
			}))
		a.Show(
			"collect the laws of the class map",
			By(tDef, vDef, v0Def, psiDef, gDef, submoduleV0, hom, image, principal, differences))
	}),
})}
