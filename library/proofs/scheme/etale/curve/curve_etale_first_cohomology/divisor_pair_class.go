// divisor_pair_class.go — the class of the pair of a divisor of the geometric
// curve, read on the divisors of the curve as an object of its site: a
// homomorphism onto the classes of invertible pairs whose kernel is the
// divisors of functions.

package curve_etale_first_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// pairClassPoint is a point of the curve, a pair of subsets of the field;
// pairClassDivisor an integer coefficient at each point; pairClassClass a
// class of pairs.
type (
	pairClassPoint   = Prod[Set[A], Set[A]]
	pairClassDivisor = Fun[pairClassPoint, Int]
	pairClassClass   = Set[pairClassPoint]
)

// DivisorPairClassMap — on the geometric curve, the class of the pair of a
// divisor is a homomorphism from the divisors of the curve as an object of
// its site onto the classes of invertible pairs, read as a module over the
// integers, and its kernel is the divisors of functions. The pair of a sum is
// the product of the pairs (DivisorLatticeAdd); every invertible pair is the
// pair of a divisor and the divisor of a function has the pair of the
// multiples of its inverse (GeometricDivisorClasses); a pair whose class is
// trivial is a multiple of the structure pair (PairClassEqIff).
var DivisorPairClassMap = divisorPairClassMapThm{family.Add(registry.ProofEntry{
	Name: "DivisorPairClassMap",
	Key:  "prop_db8309eb1ff50cc7",
	Build: family.Sections(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "module_homomorphism(int_ring, " +
			"    «baseDivisors», " +
			"    group_integer_module(«geometricPic»), " +
			"    «pairClass») ∧ " +
			"image(«pairClass», «baseDivisors».carrier) = «geometricPic».carrier ∧ " +
			"group_kernel(group_integer_module(«geometricPic»).zero, «baseDivisors».carrier, «pairClass») = " +
			"image(etale_divisor_map(«separableField», «geometricBase»), " +
			"    etale_rational_units(«separableField», «geometricBase»).carrier)",
		Abbrev: Abbrev{
			// The class of the pair of a divisor.
			{Name: "pairClass", Text: "λD:(prod(set(A), set(A)) → int). " +
				"    «geometricClass»(«geometricDivisorPair»(D))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		onto := ctx.Lemma(Statement{
			Binders: "∀S:set(B). ∀T:set(C). ∀f:(B → C).",
			Hypotheses: []string{
				"∀x:B. x ∈ S ⇒ f(x) ∈ T",
				"∀y:C. y ∈ T ⇒ ∃x:B. x ∈ S ∧ f(x) = y",
			},
			Conclusion: "image(f, S) = T",
		}, func(a *Argument, S *Expr[Set[B]], T *Expr[Set[C]], f *Arrow[B, C], into, reached Fact) {
			a.Show(
				"f maps S into T and reaches every point of T",
				BySets(into, reached))
		})
		kernel := ctx.Lemma(Statement{
			Binders: "∀z:C. ∀S:set(B). ∀f:(B → C). ∀T:set(D). ∀h:(D → B).",
			Hypotheses: []string{
				"∀y:D. y ∈ T ⇒ h(y) ∈ S ∧ f(h(y)) = z",
				"∀x:B. x ∈ S ∧ f(x) = z ⇒ ∃y:D. y ∈ T ∧ x = h(y)",
			},
			Conclusion: "group_kernel(z, S, f) = image(h, T)",
		}, func(
			a *Argument,
			z *Expr[C],
			S *Expr[Set[B]],
			f *Arrow[B, C],
			T *Expr[Set[D]],
			h *Arrow[D, B],
			killed, only Fact,
		) {
			a.Show(
				"the points of S that f kills are the images under h",
				BySets(killed, only, group_homomorphism.GroupKernelDef))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			x Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M, K, k, A0, A1, A01, t :=
				curveX.Ambient,
				curveX.Functions,
				curveX.Constants,
				curveX.Chart0,
				curveX.Chart1,
				curveX.Overlap,
				curveX.Coordinate
			sub := curveX.Subfield
			curve := curveX.Smooth
			constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
			chart0, chart1, overlap :=
				a.TermAs[Set[A]]("«geometricChart0»"),
				a.TermAs[Set[A]]("«geometricChart1»"),
				a.TermAs[Set[A]]("«geometricOverlap»")
			structure := a.TermAs[pairClassPoint]("«geometricStructurePair»")
			ringGeo := a.TermAs[RingOps[A]]("«geometricRing»")
			geo := a.Conjuncts(
				GroupPremises(sub, curve, geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t)),
				"the geometric field is a subfield of M",
				"the geometric function field is a field",
				"over it the geometric curve lies over its line",
				"the overlap lies in the geometric field",
				"the overlap is biaffine")
			fieldG, overLine, overlapIn, biaffine := geo[1], geo[2], geo[3], geo[4]
			ringG := a.Have(
				"the ring of the geometric function field is the geometric ring",
				"field_ring(«geometricFunctionField») = «geometricRing»",
				By(field.RestrictFieldRing.At(
					a.TermAs[FieldOps[A]]("X.ambient"), a.TermAs[Set[A]]("«geometricField»"))))
			operations := a.Have(
				"the geometric function field has M's operations",
				"«geometricFunctionField».carrier = «geometricField» ∧ "+
					"«geometricFunctionField».zero = X.ambient.zero ∧ "+
					"«geometricFunctionField».mul = X.ambient.mul ∧ "+
					"«geometricFunctionField».inv = X.ambient.inv",
				Simp(Fwd(field.RestrictFieldDef)),
				Basic())
			identified := a.Conjuncts(
				GroupPremises(curve_etale_sheaves.GeometricBaseDivisors.Read(x)),
				"the divisors of the object are the curve's",
				"which add coefficient by coefficient",
				"the divisor of a function is its divisor on the curve",
				"the rational units are the nonzero functions")
			members, sums, principal, rational := identified[0], identified[1], identified[2], identified[3]
			classes := a.Conjuncts(
				GroupPremises(geometric_curve.GeometricDivisorClasses.Read(x)),
				"an invertible pair is the pair of exactly one divisor",
				"the divisor of a function has the pair of the multiples of its inverse",
				"every degree is the degree of an invertible pair")
			pairsOfDivisors, pairsOfFunctions := classes[0], classes[1]
			picGroup := a.Have(
				"the classes of invertible pairs form an abelian group",
				"abelian_group_on(«geometricPic»)",
				By(geometric_curve.GeometricPicZeroGroup.Read(x)))
			classMap := a.Have(
				"the class map is a homomorphism of the invertible pairs onto the classes",
				"group_homomorphism(invertible_pair_group(«geometricRing», "+
					"        «geometricChart0», "+
					"        «geometricChart1», "+
					"        «geometricOverlap»), "+
					"    «geometricPic», "+
					"    «geometricClass») ∧ "+
					"image(«geometricClass», {N:prod(set(A), set(A)) | «geometricInvertible»(N)}) = "+
					"«geometricPic».carrier",
				ringG.RwRev(),
				By(
					overlapIn,
					biaffine,
					curve_degree.PairClassHomomorphism.Read(fieldG).At(chart0, chart1, overlap, t)))
			objects := a.Have(
				"the curve is an object of the site, where the divisors form a sheaf",
				"«geometricBase» ∈ «etaleSite».objects ∧ "+
					"module_site_sheaf(int_ring, "+
					"    «etaleSite», "+
					"    «etaleCovers», "+
					"    etale_divisors(«separableField»), "+
					"    «divisorPullback»)",
				By(
					curve_etale_site.CurveEtaleSite.Read(x),
					curve_etale_sheaves.MultiplicativeSheaves.Read(x).At(a.TermAs[Nat]("0"))))
			objectParts := a.Conjuncts(
				objects,
				"the curve is an object",
				"the divisors form a sheaf")
			presheaf := a.Unfolded(
				a.Unfolded(objectParts[1], site.ModuleSiteSheafDef),
				site.ModuleSitePresheafDef)
			moduleDivisors := a.Have(
				"so the divisors of the curve form a module over the integers",
				"module_on(int_ring, «baseDivisors»)",
				By(objectParts[0], presheaf))
			pairs := a.Have(
				"the pair of a divisor is invertible",
				Statement{
					Binders:    "∀D:(prod(set(A), set(A)) → int).",
					Hypotheses: []string{"D ∈ «baseDivisors».carrier"},
					Conclusion: "«geometricInvertible»(«geometricDivisorPair»(D))",
				},
				Derive(func(b *Argument) {
					D := b.FixAs[pairClassDivisor]("D")
					inside := b.Assume()
					b.Show(
						"a divisor of the curve has an invertible pair",
						By(
							overLine,
							fieldG,
							ringG,
							inside,
							members.At(D),
							curve_degree.DivisorLatticeInvertible.Read(fieldG).At(constants, chart0, chart1, overlap, t, D)))
				}))
			into := a.Have(
				"the class of the pair of a divisor is a class of invertible pairs",
				Statement{
					Binders:    "∀D:(prod(set(A), set(A)) → int).",
					Hypotheses: []string{"D ∈ «baseDivisors».carrier"},
					Conclusion: "«pairClass»(D) ∈ «geometricPic».carrier",
				},
				Derive(func(b *Argument) {
					D := b.FixAs[pairClassDivisor]("D")
					inside := b.Assume()
					b.Show(
						"the class map carries invertible pairs onto the classes",
						By(inside, pairs.At(D), classMap, set_basic.InImage))
				}))
			products := a.Have(
				"the class of the pair of a sum is the product of the classes",
				Statement{
					Binders:    "∀D E:(prod(set(A), set(A)) → int).",
					Hypotheses: []string{"D ∈ «baseDivisors».carrier", "E ∈ «baseDivisors».carrier"},
					Conclusion: "«pairClass»(«baseDivisors».add(D, E)) = " +
						"«geometricPic».mul(«pairClass»(D), «pairClass»(E))",
				},
				Derive(func(b *Argument) {
					D, E := b.FixAs[pairClassDivisor]("D"), b.FixAs[pairClassDivisor]("E")
					given := b.Assume()
					pd, pe :=
						b.TermAs[pairClassPoint]("«geometricDivisorPair»(D)"),
						b.TermAs[pairClassPoint]("«geometricDivisorPair»(E)")
					product := b.Have(
						"the pair of the sum is the product of the pairs",
						"«geometricDivisorPair»(«baseDivisors».add(D, E)) = "+
							"«geometricPairProduct»(«geometricDivisorPair»(D), «geometricDivisorPair»(E))",
						By(
							overLine,
							fieldG,
							ringG,
							given,
							sums.At(D, E),
							members.At(D),
							members.At(E),
							curve_degree.DivisorLatticeAdd.Read(fieldG).At(constants, chart0, chart1, overlap, t, D, E)))
					b.Show(
						"the class of a product of invertible pairs is the product of their classes",
						By(
							product,
							given,
							pairs.At(D),
							pairs.At(E),
							ringG,
							overlapIn,
							biaffine,
							curve_degree.CurvePicGroupDef.At(ringGeo, chart0, chart1, overlap),
							curve_degree.PairClassMul.Read(fieldG).At(chart0, chart1, overlap, t, pd, pe)))
				}))
			additive := a.Have(
				"so the class of the pair is a homomorphism of the additive group of the divisors",
				"group_homomorphism(module_additive_group(«baseDivisors»), «geometricPic», «pairClass»)",
				By(
					moduleDivisors,
					picGroup,
					into,
					products,
					module_record.ModuleAdditiveGroupFields.At(
						a.TermAs[module_record.ModuleOps[Int, pairClassDivisor]]("«baseDivisors»")),
					module.AddGroupOn.At(
						a.TermAs[module_record.RingOps[Int]]("int_ring"),
						a.TermAs[module_record.ModuleOps[Int, pairClassDivisor]]("«baseDivisors»")),
					abelian_group.GroupOn.At(a.TermAs[group.GroupOps[pairClassClass]]("«geometricPic»")),
					group_homomorphism.GroupHomomorphism.At(
						a.TermAs[group.GroupOps[pairClassDivisor]]("module_additive_group(«baseDivisors»)"),
						a.TermAs[group.GroupOps[pairClassClass]]("«geometricPic»"),
						a.TermAs[Fun[pairClassDivisor, pairClassClass]]("«pairClass»"))))
			linear := a.Have(
				"and, the scalars being the integers, a module homomorphism",
				"module_homomorphism(int_ring, «baseDivisors», group_integer_module(«geometricPic»), «pairClass»)",
				By(
					moduleDivisors,
					picGroup,
					additive,
					tate_module.AdditiveMapIntegerLinear.At(
						a.TermAs[module_record.ModuleOps[Int, pairClassDivisor]]("«baseDivisors»"),
						a.TermAs[group.GroupOps[pairClassClass]]("«geometricPic»"),
						a.TermAs[Fun[pairClassDivisor, pairClassClass]]("«pairClass»"))))
			reached := a.Have(
				"every class is the class of the pair of a divisor",
				Statement{
					Binders:    "∀C:set(prod(set(A), set(A))).",
					Hypotheses: []string{"C ∈ «geometricPic».carrier"},
					Conclusion: "∃D:(prod(set(A), set(A)) → int). D ∈ «baseDivisors».carrier ∧ «pairClass»(D) = C",
				},
				Derive(func(b *Argument) {
					b.FixAs[pairClassClass]("C")
					inPic := b.Assume()
					N, represented := b.ObtainAs[pairClassPoint](
						"choose an invertible pair in the class",
						"∃N:prod(set(A), set(A)). «geometricInvertible»(N) ∧ C = «geometricClass»(N)",
						By(inPic, classMap, set_basic.InImage))
					D, divisor := b.UnpackAs[pairClassDivisor](
						b.Have(
							"the pair is the pair of a divisor",
							"∃D:(prod(set(A), set(A)) → int). «geometricDivisor»(D) ∧ «geometricDivisorPair»(D) = N",
							By(represented, pairsOfDivisors.At(N))),
						"D")
					b.Take(D)
					b.Show(
						"a divisor of the object whose pair has the class C",
						By(divisor, represented, members.At(D)))
				}))
			trivial := a.Have(
				"the divisor of a nonzero function is a divisor with the trivial class",
				Statement{
					Binders:    "∀g:A.",
					Hypotheses: []string{"g ∈ etale_rational_units(«separableField», «geometricBase»).carrier"},
					Conclusion: "etale_divisor_map(«separableField», «geometricBase», g) ∈ «baseDivisors».carrier ∧ " +
						"«pairClass»(etale_divisor_map(«separableField», «geometricBase», g)) = " +
						"group_integer_module(«geometricPic»).zero",
				},
				Derive(func(b *Argument) {
					g := b.FixAs[A]("g")
					unit := b.Assume()
					function := b.Have(
						"g is a nonzero function of the geometric function field",
						"g ∈ «geometricField» ∧ g ≠ X.ambient.zero",
						BySets(unit, rational))
					divisor := b.Have(
						"its divisor on the curve is a divisor of degree zero with the trivial class",
						"«geometricDivisor»(«principalDivisor»(g)) ∧ "+
							"«geometricClass»(«geometricDivisorPair»(«principalDivisor»(g))) = "+
							"«geometricClass»(«geometricStructurePair»)",
						By(
							function,
							pairsOfFunctions.At(g),
							GroupPremises(geometric_curve.GeometricDivisorClassMap.Read(x)),
							curve_degree.CurvePicZeroGroupDef))
					b.Show(
						"so it is a divisor of the object with the class of the structure pair, the zero",
						Simp(Fwd(principal)),
						By(
							divisor,
							members.At(b.TermAs[pairClassDivisor]("«principalDivisor»(g)")),
							tate_module.GroupIntegerModuleDef))
				}))
			structureInvertible := a.Have(
				"the structure pair is invertible",
				"«geometricInvertible»(«geometricStructurePair»)",
				By(
					ringG,
					overlapIn,
					biaffine,
					invertible_lattice_pair.StructurePairInvertible.Read(fieldG).At(chart0, chart1, overlap, t)))
			only := a.Have(
				"a divisor with the trivial class is the divisor of a function",
				Statement{
					Binders: "∀D:(prod(set(A), set(A)) → int).",
					Hypotheses: []string{
						"D ∈ «baseDivisors».carrier",
						"«pairClass»(D) = group_integer_module(«geometricPic»).zero",
					},
					Conclusion: "∃g:A. " +
						"    g ∈ etale_rational_units(«separableField», «geometricBase»).carrier ∧ " +
						"    D = etale_divisor_map(«separableField», «geometricBase», g)",
				},
				Derive(func(b *Argument) {
					D := b.FixAs[pairClassDivisor]("D")
					given := b.Assume()
					pd := b.TermAs[pairClassPoint]("«geometricDivisorPair»(D)")
					z, multiple := b.ObtainAs[A](
						"its pair is a nonzero multiple of the structure pair",
						"∃z:A. "+
							"    z ∈ «geometricField» ∧ "+
							"    z ≠ X.ambient.zero ∧ "+
							"    «geometricDivisorPair»(D) = lattice_pair_scale(X.ambient.mul, z, «geometricStructurePair»)",
						By(
							given,
							pairs.At(D),
							structureInvertible,
							ringG,
							operations,
							overlapIn,
							biaffine,
							tate_module.GroupIntegerModuleDef,
							curve_degree.CurvePicGroupDef.At(ringGeo, chart0, chart1, overlap),
							curve_degree.PairClassEqIff.Read(fieldG).At(chart0, chart1, overlap, t, structure, pd)))
					f := b.TermAs[A]("X.ambient.inv(z)")
					function := b.Have(
						"its inverse is a nonzero function whose inverse is z",
						"X.ambient.inv(z) ∈ «geometricField» ∧ "+
							"X.ambient.inv(z) ≠ X.ambient.zero ∧ "+
							"X.ambient.inv(X.ambient.inv(z)) = z",
						By(
							multiple,
							operations,
							field.InvIn.Read(fieldG).AsFact().At(z),
							field.InvEqZeroOn.Read(fieldG).AsFact().At(z),
							field.InvInvOn.Read(fieldG).AsFact().At(z)))
					same := b.Have(
						"so D and the divisor of that function have one pair",
						"«geometricDivisor»(D) ∧ "+
							"«geometricDivisor»(«principalDivisor»(X.ambient.inv(z))) ∧ "+
							"«geometricDivisorPair»(«principalDivisor»(X.ambient.inv(z))) = «geometricDivisorPair»(D)",
						By(given, members.At(D), multiple, function, pairsOfFunctions.At(f)))
					unit := b.Have(
						"so its inverse is a rational unit",
						"X.ambient.inv(z) ∈ etale_rational_units(«separableField», «geometricBase»).carrier",
						BySets(function, rational))
					b.Take(f)
					b.Show(
						"and D is its divisor, a pair being the pair of only one divisor",
						Simp(Fwd(principal)),
						By(unit, same, pairs.At(D), given, pairsOfDivisors.At(pd)))
				}))
			a.Show(
				"so the class of the pair is a homomorphism onto, with the divisors of functions as its kernel",
				By(
					linear,
					into,
					reached,
					trivial,
					only,
					At(onto, a.Term("«baseDivisors».carrier"), a.Term("«geometricPic».carrier"), a.Term("«pairClass»")),
					At(
						kernel,
						a.Term("group_integer_module(«geometricPic»).zero"),
						a.Term("«baseDivisors».carrier"),
						a.Term("«pairClass»"),
						a.Term("etale_rational_units(«separableField», «geometricBase»).carrier"),
						a.Term("etale_divisor_map(«separableField», «geometricBase»)"))))
		})
	}),
})}
