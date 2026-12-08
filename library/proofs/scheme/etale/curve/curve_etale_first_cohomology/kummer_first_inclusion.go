// kummer_first_inclusion.go — the first cohomology of the n-th roots of unity
// on the geometric curve embeds in that of the units, onto the classes the
// n-th power kills: the units over the curve are n-th powers, so the connecting
// map of the Kummer sequence vanishes there.

package curve_etale_first_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech_sequence"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricBaseUnitRoots — every unit over the geometric curve has an n-th
// root among them, n positive: the units over the curve are the nonzero
// closed constants (GeometricBaseUnits), an algebraically closed field
// (AlgebraicElementsClosed), where a nonzero element has a nonzero n-th root
// (NthRootInClosedField).
var GeometricBaseUnitRoots = geometricBaseUnitRootsThm{family.Add(registry.ProofEntry{
	Name: "GeometricBaseUnitRoots",
	Key:  "prop_e32c6ab13bf81edd",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀n:num. ∀u:A.",
		Hypotheses: []string{
			"0 < n",
			"u ∈ etale_units(«separableField», «geometricBase»).carrier",
		},
		Conclusion: "∃w:A. " +
			"    w ∈ etale_units(«separableField», «geometricBase»).carrier ∧ " +
			"    monoid_pow(X.ambient.mul, X.ambient.one, w, n) = u",
	}, func(
		a *Argument,
		x Fact,
		n *Expr[Nat],
		u *Expr[A],
		positive, unit Fact,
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
		closed := curveX.Closed
		sub := curveX.Subfield
		curve := curveX.Smooth
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
		fields := a.Conjuncts(
			a.Have(
				"k and the closed constants are subfields of M, the closed constants a field",
				"subfield(X.ambient, X.constants) ∧ "+
					"subfield(X.ambient, algebraic_elements(X.ambient, X.constants)) ∧ "+
					"field_on(restrict_field(X.ambient, algebraic_elements(X.ambient, X.constants)))",
				By(
					sub,
					curve,
					curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
					algebraic_element.AlgebraicElementsSubfield.Read(M).At(k),
					field.SubfieldFieldOn.Read(M).At(constants))),
			"k is a subfield",
			"so are the closed constants",
			"which form a field")
		closedConstants := a.Have(
			"the closed constants are an algebraically closed field",
			"algebraically_closed_field(restrict_field(X.ambient, algebraic_elements(X.ambient, X.constants)))",
			By(
				closed,
				fields[0],
				algebraic_closure.AlgebraicElementsClosed.Read(M).AsFact().At(k),
				algebraic_closure.AlgebraicallyClosedDef.At(
					a.TermAs[FieldOps[A]]("restrict_field(X.ambient, algebraic_elements(X.ambient, X.constants))")),
				field.RestrictFieldDef))
		units := a.Have(
			"the units over the curve are the nonzero closed constants",
			"etale_units(«separableField», «geometricBase»).carrier = "+
				"algebraic_elements(X.ambient, X.constants) ∖ {X.ambient.zero}",
			By(curve_etale_sheaves.GeometricBaseUnits.Read(x)))
		member := a.Have(
			"u is a nonzero closed constant",
			"u ∈ algebraic_elements(X.ambient, X.constants) ∧ u ≠ X.ambient.zero",
			By(units, unit, set_basic.InDiff, set_basic.InSing))
		root := a.Have(
			"which has a nonzero n-th root among the closed constants",
			"∃w:A. "+
				"    w ∈ algebraic_elements(X.ambient, X.constants) ∧ "+
				"    w ≠ X.ambient.zero ∧ "+
				"    monoid_pow(X.ambient.mul, X.ambient.one, w, n) = u",
			By(
				closedConstants,
				positive,
				member,
				algebraic_closure.NthRootInClosedField.Read(fields[2]).AsFact().At(u, n),
				field.RestrictFieldDef))
		a.Show(
			"a unit over the curve",
			By(root, units, set_basic.InDiff, set_basic.InSing))
	}),
})}

// RootsOfUnityFirstInclusion — for n prime to the characteristic, the map
// the inclusion of the n-th roots of unity in the units induces on first
// cohomology at the geometric curve is a one-to-one homomorphism onto the
// classes the n-th power kills: in the sequence of CechFirstSequence for the
// Kummer sequence (KummerSequenceExact) the connecting map vanishes on the
// units over the curve, every one of them an n-th power (GeometricBaseUnitRoots).
var RootsOfUnityFirstInclusion = rootsOfUnityFirstInclusionThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnityFirstInclusion",
	Key:  "prop_da7ee41ee59ac17e",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀n:num.",
		Hypotheses: []string{
			"«primeToCharacteristic»(n)",
		},
		Conclusion: "module_homomorphism(int_ring, " +
			"    «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»), " +
			"    «unitsFirst», " +
			"    «inclusionOnFirst») ∧ " +
			"injective_on( " +
			"    «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier, " +
			"    «inclusionOnFirst») ∧ " +
			"image(«inclusionOnFirst», " +
			"    «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier) = " +
			"group_kernel(«unitsFirst».zero, «unitsFirst».carrier, «powerOnFirst»(n))",
		Abbrev: Abbrev{
			// The connecting map of the Kummer sequence at the curve.
			{Name: "kummerConnecting", Text: "site_connecting_map(int_ring, " +
				"    «etaleSite», " +
				"    «etaleCovers», " +
				"    etale_roots_of_unity(«separableField», n), " +
				"    «pullback», " +
				"    etale_units(«separableField»), " +
				"    «pullback», " +
				"    etale_units(«separableField»), " +
				"    «pullback», " +
				"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u, " +
				"    «powerMap»(n), " +
				"    «geometricBase»)"},
		},
	}, func(
		a *Argument,
		curveFact Fact,
		n *Expr[Nat],
		prime Fact,
	) {
		site := a.Have(
			"the site is a coverage with the curve among its objects, and the Kummer sequence is exact",
			"coverage(«etaleSite», «etaleCovers») ∧ "+
				"«geometricBase» ∈ «etaleSite».objects ∧ "+
				"site_short_exact(int_ring, "+
				"    «etaleSite», "+
				"    «etaleCovers», "+
				"    etale_roots_of_unity(«separableField», n), "+
				"    «pullback», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    etale_units(«separableField»), "+
				"    «pullback», "+
				"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u, "+
				"    «powerMap»(n))",
			By(
				prime,
				curve_etale_site.CurveEtaleSite.Read(curveFact),
				cech_complex.DecomposableCoverageDef,
				curve_etale_sheaves.KummerSequenceExact.Read(curveFact).At(n)))
		sequence := a.Conjuncts(
			a.Have(
				"so the sequence of first cohomology at the curve is exact",
				"module_homomorphism(int_ring, "+
					"    «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»), "+
					"    «unitsFirst», "+
					"    «inclusionOnFirst») ∧ "+
					"exact_at(«firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).zero, "+
					"    etale_units(«separableField», «geometricBase»).carrier, "+
					"    etale_units(«separableField», «geometricBase»).carrier, "+
					"    «powerMap»(n, «geometricBase»), "+
					"    «kummerConnecting») ∧ "+
					"exact_at(«unitsFirst».zero, "+
					"    etale_units(«separableField», «geometricBase»).carrier, "+
					"    «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier, "+
					"    «kummerConnecting», "+
					"    «inclusionOnFirst») ∧ "+
					"exact_at(«unitsFirst».zero, "+
					"    «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier, "+
					"    «unitsFirst».carrier, "+
					"    «inclusionOnFirst», "+
					"    «powerOnFirst»(n))",
				By(
					site,
					At(
						first_cech_sequence.CechFirstSequence,
						a.Term("int_ring"),
						a.Term("«etaleSite»"),
						a.Term("«etaleCovers»"),
						a.Term("etale_roots_of_unity(«separableField», n)"),
						a.Term("«pullback»"),
						a.Term("etale_units(«separableField»)"),
						a.Term("«pullback»"),
						a.Term("etale_units(«separableField»)"),
						a.Term("«pullback»"),
						a.Term("λU:prod(set(A), prod(set(A), set(A))). λu:A. u"),
						a.Term("«powerMap»(n)"),
						a.Term("«geometricBase»")))),
			"the inclusion induces a homomorphism",
			"the connecting map kills the n-th powers",
			"the kernel of the induced map is the image of the connecting map",
			"its image is the kernel of the n-th power")
		positive := a.Have(
			"n is positive, its multiple of one being nonzero",
			"0 < n",
			By(prime, comm_monoid.MonoidPowDef, nat_order.PosIffNonzero))
		vanishing := a.Have(
			"the connecting map vanishes on the units over the curve, each an n-th power",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ etale_units(«separableField», «geometricBase»).carrier"},
				Conclusion: "«kummerConnecting»(x) = " +
					"«firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).zero",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				unit := b.Assume()
				w, root := b.ObtainAs[A](
					"x has an n-th root w among the units over the curve",
					"∃w:A. "+
						"    w ∈ etale_units(«separableField», «geometricBase»).carrier ∧ "+
						"    monoid_pow(X.ambient.mul, X.ambient.one, w, n) = x",
					By(positive, unit, GeometricBaseUnitRoots.Read(curveFact).At(n, x)))
				b.Show(
					"so x is the n-th power of a unit, which the connecting map kills",
					By(
						root,
						sequence[1],
						module_homomorphism.ExactComposeZero.At(
							b.TermAs[firstClass](
								"«firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).zero"),
							b.TermAs[Set[A]]("etale_units(«separableField», «geometricBase»).carrier"),
							b.TermAs[Set[A]]("etale_units(«separableField», «geometricBase»).carrier"),
							b.TermAs[Fun[A, A]]("«powerMap»(n, «geometricBase»)"),
							b.TermAs[Fun[A, firstClass]]("«kummerConnecting»"),
							w)))
			}))
		injective := a.Have(
			"so the induced map is one-to-one",
			"injective_on( "+
				"    «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier, "+
				"    «inclusionOnFirst»)",
			By(
				vanishing,
				sequence[0],
				sequence[2],
				At(
					module_homomorphism.ExactAfterZeroInjective,
					a.Term("int_ring"),
					a.Term("«firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»)"),
					a.Term("«unitsFirst»"),
					a.Term("etale_units(«separableField», «geometricBase»).carrier"),
					a.Term("«kummerConnecting»"),
					a.Term("«inclusionOnFirst»"))))
		a.Show(
			"a one-to-one homomorphism onto the kernel of the n-th power",
			By(
				sequence[0],
				injective,
				sequence[3],
				module_homomorphism.ExactAtDef.At(
					a.TermAs[firstClass]("«unitsFirst».zero"),
					a.TermAs[Set[firstClass]](
						"«firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier"),
					a.TermAs[Set[firstClass]]("«unitsFirst».carrier"),
					a.TermAs[Fun[firstClass, firstClass]]("«inclusionOnFirst»"),
					a.TermAs[Fun[firstClass, firstClass]]("«powerOnFirst»(n)"))))
	}),
})}

// firstTuple is a tuple of morphisms of the étale site indexed by a degree,
// what a Čech cochain is evaluated at; firstClass a first Čech class of a sheaf
// of functions, a set of pairs of a covering family and a cochain.
type (
	firstTuple = Prod[Nat, Fun[Nat, Prod[siteArrow, siteArrow]]]
	firstClass = Set[Prod[Set[siteArrow], Fun[firstTuple, A]]]
)
