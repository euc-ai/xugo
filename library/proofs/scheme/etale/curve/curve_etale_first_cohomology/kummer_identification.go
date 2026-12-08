// kummer_identification.go — the first cohomology of the n-th roots of unity
// on the geometric curve is the group of Kummer classes of level n: both map
// one-to-one onto the n-torsion of the Picard group, the first through the
// units and their isomorphism with the classes of pairs, the second by first
// components.

package curve_etale_first_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/kummer_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// kummerClass is a Kummer class of the geometric curve, a set of pairs of an
// invertible lattice pair and a function.
type kummerClass = Set[Prod[Prod[Set[A], Set[A]], A]]

// KummerIdentification — for n prime to the characteristic and Φ an
// isomorphism of the first cohomology of the units at the geometric curve with
// the classes of invertible pairs, the first cohomology of the n-th roots of
// unity is isomorphic to the Kummer classes of level n by a map whose first
// components are Φ of the induced class of units: Φ after the inclusion is
// one-to-one (RootsOfUnityFirstInclusion) onto Φ of the classes n kills
// (UnitsFirstPower), the n-torsion of the Picard group, which the first
// components carry the Kummer classes onto one-to-one (KummerPicSequence,
// GeometricKummerPic).
var KummerIdentification = kummerIdentificationThm{family.Add(registry.ProofEntry{
	Name: "KummerIdentification",
	Key:  "prop_b0ae9e9f6285205d",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀n:num. " +
			"∀Φ:(set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"                prod(num, " +
			"                    num → " +
			"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"                A)) → " +
			"        set(prod(set(A), set(A)))).",
		Hypotheses: []string{
			"«primeToCharacteristic»(n)",
			"module_isomorphism(int_ring, «unitsFirst», group_integer_module(«geometricPic»), Φ)",
		},
		Conclusion: "∃ψ:(set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"                prod(num, " +
			"                    num → " +
			"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"                A)) → " +
			"        set(prod(prod(set(A), set(A)), A))). " +
			"    module_isomorphism(int_ring, " +
			"        «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»), " +
			"        group_integer_module(«geometricKummer»(n)), " +
			"        ψ) ∧ " +
			"    (∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"                prod(num, " +
			"                    num → " +
			"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"                A)). " +
			"        γ ∈ " +
			"        «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier ⇒ " +
			"        image(fst, ψ(γ)) = Φ(«inclusionOnFirst»(γ)))",
	}, func(
		a *Argument,
		x Fact,
		n *Expr[Nat],
		Φ *Arrow[firstClass, pairClassClass],
		prime, iso Fact,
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
		rootsFirst := a.TermAs[ModuleOps[Int, firstClass]](
			"«firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»)")
		unitsFirst := a.TermAs[ModuleOps[Int, firstClass]]("«unitsFirst»")
		picModule := a.TermAs[ModuleOps[Int, pairClassClass]]("group_integer_module(«geometricPic»)")
		inclusion := a.TermAs[Fun[firstClass, firstClass]]("«inclusionOnFirst»")
		included := a.Conjuncts(
			GroupPremises(prime, RootsOfUnityFirstInclusion.Read(x).At(n)),
			"the inclusion induces a homomorphism",
			"which is one-to-one",
			"onto the classes the n-th power kills")
		units := a.Conjuncts(
			a.Unfolded(iso, module_homomorphism.ModuleIsomorphismDef),
			"Φ is a homomorphism",
			"which is one-to-one",
			"onto the classes of pairs")
		homomorphism := a.Have(
			"Φ after the induced map is a homomorphism",
			"module_homomorphism(int_ring, "+
				"    «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»), "+
				"    group_integer_module(«geometricPic»), "+
				"    Φ ∘ «inclusionOnFirst»)",
			By(
				included[0],
				units[0],
				module_homomorphism.HomCompose.At(
					a.TermAs[RingOps[Int]]("int_ring"),
					rootsFirst,
					unitsFirst,
					picModule,
					inclusion,
					Φ)))
		injective := a.Have(
			"and one-to-one",
			"injective_on( "+
				"    «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier, "+
				"    Φ ∘ «inclusionOnFirst»)",
			By(
				included[1],
				units[1],
				module_homomorphism.HomIn.Read(included[0]),
				functions.InjectiveOnCompose.At(
					Φ,
					inclusion,
					a.TermAs[Set[firstClass]](
						"«firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier"),
					a.TermAs[Set[firstClass]]("«unitsFirst».carrier"))))
		power := GroupPremises(prime, At(Read(UnitsFirstPower, x), n))
		killed := a.Have(
			"Φ carries the classes the n-th power kills, the classes "+
				"n kills, onto the classes n kills in the Picard group",
			"image(Φ, group_kernel(«unitsFirst».zero, «unitsFirst».carrier, «powerOnFirst»(n))) = "+
				"{y:set(prod(set(A), set(A))) | "+
				"    y ∈ group_integer_module(«geometricPic»).carrier ∧ "+
				"    group_integer_module(«geometricPic»).smul(int_of_num(n), y) = "+
				"    group_integer_module(«geometricPic»).zero}",
			By(
				iso,
				power,
				int_real_lift.IntegerRingCarrierUniversal,
				At(
					module_homomorphism.IsomorphismScalarKernel,
					a.Term("int_ring"),
					unitsFirst,
					picModule,
					Φ,
					a.Term("«powerOnFirst»(n)"),
					a.Term("int_of_num(n)"))))
		torsion := a.Have(
			"which is the n-torsion of the Picard group, n acting by the n-th power",
			"{y:set(prod(set(A), set(A))) | "+
				"    y ∈ group_integer_module(«geometricPic»).carrier ∧ "+
				"    group_integer_module(«geometricPic»).smul(int_of_num(n), y) = "+
				"    group_integer_module(«geometricPic»).zero} = "+
				"group_torsion(«geometricPic», n)",
			Simp(Fwd(tate_module.GroupIntegerModuleDef), Fwd(abelian_torsion.GroupTorsionDef)),
			By(int_embed.EmbedNonneg.At(n), int_embed.OfNumRetract.At(n)))
		image := a.Have(
			"so Φ after the induced map has the n-torsion of the Picard group as its image",
			"image(Φ ∘ «inclusionOnFirst», "+
				"    «firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier) = "+
				"group_torsion(«geometricPic», n)",
			By(
				included[2],
				killed,
				torsion,
				set_image.ImageCompose.At(
					Φ,
					inclusion,
					a.TermAs[Set[firstClass]](
						"«firstCohomology»(etale_roots_of_unity(«separableField», n), «geometricBase»).carrier"))))
		positive := a.Have(
			"n is positive, its multiple of one being nonzero",
			"0 < n",
			By(prime, comm_monoid.MonoidPowDef, nat_order.PosIffNonzero))
		geo := a.Conjuncts(
			GroupPremises(sub, curve, geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t)),
			"the geometric field is a subfield of M",
			"the geometric function field is a field",
			"over it the geometric curve lies over its line",
			"the overlap lies in the geometric field",
			"the overlap is biaffine")
		fieldG := geo[1]
		ringG := a.Have(
			"the ring of the geometric function field is the geometric ring",
			"field_ring(«geometricFunctionField») = «geometricRing»",
			By(field.RestrictFieldRing.At(
				a.TermAs[FieldOps[A]]("X.ambient"), a.TermAs[Set[A]]("«geometricField»"))))
		chart0, chart1, overlap :=
			a.TermAs[Set[A]]("«geometricChart0»"),
			a.TermAs[Set[A]]("«geometricChart1»"),
			a.TermAs[Set[A]]("«geometricOverlap»")
		kummer := a.Have(
			"first components carry the Kummer classes of level n one-to-one "+
				"onto the n-torsion of the Picard group, both abelian groups",
			"abelian_group_on(«geometricKummer»(n)) ∧ "+
				"abelian_group_on(«geometricPic») ∧ "+
				"group_homomorphism(«geometricKummer»(n), «geometricPic», image(fst)) ∧ "+
				"injective_on(«geometricKummer»(n).carrier, image(fst)) ∧ "+
				"image(image(fst), «geometricKummer»(n).carrier) = group_torsion(«geometricPic», n)",
			SplitConjAll(
				Case(
					"the Kummer classes of level n are an abelian group",
					By(
						geo[3],
						geo[4],
						ringG,
						kummer_pair.KummerClassGroup.Read(fieldG).At(chart0, chart1, overlap, t, n))),
				Case(
					"so are the classes of invertible pairs",
					By(geometric_curve.GeometricPicZeroGroup.Read(x))),
				Case(
					"first components are a homomorphism to them",
					By(
						geo[3],
						geo[4],
						ringG,
						kummer_pair.KummerPicSequence.Read(fieldG).At(chart0, chart1, overlap, t, n))),
				Case(
					"one-to-one on the Kummer classes, which they carry "+
						"isomorphically onto the n-torsion of degree zero",
					By(positive, kummer_pair.GeometricKummerPic.Read(x).At(n), group_homomorphism.GroupIsomorphismDef)),
				Case(
					"with the n-torsion of the Picard group as image",
					By(
						geo[3],
						geo[4],
						ringG,
						kummer_pair.KummerPicSequence.Read(fieldG).At(chart0, chart1, overlap, t, n)))))
		firstComponents := a.Have(
			"so first components are a one-to-one homomorphism of the integer modules with that image",
			"module_homomorphism(int_ring, "+
				"    group_integer_module(«geometricKummer»(n)), "+
				"    group_integer_module(«geometricPic»), "+
				"    image(fst)) ∧ "+
				"injective_on(group_integer_module(«geometricKummer»(n)).carrier, image(fst)) ∧ "+
				"image(image(fst), group_integer_module(«geometricKummer»(n)).carrier) = "+
				"group_torsion(«geometricPic», n)",
			By(
				kummer,
				tate_module.GroupIntegerModuleHom.At(
					a.TermAs[GroupOps[kummerClass]]("«geometricKummer»(n)"),
					a.TermAs[GroupOps[pairClassClass]]("«geometricPic»"),
					a.TermAs[Fun[kummerClass, pairClassClass]]("image(fst)")),
				tate_module.GroupIntegerModuleDef))
		a.Show(
			"the two one-to-one homomorphisms with one image induce the isomorphism",
			By(
				homomorphism,
				injective,
				image,
				firstComponents,
				functions.ComposeApply,
				At(
					module_homomorphism.CommonImageIsomorphism,
					a.Term("int_ring"),
					rootsFirst,
					a.Term("group_integer_module(«geometricKummer»(n))"),
					picModule,
					a.Term("Φ ∘ «inclusionOnFirst»"),
					a.TermAs[Fun[kummerClass, pairClassClass]]("image(fst)"))))
	}),
})}
