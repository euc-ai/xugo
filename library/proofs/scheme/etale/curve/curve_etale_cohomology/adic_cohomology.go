// adic_cohomology.go — the cohomology of the geometric curve with
// coefficients the ℓ-power roots of unity in degrees zero and two: cyclic at
// every finite level, the Frobenius acting by the number of constants and
// trivially, and free of rank one over the ℓ-adic integers in the limit.

package curve_etale_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_tate_module"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_first_cohomology"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// adicClass a point of an ℓ-adic limit of Godement cohomology modules: a
// class at every level.
type adicClass = Fun[Nat, godementClass]

// CurveAdicCohomology — For a prime ℓ other than the characteristic, the
// cohomology of the geometric curve with coefficients the ℓ^r-th roots of
// unity is cyclic of order ℓ^r in degrees zero and two; the Frobenius
// multiplies by the number of constants in degree zero and is the identity in
// degree two; and the ℓ-adic limits in those degrees are free of rank one.
// Degree zero is the roots of unity among the constants, on which the
// Frobenius is the power by the number of constants; degree two is the classes
// modulo ℓ^r-th powers, cyclic through the degree with the Frobenius fixing
// each coset (EtaleCohomologyOfRootsOfUnity, PicModuloPrimePowers). The ℓ-th
// power maps each level onto the one below: on sections because the constants
// have ℓ-th roots, in degree two because the third cohomology of the ℓ-th
// roots of unity vanishes. So both towers have free limits of rank one
// (CyclicTowerLimit), and the Frobenius acts on them level by level, the
// number of constants acting on a level killed by ℓ^j as its residue.
var CurveAdicCohomology = curveAdicCohomologyThm{family.Add(registry.ProofEntry{
	Name: "CurveAdicCohomology",
	Key:  "prop_48b15f3fd3ae4fcb",
	Build: family.Sections(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"¬(l ∣ card(X.constants))",
		},
		Conclusion: "(∀r:num. " +
			"    group_isomorphic(module_additive_group(«cohomology»(«roots»(l, r), 0)), " +
			"        cyclic_power_group(l ^ r, 1)) ∧ " +
			"    group_isomorphic(module_additive_group(«cohomology»(«roots»(l, r), 2)), " +
			"        cyclic_power_group(l ^ r, 1)) ∧ " +
			"    (∀p:permutation(A). " +
			"    ∀κ:set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). " +
			"        «frobeniusExtends»(p) ⇒ " +
			"        (κ ∈ «cohomology»(«roots»(l, r), 0).carrier ⇒ " +
			"            «transportOnCohomology»(p, «roots»(l, r), 0, κ) = " +
			"            «cohomology»(«roots»(l, r), 0).smul(int_of_num(card(X.constants)), κ)) ∧ " +
			"        (κ ∈ «cohomology»(«roots»(l, r), 2).carrier ⇒ " +
			"            «transportOnCohomology»(p, «roots»(l, r), 2, κ) = κ))) ∧ " +
			"(∃e:(num → " +
			"        num → " +
			"        set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). " +
			"    indexed_module_basis(adic_integer_ring(l), «adicCohomology»(l, 0), 1, e)) ∧ " +
			"(∃e:(num → " +
			"        num → " +
			"        set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). " +
			"    indexed_module_basis(adic_integer_ring(l), «adicCohomology»(l, 2), 1, e)) ∧ " +
			"(∀p:permutation(A). " +
			"∀s:(num → " +
			"        set(num → " +
			"            set(prod(num, num → prod(set(A), A → A)) → " +
			"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). " +
			"    «frobeniusExtends»(p) ⇒ " +
			"    (s ∈ «adicCohomology»(l, 0).carrier ⇒ " +
			"        «transportOnAdicCohomology»(p, l, 0, s) = " +
			"        «adicCohomology»(l, 0).smul( " +
			"            integer_map(adic_integer_ring(l), int_of_num(card(X.constants))), s)) ∧ " +
			"    (s ∈ «adicCohomology»(l, 2).carrier ⇒ «transportOnAdicCohomology»(p, l, 2, s) = s))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The zeroth cohomology of the n-th roots of unity is their sections over the curve, each
		// section s sent to the class of the cochain it augments to (GodementZeroSections).
		zeroSections := ctx.Lemma(Statement{
			Binders: "∀X:geometric_curve_on(A). ∀n:num.",
			Conclusion: "module_isomorphism(int_ring, " +
				"    etale_roots_of_unity(«separableField», n, «geometricBase»), " +
				"    «cohomology»(etale_roots_of_unity(«separableField», n), 0), " +
				"    «sectionClass»(etale_roots_of_unity(«separableField», n)))",
		}, func(a *Argument, x Fact, n *Expr[Nat]) {
			a.Show(
				"the roots of unity form a sheaf on a site with conservative points, "+
					"whose sections over the curve are its zeroth Godement cohomology",
				By(
					curve_etale_site.EtaleSiteCoverage.Read(x),
					curve_etale_site.CurveEtaleSite.Read(x),
					curve_etale_site.EtalePlacesConservative.Read(x),
					curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(n),
					At(
						sheaf_cohomology.GodementZeroSections,
						a.Term("int_ring"),
						a.Term("«etaleSite»"),
						a.Term("«etaleCovers»"),
						a.Term("«places»"),
						a.Term("«placeLifts»"),
						a.Term("«liftImage»"),
						a.Term("etale_roots_of_unity(«separableField», n)"),
						a.Term("«pullback»"),
						a.Term("«geometricBase»")),
					sheaf_cohomology.SheafCohomologyDef))
		})

		// For n prime to the characteristic, the zeroth cohomology of the n-th roots of unity is
		// cyclic of order n, as their sections over the curve are (EtaleCohomologyOfRootsOfUnity).
		zeroCyclic := ctx.Lemma(Statement{
			Binders: "∀X:geometric_curve_on(A). ∀n:num.",
			Hypotheses: []string{
				"«primeToCharacteristic»(n)",
			},
			Conclusion: "group_isomorphic( " +
				"    module_additive_group(«cohomology»(etale_roots_of_unity(«separableField», n), 0)), " +
				"    cyclic_power_group(n, 1))",
		}, func(a *Argument, x Fact, n *Expr[Nat], char Fact) {
			roots := a.Conjuncts(
				GroupPremises(char, EtaleCohomologyOfRootsOfUnity.Read(x).At(n)),
				"the sections over the curve are the n-th roots of unity among the algebraic constants",
				"they form a cyclic group of order n",
				"the second cohomology is the classes modulo n-th powers",
				"the cohomology vanishes above degree two")
			sections := a.TermAs[GroupOps[A]](
				"module_additive_group(etale_roots_of_unity(«separableField», n, «geometricBase»))")
			zero := a.TermAs[GroupOps[godementClass]](
				"module_additive_group(«cohomology»(etale_roots_of_unity(«separableField», n), 0))")
			cyclic := a.TermAs[GroupOps[Fun[Nat, Nat]]]("cyclic_power_group(n, 1)")
			groups := a.Have(
				"the additive groups of the sections and of the zeroth cohomology are isomorphic",
				"group_isomorphic( "+
					"    module_additive_group(etale_roots_of_unity(«separableField», n, «geometricBase»)), "+
					"    module_additive_group(«cohomology»(etale_roots_of_unity(«separableField», n), 0)))",
				By(
					Read(zeroSections, x).At(n),
					module_homomorphism.IsomorphismAdditiveGroups,
					group_isomorphism.GroupIsomorphicDef.At(sections, zero)))
			a.Show(
				"so the zeroth cohomology is cyclic of order n",
				By(
					groups,
					roots[1],
					group_isomorphism.IsomorphicSym.At(sections, zero),
					group_isomorphism.IsomorphicTrans.At(zero, sections, cyclic)))
		})

		// An extension p of the Frobenius acts on the zeroth cohomology of the n-th roots of unity as
		// multiplication by the number q of constants: a class is the class of a section s, a root of
		// unity among the algebraic constants; p keeps the two charts (FrobeniusExtensionKeepsCharts), so
		// the transport carries it to the class of p(s) (ChartAutomorphismGodementTransport), p is the
		// Frobenius on the constants, so p(s) = s^q
		// (GeometricFrobenius), and s^q is q times s in the module of roots of unity.
		zeroFrobenius := ctx.Lemma(Statement{
			Binders: "∀X:geometric_curve_on(A). " +
				"∀n:num. " +
				"∀p:permutation(A). " +
				"∀κ:set(num → " +
				"        set(prod(num, num → prod(set(A), A → A)) → " +
				"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
			Hypotheses: []string{
				"«primeToCharacteristic»(n)",
				"«frobeniusExtends»(p)",
				"κ ∈ «cohomology»(etale_roots_of_unity(«separableField», n), 0).carrier",
			},
			Conclusion: "«transportOnCohomology»(p, etale_roots_of_unity(«separableField», n), 0, κ) = " +
				"«cohomology»(etale_roots_of_unity(«separableField», n), 0).smul(int_of_num(card(X.constants)), κ)",
		}, func(
			a *Argument,
			x Fact,
			n *Expr[Nat],
			p *Expr[symmetric_group.Permutation[A]],
			κ *Expr[godementClass],
			char, extends, class Fact,
		) {
			sections := Read(zeroSections, x).At(n)
			isomorphism := At(
				module_homomorphism.ModuleIsomorphismDef,
				a.Term("int_ring"),
				a.Term("etale_roots_of_unity(«separableField», n, «geometricBase»)"),
				a.Term("«cohomology»(etale_roots_of_unity(«separableField», n), 0)"),
				a.Term("«sectionClass»(etale_roots_of_unity(«separableField», n))"))
			onto := a.Have(
				"the classes of the sections fill the zeroth cohomology",
				"image(«sectionClass»(etale_roots_of_unity(«separableField», n)), "+
					"    etale_roots_of_unity(«separableField», n, «geometricBase»).carrier) = "+
					"«cohomology»(etale_roots_of_unity(«separableField», n), 0).carrier",
				By(sections, isomorphism))
			s, section := a.ObtainAs[A](
				"κ is the class of a section s over the curve",
				"∃s:A. "+
					"    s ∈ etale_roots_of_unity(«separableField», n, «geometricBase»).carrier ∧ "+
					"    κ = «sectionClass»(etale_roots_of_unity(«separableField», n), s)",
				By(
					onto,
					class,
					At(
						set_basic.InImage,
						a.Term("«sectionClass»(etale_roots_of_unity(«separableField», n))"),
						a.Term("etale_roots_of_unity(«separableField», n, «geometricBase»).carrier"),
						κ)))
			sectionParts := a.Conjuncts(
				section,
				"s is a section over the curve",
				"κ is its class")
			automorphism := a.Conjuncts(
				extends,
				"p is an automorphism of the separable closure",
				"which is the Frobenius on the geometric function field")
			chart := a.Simplified(
				GroupPremises(extends, curve_etale_sheaves.FrobeniusExtensionKeepsCharts.Read(x).At(p)))
			sheaf := a.TermAs[Fun[siteObject, ModuleOps[Int, A]]](
				"etale_roots_of_unity(«separableField», n)")
			transports := a.Have(
				"p transports the n-th roots of unity to themselves",
				"site_transport(int_ring, "+
					"    «etaleSite», "+
					"    «etaleCovers», "+
					"    etale_roots_of_unity(«separableField», n), "+
					"    «pullback», "+
					"    «etaleSite», "+
					"    «etaleCovers», "+
					"    etale_roots_of_unity(«separableField», n), "+
					"    «pullback», "+
					"    «transport»(p), "+
					"    λU:prod(set(A), prod(set(A), set(A))). permutation_map(p))",
				By(chart, curve_etale_sheaves.ChartAutomorphismRootsOfUnityTransport.Read(x).At(p, n)))
			transport := a.Conjuncts(
				GroupPremises(
					curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(n),
					chart,
					transports,
					ChartAutomorphismGodementTransport.Read(x).At(sheaf, p)),
				"the transport of the roots of unity is a cochain map of their complex at the curve",
				"an automorphism of their cohomology in every degree",
				"sending the class of a section to the class of its image",
				"commuting with the comparison with Čech cohomology",
				"and with the maps of sheaves p respects")
			transported := a.Have(
				"the transport carries the class of s to the class of p(s)",
				"«transportOnCohomology»(p, "+
					"    etale_roots_of_unity(«separableField», n), "+
					"    0, "+
					"    «sectionClass»(etale_roots_of_unity(«separableField», n), s)) = "+
					"«sectionClass»(etale_roots_of_unity(«separableField», n), permutation_map(p, s))",
				By(sectionParts[0], transport[2].At(s)))
			line := geometric_curve.ReadGeometricOverLine(a, x)
			constantsIn := a.Have(
				"the algebraic constants are a subfield of the geometric function field, so lie in it",
				"algebraic_elements(X.ambient, X.constants) ⊆ «geometricField»",
				By(
					a.Unfolded(line.OverLine, algebraic_curve.CurveOverLineDef),
					field.SubfieldSubset,
					field.RestrictFieldDef))
			roots := a.Conjuncts(
				GroupPremises(char, EtaleCohomologyOfRootsOfUnity.Read(x).At(n)),
				"the sections over the curve are the n-th roots of unity among the algebraic constants",
				"they form a cyclic group of order n",
				"the second cohomology is the classes modulo n-th powers",
				"the cohomology vanishes above degree two")
			constant := a.Have(
				"s is an algebraic constant",
				"s ∈ algebraic_elements(X.ambient, X.constants)",
				BySets(sectionParts[0], roots[0]))
			inField := a.Have(
				"so s lies in the geometric function field",
				"s ∈ «geometricField»",
				BySets(constant, constantsIn))
			frobenius := a.Have(
				"on it p is the Frobenius, the power by the number of constants",
				"permutation_map(p, s) = monoid_pow(X.ambient.mul, X.ambient.one, s, card(X.constants))",
				By(automorphism[1], inField, constant, geometric_curve.GeometricFrobenius.Read(x)))
			power := a.Have(
				"among the roots of unity that power is the integer multiple by the number of constants",
				"monoid_pow(X.ambient.mul, X.ambient.one, s, card(X.constants)) = "+
					"etale_roots_of_unity(«separableField», n, «geometricBase»).smul(int_of_num(card(X.constants)), s)",
				Simp(
					Fwd(curve_etale_sheaves.EtaleRootsOfUnityDef),
					Fwd(module_record.RestrictModuleDef),
					Fwd(curve_etale_sheaves.EtaleUnitsDef),
					Fwd(tate_module.GroupIntegerModuleDef),
					Fwd(group.RestrictGroupDef),
					Fwd(field.FieldUnitsDef),
					Fwd(field.RestrictFieldDef)),
				By(
					Normalized,
					int_embed.EmbedNonneg.At(a.TermAs[Nat]("card(X.constants)")),
					int_embed.OfNumRetract.At(a.TermAs[Nat]("card(X.constants)"))))
			linear := a.Have(
				"the class of a multiple of s is that multiple of its class",
				"«sectionClass»(etale_roots_of_unity(«separableField», n), "+
					"    etale_roots_of_unity(«separableField», n, «geometricBase»).smul( "+
					"        int_of_num(card(X.constants)), s)) = "+
					"«cohomology»(etale_roots_of_unity(«separableField», n), 0).smul(int_of_num(card(X.constants)), "+
					"    «sectionClass»(etale_roots_of_unity(«separableField», n), s))",
				By(
					sections,
					sectionParts[0],
					isomorphism,
					module_homomorphism.HomSmul,
					int_ring.IntegerRingCarrierUniversal))
			a.Show(
				"so the transport multiplies κ by the number of constants",
				By(sectionParts[1], transported, frobenius, power, linear))
		})

		// For ℓ prime and not dividing the number of constants, the second cohomology of the ℓ^r-th
		// roots of unity is cyclic of order ℓ^r and fixed by every extension of the Frobenius: it is
		// the classes modulo ℓ^r-th powers by ψ, on which the Frobenius acts as on cosets
		// (EtaleCohomologyOfRootsOfUnity), and that quotient is cyclic of order ℓ^r with every coset
		// fixed by the Frobenius (PicModuloPrimePowers); the transport is an automorphism of the
		// second cohomology, an extension keeping the two charts (FrobeniusExtensionKeepsCharts,
		// rootsTransportIsomorphism), so ψ being one-to-one it fixes every class.
		secondCohomology := ctx.Lemma(Statement{
			Binders: "∀X:geometric_curve_on(A). ∀l r:num.",
			Hypotheses: []string{
				"nat_prime(l)",
				"¬(l ∣ card(X.constants))",
			},
			Conclusion: "group_isomorphic(module_additive_group(«second»), cyclic_power_group(l ^ r, 1)) ∧ " +
				"(∀p:permutation(A). " +
				"∀κ:set(num → " +
				"        set(prod(num, num → prod(set(A), A → A)) → " +
				"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). " +
				"    «frobeniusExtends»(p) ∧ κ ∈ «second».carrier ⇒ " +
				"    «transportOnCohomology»(p, etale_roots_of_unity(«separableField», l ^ r), 2, κ) = κ)",
			Abbrev: Abbrev{
				// The second cohomology of the ℓ^r-th roots of unity.
				{Name: "second", Text: "«cohomology»(etale_roots_of_unity(«separableField», l ^ r), 2)"},
				// The classes of invertible pairs modulo ℓ^r-th powers.
				{Name: "picQuotient", Text: "quotient_group(«geometricPic», " +
					"    {monoid_pow(«geometricPic».mul, «geometricPic».one, C, l ^ r) | " +
					"        C:set(prod(set(A), set(A))) | " +
					"        C ∈ «geometricPic».carrier})"},
			},
		}, func(a *Argument, x Fact, l, r *Expr[Nat], prime Fact) {
			level := a.TermAs[Nat]("l ^ r")
			char := a.Have(
				"ℓ^r is prime to the characteristic",
				"«primeToCharacteristic»(l ^ r)",
				By(prime, curve_etale_first_cohomology.PrimePowerPrimeToCharacteristic.Read(x).At(l, r)))
			roots := a.Conjuncts(
				GroupPremises(char, EtaleCohomologyOfRootsOfUnity.Read(x).At(level)),
				"the sections over the curve are the ℓ^r-th roots of unity among the algebraic constants",
				"they form a cyclic group of order ℓ^r",
				"the second cohomology is the classes modulo ℓ^r-th powers",
				"the cohomology vanishes above degree two")
			ψ, classes := a.UnpackAs[Fun[godementClass, Set[pairClassClass]]](roots[2], "ψ")
			psi := a.Conjuncts(
				classes,
				"ψ is an isomorphism of the second cohomology with the classes modulo ℓ^r-th powers",
				"which carries the transport along an extension of the Frobenius to the Frobenius on cosets")
			pic := a.Conjuncts(
				GroupPremises(prime, curve_tate_module.PicModuloPrimePowers.Read(x).At(l, r)),
				"a class is an ℓ^r-th power exactly when ℓ^r divides its degree",
				"the quotient by the ℓ^r-th powers is cyclic of order ℓ^r",
				"and the Frobenius fixes each coset")
			groups := a.Have(
				"so ψ is an isomorphism of the additive group of the second cohomology with the quotient",
				"group_isomorphism(module_additive_group(«second»), «picQuotient», ψ)",
				By(
					psi[0],
					At(tate_module.IntegerModuleIsomorphismGroups, a.Term("«second»"), a.Term("«picQuotient»"), ψ)))
			second := a.TermAs[GroupOps[godementClass]]("module_additive_group(«second»)")
			quotient := a.TermAs[GroupOps[Set[pairClassClass]]]("«picQuotient»")
			cyclic := a.Have(
				"the second cohomology is cyclic of order ℓ^r",
				"group_isomorphic(module_additive_group(«second»), cyclic_power_group(l ^ r, 1))",
				By(
					groups,
					pic[1],
					group_isomorphism.IsomorphicTrans.At(
						second, quotient, a.TermAs[GroupOps[Fun[Nat, Nat]]]("cyclic_power_group(l ^ r, 1)")),
					group_isomorphism.GroupIsomorphicDef.At(second, quotient)))
			fixed := a.Have(
				"an extension of the Frobenius fixes every class",
				"∀p:permutation(A). "+
					"∀κ:set(num → "+
					"        set(prod(num, num → prod(set(A), A → A)) → "+
					"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). "+
					"    «frobeniusExtends»(p) ⇒ "+
					"    κ ∈ «second».carrier ⇒ "+
					"    «transportOnCohomology»(p, etale_roots_of_unity(«separableField», l ^ r), 2, κ) = κ",
				Derive(func(b *Argument) {
					p := b.FixAs[symmetric_group.Permutation[A]]("p")
					κ := b.FixAs[godementClass]("κ")
					extends := b.Assume()
					class := b.Assume()
					automorphic := b.Have(
						"the transport is an automorphism of the second cohomology",
						"module_isomorphism(int_ring, "+
							"    «second», "+
							"    «second», "+
							"    «transportOnCohomology»(p, etale_roots_of_unity(«separableField», l ^ r), 2))",
						By(
							extends,
							curve_etale_sheaves.FrobeniusExtensionKeepsCharts.Read(x).At(p),
							rootsTransportIsomorphism.Read(x).At(level, p, b.TermAs[Nat]("2"))))
					stays := b.Have(
						"so the transported class is a class",
						"«transportOnCohomology»(p, etale_roots_of_unity(«separableField», l ^ r), 2, κ) ∈ "+
							"«second».carrier",
						By(class, automorphic, module_homomorphism.ModuleIsomorphismDef, module_homomorphism.HomIn))
					image := b.Have(
						"ψ(κ) is a coset of the ℓ^r-th powers",
						"ψ(κ) ∈ «picQuotient».carrier",
						By(
							class,
							groups,
							group_homomorphism.IsomorphismHomomorphism.At(second, quotient, ψ),
							group_homomorphism.MapIn.At(second, quotient, ψ, κ),
							module_record.ModuleAdditiveGroupFields.At(b.TermAs[ModuleOps[Int, godementClass]]("«second»"))))
					same := b.Have(
						"ψ carries the transported class to the coset of ψ(κ) under the Frobenius, which is ψ(κ)",
						"ψ(«transportOnCohomology»(p, etale_roots_of_unity(«separableField», l ^ r), 2, κ)) = ψ(κ)",
						By(extends, class, image, psi[1].At(p, κ), pic[2]))
					injective := b.Have(
						"ψ is one-to-one on the second cohomology",
						"injective_on(«second».carrier, ψ)",
						By(
							psi[0],
							At(
								module_homomorphism.ModuleIsomorphismDef,
								b.Term("int_ring"),
								b.Term("«second»"),
								b.Term("group_integer_module(«picQuotient»)"),
								ψ)))
					b.Show(
						"so the transport fixes κ",
						By(
							same,
							injective,
							class,
							stays,
							functions.InjectiveOnDef.At(b.TermAs[Set[godementClass]]("«second».carrier"), ψ)))
				}))
			a.Show(
				"so the second cohomology is cyclic and fixed by every extension of the Frobenius",
				By(cyclic, fixed))
		})

		// For ℓ prime to the characteristic, the ℓ-th power maps the zeroth cohomology of the
		// ℓ^(j+1)-th roots of unity onto that of the ℓ^j-th: on sections it is the ℓ-th power of
		// roots of unity, which is onto because the units over the curve, the nonzero algebraic
		// constants, have ℓ-th roots (GeometricBaseUnitRoots), and the classes of sections commute
		// with it (GodementZeroSectionsNaturality).
		zeroOnto := ctx.Lemma(Statement{
			Binders: "∀X:geometric_curve_on(A). ∀l j:num.",
			Hypotheses: []string{
				"«primeToCharacteristic»(l)",
			},
			Conclusion: "image(«godementStep»(l, 0, j), «cohomology»(«roots»(l, j + 1), 0).carrier) = " +
				"«cohomology»(«roots»(l, j), 0).carrier",
		}, func(a *Argument, x Fact, l, j *Expr[Nat], char Fact) {
			lower, upper := a.TermAs[Nat]("l ^ j"), a.TermAs[Nat]("l ^ (j + 1)")
			level := a.Have(
				"the next level is ℓ times this one",
				"l ^ (j + 1) = l * l ^ j",
				By(Normalized, At(nat_arith.NatPow, l, j), nat_arith.Add1.At(j)))
			positive := a.Have(
				"ℓ is not zero, its numeral not being zero",
				"0 < l",
				By(char, comm_monoid.MonoidPowDef, nat_order.PosIffNonzero.At(l)))
			coverage := a.Have(
				"the étale site is a coverage with the curve among its objects",
				"coverage(«etaleSite», «etaleCovers») ∧ «geometricBase» ∈ «etaleSite».objects",
				By(curve_etale_site.EtaleSiteCoverage.Read(x), curve_etale_site.CurveEtaleSite.Read(x)))
			units := a.Have(
				"the units over the curve form a module",
				"module_on(int_ring, etale_units(«separableField», «geometricBase»))",
				By(
					coverage,
					site.ModulePresheafModule.Read(
						site.ModuleSheafPresheaf.Read(curve_etale_sheaves.UnitsSheaf.Read(x))).AsFact().At(
						a.TermAs[siteObject]("«geometricBase»"))))
			into := a.Have(
				"the ℓ-th power of an ℓ^(j+1)-th root of unity is an ℓ^j-th root of unity",
				Statement{
					Binders: "∀u:A.",
					Hypotheses: []string{
						"u ∈ «roots»(l, j + 1)(«geometricBase»).carrier",
					},
					Conclusion: "monoid_pow(X.ambient.mul, X.ambient.one, u, l) ∈ " +
						"«roots»(l, j)(«geometricBase»).carrier",
				},
				Derive(func(c *Argument) {
					u := c.FixAs[A]("u")
					root := c.Assume()
					c.Show(
						"its power to ℓ·ℓ^j is one",
						By(
							level,
							units,
							root,
							curve_etale_first_cohomology.RootsOfUnityPowerIn.At(
								c.TermAs[FieldOps[A]]("«separableField»"),
								c.TermAs[siteObject]("«geometricBase»"),
								lower,
								l,
								u),
							field.RestrictFieldDef))
				}))
			onto := a.Have(
				"every ℓ^j-th root of unity is the ℓ-th power of an ℓ^(j+1)-th one",
				Statement{
					Binders: "∀v:A.",
					Hypotheses: []string{
						"v ∈ «roots»(l, j)(«geometricBase»).carrier",
					},
					Conclusion: "∃u:A. " +
						"    u ∈ «roots»(l, j + 1)(«geometricBase»).carrier ∧ " +
						"    monoid_pow(X.ambient.mul, X.ambient.one, u, l) = v",
				},
				Derive(func(c *Argument) {
					v := c.FixAs[A]("v")
					root := c.Assume()
					unit := c.Have(
						"v is a unit over the curve",
						"v ∈ etale_units(«separableField», «geometricBase»).carrier",
						BySets(root))
					w, lth := c.ObtainAs[A](
						"which has an ℓ-th root w among the units over the curve",
						"∃w:A. "+
							"    w ∈ etale_units(«separableField», «geometricBase»).carrier ∧ "+
							"    monoid_pow(X.ambient.mul, X.ambient.one, w, l) = v",
						By(positive, unit, curve_etale_first_cohomology.GeometricBaseUnitRoots.Read(x).At(l, v)))
					c.Take(w)
					c.Show(
						"w is an ℓ^(j+1)-th root of unity, its ℓ-th power being an ℓ^j-th one",
						By(
							level,
							units,
							root,
							lth,
							RootsOfUnityRootIn.At(
								c.TermAs[FieldOps[A]]("«separableField»"),
								c.TermAs[siteObject]("«geometricBase»"),
								lower,
								l,
								w),
							field.RestrictFieldDef))
				}))
			powers := a.Have(
				"so the ℓ-th power maps the ℓ^(j+1)-th roots of unity onto the ℓ^j-th",
				"image(λu:A. monoid_pow(X.ambient.mul, X.ambient.one, u, l), "+
					"    «roots»(l, j + 1)(«geometricBase»).carrier) = "+
					"«roots»(l, j)(«geometricBase»).carrier",
				BySets(onto, into))
			sheafMap := a.Have(
				"the ℓ-th power is a map of sheaves from the ℓ^(j+1)-th roots of unity to the ℓ^j-th",
				"site_sheaf_map(int_ring, "+
					"    «etaleSite», "+
					"    «roots»(l, j + 1), "+
					"    «pullback», "+
					"    «roots»(l, j), "+
					"    «pullback», "+
					"    «powerMap»(l))",
				By(level, curve_etale_first_cohomology.RootsOfUnityPowerSheafMap.Read(x).At(lower, l)))
			natural := a.Have(
				"the classes of sections commute with it",
				Statement{
					Binders: "∀u:A.",
					Hypotheses: []string{
						"u ∈ «roots»(l, j + 1)(«geometricBase»).carrier",
					},
					Conclusion: "«godementStep»(l, 0, j, «sectionClass»(«roots»(l, j + 1), u)) = " +
						"«sectionClass»(«roots»(l, j), monoid_pow(X.ambient.mul, X.ambient.one, u, l))",
				},
				Derive(func(c *Argument) {
					u := c.FixAs[A]("u")
					root := c.Assume()
					c.Show(
						"the zeroth cohomology is natural in maps of sheaves",
						By(
							coverage,
							root,
							sheafMap,
							curve_etale_site.EtalePlacesConservative.Read(x),
							curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(upper),
							curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(lower),
							At(
								sheaf_cohomology.GodementZeroSectionsNaturality,
								c.Term("int_ring"),
								c.Term("«etaleSite»"),
								c.Term("«etaleCovers»"),
								c.Term("«places»"),
								c.Term("«placeLifts»"),
								c.Term("«liftImage»"),
								c.Term("«roots»(l, j + 1)"),
								c.Term("«pullback»"),
								c.Term("«roots»(l, j)"),
								c.Term("«pullback»"),
								c.Term("«powerMap»(l)"),
								c.Term("«geometricBase»"),
								u)))
				}))
			upperClasses := a.Have(
				"the classes of the sections fill the zeroth cohomology at level j + 1",
				"image(«sectionClass»(«roots»(l, j + 1)), «roots»(l, j + 1)(«geometricBase»).carrier) = "+
					"«cohomology»(«roots»(l, j + 1), 0).carrier",
				By(
					Read(zeroSections, x).At(upper),
					At(
						module_homomorphism.ModuleIsomorphismDef,
						a.Term("int_ring"),
						a.Term("«roots»(l, j + 1)(«geometricBase»)"),
						a.Term("«cohomology»(«roots»(l, j + 1), 0)"),
						a.Term("«sectionClass»(«roots»(l, j + 1))"))))
			lowerClasses := a.Have(
				"and at level j",
				"image(«sectionClass»(«roots»(l, j)), «roots»(l, j)(«geometricBase»).carrier) = "+
					"«cohomology»(«roots»(l, j), 0).carrier",
				By(
					Read(zeroSections, x).At(lower),
					At(
						module_homomorphism.ModuleIsomorphismDef,
						a.Term("int_ring"),
						a.Term("«roots»(l, j)(«geometricBase»)"),
						a.Term("«cohomology»(«roots»(l, j), 0)"),
						a.Term("«sectionClass»(«roots»(l, j))"))))
			a.Show(
				"so the ℓ-th power maps the classes of the ℓ^(j+1)-th roots of unity "+
					"onto the classes of their ℓ-th powers, all the classes at level j",
				By(
					natural,
					powers,
					upperClasses,
					lowerClasses,
					At(
						set_image.ImageSquare,
						a.Term("«sectionClass»(«roots»(l, j + 1))"),
						a.Term("«godementStep»(l, 0, j)"),
						a.Term("λu:A. monoid_pow(X.ambient.mul, X.ambient.one, u, l)"),
						a.Term("«sectionClass»(«roots»(l, j))"),
						a.Term("«roots»(l, j + 1)(«geometricBase»).carrier"))))
		})

		// For ℓ prime to the characteristic, the ℓ-th power maps the second cohomology of the
		// ℓ^(j+1)-th roots of unity onto that of the ℓ^j-th: the ℓ-th roots of unity, the
		// ℓ^(j+1)-th and the ℓ^j-th form a short exact sequence with the ℓ-th power
		// (RootsOfUnitySequenceExact), whose Godement complexes are short exact
		// (SheafCohomologyLongExact), and the third cohomology of the ℓ-th roots of unity vanishes
		// (EtaleCohomologyOfRootsOfUnity), so the map in degree two is onto (CohomologyProjectionOnto).
		secondOnto := ctx.Lemma(Statement{
			Binders: "∀X:geometric_curve_on(A). ∀l j:num.",
			Hypotheses: []string{
				"«primeToCharacteristic»(l)",
			},
			Conclusion: "image(«godementStep»(l, 2, j), «cohomology»(«roots»(l, j + 1), 2).carrier) = " +
				"«cohomology»(«roots»(l, j), 2).carrier",
		}, func(a *Argument, x Fact, l, j *Expr[Nat], char Fact) {
			lower := a.TermAs[Nat]("l ^ j")
			level := a.Have(
				"the next level is ℓ times this one",
				"l ^ (j + 1) = l * l ^ j",
				By(Normalized, At(nat_arith.NatPow, l, j), nat_arith.Add1.At(j)))
			exact := a.Have(
				"the ℓ-th roots of unity, the ℓ^(j+1)-th and the ℓ^j-th form a short exact sequence",
				"site_short_exact(int_ring, "+
					"    «etaleSite», "+
					"    «etaleCovers», "+
					"    etale_roots_of_unity(«separableField», l), "+
					"    «pullback», "+
					"    «roots»(l, j + 1), "+
					"    «pullback», "+
					"    «roots»(l, j), "+
					"    «pullback», "+
					"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u, "+
					"    «powerMap»(l))",
				By(char, level, RootsOfUnitySequenceExact.Read(x).At(lower, l)))
			complexes := a.Have(
				"so are their Godement complexes over the curve",
				"short_exact_cochain_complexes(int_ring, "+
					"    «godement»(etale_roots_of_unity(«separableField», l), «geometricBase»), "+
					"    «godement»(«roots»(l, j + 1), «geometricBase»), "+
					"    «godement»(«roots»(l, j), «geometricBase»), "+
					"    λd:num. "+
					"        godement_complex_map(int_ring, "+
					"            «etaleSite», "+
					"            «places», "+
					"            «placeLifts», "+
					"            «liftImage», "+
					"            «roots»(l, j + 1), "+
					"            «pullback», "+
					"            «geometricBase», "+
					"            λU:prod(set(A), prod(set(A), set(A))). λu:A. u), "+
					"    λd:num. "+
					"        godement_complex_map(int_ring, "+
					"            «etaleSite», "+
					"            «places», "+
					"            «placeLifts», "+
					"            «liftImage», "+
					"            «roots»(l, j), "+
					"            «pullback», "+
					"            «geometricBase», "+
					"            «powerMap»(l)))",
				By(
					exact,
					curve_etale_site.EtaleSiteCoverage.Read(x),
					curve_etale_site.CurveEtaleSite.Read(x),
					site_points.ConservativePointsArePoints.Read(curve_etale_site.EtalePlacesConservative.Read(x)),
					At(
						sheaf_cohomology.SheafCohomologyLongExact,
						a.Term("int_ring"),
						a.Term("«etaleSite»"),
						a.Term("«etaleCovers»"),
						a.Term("«places»"),
						a.Term("«placeLifts»"),
						a.Term("«liftImage»"),
						a.Term("etale_roots_of_unity(«separableField», l)"),
						a.Term("«pullback»"),
						a.Term("«roots»(l, j + 1)"),
						a.Term("«pullback»"),
						a.Term("«roots»(l, j)"),
						a.Term("«pullback»"),
						a.Term("λU:prod(set(A), prod(set(A), set(A))). λu:A. u"),
						a.Term("«powerMap»(l)"),
						a.Term("«geometricBase»"))))
			vanishing := a.Have(
				"the third cohomology of the ℓ-th roots of unity vanishes",
				"cocycles(«godement»(etale_roots_of_unity(«separableField», l), «geometricBase»), 2 + 1) = "+
					"coboundaries(«godement»(etale_roots_of_unity(«separableField», l), «geometricBase»), 2 + 1)",
				By(
					char,
					EtaleCohomologyOfRootsOfUnity.Read(x).At(l),
					curve_etale_site.CurveEtaleSite.Read(x),
					curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(l),
					CurveCohomologyTrivialIffExact.Read(x).At(
						a.TermAs[Fun[siteObject, ModuleOps[Int, A]]]("etale_roots_of_unity(«separableField», l)"),
						a.TermAs[siteObject]("«geometricBase»"),
						a.TermAs[Nat]("2 + 1"))))
			a.Show(
				"so the ℓ-th power maps the classes of the complex at level "+
					"j + 1 onto those at level j, the second cohomology modules",
				By(
					vanishing,
					cohomology_long_exact.CohomologyProjectionOnto.Read(complexes).At(a.TermAs[Nat]("2")),
					sheaf_cohomology.SheafCohomologyDef,
					At(
						cochain_complex.CohomologyClassCarrier,
						a.Term("«godement»(«roots»(l, j + 1), «geometricBase»)"),
						a.TermAs[Nat]("2")),
					At(
						cochain_complex.CohomologyClassCarrier,
						a.Term("«godement»(«roots»(l, j), «geometricBase»)"),
						a.TermAs[Nat]("2"))))
		})

		// The cohomology of the n-th roots of unity is killed by n, as their sections are
		// (SheafCohomologyTorsion).
		killed := ctx.Lemma(Statement{
			Binders: "∀X:geometric_curve_on(A). " +
				"∀n d:num. " +
				"∀κ:set(num → " +
				"        set(prod(num, num → prod(set(A), A → A)) → " +
				"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))).",
			Hypotheses: []string{
				"κ ∈ «cohomology»(etale_roots_of_unity(«separableField», n), d).carrier",
			},
			Conclusion: "«cohomology»(etale_roots_of_unity(«separableField», n), d).smul(int_of_num(n), κ) = " +
				"«cohomology»(etale_roots_of_unity(«separableField», n), d).zero",
		}, func(a *Argument, x Fact, n, d *Expr[Nat], κ *Expr[godementClass], class Fact) {
			coverage := a.Have(
				"the étale site is a coverage with the curve among its objects",
				"coverage(«etaleSite», «etaleCovers») ∧ «geometricBase» ∈ «etaleSite».objects",
				By(curve_etale_site.EtaleSiteCoverage.Read(x), curve_etale_site.CurveEtaleSite.Read(x)))
			sections := a.Have(
				"n kills the n-th roots of unity over every object",
				Statement{
					Binders: "∀V:prod(set(A), prod(set(A), set(A))). ∀s:A.",
					Hypotheses: []string{
						"V ∈ «etaleSite».objects",
						"s ∈ etale_roots_of_unity(«separableField», n, V).carrier",
					},
					Conclusion: "etale_roots_of_unity(«separableField», n, V).smul(int_of_num(n), s) = " +
						"etale_roots_of_unity(«separableField», n, V).zero",
				},
				Derive(func(c *Argument) {
					c.FixAs[siteObject]("V")
					c.FixAs[A]("s")
					root := c.Assume()
					c.Show(
						"the n-th power of a root of unity is one",
						Simp(
							Fwd(curve_etale_sheaves.EtaleRootsOfUnityDef),
							Fwd(module_record.RestrictModuleDef),
							Fwd(curve_etale_sheaves.EtaleUnitsDef),
							Fwd(tate_module.GroupIntegerModuleDef),
							Fwd(group.RestrictGroupDef),
							Fwd(field.FieldUnitsDef),
							Fwd(field.RestrictFieldDef)),
						By(
							root,
							int_embed.EmbedNonneg.At(n),
							int_embed.OfNumRetract.At(n),
							curve_etale_sheaves.EtaleRootsOfUnityDef,
							module_record.RestrictModuleDef,
							field.RestrictFieldDef))
				}))
			a.Show(
				"so n kills their cohomology",
				By(
					class,
					sections,
					coverage,
					site_points.ConservativePointsArePoints.Read(curve_etale_site.EtalePlacesConservative.Read(x)),
					curve_etale_sheaves.RootsOfUnitySheaf.Read(x).At(n),
					At(
						site.ModuleSheafPresheaf,
						a.Term("int_ring"),
						a.Term("«etaleSite»"),
						a.Term("«etaleCovers»"),
						a.Term("etale_roots_of_unity(«separableField», n)"),
						a.Term("«pullback»")),
					int_ring.IntegerRingCarrierUniversal,
					At(
						sheaf_cohomology.SheafCohomologyTorsion,
						a.Term("int_ring"),
						a.Term("«etaleSite»"),
						a.Term("«etaleCovers»"),
						a.Term("«places»"),
						a.Term("«placeLifts»"),
						a.Term("«liftImage»"),
						a.Term("etale_roots_of_unity(«separableField», n)"),
						a.Term("«pullback»"),
						a.TermAs[Int]("int_of_num(n)"),
						a.Term("«geometricBase»"),
						d,
						κ)))
		})

		return ctx.Theorem(headline, func(a *Argument, x Fact, l *Expr[Nat], prime Fact) {
			powers := a.Have(
				"every power of ℓ is prime to the characteristic",
				"∀j:num. «primeToCharacteristic»(l ^ j)",
				a.ForEach(func(j *Expr[Nat]) Action {
					return By(prime, curve_etale_first_cohomology.PrimePowerPrimeToCharacteristic.Read(x).At(l, j))
				}))
			char := a.Have(
				"in particular ℓ is",
				"«primeToCharacteristic»(l)",
				By(Normalized, powers.At(a.TermAs[Nat]("1")), nat_arith.PowOne.At(l)))
			positive := a.Have(
				"ℓ is positive",
				"0 < l",
				ByArith(prime, nat_prime.PrimeAtLeastTwo.At(l)))
			second := Read(secondCohomology, x)
			zeroLevels := a.Have(
				"the zeroth cohomology is cyclic of order ℓ^r at every level",
				"∀r:num. "+
					"    group_isomorphic(module_additive_group(«cohomology»(«roots»(l, r), 0)), "+
					"        cyclic_power_group(l ^ r, 1))",
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					b.Show(
						"ℓ^r being prime to the characteristic",
						By(powers.At(r), Read(zeroCyclic, x).At(b.TermAs[Nat]("l ^ r"))))
				}))
			secondLevels := a.Have(
				"and so is the second",
				"∀r:num. "+
					"    group_isomorphic(module_additive_group(«cohomology»(«roots»(l, r), 2)), "+
					"        cyclic_power_group(l ^ r, 1))",
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					b.Show(
						"ℓ being prime and not dividing the number of constants",
						By(prime, second.At(l, r)))
				}))
			zeroFrobeniusLevels := a.Have(
				"an extension of the Frobenius multiplies the zeroth cohomology by the number of constants",
				"∀r:num. "+
					"∀p:permutation(A). "+
					"∀κ:set(num → "+
					"        set(prod(num, num → prod(set(A), A → A)) → "+
					"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). "+
					"    «frobeniusExtends»(p) ⇒ "+
					"    κ ∈ «cohomology»(«roots»(l, r), 0).carrier ⇒ "+
					"    «transportOnCohomology»(p, «roots»(l, r), 0, κ) = "+
					"    «cohomology»(«roots»(l, r), 0).smul(int_of_num(card(X.constants)), κ)",
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					p := b.FixAs[symmetric_group.Permutation[A]]("p")
					κ := b.FixAs[godementClass]("κ")
					extends := b.Assume()
					class := b.Assume()
					b.Show(
						"the finite level ℓ^r",
						By(Read(zeroFrobenius, x).At(b.TermAs[Nat]("l ^ r"), p, κ), powers.At(r), extends, class))
				}))
			secondFrobeniusLevels := a.Have(
				"and fixes the second",
				"∀r:num. "+
					"∀p:permutation(A). "+
					"∀κ:set(num → "+
					"        set(prod(num, num → prod(set(A), A → A)) → "+
					"            prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A)))). "+
					"    «frobeniusExtends»(p) ⇒ "+
					"    κ ∈ «cohomology»(«roots»(l, r), 2).carrier ⇒ "+
					"    «transportOnCohomology»(p, «roots»(l, r), 2, κ) = κ",
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					p := b.FixAs[symmetric_group.Permutation[A]]("p")
					κ := b.FixAs[godementClass]("κ")
					extends := b.Assume()
					class := b.Assume()
					fixed := b.Conjuncts(
						GroupPremises(prime, second.At(l, r)),
						"the second cohomology is cyclic of order ℓ^r",
						"and fixed by every extension of the Frobenius")
					b.Show(
						"the finite level ℓ^r",
						By(fixed[1].At(p, κ), extends, class))
				}))
			zeroTransitionsOnto := a.Have(
				"the ℓ-th power maps each level of the zeroth cohomology onto the one below",
				"tower_onto(«godementLevel»(l, 0), «godementStep»(l, 0))",
				By(char, Read(zeroOnto, x), derived_limit.TowerOntoDef))
			secondTransitionsOnto := a.Have(
				"and so it does in the second",
				"tower_onto(«godementLevel»(l, 2), «godementStep»(l, 2))",
				By(char, Read(secondOnto, x), derived_limit.TowerOntoDef))
			zeroBasis := a.Have(
				"the ℓ-adic limit of the zeroth cohomology is free of rank one, "+
					"its levels being cyclic of order ℓ^j and its transitions onto",
				"∃e:(num → "+
					"        num → "+
					"        set(num → "+
					"            set(prod(num, num → prod(set(A), A → A)) → "+
					"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). "+
					"    indexed_module_basis(adic_integer_ring(l), «adicCohomology»(l, 0), 1, e)",
				By(
					positive,
					zeroLevels,
					zeroTransitionsOnto,
					RootsCohomologyTower.Read(x).At(l, a.TermAs[Nat]("0")),
					At(
						adic_integers.CyclicTowerLimit,
						l,
						a.Term("«godementLevel»(l, 0)"),
						a.Term("«godementStep»(l, 0)"))))
			secondBasis := a.Have(
				"and so is that of the second cohomology",
				"∃e:(num → "+
					"        num → "+
					"        set(num → "+
					"            set(prod(num, num → prod(set(A), A → A)) → "+
					"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). "+
					"    indexed_module_basis(adic_integer_ring(l), «adicCohomology»(l, 2), 1, e)",
				By(
					positive,
					secondLevels,
					secondTransitionsOnto,
					RootsCohomologyTower.Read(x).At(l, a.TermAs[Nat]("2")),
					At(
						adic_integers.CyclicTowerLimit,
						l,
						a.Term("«godementLevel»(l, 2)"),
						a.Term("«godementStep»(l, 2)"))))
			adicFrobenius := a.Have(
				"an extension of the Frobenius acts on the limits coordinate by coordinate",
				Statement{
					Binders: "∀p:permutation(A). " +
						"∀s:(num → " +
						"        set(num → " +
						"            set(prod(num, num → prod(set(A), A → A)) → " +
						"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))).",
					Hypotheses: []string{
						"«frobeniusExtends»(p)",
					},
					Conclusion: "(s ∈ «adicCohomology»(l, 0).carrier ⇒ " +
						"    «transportOnAdicCohomology»(p, l, 0, s) = " +
						"    «adicCohomology»(l, 0).smul( " +
						"        integer_map(adic_integer_ring(l), int_of_num(card(X.constants))), s)) ∧ " +
						"(s ∈ «adicCohomology»(l, 2).carrier ⇒ «transportOnAdicCohomology»(p, l, 2, s) = s)",
				},
				Derive(func(b *Argument) {
					p := b.FixAs[symmetric_group.Permutation[A]]("p")
					s := b.FixAs[adicClass]("s")
					extends := b.Assume()
					zero := b.Have(
						"on the limit of the zeroth cohomology it multiplies by the number of constants",
						Statement{
							Hypotheses: []string{
								"s ∈ «adicCohomology»(l, 0).carrier",
							},
							Conclusion: "«transportOnAdicCohomology»(p, l, 0, s) = " +
								"«adicCohomology»(l, 0).smul(integer_map(adic_integer_ring(l), int_of_num(card(X.constants))), s)",
						},
						Derive(func(c *Argument) {
							limit := c.Assume()
							coordinates := c.Have(
								"each coordinate of s is a class of its level",
								"∀j:num. s(j) ∈ «cohomology»(«roots»(l, j), 0).carrier",
								By(
									limit,
									adic_integers.AdicLimitModuleDef,
									At(
										derived_limit.InverseLimitMembership,
										c.Term("«godementLevel»(l, 0)"),
										c.Term("«godementStep»(l, 0)"),
										s)))
							modules := c.Have(
								"each level is a module",
								"∀j:num. module_on(int_ring, «cohomology»(«roots»(l, j), 0))",
								By(RootsCohomologyTower.Read(x).At(l, c.TermAs[Nat]("0")), derived_limit.TowerDef))
							pointwise := c.Have(
								"at each level the transport multiplies by the number of constants, "+
									"which acts as its residue modulo ℓ^j, the level being killed by ℓ^j",
								"∀j:num. "+
									"    «transportOnAdicCohomology»(p, l, 0, s, j) = "+
									"    «cohomology»(«roots»(l, j), 0).smul( "+
									"        rem(int_of_num(card(X.constants)), int_pow(int_of_num(l), j)), s(j))",
								Derive(func(e *Argument) {
									j := e.FixAs[Nat]("j")
									level := e.TermAs[Nat]("l ^ j")
									coordinate := e.TermAs[godementClass]("s(j)")
									multiplied := e.Have(
										"the transport multiplies the coordinate by the number of constants",
										"«transportOnAdicCohomology»(p, l, 0, s, j) = "+
											"«cohomology»(«roots»(l, j), 0).smul(int_of_num(card(X.constants)), s(j))",
										By(Read(zeroFrobenius, x).At(level, p, coordinate), powers.At(j), extends, coordinates.At(j)))
									torsion := e.Have(
										"ℓ^j kills the coordinate",
										"«cohomology»(«roots»(l, j), 0).smul(int_pow(int_of_num(l), j), s(j)) = "+
											"«cohomology»(«roots»(l, j), 0).zero",
										By(
											Read(killed, x).At(level, e.TermAs[Nat]("0"), coordinate),
											coordinates.At(j),
											int_pow.OfNumPow.At(l, j)))
									e.Show(
										"so the number of constants acts as its residue",
										By(
											multiplied,
											torsion,
											modules.At(j),
											coordinates.At(j),
											At(
												adic_integers.IntegerModuleRemainderAction,
												e.Term("«cohomology»(«roots»(l, j), 0)"),
												e.TermAs[Int]("int_of_num(card(X.constants))"),
												e.TermAs[Int]("int_pow(int_of_num(l), j)"),
												coordinate)))
								}))
							c.Show(
								"the ℓ-adic multiple acts by the residues coordinate by coordinate",
								By(
									pointwise,
									positive,
									adic_integers.AdicLimitModuleDef,
									adic_integers.AdicIntegerMapResidues.At(l)))
						}))
					two := b.Have(
						"on the limit of the second cohomology it is the identity",
						"s ∈ «adicCohomology»(l, 2).carrier ⇒ «transportOnAdicCohomology»(p, l, 2, s) = s",
						Derive(func(c *Argument) {
							limit := c.Assume()
							coordinates := c.Have(
								"each coordinate of s is a class of its level",
								"∀j:num. s(j) ∈ «cohomology»(«roots»(l, j), 2).carrier",
								By(
									limit,
									adic_integers.AdicLimitModuleDef,
									At(
										derived_limit.InverseLimitMembership,
										c.Term("«godementLevel»(l, 2)"),
										c.Term("«godementStep»(l, 2)"),
										s)))
							pointwise := c.Have(
								"at each level the transport fixes the coordinate",
								"∀j:num. «transportOnAdicCohomology»(p, l, 2, s, j) = s(j)",
								Derive(func(e *Argument) {
									j := e.FixAs[Nat]("j")
									secondParts := e.Conjuncts(
										GroupPremises(prime, second.At(l, j)),
										"the second cohomology at level j is cyclic",
										"and fixed by every extension of the Frobenius")
									e.Show(
										"the coordinate is a class of level j",
										By(secondParts[1].At(p, e.TermAs[godementClass]("s(j)")), extends, coordinates.At(j)))
								}))
							c.Show(
								"so it fixes s",
								By(pointwise))
						}))
					b.Show(
						"both",
						By(zero, two))
				}))
			a.Show(
				"so the finite levels, the two limits and the Frobenius on them are as stated",
				By(
					zeroLevels,
					secondLevels,
					zeroFrobeniusLevels,
					secondFrobeniusLevels,
					zeroBasis,
					secondBasis,
					adicFrobenius))
		})
	}),
	Reading: "The divisibility of the classes of degree zero is what makes the second " +
		"cohomology cyclic at every finite level: the rank of the Tate module alone would " +
		"allow a finite summand. The Frobenius on degree zero is multiplication by q because " +
		"the coefficients are the roots of unity; with constant coefficients it would be the " +
		"identity there and multiplication by q in degree two. At r = 0 every group is trivial.",
})}
