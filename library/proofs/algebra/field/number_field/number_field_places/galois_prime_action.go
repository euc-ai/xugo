// galois_prime_action.go — the Galois group of a finite Galois extension of
// number fields acting on the primes above a prime: the relative group, its
// transitive action, the decomposition group of order e·f, inertia of order
// e, Frobenius, and the lift of residue automorphisms.

package number_field_places

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/decomposition_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// DecompositionSubgroup — the decomposition group of a set W, the elements of
// the relative group of E over F mapping W onto itself, is a subgroup of the
// relative group, and the relative group restricted to it is a group
// composing permutations: the relative group acts on the subsets of ℂ by
// images, and the decomposition group is the stabilizer of W.
var DecompositionSubgroup = decompositionSubgroupThm{family.Add(registry.ProofEntry{
	Name: "DecompositionSubgroup",
	Key:  "prop_18af37460955c4b",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀W:set(complex).",
		Hypotheses: []string{
			"group_on(nf_relative_group(F, E))",
		},
		Conclusion: "subgroup(nf_relative_group(F, E), nf_stabilizer(F, E, W)) ∧ " +
			"group_on(«D») ∧ " +
			"«D».carrier = nf_stabilizer(F, E, W) ∧ " +
			"«D».mul = permutation_compose",
		Abbrev: Abbrev{
			{Name: "D", Text: "restrict_group(nf_relative_group(F, E), nf_stabilizer(F, E, W))"},
		},
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], W *Expr[Set[Complex]], relativeGroup Fact) {
		relative := a.TermAs[group.GroupOps[Permutation[Complex]]]("nf_relative_group(F, E)")
		stabilizer := a.TermAs[Set[Permutation[Complex]]]("nf_stabilizer(F, E, W)")
		universe := a.TermAs[Set[Set[Complex]]]("𝕌")
		images := a.TermAs[Fun2[Permutation[Complex], Set[Complex], Set[Complex]]](
			"λg:permutation(complex). λV:set(complex). image(permutation_map(g), V)")
		operations := a.Have(
			"the relative group has the identity as unit and composes permutations",
			"nf_relative_group(F, E).one = permutation_identity ∧ "+
				"nf_relative_group(F, E).mul = permutation_compose",
			Simp(Fwd(NfRelativeGroupDef)),
			Basic())
		allSubsets := a.Have(
			"every subset of ℂ belongs to 𝕌",
			"∀S:set(complex). S ∈ 𝕌",
			SetTacMembership())
		actionOnSubsets := a.Have(
			"so the relative group acts on the subsets of ℂ by images",
			"group_action(nf_relative_group(F, E), "+
				"    𝕌, "+
				"    λg:permutation(complex). λV:set(complex). image(permutation_map(g), V))",
			By(operations, allSubsets, group_action.PermutationActionOnSets.Read(relativeGroup).At(universe)))
		stabilizerOfW := a.Have(
			"the stabilizer of W under this action is the decomposition group",
			"group_stabilizer(nf_relative_group(F, E), "+
				"    λg:permutation(complex). λV:set(complex). image(permutation_map(g), V), "+
				"    W) = "+
				"nf_stabilizer(F, E, W)",
			By(group_action.GroupStabilizerDef.At(relative, images, W), NfStabilizerDef.At(F, E, W)))
		subgroup := a.Have(
			"so the decomposition group is a subgroup",
			"subgroup(nf_relative_group(F, E), nf_stabilizer(F, E, W))",
			By(
				actionOnSubsets,
				allSubsets,
				stabilizerOfW,
				group_action.StabilizerSubgroup.At(relative, universe, images, W)))
		restricted := a.Have(
			"restricted to it the relative group is a group",
			"group_on(«D»)",
			By(relativeGroup, subgroup, group.SubgroupGroupOn.At(relative, stabilizer)))
		a.Show(
			"with the decomposition group as carrier and the product of the relative group",
			By(
				subgroup,
				restricted,
				operations,
				group.RestrictGroupDef.At(relative, stabilizer),
				group.GroupCarrierDef,
				group.GroupMulDef))
	}),
})}

// RelativeGaloisGroup — the relative group of a finite Galois extension E of
// F is its Galois group over F, a finite group of [E : F] permutations of the
// complex numbers composed as maps, whose fixed field is F: the order and the
// fixed field are the two Galois criteria, and the operations are those of
// the permutation group it is cut from.
var RelativeGaloisGroup = relativeGaloisGroupThm{family.Add(registry.ProofEntry{
	Name: "RelativeGaloisGroup",
	Key:  "prop_1d321136e89233f4",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex).",
		Hypotheses: []string{
			"field_on(E)",
			"subfield(E, F.carrier)",
			"galois_over(E, F.carrier, E.carrier)",
		},
		Conclusion: "group_on(nf_relative_group(F, E)) ∧ " +
			"finite(nf_relative_group(F, E).carrier) ∧ " +
			"card(nf_relative_group(F, E).carrier) = extension_degree(E, F.carrier, E.carrier) ∧ " +
			"nf_relative_group(F, E).carrier = field_automorphisms(E, F.carrier, E.carrier) ∧ " +
			"nf_relative_group(F, E).one = permutation_identity ∧ " +
			"nf_relative_group(F, E).inv = permutation_inverse ∧ " +
			"nf_relative_group(F, E).mul = permutation_compose ∧ " +
			"fixed_field(E.carrier, nf_relative_group(F, E).carrier) = F.carrier",
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], upperField, baseSubfield, galois Fact) {
		base := a.TermAs[Set[Complex]]("F.carrier")
		upper := a.TermAs[Set[Complex]]("E.carrier")
		whole := a.Have(
			"E is a subfield of itself",
			"subfield(E, E.carrier)",
			By(upperField, field.CarrierSubfield.At(E)))
		inside := a.Have(
			"F lies in E",
			"F.carrier ⊆ E.carrier",
			By(baseSubfield, field.SubfieldSubset.At(E, base)))
		finiteDegree := a.Have(
			"a Galois extension is finite",
			"finite_extension(E, F.carrier, E.carrier)",
			By(galois, galois_correspondence.GaloisOverDef.At(E, base, upper)))
		groupFacts := a.Have(
			"the relative group is the Galois group of E over F",
			"group_on(nf_relative_group(F, E)) ∧ "+
				"nf_relative_group(F, E).carrier = field_automorphisms(E, F.carrier, E.carrier)",
			By(
				Normalized,
				upperField,
				NfRelativeGroupDef.At(F, E),
				field_automorphism.GaloisGroupOn.At(E, base, upper),
				field_automorphism.GaloisGroupCarrier.At(E, base, upper)))
		finite := a.Have(
			"a finite extension has finitely many automorphisms",
			"finite(nf_relative_group(F, E).carrier)",
			By(
				upperField,
				baseSubfield,
				whole,
				inside,
				finiteDegree,
				galois,
				groupFacts,
				field_automorphism.AutomorphismsBound.At(E, base, upper)))
		order := a.Have(
			"the Galois group has order the degree",
			"card(nf_relative_group(F, E).carrier) = extension_degree(E, F.carrier, E.carrier)",
			By(
				upperField,
				baseSubfield,
				whole,
				inside,
				finiteDegree,
				galois,
				groupFacts,
				galois_correspondence.GaloisIffCard.At(E, base, upper)))
		fixed := a.Have(
			"the fixed field of the Galois group is F",
			"fixed_field(E.carrier, nf_relative_group(F, E).carrier) = F.carrier",
			By(
				upperField,
				baseSubfield,
				whole,
				inside,
				finiteDegree,
				galois,
				groupFacts,
				galois_correspondence.GaloisIffFixed.At(E, base, upper)))
		operations := a.Have(
			"the group operations are those of permutations",
			"nf_relative_group(F, E).one = permutation_identity ∧ "+
				"nf_relative_group(F, E).inv = permutation_inverse ∧ "+
				"nf_relative_group(F, E).mul = permutation_compose",
			Simp(
				Fwd(NfRelativeGroupDef),
				Fwd(field_automorphism.GaloisGroupDef),
				Fwd(group.RestrictGroupDef),
				Fwd(symmetric_group.PermutationGroupDef),
				Fwd(group.GroupOneDef),
				Fwd(group.GroupInvDef),
				Fwd(group.GroupMulDef)),
			Basic())
		a.Show(
			"the relative group is a finite group of order [E : F] fixing F",
			By(groupFacts, finite, order, fixed, operations))
	}),
})}

// GaloisPrimeAction — in a finite Galois extension E of F, the Galois group
// permutes the primes W above a prime P of F transitively; the decomposition
// group of W has order e·f; its inertia group has order e; an arithmetic
// Frobenius at W exists, unique when e = 1; and every automorphism of the
// residue field at W over that at P is induced by the decomposition group.
// The setting — the integers of E, the primes above P, a uniformizer t of P
// and the residue field at W over the image k of the integers of F — is laid
// out first. Transitivity comes from the norms of the integers of E lying in
// F; with it, conjugate primes share e and f, so the orbit–stabilizer theorem
// and Σ e·f = [E : F] give the decomposition order; reduction maps the
// decomposition group onto the residue Galois group, whose kernel is inertia
// and whose Frobenius lifts.
var GaloisPrimeAction = galoisPrimeActionThm{family.Add(registry.ProofEntry{
	Name: "GaloisPrimeAction",
	Key:  "prop_b59b32f7c32ef85",
	Reading: "Primes above v in a finite Galois extension form one orbit. The " +
		"decomposition group has order ef and maps onto the residue Galois group " +
		"with inertia kernel of order e. Unramified arithmetic Frobenius is unique.",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"galois_over(E, F.carrier, E.carrier)",
		},
		Conclusion: "image(λg:permutation(complex). image(permutation_map(g), W), " +
			"    nf_relative_group(F, E).carrier) = " +
			"nf_fibre(F, E, P) ∧ " +
			"card(nf_stabilizer(F, E, W)) = nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W) ∧ " +
			"card(nf_inertia(F, E, W)) = nf_rel_e(F, E, P, W) ∧ " +
			"(∃g:permutation(complex). " +
			"    nf_frobenius(F, E, P, W, g) ∧ " +
			"    (nf_rel_e(F, E, P, W) = 1 ⇒ " +
			"        ∀h:permutation(complex). nf_frobenius(F, E, P, W, h) ⇒ h = g)) ∧ " +
			"(∀u:(set(complex) → set(complex)). " +
			"    ring_isomorphism(ideal_quotient_ring(nf_integers(E), W), " +
			"        ideal_quotient_ring(nf_integers(E), W), " +
			"        u) ∧ " +
			"    (∀x:complex. " +
			"        x ∈ nf_integers(F).carrier ⇒ " +
			"        u(ideal_quotient_projection(nf_integers(E), W, x)) = " +
			"        ideal_quotient_projection(nf_integers(E), W, x)) ⇒ " +
			"    ∃g:permutation(complex). " +
			"        g ∈ nf_stabilizer(F, E, W) ∧ " +
			"        (∀y:complex. " +
			"            y ∈ nf_integers(E).carrier ⇒ " +
			"            u(ideal_quotient_projection(nf_integers(E), W, y)) = " +
			"            ideal_quotient_projection(nf_integers(E), W, permutation_map(g, y))))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// An automorphism of the integers of E fixing P carries a prime V
			// above P to a maximal ideal holding P, nonzero as V is: to a prime
			// above P.
			conjugatePrimeInFibre := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex). ∀P V:set(complex). ∀g:permutation(complex).",
				Hypotheses: []string{
					"comm_ring_on(nf_integers(E))",
					"nf_integers(E).zero = &0",
					"V ∈ nf_fibre(F, E, P)",
					"maximal_ideal(nf_integers(E), V)",
					"ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g))",
					"∀x:complex. x ∈ P ⇒ permutation_map(g, x) = x",
				},
				Conclusion: "image(permutation_map(g), V) ∈ nf_fibre(F, E, P)",
			},
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P, V *Expr[Set[Complex]],
					g *Expr[Permutation[Complex]],
					integerRing, integerZero, above, maximal, automorphism, fixesP Fact,
				) {
					integers := a.TermAs[RingOps[Complex]]("nf_integers(E)")
					gMap := a.TermAs[Fun[Complex, Complex]]("permutation_map(g)")
					conjugate := a.TermAs[Set[Complex]]("image(permutation_map(g), V)")
					primeV := a.Have(
						"V is a nonzero prime holding P",
						"nf_prime(E, V) ∧ P ⊆ V",
						BySets(above, NfFibreDef.At(F, E, P)))
					holdsP := a.Have(
						"g(V) holds g(P) = P",
						"P ⊆ image(permutation_map(g), V)",
						BySets(primeV, fixesP))
					maximalImage := a.Have(
						"g(V) is maximal",
						"maximal_ideal(nf_integers(E), image(permutation_map(g), V))",
						By(automorphism, maximal, ring_homomorphism.MaximalIdealImage.At(integers, integers, gMap, V)))
					primeImage := a.Have(
						"so it is prime",
						"prime_ideal(nf_integers(E), image(permutation_map(g), V))",
						By(integerRing, maximalImage, ring_ideal.MaximalIsPrime.At(integers, conjugate)))
					hom := a.Conjuncts(
						a.Unfolded(automorphism, ring_homomorphism.RingIsomorphismDef),
						"g is a ring homomorphism of the integers",
						"g is one to one on them",
						"g maps them onto themselves")[0]
					fixesZero := a.Have(
						"g fixes 0",
						"permutation_map(g, complex_of_real(&0)) = &0",
						By(Normalized, ring_homomorphism.MapZero.Read(hom), integerZero))
					zeroIdeal := a.Have(
						"so g fixes the zero ideal",
						"image(permutation_map(g), {complex_of_real(&0)}) = {complex_of_real(&0)}",
						BySets(fixesZero))
					nonzero := a.Have(
						"g(V) is not the zero ideal, V not being it",
						"image(permutation_map(g), V) ≠ {complex_of_real(&0)}",
						By(
							primeV,
							zeroIdeal,
							symmetric_group.PermutationImageEq.At(g, V, a.TermAs[Set[Complex]]("{complex_of_real(&0)}")),
							NfPrimeDef.At(E, V)))
					nonzeroPrime := a.Have(
						"so g(V) is a nonzero prime",
						"nf_prime(E, image(permutation_map(g), V))",
						By(primeImage, nonzero, NfPrimeDef.At(E, conjugate)))
					a.Show(
						"a nonzero prime holding P lies above P",
						Simp(Fwd(NfFibreDef)),
						By(holdsP, nonzeroPrime))
				})
			// The relative Galois group acts on the integers of E by ring
			// automorphisms fixing F and on the primes above P, transitively:
			// the norm of an integer of E lies in F and is integral, so it is an
			// integer of F, and these meet every prime above P in P.
			primesAboveTransitive := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
				Hypotheses: []string{
					"field_on(E)",
					"number_field(E)",
					"subfield(E, F.carrier)",
					"galois_over(E, F.carrier, E.carrier)",
					"comm_ring_on(nf_integers(E))",
					"nf_integers(E).zero = &0",
					"nf_integers(E).mul = E.mul",
					"nf_integers(E).one = E.one",
					"nf_integers(E).carrier ⊆ E.carrier",
					"P ⊆ nf_integers(F).carrier",
					"nf_integers(F).carrier = nf_integers(E).carrier ∩ F.carrier",
					"integer_image(field_ring(E)) ⊆ F.carrier",
					"finite(nf_fibre(F, E, P))",
					"W ∈ nf_fibre(F, E, P)",
					"∀V:set(complex). " +
						"    V ∈ nf_fibre(F, E, P) ⇒ " +
						"    prime_ideal(nf_integers(E), V) ∧ " +
						"    maximal_ideal(nf_integers(E), V) ∧ " +
						"    nf_integers(F).carrier ∩ V = P",
				},
				Conclusion: "image(λg:permutation(complex). image(permutation_map(g), W), " +
					"    nf_relative_group(F, E).carrier) = " +
					"nf_fibre(F, E, P) ∧ " +
					"group_action(nf_relative_group(F, E), " +
					"    nf_fibre(F, E, P), " +
					"    λg:permutation(complex). λV:set(complex). image(permutation_map(g), V)) ∧ " +
					"group_action(nf_relative_group(F, E), nf_integers(E).carrier, permutation_map) ∧ " +
					"(∀g:permutation(complex). " +
					"    g ∈ nf_relative_group(F, E).carrier ⇒ " +
					"    ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g)) ∧ " +
					"    (∀x:complex. x ∈ F.carrier ⇒ permutation_map(g, x) = x)) ∧ " +
					"(∀g:permutation(complex). ∀V:set(complex). " +
					"    g ∈ nf_relative_group(F, E).carrier ∧ V ∈ nf_fibre(F, E, P) ⇒ " +
					"    image(permutation_map(g), V) ∈ nf_fibre(F, E, P)) ∧ " +
					"finite(nf_relative_group(F, E).carrier) ∧ " +
					"card(nf_relative_group(F, E).carrier) = extension_degree(E, F.carrier, E.carrier) ∧ " +
					"nf_relative_group(F, E).mul = permutation_compose ∧ " +
					"nf_relative_group(F, E).one = permutation_identity ∧ " +
					"nf_relative_group(F, E).inv = permutation_inverse ∧ " +
					"fixed_field(E.carrier, nf_relative_group(F, E).carrier) = F.carrier",
			},
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P, W *Expr[Set[Complex]],
					upperField, numberField, baseSubfield, galois, integerRing, integerZero, integerMul, integerOne,
					integersInE, basePrimeIntegral, baseIntegers, rationalIntegers, finiteFibre, chosen, fibrePrimes Fact,
				) {
					relative := a.TermAs[group.GroupOps[Permutation[Complex]]]("nf_relative_group(F, E)")
					groupCarrier := a.TermAs[Set[Permutation[Complex]]]("nf_relative_group(F, E).carrier")
					fibre := a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)")
					integers := a.TermAs[RingOps[Complex]]("nf_integers(E)")
					integerCarrier := a.TermAs[Set[Complex]]("nf_integers(E).carrier")
					base := a.TermAs[Set[Complex]]("F.carrier")
					groupFacts := a.Conjuncts(
						GroupPremises(upperField, baseSubfield, galois, RelativeGaloisGroup.At(F, E)),
						"the relative group is a group",
						"it is finite",
						"its order is [E : F]",
						"it consists of the automorphisms of E over F",
						"its unit is the identity",
						"its inverse is the inverse permutation",
						"it composes as maps",
						"its fixed field is F")
					isGroup, finiteGroup, order, overF := groupFacts[0], groupFacts[1], groupFacts[2], groupFacts[3]
					unit, inverse, composition, fixedF := groupFacts[4], groupFacts[5], groupFacts[6], groupFacts[7]
					integerAutomorphisms := a.Have(
						"each element of the group is a ring automorphism of the integers of E fixing F",
						Statement{
							Binders:    "∀g:permutation(complex).",
							Hypotheses: []string{"g ∈ nf_relative_group(F, E).carrier"},
							Conclusion: "ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g)) ∧ " +
								"(∀x:complex. x ∈ F.carrier ⇒ permutation_map(g, x) = x)",
						},
						Derive(func(b *Argument) {
							g := b.FixAs[Permutation[Complex]]("g")
							inGroup := b.Assume()
							b.Show(
								"g is an automorphism of E over F, and F holds the rational integers",
								By(
									upperField,
									numberField,
									rationalIntegers,
									overF,
									inGroup,
									AutomorphismOfIntegers.At(E, base, g)))
						}))
					fibreKept := a.Have(
						"each element of the group keeps the primes above P",
						Statement{
							Binders:    "∀g:permutation(complex). ∀V:set(complex).",
							Hypotheses: []string{"g ∈ nf_relative_group(F, E).carrier", "V ∈ nf_fibre(F, E, P)"},
							Conclusion: "image(permutation_map(g), V) ∈ nf_fibre(F, E, P)",
						},
						Derive(func(b *Argument) {
							g, V := b.FixAs[Permutation[Complex]]("g"), b.FixAs[Set[Complex]]("V")
							given := b.Assume()
							fixesP := b.Have(
								"g fixes P, which lies in F",
								"∀x:complex. x ∈ P ⇒ permutation_map(g, x) = x",
								BySets(given, basePrimeIntegral, baseIntegers, integerAutomorphisms.At(g)))
							b.Show(
								"so g carries V to a prime above P",
								By(
									integerRing,
									given,
									integerZero,
									fibrePrimes.At(V),
									integerAutomorphisms.At(g),
									fixesP,
									At(conjugatePrimeInFibre, F, E, P, V, g)))
						}))
					fibreAction := a.Have(
						"the group acts on the primes above P by images",
						"group_action(nf_relative_group(F, E), "+
							"    nf_fibre(F, E, P), "+
							"    λg:permutation(complex). λV:set(complex). image(permutation_map(g), V))",
						By(isGroup, composition, unit, fibreKept, group_action.PermutationActionOnSets.At(relative, fibre)))
					integersKept := a.Have(
						"each element of the group keeps the integers of E",
						Statement{
							Binders:    "∀g:permutation(complex). ∀x:complex.",
							Hypotheses: []string{"g ∈ nf_relative_group(F, E).carrier", "x ∈ nf_integers(E).carrier"},
							Conclusion: "permutation_map(g, x) ∈ nf_integers(E).carrier",
						},
						Derive(func(b *Argument) {
							g, x := b.FixAs[Permutation[Complex]]("g"), b.FixAs[Complex]("x")
							given := b.Assume()
							gMap := b.TermAs[Fun[Complex, Complex]]("permutation_map(g)")
							b.Show(
								"an automorphism of the integers maps them onto themselves",
								By(
									given,
									integerAutomorphisms.At(g),
									ring_homomorphism.RingIsomorphismDef.At(integers, integers, gMap),
									set_image.FunInImage.At(gMap, integerCarrier, x)))
						}))
					integerAction := a.Have(
						"the group acts on the integers of E",
						"group_action(nf_relative_group(F, E), nf_integers(E).carrier, permutation_map)",
						By(
							isGroup,
							composition,
							unit,
							integersKept,
							group_action.PermutationGroupAction.At(relative, integerCarrier)))
					identityIn := a.Have(
						"the identity lies in the group",
						"permutation_identity ∈ nf_relative_group(F, E).carrier",
						By(isGroup, unit, group.OneIn.At(relative)))
					inversesIn := a.Have(
						"the group holds the inverse of each element",
						Statement{
							Binders:    "∀g:permutation(complex).",
							Hypotheses: []string{"g ∈ nf_relative_group(F, E).carrier"},
							Conclusion: "permutation_inverse(g) ∈ nf_relative_group(F, E).carrier",
						},
						By(isGroup, inverse, At(group.InvIn.Inst[Permutation[Complex]](), relative)))
					normsIntegral := a.Have(
						"the norm of an integer of E is an integer of F",
						Statement{
							Binders:    "∀x:complex.",
							Hypotheses: []string{"x ∈ nf_integers(E).carrier"},
							Conclusion: "module_sum(nf_integers(E).mul, " +
								"    nf_integers(E).one, " +
								"    nf_relative_group(F, E).carrier, " +
								"    λg:permutation(complex). permutation_map(g, x)) ∈ " +
								"nf_integers(F).carrier",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Complex]("x")
							integral := b.Assume()
							conjugates := b.TermAs[Fun[Permutation[Complex], Complex]](
								"λg:permutation(complex). permutation_map(g, x)")
							xInE := b.Have(
								"x lies in E",
								"x ∈ E.carrier",
								BySets(integral, integersInE))
							fields := b.Have(
								"E is a subfield of itself holding F",
								"subfield(E, E.carrier) ∧ F.carrier ⊆ E.carrier",
								By(upperField, baseSubfield, field.CarrierSubfield.At(E), field.SubfieldSubset.At(E, base)))
							inF := b.Have(
								"the norm of x over F lies in F",
								"module_sum(nf_integers(E).mul, "+
									"    nf_integers(E).one, "+
									"    nf_relative_group(F, E).carrier, "+
									"    λg:permutation(complex). permutation_map(g, x)) ∈ "+
									"F.carrier",
								By(
									upperField,
									baseSubfield,
									galois,
									fields,
									xInE,
									overF,
									integerOne,
									integerMul,
									galois_correspondence.GaloisNormProduct.At(E, base, b.TermAs[Set[Complex]]("E.carrier"), x)))
							conjugatesIntegral := b.Have(
								"each conjugate of x is an integer of E",
								Statement{
									Binders:    "∀g:permutation(complex).",
									Hypotheses: []string{"g ∈ nf_relative_group(F, E).carrier"},
									Conclusion: "permutation_map(g, x) ∈ nf_integers(E).carrier",
								},
								By(integral, integersKept))
							integralNorm := b.Have(
								"so is their product",
								"module_sum(nf_integers(E).mul, "+
									"    nf_integers(E).one, "+
									"    nf_relative_group(F, E).carrier, "+
									"    λg:permutation(complex). permutation_map(g, x)) ∈ "+
									"nf_integers(E).carrier",
								By(
									integerRing,
									finiteGroup,
									conjugatesIntegral,
									comm_ring.MulMonoidOn.At(integers),
									finite_sum.ModuleSumIn.At(
										integerCarrier,
										b.TermAs[Op[Complex]]("nf_integers(E).mul"),
										b.TermAs[Complex]("nf_integers(E).one"),
										groupCarrier,
										conjugates)))
							b.Show(
								"an integer of E lying in F is an integer of F",
								BySets(baseIntegers, inF, integralNorm))
						}))
					transitive := a.Have(
						"the group permutes the primes above P transitively",
						"image(λg:permutation(complex). image(permutation_map(g), W), nf_relative_group(F, E).carrier) = "+
							"nf_fibre(F, E, P)",
						By(
							integerRing,
							finiteGroup,
							finiteFibre,
							chosen,
							identityIn,
							inversesIn,
							fibrePrimes,
							fibreKept,
							integersKept,
							normsIntegral,
							decomposition_group.ConjugatePrimesTransitive.At(
								integers,
								groupCarrier,
								fibre,
								W,
								a.TermAs[Set[Complex]]("nf_integers(F).carrier"),
								P)))
					a.Show(
						"a finite group of order [E : F] acting on the integers and transitively on the primes above P",
						By(
							transitive,
							fibreAction,
							integerAction,
							integerAutomorphisms,
							fibreKept,
							finiteGroup,
							order,
							composition,
							unit,
							inverse,
							fixedF))
				})
			// A ring automorphism carrying W to V and fixing t carries the n-th
			// power of W to that of V, so t lies in the powers of W and of V
			// alike, and the two thresholds of t agree.
			conjugateThresholds := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(complex). " +
					"∀W V:set(complex). " +
					"∀g:permutation(complex). " +
					"∀t:complex. " +
					"∀a b:num.",
				Hypotheses: []string{
					"ring_ideal(R, W)",
					"ring_isomorphism(R, R, permutation_map(g))",
					"image(permutation_map(g), W) = V",
					"permutation_map(g, t) = t",
					"∀n:num. t ∈ ideal_pow(R, W, n) ⇔ n ≤ a",
					"∀n:num. t ∈ ideal_pow(R, V, n) ⇔ n ≤ b",
				},
				Conclusion: "a = b",
			},
				func(
					arg *Argument,
					R comm_ring.CommRingFact[on.R],
					W, V *Expr[Set[Complex]],
					g *Expr[Permutation[Complex]],
					t *Expr[Complex],
					a, b *Expr[Nat],
					ideal, automorphism, carries, fixes, belowA, belowB Fact,
				) {
					gMap := arg.TermAs[Fun[Complex, Complex]]("permutation_map(g)")
					inverseFixes := arg.Have(
						"g⁻¹ fixes t as well",
						"permutation_map(permutation_inverse(g), t) = t",
						By(Normalized, fixes, symmetric_group.MapInverse.At(g, t)))
					samePowers := arg.Have(
						"t lies in the n-th power of V exactly when it lies in that of W",
						"∀n:num. t ∈ ideal_pow(R, V, n) ⇔ t ∈ ideal_pow(R, W, n)",
						Derive(func(c *Argument) {
							n := c.FixAs[Nat]("n")
							c.Show(
								"g carries the n-th power of W onto that of V and fixes t",
								By(
									Normalized,
									ideal,
									automorphism,
									carries,
									inverseFixes,
									ring_homomorphism.IdealPowerImage.Read(R).At(c.TermAs[RingOps[Complex]]("R"), gMap, W, n),
									symmetric_group.PermutationImageMember.At(g, c.TermAs[Set[Complex]]("ideal_pow(R, W, n)"), t)))
						}))
					arg.Show(
						"each threshold is at most the other",
						ByArith(samePowers.At(a), samePowers.At(b), belowA.At(a), belowA.At(b), belowB.At(a), belowB.At(b)))
				})
			// An automorphism of the integers of E carrying W to V induces an
			// isomorphism of the residue rings, which have the sizes of the ideal
			// norms; over one rational prime the residue degrees then agree.
			conjugateResidueDegree := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex). ∀P W V:set(complex). ∀g:permutation(complex).",
				Hypotheses: []string{
					"ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g))",
					"ring_ideal(nf_integers(E), W)",
					"ring_ideal(nf_integers(E), V)",
					"image(permutation_map(g), W) = V",
					"finite(ideal_quotient_ring(nf_integers(E), W).carrier)",
					"card(ideal_quotient_ring(nf_integers(E), W).carrier) = number_ideal_norm(field_ring(E), W)",
					"card(ideal_quotient_ring(nf_integers(E), V).carrier) = number_ideal_norm(field_ring(E), V)",
					"nf_below(E, W) = nf_below(E, V)",
				},
				Conclusion: "nf_rel_f(F, E, P, W) = nf_rel_f(F, E, P, V)",
			},
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P, W, V *Expr[Set[Complex]],
					g *Expr[Permutation[Complex]],
					automorphism, idealW, idealV, carries, finiteW, sizeW, sizeV, samePrime Fact,
				) {
					integers := a.TermAs[RingOps[Complex]]("nf_integers(E)")
					induced := a.TermAs[Fun[Set[Complex], Set[Complex]]](
						"induced_map(λx:complex. ideal_quotient_projection(nf_integers(E), V, permutation_map(g, x)))")
					isomorphism := a.Have(
						"g induces an isomorphism of the residue ring at W onto that at V",
						"ring_isomorphism(ideal_quotient_ring(nf_integers(E), W), "+
							"    ideal_quotient_ring(nf_integers(E), V), "+
							"    induced_map(λx:complex. ideal_quotient_projection(nf_integers(E), V, permutation_map(g, x))))",
						By(
							automorphism,
							idealW,
							idealV,
							carries,
							quotient_ring.QuotientAutoIso.At(
								integers, a.TermAs[Fun[Complex, Complex]]("permutation_map(g)"), W, V)))
					bijection := a.Conjuncts(
						a.Unfolded(isomorphism, ring_homomorphism.RingIsomorphismDef),
						"the induced map is a ring homomorphism",
						"it is one to one",
						"it is onto")
					sameSize := a.Have(
						"so the two residue rings have one size",
						"card(ideal_quotient_ring(nf_integers(E), W).carrier) = "+
							"card(ideal_quotient_ring(nf_integers(E), V).carrier)",
						By(
							finiteW,
							bijection[1],
							bijection[2],
							cardinality.CardImageInj.At(
								induced, a.TermAs[Set[Set[Complex]]]("ideal_quotient_ring(nf_integers(E), W).carrier"))))
					sameNorm := a.Have(
						"so the two primes have one norm",
						"number_ideal_norm(field_ring(E), W) = number_ideal_norm(field_ring(E), V)",
						By(sizeW, sizeV, sameSize))
					sameDegree := a.Have(
						"over one rational prime, one norm is one residue degree",
						"nf_f(E, W) = nf_f(E, V)",
						By(samePrime, sameNorm, NfFDef.At(E, W), NfFDef.At(E, V)))
					a.Show(
						"so the relative residue degrees agree",
						By(sameDegree, NfRelFDef.At(F, E, P, W), NfRelFDef.At(F, E, P, V)))
				})
			// The group permutes the primes above P transitively, and conjugate
			// primes share their ramification index — a fixed uniformizer t of P
			// measures it in the powers of each — and their residue degree. So
			// Σ e·f = [E : F] is |fibre|·e·f at W, and the orbit–stabilizer
			// theorem gives the stabilizer of W the order e·f.
			decompositionOrder := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀t:complex.",
				Hypotheses: []string{
					"comm_ring_on(nf_integers(E))",
					"W ∈ nf_fibre(F, E, P)",
					"finite(nf_fibre(F, E, P))",
					"group_action(nf_relative_group(F, E), " +
						"    nf_fibre(F, E, P), " +
						"    λg:permutation(complex). λV:set(complex). image(permutation_map(g), V))",
					"image(λg:permutation(complex). image(permutation_map(g), W), nf_relative_group(F, E).carrier) = " +
						"nf_fibre(F, E, P)",
					"finite(nf_relative_group(F, E).carrier)",
					"card(nf_relative_group(F, E).carrier) = " +
						"Σ_{V∈nf_fibre(F, E, P)} nf_rel_e(F, E, P, V) * nf_rel_f(F, E, P, V)",
					"∀g:permutation(complex). " +
						"    g ∈ nf_relative_group(F, E).carrier ⇒ " +
						"    ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g)) ∧ " +
						"    (∀x:complex. x ∈ F.carrier ⇒ permutation_map(g, x) = x)",
					"∀V:set(complex). " +
						"    V ∈ nf_fibre(F, E, P) ⇒ " +
						"    ring_ideal(nf_integers(E), V) ∧ " +
						"    finite(ideal_quotient_ring(nf_integers(E), V).carrier) ∧ " +
						"    card(ideal_quotient_ring(nf_integers(E), V).carrier) = " +
						"    number_ideal_norm(field_ring(E), V) ∧ " +
						"    nf_below(E, V) = nf_below(F, P)",
					"t ∈ F.carrier",
					"∀V:set(complex). " +
						"    V ∈ nf_fibre(F, E, P) ⇒ " +
						"    ∀n:num. t ∈ ideal_pow(nf_integers(E), V, n) ⇔ n ≤ nf_rel_e(F, E, P, V)",
				},
				Conclusion: "card(nf_stabilizer(F, E, W)) = nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W)",
			},
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P, W *Expr[Set[Complex]],
					t *Expr[Complex],
					integerRing, chosen, finiteFibre, fibreAction, transitive, finiteGroup, splitting, automorphisms,
					residueData, tInF, thresholds Fact,
				) {
					relative := a.TermAs[group.GroupOps[Permutation[Complex]]]("nf_relative_group(F, E)")
					groupCarrier := a.TermAs[Set[Permutation[Complex]]]("nf_relative_group(F, E).carrier")
					fibre := a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)")
					conjugation := a.TermAs[Fun3[Permutation[Complex], Set[Complex], Complex, Bool]](
						"λg:permutation(complex). λV:set(complex). image(permutation_map(g), V)")
					localDegree := a.TermAs[Nat]("nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W)")
					uniform := a.Have(
						"every prime above P has the e·f of W",
						Statement{
							Binders:    "∀V:set(complex).",
							Hypotheses: []string{"V ∈ nf_fibre(F, E, P)"},
							Conclusion: "nf_rel_e(F, E, P, V) * nf_rel_f(F, E, P, V) = " +
								"nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W)",
						},
						Derive(func(b *Argument) {
							V := b.FixAs[Set[Complex]]("V")
							above := b.Assume()
							g, gFacts := b.ObtainAs[Permutation[Complex]](
								"V is g(W) for some g in the group",
								"∃g:permutation(complex). g ∈ nf_relative_group(F, E).carrier ∧ image(permutation_map(g), W) = V",
								By(
									transitive,
									above,
									set_basic.InImage.At(
										b.TermAs[Fun2[Permutation[Complex], Complex, Bool]](
											"λg:permutation(complex). image(permutation_map(g), W)"),
										groupCarrier,
										V)))
							gAutomorphism := b.Have(
								"g is an automorphism of the integers of E fixing t",
								"ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g)) ∧ permutation_map(g, t) = t",
								By(gFacts, tInF, automorphisms.At(g)))
							sameE := b.Have(
								"W and V share their ramification index",
								"nf_rel_e(F, E, P, W) = nf_rel_e(F, E, P, V)",
								By(
									integerRing,
									gFacts,
									gAutomorphism,
									above,
									chosen,
									thresholds.At(V),
									thresholds.At(W),
									residueData.At(W),
									At(
										conjugateThresholds,
										b.TermAs[RingOps[Complex]]("nf_integers(E)"),
										W,
										V,
										g,
										t,
										b.TermAs[Nat]("nf_rel_e(F, E, P, W)"),
										b.TermAs[Nat]("nf_rel_e(F, E, P, V)"))))
							sameF := b.Have(
								"and their residue degree",
								"nf_rel_f(F, E, P, W) = nf_rel_f(F, E, P, V)",
								By(
									gFacts,
									gAutomorphism,
									above,
									chosen,
									residueData.At(V),
									residueData.At(W),
									At(conjugateResidueDegree, F, E, P, W, V, g)))
							b.Show(
								"so they share e·f",
								By(sameE, sameF))
						}))
					total := a.Have(
						"the group order is |fibre|·e·f at W",
						"card(nf_relative_group(F, E).carrier) = "+
							"card(nf_fibre(F, E, P)) * (nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W))",
						By(
							splitting,
							finiteFibre,
							uniform,
							nat_sum.Congruence.At(
								fibre,
								a.TermAs[Fun[Set[Complex], Nat]]("λV:set(complex). nf_rel_e(F, E, P, V) * nf_rel_f(F, E, P, V)"),
								a.TermAs[Fun[Set[Complex], Nat]]("λV:set(complex). nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W)")),
							nat_sum.SumConst.At(fibre, localDegree)))
					orbit := a.Have(
						"the orbit of W is the fibre",
						"group_orbit(nf_relative_group(F, E), "+
							"    λg:permutation(complex). λV:set(complex). image(permutation_map(g), V), "+
							"    W) = "+
							"nf_fibre(F, E, P)",
						By(transitive, group_action.GroupOrbitDef.At(relative, conjugation, W)))
					stabilizer := a.Have(
						"the stabilizer of W is the decomposition group",
						"group_stabilizer(nf_relative_group(F, E), "+
							"    λg:permutation(complex). λV:set(complex). image(permutation_map(g), V), "+
							"    W) = "+
							"nf_stabilizer(F, E, W)",
						By(group_action.GroupStabilizerDef.At(relative, conjugation, W), NfStabilizerDef.At(F, E, W)))
					a.Show(
						"orbit–stabilizer: the stabilizer of W has order e·f",
						By(
							stabilizer,
							fibreAction,
							finiteGroup,
							chosen,
							orbit,
							total,
							group_action.TransitiveStabilizerOrder.At(relative, fibre, conjugation, W, localDegree)))
				})
			// The decomposition group D of W reduces onto the Galois group of
			// the residue field at W over the image k of the integers of F, every
			// residue automorphism over k lifting to D; its kernel is the inertia
			// group, of order e, and the lifts of Frobenius are the Frobenius
			// elements at W, unique when e = 1.
			residueAction := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀k:set(set(complex)).",
				Hypotheses: []string{
					"integral_domain_on(nf_integers(E))",
					"nf_integers(E).sub = complex_sub",
					"nf_integers(E).mul = complex_mul",
					"nf_integers(E).one = &1",
					"W ∈ nf_fibre(F, E, P)",
					"finite(nf_fibre(F, E, P))",
					"∀V:set(complex). " +
						"    V ∈ nf_fibre(F, E, P) ⇒ " +
						"    prime_ideal(nf_integers(E), V) ∧ " +
						"    maximal_ideal(nf_integers(E), V) ∧ " +
						"    nf_integers(F).carrier ∩ V = P",
					"nf_integers(E).carrier ⊆ E.carrier",
					"nf_integers(F).carrier = nf_integers(E).carrier ∩ F.carrier",
					"∀g:permutation(complex). " +
						"    g ∈ nf_relative_group(F, E).carrier ⇒ " +
						"    ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g)) ∧ " +
						"    (∀x:complex. x ∈ F.carrier ⇒ permutation_map(g, x) = x)",
					"∀g:permutation(complex). ∀V:set(complex). " +
						"    g ∈ nf_relative_group(F, E).carrier ∧ V ∈ nf_fibre(F, E, P) ⇒ " +
						"    image(permutation_map(g), V) ∈ nf_fibre(F, E, P)",
					"group_action(nf_relative_group(F, E), " +
						"    nf_fibre(F, E, P), " +
						"    λg:permutation(complex). λV:set(complex). image(permutation_map(g), V))",
					"group_action(nf_relative_group(F, E), nf_integers(E).carrier, permutation_map)",
					"finite(nf_relative_group(F, E).carrier)",
					"nf_relative_group(F, E).inv = permutation_inverse",
					"fixed_field(E.carrier, nf_relative_group(F, E).carrier) = F.carrier",
					"field_on(ideal_quotient_field(nf_integers(E), W))",
					"finite(ideal_quotient_field(nf_integers(E), W).carrier)",
					"subfield(ideal_quotient_field(nf_integers(E), W), k)",
					"k = image(ideal_quotient_projection(nf_integers(E), W), nf_integers(F).carrier)",
					"card(k) = number_ideal_norm(field_ring(F), P)",
					"extension_degree(ideal_quotient_field(nf_integers(E), W), " +
						"    k, " +
						"    ideal_quotient_field(nf_integers(E), W).carrier) = " +
						"nf_rel_f(F, E, P, W)",
					"card(nf_stabilizer(F, E, W)) = nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W)",
				},
				Conclusion: "card(nf_inertia(F, E, W)) = nf_rel_e(F, E, P, W) ∧ " +
					"(∃g:permutation(complex). " +
					"    nf_frobenius(F, E, P, W, g) ∧ " +
					"    (nf_rel_e(F, E, P, W) = 1 ⇒ " +
					"        ∀h:permutation(complex). nf_frobenius(F, E, P, W, h) ⇒ h = g)) ∧ " +
					"(∀u:(set(complex) → set(complex)). " +
					"    ring_isomorphism(ideal_quotient_ring(nf_integers(E), W), " +
					"        ideal_quotient_ring(nf_integers(E), W), " +
					"        u) ∧ " +
					"    (∀x:complex. " +
					"        x ∈ nf_integers(F).carrier ⇒ " +
					"        u(ideal_quotient_projection(nf_integers(E), W, x)) = " +
					"        ideal_quotient_projection(nf_integers(E), W, x)) ⇒ " +
					"    ∃g:permutation(complex). " +
					"        g ∈ nf_stabilizer(F, E, W) ∧ " +
					"        (∀y:complex. " +
					"            y ∈ nf_integers(E).carrier ⇒ " +
					"            u(ideal_quotient_projection(nf_integers(E), W, y)) = " +
					"            ideal_quotient_projection(nf_integers(E), W, permutation_map(g, y))))",
			},
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P, W *Expr[Set[Complex]],
					k *Expr[Set[Set[Complex]]],
					integerDomain, integerSub, integerMul, integerOne, chosen, finiteFibre, fibrePrimes, integersInE,
					baseIntegers, automorphisms, fibreKept, fibreAction, integerAction, finiteGroup, inverse,
					fixedF, residueField, finiteResidues, residueSubfield, residuesOfBase, baseResidueSize, residueDegree,
					decompositionOrder Fact,
				) {
					integers := a.TermAs[RingOps[Complex]]("nf_integers(E)")
					relative := a.TermAs[group.GroupOps[Permutation[Complex]]]("nf_relative_group(F, E)")
					groupCarrier := a.TermAs[Set[Permutation[Complex]]]("nf_relative_group(F, E).carrier")
					fibre := a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)")
					stabilizerSet := a.TermAs[Set[Permutation[Complex]]]("nf_stabilizer(F, E, W)")
					baseIntegerCarrier := a.TermAs[Set[Complex]]("nf_integers(F).carrier")
					residueOps := a.TermAs[FieldOps[Set[Complex]]]("ideal_quotient_field(nf_integers(E), W)")
					residueCarrier := a.TermAs[Set[Set[Complex]]]("ideal_quotient_field(nf_integers(E), W).carrier")
					conjugation := a.TermAs[Fun3[Permutation[Complex], Set[Complex], Complex, Bool]](
						"λg:permutation(complex). λV:set(complex). image(permutation_map(g), V)")
					D, DDef := a.LetAs[group.GroupOps[Permutation[Complex]]](
						"D", "restrict_group(nf_relative_group(F, E), nf_stabilizer(F, E, W))")
					ring := a.Have(
						"the integers of E form a commutative ring",
						"comm_ring_on(nf_integers(E))",
						By(integerDomain, integral_domain.Ring.At(integers)))
					primeW := a.Have(
						"W is a prime ideal",
						"prime_ideal(nf_integers(E), W) ∧ ring_ideal(nf_integers(E), W)",
						By(chosen, fibrePrimes.At(W), ring_ideal.PrimeIdealIdeal.At(integers, W)))
					maximals := a.Have(
						"every prime above P is maximal",
						"∀V:set(complex). V ∈ nf_fibre(F, E, P) ⇒ maximal_ideal(nf_integers(E), V)",
						By(fibrePrimes))
					isGroup := a.Have(
						"the relative group is a group",
						"group_on(nf_relative_group(F, E))",
						By(fibreAction, group_action.ActingGroup.At(relative, fibre, conjugation)))
					decompositionGroup := a.Have(
						"D is a group on the decomposition group, which lies in the relative group",
						"group_on(D) ∧ nf_stabilizer(F, E, W) ⊆ nf_relative_group(F, E).carrier",
						By(
							Normalized,
							isGroup,
							DDef,
							DecompositionSubgroup.At(F, E, W),
							group.SubgroupGroupOn.At(relative, stabilizerSet)))
					operations := a.Have(
						"D has the decomposition group as carrier and composes as maps",
						"D.carrier = nf_stabilizer(F, E, W) ∧ D.mul = permutation_compose",
						By(Normalized, isGroup, DDef, DecompositionSubgroup.At(F, E, W)))
					finiteD := a.Have(
						"D is finite",
						"finite(D.carrier)",
						By(
							Normalized,
							finiteGroup,
							operations,
							decompositionGroup,
							finite_set.FiniteSubset.At(stabilizerSet, groupCarrier)))
					carrierD := a.Have(
						"D consists of the elements of the relative group fixing W",
						"D.carrier = "+
							"{g:permutation(complex) | g ∈ nf_relative_group(F, E).carrier ∧ image(permutation_map(g), W) = W}",
						By(operations, NfStabilizerDef.At(F, E, W)))
					membership := a.Have(
						"an element lies in D exactly when it lies in the relative group and fixes W",
						"∀g:permutation(complex). "+
							"    g ∈ D.carrier ⇔ g ∈ nf_relative_group(F, E).carrier ∧ image(permutation_map(g), W) = W",
						a.ForEach(func(g *Expr[Permutation[Complex]]) Action {
							return BySets(carrierD)
						}))
					baseInside := a.Have(
						"the integers of F lie in those of E and in F",
						"nf_integers(F).carrier ⊆ nf_integers(E).carrier ∧ nf_integers(F).carrier ⊆ F.carrier",
						BySets(baseIntegers))
					stabilizing := a.Have(
						"each element of D is an automorphism of the integers of E fixing W and the integers of F",
						Statement{
							Binders:    "∀g:permutation(complex).",
							Hypotheses: []string{"g ∈ D.carrier"},
							Conclusion: "ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g)) ∧ " +
								"image(permutation_map(g), W) = W ∧ " +
								"(∀x:complex. x ∈ nf_integers(F).carrier ⇒ permutation_map(g, x) = x)",
						},
						Derive(func(b *Argument) {
							g := b.FixAs[Permutation[Complex]]("g")
							b.Show(
								"g fixes F, which holds the integers of F",
								BySets(b.Assume(), membership.At(g), automorphisms.At(g), baseInside))
						}))
					inversesIn := a.Have(
						"the relative group holds the inverse of each element",
						Statement{
							Binders:    "∀g:permutation(complex).",
							Hypotheses: []string{"g ∈ nf_relative_group(F, E).carrier"},
							Conclusion: "permutation_inverse(g) ∈ nf_relative_group(F, E).carrier",
						},
						By(isGroup, inverse, At(group.InvIn.Inst[Permutation[Complex]](), relative)))
					movesW := a.Have(
						"each element of the relative group is an automorphism of the integers moving W within the fibre",
						Statement{
							Binders:    "∀g:permutation(complex).",
							Hypotheses: []string{"g ∈ nf_relative_group(F, E).carrier"},
							Conclusion: "ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g)) ∧ " +
								"image(permutation_map(permutation_inverse(g)), W) ∈ nf_fibre(F, E, P)",
						},
						By(automorphisms, inversesIn, chosen, fibreKept))
					lifts := a.Have(
						"every residue automorphism fixing the residues of the integers of F is induced by D",
						Statement{
							Binders: "∀u:(set(complex) → set(complex)).",
							Hypotheses: []string{
								"ring_isomorphism(ideal_quotient_ring(nf_integers(E), W), " +
									"    ideal_quotient_ring(nf_integers(E), W), " +
									"    u)",
								"∀x:complex. " +
									"    x ∈ nf_integers(F).carrier ⇒ " +
									"    u(ideal_quotient_projection(nf_integers(E), W, x)) = " +
									"    ideal_quotient_projection(nf_integers(E), W, x)",
							},
							Conclusion: "∃g:permutation(complex). " +
								"    g ∈ D.carrier ∧ " +
								"    (∀y:complex. " +
								"        y ∈ nf_integers(E).carrier ⇒ " +
								"        u(ideal_quotient_projection(nf_integers(E), W, y)) = " +
								"        ideal_quotient_projection(nf_integers(E), W, permutation_map(g, y)))",
						},
						Derive(func(b *Argument) {
							u := b.FixAs[Fun[Set[Complex], Set[Complex]]]("u")
							given := b.Assume()
							g, gFacts := b.ObtainAs[Permutation[Complex]](
								"u lifts to an element g of the relative group fixing W",
								"∃g:permutation(complex). "+
									"    g ∈ nf_relative_group(F, E).carrier ∧ "+
									"    image(permutation_map(g), W) = W ∧ "+
									"    (∀y:complex. "+
									"        y ∈ nf_integers(E).carrier ⇒ "+
									"        u(ideal_quotient_projection(nf_integers(E), W, y)) = "+
									"        ideal_quotient_projection(nf_integers(E), W, permutation_map(g, y)))",
								By(
									integerDomain,
									finiteGroup,
									finiteFibre,
									chosen,
									maximals,
									integerAction,
									movesW,
									integersInE,
									fixedF,
									baseIntegers,
									residueField,
									finiteResidues,
									residueSubfield,
									residuesOfBase,
									given,
									decomposition_group.ResidueAutomorphismLift.At(
										integers,
										relative,
										fibre,
										W,
										baseIntegerCarrier,
										b.TermAs[Set[Complex]]("E.carrier"),
										b.TermAs[Set[Complex]]("F.carrier"),
										k,
										u)))
							b.Take(g)
							b.Show(
								"g lies in D",
								By(gFacts, membership.At(g)))
						}))
					d, reduction := a.ObtainAs[Fun[Permutation[Complex], Permutation[Set[Complex]]]](
						"reduction d of D to the Galois group of the residue field over k",
						"∃d:(permutation(complex) → permutation(complex → bool)). "+
							"    group_homomorphism(D, "+
							"        galois_group(ideal_quotient_field(nf_integers(E), W), "+
							"            k, "+
							"            ideal_quotient_field(nf_integers(E), W).carrier), "+
							"        d) ∧ "+
							"    (∀g:permutation(complex). ∀y:complex. "+
							"        g ∈ D.carrier ∧ y ∈ nf_integers(E).carrier ⇒ "+
							"        permutation_map(d(g), ideal_quotient_projection(nf_integers(E), W, y)) = "+
							"        ideal_quotient_projection(nf_integers(E), W, permutation_map(g, y)))",
						By(
							ring,
							primeW,
							residueField,
							decompositionGroup,
							operations,
							baseInside,
							residuesOfBase,
							stabilizing,
							decomposition_group.DecompositionReduction.At(integers, D, W, baseIntegerCarrier, k)))
					reductionParts := a.Conjuncts(
						reduction,
						"d is a homomorphism into the residue Galois group",
						"d(g) acts on residues as g")
					onto := a.Have(
						"every residue automorphism over k lifting to D, d is onto",
						"image(d, D.carrier) = "+
							"galois_group(ideal_quotient_field(nf_integers(E), W), "+
							"    k, "+
							"    ideal_quotient_field(nf_integers(E), W).carrier).carrier",
						By(
							ring,
							primeW,
							residueField,
							residuesOfBase,
							reductionParts[0],
							reductionParts[1],
							lifts,
							decomposition_group.DecompositionReductionOnto.At(integers, D, W, baseIntegerCarrier, k, d)))
					residueGalois := a.Conjuncts(
						GroupPremises(
							residueSubfield,
							finiteResidues,
							finite_field.FiniteFieldGalois.Read(residueField).At(k)),
						"the residue field has finitely many automorphisms over k",
						"as many as its degree over k",
						"arithmetic Frobenius is one of them")
					galoisCarrier := field_automorphism.GaloisGroupCarrier.At(residueOps, k, residueCarrier)
					galoisOrder := a.Have(
						"the residue Galois group has order f",
						"card(galois_group(ideal_quotient_field(nf_integers(E), W), "+
							"        k, "+
							"        ideal_quotient_field(nf_integers(E), W).carrier).carrier) = "+
							"nf_rel_f(F, E, P, W)",
						By(residueGalois[1], residueDegree, galoisCarrier))
					p, frobenius := a.ObtainAs[Permutation[Set[Complex]]](
						"arithmetic Frobenius p in the residue Galois group",
						"∃p:permutation(complex → bool). "+
							"    p ∈ "+
							"    galois_group(ideal_quotient_field(nf_integers(E), W), "+
							"        k, "+
							"        ideal_quotient_field(nf_integers(E), W).carrier).carrier ∧ "+
							"    (∀z:set(complex). "+
							"        z ∈ ideal_quotient_field(nf_integers(E), W).carrier ⇒ "+
							"        permutation_map(p, z) = "+
							"        monoid_pow(ideal_quotient_field(nf_integers(E), W).mul, "+
							"            ideal_quotient_field(nf_integers(E), W).one, "+
							"            z, "+
							"            card(k)))",
						By(residueGalois[2], galoisCarrier))
					orderD := a.Have(
						"D has order e·f",
						"card(D.carrier) = nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W)",
						By(operations, decompositionOrder))
					keepsIntegers := a.Have(
						"each g in D keeps the integers of E, and d(g) acts on their residues as g",
						Statement{
							Binders:    "∀g:permutation(complex). ∀y:complex.",
							Hypotheses: []string{"g ∈ D.carrier", "y ∈ nf_integers(E).carrier"},
							Conclusion: "permutation_map(g, y) ∈ nf_integers(E).carrier ∧ " +
								"permutation_map(d(g), ideal_quotient_projection(nf_integers(E), W, y)) = " +
								"ideal_quotient_projection(nf_integers(E), W, permutation_map(g, y))",
						},
						Derive(func(b *Argument) {
							g, y := b.FixAs[Permutation[Complex]]("g"), b.FixAs[Complex]("y")
							given := b.Assume()
							gMap := b.TermAs[Fun[Complex, Complex]]("permutation_map(g)")
							b.Show(
								"g is an automorphism of the integers of E",
								By(
									given,
									stabilizing.At(g),
									reductionParts[1].At(g, y),
									ring_homomorphism.RingIsomorphismDef.At(integers, integers, gMap),
									set_image.FunInImage.At(gMap, b.TermAs[Set[Complex]]("nf_integers(E).carrier"), y)))
						}))
					inertiaAndFrobenius := a.Have(
						"the kernel of d has order e, and Frobenius lifts to D, uniquely when e = 1",
						"card({g:permutation(complex) | "+
							"        g ∈ D.carrier ∧ "+
							"        (∀y:complex. "+
							"            y ∈ nf_integers(E).carrier ⇒ nf_integers(E).sub(permutation_map(g, y), y) ∈ W)}) = "+
							"nf_rel_e(F, E, P, W) ∧ "+
							"(∃g:permutation(complex). "+
							"    g ∈ D.carrier ∧ "+
							"    (∀y:complex. "+
							"        y ∈ nf_integers(E).carrier ⇒ "+
							"        nf_integers(E).sub(permutation_map(g, y), "+
							"            monoid_pow(nf_integers(E).mul, nf_integers(E).one, y, card(k))) ∈ "+
							"        W) ∧ "+
							"    (nf_rel_e(F, E, P, W) = 1 ⇒ "+
							"        ∀h:permutation(complex). "+
							"            h ∈ D.carrier ∧ "+
							"            (∀y:complex. "+
							"                y ∈ nf_integers(E).carrier ⇒ "+
							"                nf_integers(E).sub(permutation_map(h, y), "+
							"                    monoid_pow(nf_integers(E).mul, nf_integers(E).one, y, card(k))) ∈ "+
							"                W) ⇒ "+
							"            h = g))",
						By(
							ring,
							primeW,
							residueField,
							reductionParts[0],
							onto,
							finiteD,
							orderD,
							galoisOrder,
							frobenius,
							keepsIntegers,
							decomposition_group.InertiaOrderAndFrobenius.At(
								integers,
								D,
								W,
								k,
								d,
								p,
								a.TermAs[Nat]("nf_rel_e(F, E, P, W)"),
								a.TermAs[Nat]("nf_rel_f(F, E, P, W)"))))
					inertia := a.Have(
						"the kernel of d is the inertia group, of order e",
						"card(nf_inertia(F, E, W)) = nf_rel_e(F, E, P, W)",
						By(inertiaAndFrobenius, operations, integerSub, NfInertiaDef.At(F, E, W)))
					frobeniusElements := a.Have(
						"the Frobenius elements at W are the lifts of Frobenius to D",
						"∀g:permutation(complex). "+
							"    nf_frobenius(F, E, P, W, g) ⇔ "+
							"    g ∈ D.carrier ∧ "+
							"    (∀y:complex. "+
							"        y ∈ nf_integers(E).carrier ⇒ "+
							"        nf_integers(E).sub(permutation_map(g, y), "+
							"            monoid_pow(nf_integers(E).mul, nf_integers(E).one, y, card(k))) ∈ "+
							"        W)",
						a.ForEach(func(g *Expr[Permutation[Complex]]) Action {
							return By(
								operations,
								integerSub,
								integerMul,
								integerOne,
								baseResidueSize,
								NfFrobeniusDef.At(F, E, P, W, g))
						}))
					frobeniusExists := a.Have(
						"so a Frobenius element exists, unique when e = 1",
						"∃g:permutation(complex). "+
							"    nf_frobenius(F, E, P, W, g) ∧ "+
							"    (nf_rel_e(F, E, P, W) = 1 ⇒ ∀h:permutation(complex). nf_frobenius(F, E, P, W, h) ⇒ h = g)",
						By(inertiaAndFrobenius, frobeniusElements))
					a.Show(
						"inertia has order e, Frobenius exists, and residue automorphisms lift to the decomposition group",
						By(inertia, frobeniusExists, lifts, operations))
				})
			// With t a uniformizer of P, nonzero in E, the order of t at each
			// prime above P is its ramification index, and powers of a prime are
			// read off the order: t lies in the n-th power exactly when n ≤ e.
			uniformizerThresholds := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex). ∀P:set(complex). ∀t:complex. ∀V:set(complex). ∀n:num.",
				Hypotheses: []string{
					"t ≠ E.zero",
					"∀V:set(complex). V ∈ nf_fibre(F, E, P) ⇒ nf_order(E, V, t) = nf_rel_e(F, E, P, V)",
					"∀V:set(complex). " +
						"    V ∈ nf_fibre(F, E, P) ⇒ " +
						"    ∀n:num. t ∈ ideal_pow(nf_integers(E), V, n) ⇔ t = E.zero ∨ n ≤ nf_order(E, V, t)",
					"V ∈ nf_fibre(F, E, P)",
				},
				Conclusion: "t ∈ ideal_pow(nf_integers(E), V, n) ⇔ n ≤ nf_rel_e(F, E, P, V)",
			},
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P *Expr[Set[Complex]],
					t *Expr[Complex],
					V *Expr[Set[Complex]],
					n *Expr[Nat],
					nonzero, orders, powers, above Fact,
				) {
					a.Show(
						"the order of t at V is e, and t lies in the n-th power of V exactly when n is at most its order",
						By(
							Normalized,
							nonzero,
							above,
							powers.At(V, n),
							orders.At(V),
							int_embed.OfNumLe.At(n, a.TermAs[Nat]("nf_rel_e(F, E, P, V)"))))
				})
			// The integers of F are the elements of F integral over the rational
			// integers, which F and E share; restricting E's field ring to F and
			// then to them restricts it to them at once.
			baseIntegerIntersection := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex).",
				Hypotheses: []string{
					"field_ring(F) = restrict_ring(field_ring(E), F.carrier)",
					"integer_image(field_ring(F)) = integer_image(field_ring(E))",
					"F.carrier ⊆ E.carrier",
				},
				Conclusion: "nf_integers(F).carrier = nf_integers(E).carrier ∩ F.carrier",
			},
				func(a *Argument, F, E *Expr[FieldOps[Complex]], restriction, sameRationals, inside Fact) {
					twice := a.Have(
						"restricting to F and then to the rational integers restricts E's field ring to them",
						"restrict_ring(field_ring(F), integer_image(field_ring(F))) = "+
							"restrict_ring(field_ring(E), integer_image(field_ring(E)))",
						By(
							Normalized,
							sameRationals,
							restriction,
							module_record.RestrictRingTwice.At(
								a.TermAs[RingOps[Complex]]("field_ring(E)"),
								a.TermAs[Set[Complex]]("F.carrier"),
								a.TermAs[Set[Complex]]("integer_image(field_ring(E))"))))
					a.Show(
						"the integers of F are the integers of E lying in F",
						Simp(Fwd(NfIntegersDef), Fwd(module_record.RestrictRingDef), Fwd(module_record.RingCarrierDef)),
						Simp(Fwd(integral_closure.RingOfIntegersDef), Fwd(twice)),
						Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingCarrierDef)),
						BySets(inside))
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				F, E *Expr[FieldOps[Complex]],
				P, W *Expr[Set[Complex]],
				extension, basePrime, chosen, galois Fact,
			) {
				baseData := a.Have(
					"F and E are hosts, F a subfield of E whose field ring and rational integers are E's restricted",
					"nf_host(F) ∧ "+
						"nf_host(E) ∧ "+
						"subfield(E, F.carrier) ∧ "+
						"F.carrier ⊆ E.carrier ∧ "+
						"field_ring(F) = restrict_ring(field_ring(E), F.carrier) ∧ "+
						"integer_image(field_ring(F)) = integer_image(field_ring(E))",
					By(extension, ExtensionSubfield.At(F, E)))
				integerIntersection := a.Have(
					"the integers of F are the integers of E lying in F",
					"nf_integers(F).carrier = nf_integers(E).carrier ∩ F.carrier",
					By(baseData, At(baseIntegerIntersection, F, E)))
				upperIntegerData := a.Have(
					"the integers of E form a subring of E",
					"field_on(E) ∧ "+
						"number_field(E) ∧ "+
						"comm_ring_on(nf_integers(E)) ∧ "+
						"nf_integers(E) = restrict_ring(field_ring(E), nf_integers(E).carrier) ∧ "+
						"subring(field_ring(E), nf_integers(E).carrier)",
					By(baseData, IntegersSubring.At(E), IntegersCommRing.At(E)))
				hostOperations := a.Have(
					"F and E carry the complex operations",
					"F.zero = &0 ∧ "+
						"E.zero = &0 ∧ "+
						"E.one = &1 ∧ "+
						"E.mul = complex_mul ∧ "+
						"E.sub = complex_sub ∧ "+
						"field_ring(E).carrier = E.carrier",
					By(
						baseData,
						HostComplexOperations.At(F),
						HostComplexOperations.At(E),
						HostRestriction.At(E),
						HostRingOperations.At(E)))
				upperDomain := a.Have(
					"the integers of E form an integral domain inside E",
					"integral_domain_on(nf_integers(E)) ∧ nf_integers(E).carrier ⊆ E.carrier",
					By(
						Normalized,
						upperIntegerData,
						hostOperations,
						field.SubringOfFieldDomain.At(E, a.TermAs[Set[Complex]]("nf_integers(E).carrier")),
						comm_ring.SubringSubset.At(
							a.TermAs[RingOps[Complex]]("field_ring(E)"),
							a.TermAs[Set[Complex]]("nf_integers(E).carrier"))))
				restrictedOperations := a.Have(
					"restricting E's field ring keeps its operations",
					"restrict_ring(field_ring(E), nf_integers(E).carrier).sub = E.sub ∧ "+
						"restrict_ring(field_ring(E), nf_integers(E).carrier).mul = E.mul ∧ "+
						"restrict_ring(field_ring(E), nf_integers(E).carrier).zero = E.zero ∧ "+
						"restrict_ring(field_ring(E), nf_integers(E).carrier).one = E.one",
					Simp(
						Fwd(module_record.RestrictRingDef),
						Fwd(field.FieldRingDef),
						Fwd(module_record.RingSubDef),
						Fwd(module_record.RingMulDef),
						Fwd(module_record.RingZeroDef),
						Fwd(module_record.RingOneDef)),
					Basic())
				integerOperations := a.Have(
					"the integers of E compute with the complex operations",
					"nf_integers(E).zero = &0 ∧ "+
						"nf_integers(E).one = &1 ∧ "+
						"nf_integers(E).one = E.one ∧ "+
						"nf_integers(E).mul = complex_mul ∧ "+
						"nf_integers(E).mul = E.mul ∧ "+
						"nf_integers(E).sub = complex_sub",
					By(upperIntegerData, hostOperations, restrictedOperations))
				baseField := a.Have(
					"F is a number field",
					"number_field(F) ∧ field_on(F)",
					By(baseData, IntegersSubring.At(F)))
				rationalIntegers := a.Have(
					"F holds the rational integers of E",
					"integer_image(field_ring(E)) ⊆ F.carrier",
					BySets(baseData, baseField, integerIntersection, integral_closure.IntegralClosureSubring.At(F)))
				basePrimeIntegral := a.Have(
					"P consists of integers of F",
					"P ⊆ nf_integers(F).carrier",
					By(baseData, basePrime, NonzeroPrimeIdeal.At(F, P)))
				primeFibre := a.Have(
					"the primes above P are maximal and contract to P",
					Statement{
						Binders:    "∀V:set(complex).",
						Hypotheses: []string{"V ∈ nf_fibre(F, E, P)"},
						Conclusion: "prime_ideal(nf_integers(E), V) ∧ " +
							"maximal_ideal(nf_integers(E), V) ∧ " +
							"nf_integers(F).carrier ∩ V = P",
					},
					Derive(func(b *Argument) {
						V := b.FixAs[Set[Complex]]("V")
						above := b.Assume()
						contraction := b.Have(
							"V is a nonzero prime contracting to P",
							"nf_prime(E, V) ∧ nf_integers(F).carrier ∩ V = P",
							By(extension, basePrime, above, PrimeAboveContraction.At(F, E, P, V)))
						b.Show(
							"a nonzero prime of the integers is maximal",
							By(baseData, contraction, NonzeroPrimeIdeal.At(E, V)))
					}))
				splitting := a.Conjuncts(
					GroupPremises(extension, basePrime, chosen, RelativePrimeSplitting.At(F, E, P, W)),
					"finitely many primes lie above P",
					"Σ e·f over them is [E : F]",
					"e is multiplicative along the tower",
					"f is multiplicative along the tower",
					"orders at W restrict to e times orders at P",
					"e and f are multiplicative along longer towers")
				finiteFibre, degreeSum := splitting[0], splitting[1]
				residueNorms := a.Have(
					"the residue rings above P have the ideal norms as sizes over one rational prime",
					Statement{
						Binders:    "∀V:set(complex).",
						Hypotheses: []string{"V ∈ nf_fibre(F, E, P)"},
						Conclusion: "ring_ideal(nf_integers(E), V) ∧ " +
							"finite(ideal_quotient_ring(nf_integers(E), V).carrier) ∧ " +
							"card(ideal_quotient_ring(nf_integers(E), V).carrier) = number_ideal_norm(field_ring(E), V) ∧ " +
							"nf_below(E, V) = nf_below(F, P)",
					},
					Derive(func(b *Argument) {
						V := b.FixAs[Set[Complex]]("V")
						above := b.Assume()
						upperPrime := b.Have(
							"V is a nonzero prime",
							"nf_prime(E, V)",
							By(extension, basePrime, above, PrimeAboveContraction.At(F, E, P, V)))
						b.Show(
							"read the residue size and the rational prime under V",
							By(
								extension,
								basePrime,
								baseData,
								above,
								upperPrime,
								NonzeroPrimeIdeal.At(E, V),
								ResidueField.At(E, V),
								CommonRationalPrime.At(F, E, P, V)))
					}))
				t, uniformizer := a.ObtainAs[Complex](
					"a uniformizer t of P",
					"∃t:complex. t ∈ P ∧ t ≠ F.zero ∧ nf_order(F, P, t) = 1",
					By(baseData, basePrime, PrimeUniformizer.At(F, P)),
					Named("t"))
				tIntegral := a.Have(
					"t is a nonzero integer of E lying in F",
					"t ∈ F.carrier ∧ t ∈ nf_integers(E).carrier ∧ t ≠ E.zero ∧ t ≠ &0",
					BySets(uniformizer, basePrimeIntegral, integerIntersection, hostOperations))
				tOrders := a.Have(
					"the order of t at each prime above P is its ramification index",
					"∀V:set(complex). V ∈ nf_fibre(F, E, P) ⇒ nf_order(E, V, t) = int_of_num(nf_rel_e(F, E, P, V))",
					Derive(func(b *Argument) {
						V := b.FixAs[Set[Complex]]("V")
						above := b.Assume()
						restriction := b.Have(
							"orders at V restrict to e times orders at P",
							Statement{
								Binders:    "∀x:complex.",
								Hypotheses: []string{"x ∈ F.carrier", "x ≠ &0"},
								Conclusion: "nf_order(E, V, x) = int_of_num(nf_rel_e(F, E, P, V)) * nf_order(F, P, x)",
							},
							By(extension, basePrime, above, RelativePrimeSplitting.At(F, E, P, V)))
						b.Show(
							"t has order 1 at P",
							By(
								Normalized,
								tIntegral,
								restriction.At(t),
								uniformizer,
								int_ring.MulRightIdentity.At(b.TermAs[Int]("int_of_num(nf_rel_e(F, E, P, V))"))))
					}))
				primePowers := a.Have(
					"prime powers above P are read off the order of t",
					Statement{
						Binders:    "∀V:set(complex).",
						Hypotheses: []string{"V ∈ nf_fibre(F, E, P)"},
						Conclusion: "∀n:num. " +
							"    t ∈ ideal_pow(nf_integers(E), V, n) ⇔ t = E.zero ∨ int_of_num(n) ≤ nf_order(E, V, t)",
					},
					Derive(func(b *Argument) {
						V := b.FixAs[Set[Complex]]("V")
						above := b.Assume()
						n := b.FixAs[Nat]("n")
						upperPrime := b.Have(
							"V is a nonzero prime",
							"nf_prime(E, V)",
							By(extension, basePrime, above, PrimeAboveContraction.At(F, E, P, V)))
						b.Show(
							"the order test at V, t being an integer of E",
							By(baseData, upperPrime, tIntegral, PrimePowerMembership.At(E, V, n, t)))
					}))
				thresholds := a.Have(
					"t lies in the n-th power of a prime V above P exactly when n is at most e at V",
					Statement{
						Binders:    "∀V:set(complex).",
						Hypotheses: []string{"V ∈ nf_fibre(F, E, P)"},
						Conclusion: "∀n:num. t ∈ ideal_pow(nf_integers(E), V, n) ⇔ n ≤ nf_rel_e(F, E, P, V)",
					},
					By(tIntegral, primePowers, tOrders, At(uniformizerThresholds, F, E, P, t)))
				k, kDef := a.LetAs[Set[Set[Complex]]](
					"k", "image(ideal_quotient_projection(nf_integers(E), W), nf_integers(F).carrier)")
				residueExtension := a.Have(
					"the residue field at W is finite over k, the residue field at P, of degree f",
					"field_on(ideal_quotient_field(nf_integers(E), W)) ∧ "+
						"finite(ideal_quotient_field(nf_integers(E), W).carrier) ∧ "+
						"subfield(ideal_quotient_field(nf_integers(E), W), k) ∧ "+
						"card(k) = number_ideal_norm(field_ring(F), P) ∧ "+
						"extension_degree(ideal_quotient_field(nf_integers(E), W), "+
						"    k, "+
						"    ideal_quotient_field(nf_integers(E), W).carrier) = "+
						"nf_rel_f(F, E, P, W)",
					By(Normalized, extension, basePrime, chosen, kDef, ResidueExtension.At(F, E, P, W)))
				action := a.Conjuncts(
					GroupPremises(
						upperIntegerData,
						baseData,
						galois,
						integerOperations,
						upperDomain,
						basePrimeIntegral,
						integerIntersection,
						rationalIntegers,
						finiteFibre,
						chosen,
						primeFibre,
						At(primesAboveTransitive, F, E, P, W)),
					"the Galois group permutes the primes above P transitively",
					"it acts on the primes above P",
					"it acts on the integers of E",
					"its elements are automorphisms of the integers fixing F",
					"its elements keep the primes above P",
					"it is finite",
					"its order is [E : F]",
					"it composes as maps",
					"its unit is the identity",
					"its inverse is the inverse permutation",
					"its fixed field is F")
				transitive, fibreAction, integerAction, automorphisms, fibreKept :=
					action[0], action[1], action[2], action[3], action[4]
				finiteGroup, order, inverse, fixedF :=
					action[5], action[6], action[9], action[10]
				groupOrder := a.Have(
					"the order of the Galois group is Σ e·f over the primes above P",
					"card(nf_relative_group(F, E).carrier) = "+
						"Σ_{V∈nf_fibre(F, E, P)} nf_rel_e(F, E, P, V) * nf_rel_f(F, E, P, V)",
					By(order, degreeSum))
				decomposition := a.Have(
					"the decomposition group of W has order e·f",
					"card(nf_stabilizer(F, E, W)) = nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W)",
					By(
						upperIntegerData,
						chosen,
						finiteFibre,
						fibreAction,
						transitive,
						finiteGroup,
						groupOrder,
						automorphisms,
						residueNorms,
						tIntegral,
						thresholds,
						At(decompositionOrder, F, E, P, W, t)))
				residueParts := a.Conjuncts(
					GroupPremises(
						upperDomain,
						integerOperations,
						chosen,
						finiteFibre,
						primeFibre,
						integerIntersection,
						automorphisms,
						fibreKept,
						fibreAction,
						integerAction,
						finiteGroup,
						inverse,
						fixedF,
						residueExtension,
						kDef,
						decomposition,
						At(residueAction, F, E, P, W, k)),
					"the inertia group has order e",
					"a Frobenius element exists, unique when e = 1",
					"every residue automorphism over k is induced by the decomposition group")
				a.Show(
					"transitivity, the decomposition order, inertia, Frobenius and the lift of residue automorphisms",
					By(transitive, decomposition, residueParts[0], residueParts[1], residueParts[2]))
			})
		}),
})}
