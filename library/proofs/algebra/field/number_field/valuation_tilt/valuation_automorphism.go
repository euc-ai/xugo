package valuation_tilt

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// AlgebraicValuationAutomorphism — two valuation rings of the algebraic
// numbers above p that cut out one prime of a number field E are carried one
// onto the other by an automorphism of the algebraic numbers fixing E. The
// algebraic numbers are the union of a tower of number fields K(n), Galois
// over ℚ and containing E (AlgebraicNumbersGaloisTower). Both rings meet E in
// the localization at the common prime, so at each level the automorphisms of
// K(n) over E carrying O₁ ∩ K(n) onto O₂ ∩ K(n) form a nonempty finite set
// (AlgebraicValuationConjugate), and restriction to the normal subfield K(n)
// maps the set of level n + 1 into that of level n. König's lemma chooses one
// automorphism at every level, each agreeing with the next on its field; the
// choices along the tower glue to an automorphism of the union fixing E
// (field_automorphism.TowerUnionAutomorphism), which carries O₁ onto O₂
// since each ring is the union of its traces on the K(n).
var AlgebraicValuationAutomorphism = algebraicValuationAutomorphismThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationAutomorphism",
	Key:  "prop_29f3c3dc32976570",
	Reading: "Two valuation rings of the algebraic numbers above p that cut out one prime of a " +
		"number field E are carried one onto the other by an automorphism of the algebraic numbers " +
		"that fixes E pointwise, made a permutation of the complex numbers that moves nothing else.",
	Build: family.Sections(Statement{
		Binders: "∀p:num. ∀O₁ O₂:set(complex). ∀E:field_ops(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O₁)",
			"algebraic_valuation_ring(p, O₂)",
			"nf_host(E)",
			"place_prime(O₁, E) = place_prime(O₂, E)",
		},
		Conclusion: "∃σ:permutation(complex). " +
			"    σ ∈ field_automorphisms(complex_field_ops, E.carrier, algebraic_numbers) ∧ " +
			"    image(permutation_map(σ), O₁) = O₂",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// An automorphism h of M over F carrying O₁ ∩ M onto O₂ ∩ M restricts to
		// the subfield K, Galois over F, and the restriction carries O₁ ∩ K
		// onto O₂ ∩ K: h maps K onto itself and, being one-to-one, carries the
		// trace of a set on K to the trace of its image. O₁ and O₂ are any
		// two sets here; nothing is asked of them as rings.
		restrict := ctx.Lemma(Statement{
			Binders: "∀F K M O₁ O₂:set(complex). ∀h:permutation(complex).",
			Hypotheses: []string{
				"subfield(complex_field_ops, F)",
				"subfield(complex_field_ops, K)",
				"subfield(complex_field_ops, M)",
				"F ⊆ K",
				"K ⊆ M",
				"galois_over(complex_field_ops, F, K)",
				"h ∈ field_automorphisms(complex_field_ops, F, M)",
				"image(permutation_map(h), O₁ ∩ M) = O₂ ∩ M",
			},
			Conclusion: "∃g:permutation(complex). " +
				"    (g ∈ field_automorphisms(complex_field_ops, F, K) ∧ " +
				"        image(permutation_map(g), O₁ ∩ K) = O₂ ∩ K) ∧ " +
				"    (∀x:complex. x ∈ K ⇒ permutation_map(h, x) = permutation_map(g, x))",
		}, func(
			a *Argument,
			F, K, M, O1, O2 *Expr[Set[Complex]],
			h *Expr[symmetric_group.Permutation[Complex]],
			subF, subK, subM, inK, inM, galois, automorphism, carries Fact,
		) {
			restricted := a.Have(
				"h restricts to an automorphism g of K over F, agreeing with h on K",
				"permutation_restrict(K, h) ∈ field_automorphisms(complex_field_ops, F, K) ∧ "+
					"(∀x:complex. x ∈ K ⇒ permutation_map(permutation_restrict(K, h), x) = permutation_map(h, x))",
				By(
					automorphism,
					subF,
					subK,
					subM,
					inK,
					inM,
					galois,
					galois_correspondence.GaloisOverDef,
					At(galois_correspondence.RestrictionAutomorphism.Read(complex_field.FieldOn), F, K, M, h)))
			g := a.TermAs[symmetric_group.Permutation[Complex]]("permutation_restrict(K, h)")
			a.Take(g)
			fixesOutside := a.Have(
				"g moves nothing outside K",
				"permutation_restrict(K, h) ∈ symmetric_group(K)",
				BySets(restricted, At(field_automorphism.AutomorphismsSubgroup.Read(complex_field.FieldOn), F, K)))
			gOnto := a.Have(
				"so g maps K onto K",
				"image(permutation_map(permutation_restrict(K, h)), K) = K",
				By(fixesOutside, symmetric_group.SymmetricGroupMapsOnto.At(K, g)))
			hOnto := a.Have(
				"and so does h, which agrees with g there",
				"image(permutation_map(h), K) = K",
				BySets(gOnto, restricted))
			meet := a.Have(
				"h is one-to-one, so it carries intersections to intersections",
				"image(permutation_map(h), (O₁ ∩ M) ∩ K) = "+
					"image(permutation_map(h), O₁ ∩ M) ∩ image(permutation_map(h), K)",
				By(
					symmetric_group.MapBijective.At(h),
					set_image.ImageInterInj.At(
						a.TermAs[Fun[Complex, Complex]]("permutation_map(h)"),
						a.TermAs[Set[Complex]]("O₁ ∩ M"),
						K)))
			onTraces := a.Have(
				"on O₁ ∩ K, inside M, g acts as h does",
				"image(permutation_map(permutation_restrict(K, h)), O₁ ∩ K) = "+
					"image(permutation_map(h), (O₁ ∩ M) ∩ K)",
				BySets(inM, restricted))
			carriesK := a.Have(
				"so g carries O₁ ∩ K onto (O₂ ∩ M) ∩ K, which is O₂ ∩ K",
				"image(permutation_map(permutation_restrict(K, h)), O₁ ∩ K) = O₂ ∩ K",
				onTraces.Rw(),
				meet.Rw(),
				carries.Rw(),
				hOnto.Rw(),
				BySets(inM))
			a.Show(
				"g is the restriction asked for",
				By(restricted, carriesK))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			p *Expr[Nat],
			O1, O2 *Expr[Set[Complex]],
			E *Expr[FieldOps[Complex]],
			valuation1, valuation2, host, samePrime Fact,
		) {
			C := a.TermAs[FieldOps[Complex]]("complex_field_ops")
			Q := a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
			carrierE := a.TermAs[Set[Complex]]("E.carrier")
			trace := a.Have(
				"O₁ and O₂ meet E in one ring, the localization at their common prime",
				"O₁ ∩ E.carrier = O₂ ∩ E.carrier",
				By(
					host,
					samePrime,
					valuation1,
					valuation2,
					AlgebraicValuationRestriction.At(p, O1, E),
					AlgebraicValuationRestriction.At(p, O2, E)))
			_, tower := a.ObtainAs[Fun[Nat, FieldOps[Complex]]](
				"the algebraic numbers are the union of a tower K of Galois number fields containing E",
				"∃K:num → field_ops(complex). "+
					"    (∀n:num. nf_galois(K(n)) ∧ E.carrier ⊆ K(n).carrier ∧ K(n).carrier ⊆ K(n + 1).carrier) ∧ "+
					"    (∀x:complex. x ∈ algebraic_numbers ⇒ ∃n:num. x ∈ K(n).carrier)",
				By(host, At(AlgebraicNumbersGaloisTower, E)))
			parts := a.Conjuncts(
				tower,
				"each K(n) is Galois, contains E and lies in K(n + 1)",
				"every algebraic number lies in some K(n)")
			fields, covered := parts[0], parts[1]
			subE := a.Have(
				"E is a subfield of ℂ containing ℚ",
				"subfield(complex_field_ops, E.carrier) ∧ rational_image(complex_field_ops) ⊆ E.carrier",
				By(host, number_field_places.HostAlgebraic.At(E)))
			levels := a.Have(
				"each K(n) is a number field inside ℂ, Galois over E",
				"∀n:num. "+
					"    nf_host(K(n)) ∧ "+
					"    subfield(complex_field_ops, K(n).carrier) ∧ "+
					"    galois_over(complex_field_ops, E.carrier, K(n).carrier)",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					Kn := b.TermAs[FieldOps[Complex]]("K(n)")
					carrierKn := b.TermAs[Set[Complex]]("K(n).carrier")
					galoisKn := b.Have(
						"K(n) is a number field Galois over its rationals",
						"nf_host(K(n)) ∧ galois_over(K(n), rational_image(K(n)), K(n).carrier)",
						By(fields.At(n), number_field_places.NfGaloisDef))
					overQ := b.Have(
						"so K(n) is Galois over ℚ inside ℂ",
						"galois_over(complex_field_ops, rational_image(complex_field_ops), K(n).carrier)",
						By(
							Normalized,
							galoisKn,
							number_field_places.HostAlgebraic.At(Kn),
							number_field_places.NfHostDef,
							galois_correspondence.RestrictFieldGalois.At(C, carrierKn, Q, carrierKn)))
					b.Show(
						"so K(n), a number field and a subfield of ℂ, is Galois over the intermediate field E",
						By(
							galoisKn,
							fields.At(n),
							complex_field.ComplexFieldCharacteristicZero,
							rational_image.RationalEmbedding.Read(complex_field.FieldOn),
							subE,
							overQ,
							number_field_places.HostAlgebraic.At(Kn),
							At(galois_correspondence.GaloisTower.Read(complex_field.FieldOn), Q, carrierE, carrierKn)))
				}))
			level, levelDef := a.LetAs[Fun[Nat, Set[symmetric_group.Permutation[Complex]]]](
				"level",
				"λn:num. "+
					"    {h:permutation(complex) | "+
					"        h ∈ field_automorphisms(complex_field_ops, E.carrier, K(n).carrier) ∧ "+
					"        image(permutation_map(h), O₁ ∩ K(n).carrier) = O₂ ∩ K(n).carrier}")
			nonempty := a.Have(
				"every level has a member: an automorphism of K(n) over E carrying O₁ ∩ K(n) onto O₂ ∩ K(n)",
				"∀n:num. ∃g:permutation(complex). g ∈ level(n)",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					Kn := b.TermAs[FieldOps[Complex]]("K(n)")
					carrierKn := b.TermAs[Set[Complex]]("K(n).carrier")
					relative := b.Have(
						"K(n) is Galois over E, its group over E being its automorphisms over E inside ℂ",
						"nf_extension(E, K(n)) ∧ "+
							"galois_over(K(n), E.carrier, K(n).carrier) ∧ "+
							"nf_relative_group(E, K(n)).carrier = "+
							"field_automorphisms(complex_field_ops, E.carrier, K(n).carrier)",
						By(
							host,
							fields.At(n),
							levels.At(n),
							number_field_places.NfExtensionDef,
							number_field_places.NfHostDef,
							number_field_places.NfRelativeGroupDef,
							field_automorphism.GaloisGroupCarrier,
							galois_correspondence.RestrictFieldGalois.At(C, carrierKn, carrierE, carrierKn)))
					g, conjugate := b.ObtainAs[symmetric_group.Permutation[Complex]](
						"the two rings, equal on E, are conjugate over E inside K(n)",
						"∃g:permutation(complex). "+
							"    g ∈ nf_relative_group(E, K(n)).carrier ∧ "+
							"    image(permutation_map(g), O₁ ∩ K(n).carrier) = O₂ ∩ K(n).carrier ∧ "+
							"    (∀x:complex. "+
							"        x ∈ K(n).carrier ∧ x ≠ &0 ⇒ "+
							"        place_value(p, O₂, permutation_map(g, x)) = place_value(p, O₁, x))",
						By(valuation1, valuation2, relative, trace, AlgebraicValuationConjugate.At(p, O1, O2, E, Kn)))
					b.Take(g)
					b.Show(
						"g lies in level n",
						levelDef.Rw(),
						BySets(relative, conjugate))
				}))
			finiteLevels := a.Have(
				"each level is finite",
				"∀n:num. finite(level(n))",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					carrierKn := b.TermAs[Set[Complex]]("K(n).carrier")
					automorphisms := b.TermAs[Set[symmetric_group.Permutation[Complex]]](
						"field_automorphisms(complex_field_ops, E.carrier, K(n).carrier)")
					few := b.Have(
						"K(n) is finite over E, so it has finitely many automorphisms over E",
						"finite(field_automorphisms(complex_field_ops, E.carrier, K(n).carrier))",
						By(
							fields.At(n),
							levels.At(n),
							subE,
							galois_correspondence.GaloisOverDef,
							At(field_automorphism.AutomorphismsBound.Read(complex_field.FieldOn), carrierE, carrierKn)))
					inside := b.Have(
						"level n is a set of them",
						"level(n) ⊆ field_automorphisms(complex_field_ops, E.carrier, K(n).carrier)",
						levelDef.Rw(),
						BySets())
					b.Show(
						"a subset of a finite set is finite",
						By(
							few,
							inside,
							finite_set.FiniteSubset.At(
								b.TermAs[Set[symmetric_group.Permutation[Complex]]]("level(n)"), automorphisms)))
				}))
			parents := a.Have(
				"restricting a member of level n + 1 to K(n) gives a member of level n agreeing with it on K(n)",
				Statement{
					Binders: "∀n:num. ∀y:permutation(complex).",
					Hypotheses: []string{
						"y ∈ level(n + 1)",
					},
					Conclusion: "∃x:permutation(complex). " +
						"    x ∈ level(n) ∧ (∀z:complex. z ∈ K(n).carrier ⇒ permutation_map(y, z) = permutation_map(x, z))",
				},
				levelDef.Rw(),
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					y := b.FixAs[symmetric_group.Permutation[Complex]]("y")
					next := b.TermAs[Nat]("n + 1")
					member := b.Conjuncts(
						b.Assume(),
						"y is an automorphism of K(n + 1) over E",
						"carrying O₁ ∩ K(n + 1) onto O₂ ∩ K(n + 1)")
					b.Show(
						"K(n) is Galois over E, so y restricts to it",
						By(
							subE,
							levels.At(n),
							levels.At(next),
							fields.At(n),
							fields.At(next),
							member[0],
							member[1],
							At(
								restrict,
								carrierE,
								b.TermAs[Set[Complex]]("K(n).carrier"),
								b.TermAs[Set[Complex]]("K(n + 1).carrier"),
								O1,
								O2,
								y)))
				}))
			c, chosen := a.ObtainAs[Fun[Nat, symmetric_group.Permutation[Complex]]](
				"König's lemma chooses a member c(n) of every level, each agreeing on K(n) with the next",
				"∃c:num → permutation(complex). ∀n:num. "+
					"    c(n) ∈ level(n) ∧ "+
					"    (∀z:complex. z ∈ K(n).carrier ⇒ permutation_map(c(n + 1), z) = permutation_map(c(n), z))",
				By(
					finiteLevels,
					parents,
					nonempty,
					At(
						num_segment.KonigLemma,
						level,
						a.TermAs[Fun3[Nat, symmetric_group.Permutation[Complex], symmetric_group.Permutation[Complex], Bool]](
							"λn:num. λh:permutation(complex). λg:permutation(complex). ∀z:complex. "+
								"    z ∈ K(n).carrier ⇒ permutation_map(h, z) = permutation_map(g, z)"))))
			automorphisms := a.Have(
				"each c(n) is an automorphism of the subfield K(n) over E",
				"∀n:num. "+
					"    subfield(complex_field_ops, K(n).carrier) ∧ "+
					"    c(n) ∈ field_automorphisms(complex_field_ops, E.carrier, K(n).carrier)",
				BySets(levelDef, chosen, levels))
			images := a.Have(
				"carrying O₁ ∩ K(n) onto O₂ ∩ K(n)",
				"∀n:num. image(permutation_map(c(n)), O₁ ∩ K(n).carrier) = O₂ ∩ K(n).carrier",
				BySets(levelDef, chosen))
			consecutive := a.Have(
				"and agreeing with c(n + 1) on K(n)",
				"∀n:num. ∀x:complex. x ∈ K(n).carrier ⇒ permutation_map(c(n + 1), x) = permutation_map(c(n), x)",
				By(chosen))
			increasing := a.Have(
				"the tower increases",
				"∀n:num. K(n).carrier ⊆ K(n + 1).carrier",
				By(fields))
			algebraicField := a.Have(
				"the algebraic numbers form a subfield of ℂ containing E",
				"subfield(complex_field_ops, algebraic_numbers) ∧ E.carrier ⊆ algebraic_numbers",
				BySets(
					host,
					AlgebraicNumbersField,
					AlgebraicNumbersGaloisHost,
					complex_field.ComplexFieldOpsDef,
					field.FieldCarrierDef,
					At(field.SubfieldFieldOn.Read(complex_field.FieldOn), a.TermAs[Set[Complex]]("algebraic_numbers"))))
			union := a.Have(
				"the algebraic numbers are exactly the union of the K(n)",
				"∀x:complex. x ∈ algebraic_numbers ⇔ (∃n:num. x ∈ K(n).carrier)",
				Derive(func(b *Argument) {
					algebraicLevels := b.Have(
						"each K(n) consists of algebraic numbers",
						"∀n:num. K(n).carrier ⊆ algebraic_numbers",
						By(levels, AlgebraicNumbersGaloisHost))
					b.Show(
						"every algebraic number lies in some K(n)",
						BySets(covered, algebraicLevels))
				}))
			q, glued := a.ObtainAs[symmetric_group.Permutation[Complex]](
				"the c(n) glue to an automorphism q of the algebraic numbers over E",
				"∃q:permutation(complex). "+
					"    q ∈ field_automorphisms(complex_field_ops, E.carrier, algebraic_numbers) ∧ "+
					"    (∀n:num. ∀x:complex. x ∈ K(n).carrier ⇒ permutation_map(q, x) = permutation_map(c(n), x))",
				By(
					algebraicField,
					union,
					increasing,
					automorphisms,
					consecutive,
					At(
						Read(field_automorphism.TowerUnionAutomorphism, complex_field.FieldOn),
						carrierE,
						a.TermAs[Set[Complex]]("algebraic_numbers"),
						a.TermAs[Fun[Nat, Set[Complex]]]("λn:num. K(n).carrier"),
						c)))
			integral := a.Have(
				"both rings consist of algebraic numbers",
				"O₁ ⊆ algebraic_numbers ∧ O₂ ⊆ algebraic_numbers",
				By(
					valuation1,
					valuation2,
					AlgebraicValuationRingDef,
					AlgebraicValuationIntegrallyClosed.At(O1),
					AlgebraicValuationIntegrallyClosed.At(O2)))
			a.Take(q)
			carried := a.Have(
				"so q carries O₁ onto O₂, each ring being the union of its traces on the K(n)",
				"image(permutation_map(q), O₁) = O₂",
				BySets(union, images, glued, integral))
			a.Show(
				"q is the automorphism asked for",
				By(glued, carried))
		})
	}),
})}
