// places_count.go — the archimedean places of a number field inside ℂ are
// finitely many and not none, its degree is positive, and the weight of a
// place is 1 or 2.

package number_field_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// ArchPlacesFiniteNonempty — a number field inside ℂ has finitely many
// archimedean places, at least one, and positive degree. The places are
// embeddings, finitely many since an integral basis bounds them; the
// inclusion of K into ℂ is an embedding, and it or its conjugate is a place;
// and K has characteristic zero and is a finite extension of ℚ, so its trace
// form is nondegenerate and its degree is not 0.
var ArchPlacesFiniteNonempty = archPlacesFiniteNonemptyThm{family.Add(registry.ProofEntry{
	Name: "ArchPlacesFiniteNonempty",
	Key:  "prop_77eb480b62fd3e3a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "finite(nf_arch(K)) ∧ nf_arch(K) ≠ ∅ ∧ 0 < nf_degree(K)",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		embeddings := a.Have(
			"there are finitely many embeddings, [K:ℚ] of them",
			"finite(nf_embeddings(K))",
			By(host, number_field_places.EmbeddingCount.At(K)))
		inside := a.Conjuncts(
			ArchPlaces.At(K),
			"the places are embeddings",
			"each embedding or its conjugate is a place")
		finitePlaces := a.Have(
			"so the places are finitely many",
			"finite(nf_arch(K))",
			By(embeddings, inside[0], finite_set.FiniteSubset))
		ring := field.RingOn.Read(fieldK)
		inclusion := a.Have(
			"the inclusion of K into ℂ is a ring homomorphism, K computing with ℂ's operations",
			"ring_homomorphism(field_ring(K), complex_ring, λx:complex. COND(x ∈ K.carrier, x, &0))",
			Simp(Fwd(ring_homomorphism.RingHomomorphism)),
			SplitConjAll(
				Case(
					"K is a commutative ring",
					By(ring)),
				Case(
					"so is ℂ",
					By(complex_field.CommRingOn)),
				Case(
					"every value lies in ℂ",
					BySets()),
				Case(
					"a sum of elements of K lies in K, and K adds as ℂ does",
					Derive(func(b *Argument) {
						x := b.FixAs[Complex]("x")
						y := b.FixAs[Complex]("y")
						both := b.Assume()
						b.Show(
							"x + y ∈ K",
							By(
								host,
								both,
								number_field_places.HostOperations,
								field.FieldRingDef,
								At(comm_ring.AddIn.Read(ring), x, y)))
					})),
				Case(
					"a product of elements of K lies in K, and K multiplies as ℂ does",
					Derive(func(b *Argument) {
						x := b.FixAs[Complex]("x")
						y := b.FixAs[Complex]("y")
						both := b.Assume()
						b.Show(
							"x y ∈ K",
							By(
								host,
								both,
								number_field_places.HostOperations,
								field.FieldRingDef,
								At(comm_ring.MulIn.Read(ring), x, y)))
					})),
				Case(
					"the one of K is the one of ℂ",
					By(host, number_field_places.HostOperations, field.FieldRingDef, comm_ring.OneIn.Read(ring)))))
		embedding := a.Have(
			"so it is an embedding, vanishing off K",
			"(λx:complex. COND(x ∈ K.carrier, x, &0)) ∈ nf_embeddings(K)",
			BySets(inclusion, number_field_places.NfEmbeddingsDef))
		nonempty := a.Have(
			"it or its conjugate is a place, so there is one",
			"nf_arch(K) ≠ ∅",
			BySets(embedding, inside[1]))
		positive := a.Have(
			"K has positive degree",
			"0 < nf_degree(K)",
			By(
				Normalized,
				a.Have(
					"K has characteristic zero and contains ℚ",
					"characteristic_zero(field_ring(K)) ∧ subfield(K, rational_image(K))",
					By(numberField, number_field.NumberFieldScalars.Read(fieldK))),
				a.Have(
					"K is a finite extension of ℚ",
					"finite_extension(K, rational_image(K), K.carrier)",
					By(numberField, number_field_places.HostRationalExtension.At(K))),
				number_field_places.NfDegreeDef.At(K),
				field_trace.CharZeroTraceNondegenerate.Read(fieldK).At(
					a.TermAs[Set[Complex]]("rational_image(K)"))))
		a.Show(
			"finitely many places, at least one, and positive degree",
			By(finitePlaces, nonempty, positive))
	}),
})}

// NfMultBounds — the weight of a place lies between 1 and 2: it is 1 at a
// real place and 2 at a complex one.
var NfMultBounds = nfMultBoundsThm{family.Add(registry.ProofEntry{
	Name: "NfMultBounds",
	Key:  "prop_b252c5ed66fb2a3",
	Build: family.Theorem("∀u:(complex → complex). 1 ≤ nf_mult(u) ∧ nf_mult(u) ≤ 2",
		func(a *Argument, u *Expr[Fun[Complex, Complex]]) {
			weight := a.Have(
				"the weight is 1 or 2",
				"nf_mult(u) = 1 ∨ nf_mult(u) = 2",
				By(NfMultDef.At(u)))
			a.Show(
				"either lies between 1 and 2",
				ByArith(weight))
		}),
})}
