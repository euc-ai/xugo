// Embeddings of a finite field extension, and the lifts of the generic
// point to an object of the étale site of the geometric curve: a finite
// extension has finitely many embeddings over its base, and a lift fixes
// the geometric function field, of which the function field of an object
// is a finite extension; so an object has finitely many lifts.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_places"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// etaleLiftsFinite — an object of the étale site of the geometric curve has finitely many lifts of the generic point: each is an embedding in M of its function field, a finite extension of the geometric function field, over the geometric function field, on which it agrees with an automorphism of the ambient field over it.
var etaleLiftsFinite = etaleLiftsFiniteThm{family.Add(registry.ProofEntry{
	Name: "etaleLiftsFinite",
	Key:  "prop_c5fc29ba34f61885",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
		},
		Conclusion: "finite(«placeLifts»(«separableField».carrier, U))",
	}, func(
		a *Argument,
		x Fact,
		U *Expr[etaleChart],
		object Fact,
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
		ambient := a.TermAs[FieldOps[A]]("X.ambient")
		G := a.TermAs[Set[A]]("«geometricField»")
		fieldU := a.TermAs[Set[A]]("etale_chart_field(«separableField», U)")
		closure := a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)")
		extension := a.Have(
			"the function field of U is a finite extension of the geometric "+
				"function field inside M, and the separable closure is a subfield of M",
			"subfield(X.ambient, «geometricField») ∧ "+
				"subfield(X.ambient, etale_chart_field(«separableField», U)) ∧ "+
				"«geometricField» ⊆ etale_chart_field(«separableField», U) ∧ "+
				"finite_extension(X.ambient, «geometricField», etale_chart_field(«separableField», U)) ∧ "+
				"subfield(X.ambient, separable_closure(X.ambient, «geometricField»))",
			By(
				M,
				curveX.Subfield,
				curveX.Smooth,
				object,
				geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t),
				curve_etale_objects.EtaleChartIsCurve.Read(x).At(U),
				curve_etale_objects.SeparableFieldOn.Read(x)))
		E, embeddingsDef := a.LetAs[Set[Fun[A, A]]](
			"E",
			"{σ:A → A | "+
				"    σ = normalize_on(etale_chart_field(«separableField», U), X.ambient.zero, σ) ∧ "+
				"    ring_homomorphism( "+
				"        restrict_ring(field_ring(X.ambient), etale_chart_field(«separableField», U)), "+
				"        field_ring(X.ambient), "+
				"        σ) ∧ "+
				"    (∀x:A. x ∈ «geometricField» ⇒ σ(x) = x)}")
		finiteE := a.Have(
			"the embeddings E of the function field of U in M "+
				"over the geometric function field are finitely many",
			"finite(E)",
			embeddingsDef.Rw(),
			By(M, extension, algebraic_element.FieldEmbeddingsFinite.At(ambient, G, fieldU)))
		lifts := a.TermAs[Set[Fun[A, A]]]("«placeLifts»(«separableField».carrier, U)")
		inE := a.Have(
			"each lift is such an embedding",
			"«placeLifts»(«separableField».carrier, U) ⊆ E",
			BySets(a.Have(
				"a lift is zero off the function field of U, a ring "+
					"homomorphism into M, and fixes the geometric function field",
				"∀ι:(A → A). ι ∈ «placeLifts»(«separableField».carrier, U) ⇒ ι ∈ E",
				Derive(func(b *Argument) {
					ι := b.FixAs[Fun[A, A]]("ι")
					lift := b.Assume()
					lifted := b.Conjuncts(
						b.Unfolded(lift, curve_etale_objects.EtalePlaceLiftsDef),
						"ι is zero off the function field of U",
						"ι is a ring homomorphism of the function field of U into the ambient field",
						"ι fixes the base's charts",
						"ι carries a chart ring of U into the ambient field")
					intoM := b.Have(
						"read in M, ι is a ring homomorphism into M",
						"ring_homomorphism(restrict_ring(field_ring(X.ambient), etale_chart_field(«separableField», U)), "+
							"    field_ring(X.ambient), "+
							"    ι)",
						By(
							M,
							lifted[1],
							extension,
							field.RestrictFieldRecords.At(ambient, closure, fieldU),
							field.RestrictFieldRing.At(ambient, closure),
							field.RingOn.Read(M),
							field.SubfieldSubset.At(ambient, closure),
							ring_homomorphism.RingHomExtendTarget.At(
								b.TermAs[RingOps[A]](
									"restrict_ring(field_ring(X.ambient), etale_chart_field(«separableField», U))"),
								b.TermAs[RingOps[A]]("field_ring(X.ambient)"),
								ι,
								closure)))
					_, automorphism := b.ObtainAs[Permutation[A]](
						"ι agrees on the function field of U with an automorphism "+
							"q of the ambient field over the geometric function field",
						"∃q:permutation(A). "+
							"    q ∈ "+
							"    field_automorphisms(X.ambient, "+
							"        «geometricField», "+
							"        separable_closure(X.ambient, «geometricField»)) ∧ "+
							"    (∀x:A. x ∈ etale_chart_field(«separableField», U) ⇒ permutation_map(q, x) = ι(x))",
						By(M, object, lift, curve_etale_places.GenericLiftAutomorphism.Read(x).At(U, ι)))
					fixes := b.Have(
						"so ι fixes the geometric function field, which lies in the function field of U",
						"∀x:A. x ∈ «geometricField» ⇒ ι(x) = x",
						BySets(b.Unfolded(automorphism, field_automorphism.FieldAutomorphismsDef), extension))
					b.Show(
						"the three clauses of an embedding over the geometric function field",
						embeddingsDef.Rw(),
						BySets(lifted[0], intoM, fixes))
				}))))
		a.Show(
			"a subset of a finite set is finite",
			By(finiteE, inE, finite_set.FiniteSubset.At(lifts, E)))
	}),
})}
