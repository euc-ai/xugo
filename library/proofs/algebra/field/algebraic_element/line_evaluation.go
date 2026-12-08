package algebraic_element

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// PolynomialImageEvaluationIsomorphism identifies k[X] with k[t] when t is
// transcendental. The carrier of the target consists of polynomial values,
// and transcendence gives uniqueness of the representing polynomial.
var PolynomialImageEvaluationIsomorphism = polynomialImageEvaluationIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "PolynomialImageEvaluationIsomorphism", Key: "prop_9fc0136839deb5a1",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "P", Text: "polynomial_ring(«scalars»)"},
			{Name: "line", Text: "polynomial_image(field_ring(L),K,t)"},
			{Name: "target", Text: "restrict_ring(field_ring(L),«line»)"},
			{Name: "adj", Text: "restrict_ring(field_ring(L),field_adjoin(L,K,{t}))"},
			{Name: "eval", Text: "λp:(num→A). polynomial_eval(p,t)"},
		},
		Binders:    "∀L:field_on(A). ∀K:set(A). ∀t:A.",
		Hypotheses: []string{"subfield(L,K)", "t∈L.carrier", "¬algebraic_over(L,K,t)"},
		Conclusion: "ring_isomorphism(«P»,«target»,«eval»)",
	}, func(a *Argument, L field.FieldFact[on.L], K *Expr[Set[A]], t *Expr[A], sub, in, trans Fact) {
		P, S, J :=
			a.TermAs[module_record.RingOps[Fun[Nat, A]]]("«P»"),
			a.TermAs[module_record.RingOps[A]]("«target»"),
			a.TermAs[module_record.RingOps[A]]("«adj»")
		LR := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
		line := a.TermAs[Set[A]]("«line»")
		eval := a.TermAs[Fun[Fun[Nat, A], A]]("«eval»")
		pc := a.TermAs[Set[Fun[Nat, A]]]("«P».carrier")
		hom := a.Have(
			"evaluation maps into the simple field extension",
			"ring_homomorphism(«P»,«adj»,«eval»)",
			By(sub, in, AdjoinEvaluationHomomorphism.Read(L).AsFact().At(K, t)))
		source := a.Have(
			"the source is a commutative ring",
			"comm_ring_on(«P»)",
			By(hom, ring_homomorphism.Source.At(P, J, eval)))
		target := a.Have(
			"the polynomial values form a subring",
			"subring(field_ring(L),«line»)",
			By(in, sub, field.SubfieldSubring.Read(L).At(K), PolynomialImageSubring.Read(L).AsFact().At(K, t)))
		ring := a.Have(
			"the polynomial image has its restricted ring structure",
			"comm_ring_on(«target»)",
			By(target, comm_ring.SubringRingOn.Read(field.RingOn.Read(L)).At(line)))
		carrier := a.Have(
			"the source carrier consists of the polynomials over K",
			"∀p:(num→A). p∈«P».carrier ⇔ polynomial_over(K,p)",
			BySets(polynomial.PolynomialRingDef, module_record.RestrictRingDef, field.FieldRingDef))
		image := a.Have(
			"the range of evaluation on polynomials is the polynomial image",
			"image(«eval»,«P».carrier)=«target».carrier",
			BySets(Normalized, carrier, PolynomialImageDef.At(LR, K, t)))
		into := a.Have(
			"evaluation takes values in the target",
			"∀p:(num→A). p∈«P».carrier ⇒ «eval»(p)∈«target».carrier",
			a.ForEach(func(p *Expr[Fun[Nat, A]]) Action {
				return BySets(image, set_image.FunInImage.At(eval, pc, p))
			}))
		parts := a.Conjuncts(
			a.Unfolded(hom, ring_homomorphism.RingHomomorphism),
			"the polynomial source is a ring",
			"the field extension is a ring",
			"evaluation stays in the extension",
			"evaluation preserves addition",
			"evaluation preserves multiplication",
			"evaluation preserves one")
		toLine := a.Have(
			"the operations in the image agree with those in the field extension",
			"ring_homomorphism(«P»,«target»,«eval»)",
			Unfold(ring_homomorphism.RingHomomorphism),
			By(source, ring, into, parts[3], parts[4], parts[5], module_record.RestrictRingDef))
		inject := a.Have(
			"transcendence makes polynomial evaluation injective",
			"injective_on(«P».carrier,«eval»)",
			Unfold(functions.InjectiveOnDef),
			Derive(func(b *Argument) {
				p, r := b.FixAs[Fun[Nat, A]]("p"), b.FixAs[Fun[Nat, A]]("r")
				h := b.Assume()
				b.Show(
					"equal values of two polynomials over K force equality",
					By(h, sub, in, trans, carrier, EvalInjectiveTranscendental.Read(L).AsFact().At(K, t, p, r)))
			}))
		a.Show(
			"bijective evaluation is a ring isomorphism",
			By(toLine, inject, image, ring_homomorphism.RingIsomorphismDef.At(P, S, eval)))
	}),
})}
