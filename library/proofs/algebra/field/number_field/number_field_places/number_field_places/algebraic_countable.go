package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_roots"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// AlgebraicNumbersCountable — the complex numbers lying in some number field
// form a countable set. Each is a root of a nonzero polynomial with rational
// coefficients. Such a polynomial is a sequence of rationals that vanishes
// past some index, so these polynomials are countably many; each has
// finitely many roots, and the numbers lie in the union of these countably
// many finite root sets.
var AlgebraicNumbersCountable = algebraicNumbersCountableThm{family.Add(registry.ProofEntry{
	Name:    "AlgebraicNumbersCountable",
	Key:     "prop_9cadaf6620b3cd7",
	Reading: "The complex numbers that lie in some number field form a countable set.",
	Build: family.Theorem(Statement{
		Conclusion: "countable({x:complex | ∃K:field_ops(complex). nf_host(K) ∧ x ∈ K.carrier})",
		Abbrev: Abbrev{
			{Name: "polynomials", Text: "{p:(num → complex) | " +
				"    polynomial_over(&0, rational_image(complex_field_ops), p) ∧ " +
				"    p ≠ vec_zero(complex_of_real(&0))}"},
			{Name: "roots", Text: "λp:(num → complex). " +
				"    polynomial_roots(complex_add, &0, complex_mul, &1, 𝕌, p)"},
		},
	}, func(a *Argument) {
		rationals := a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
		polynomials := a.TermAs[Set[Fun[Nat, Complex]]]("«polynomials»")
		roots := a.TermAs[Fun[Fun[Nat, Complex], Set[Complex]]]("«roots»")
		rootSets := a.TermAs[Set[Set[Complex]]]("image(«roots», «polynomials»)")
		countableRationals := a.Have(
			"the rationals of ℂ are countable, the image of the countable rationals",
			"countable(rational_image(complex_field_ops))",
			By(
				rational_image.RationalImageDef,
				real_cardinality.CountableRational,
				cardinal.CountableImage.At(
					a.TermAs[Fun[Real, Complex]]("rational_map(complex_field_ops)"),
					a.TermAs[Set[Real]]("{r:real | rational(r)}"))))
		finiteSupport := a.Have(
			"a polynomial has finitely many nonzero coefficients",
			Statement{
				Binders: "∀p:(num → complex).",
				Hypotheses: []string{
					"polynomial_over(&0, rational_image(complex_field_ops), p)",
				},
				Conclusion: "finite({i:num | p(i) ≠ &0})",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Complex]]("p")
				coefficients := b.Conjuncts(
					b.Unfolded(b.Assume(), polynomial.PolynomialOverDef),
					"p vanishes past some index",
					"its coefficients are rational")
				n, vanishes := b.UnpackAs[Nat](coefficients[0], "n")
				below := b.Have(
					"a nonzero coefficient has index below n",
					"{i:num | p(i) ≠ &0} ⊆ {i:num | i < n}",
					BySets(vanishes, vec_space.VecDef, nat_order.NotLessThan))
				b.Show(
					"a subset of the indices below n is finite",
					By(
						below,
						num_segment.FiniteBelowStrict.At(n),
						finite_set.FiniteSubset.At(
							b.TermAs[Set[Nat]]("{i:num | p(i) ≠ &0}"),
							b.TermAs[Set[Nat]]("{i:num | i < n}"))))
			}))
		supported := a.Have(
			"a rational polynomial is a finitely supported sequence of rationals",
			"«polynomials» ⊆ "+
				"{f:(num → complex) | "+
				"    finite({i:num | f(i) ≠ &0}) ∧ "+
				"    (∀i:num. f(i) ≠ &0 ⇒ i ∈ 𝕌 ∧ f(i) ∈ rational_image(complex_field_ops))}",
			BySets(finiteSupport, polynomial.PolynomialOverDef, set_basic.InUniv))
		countablePolynomials := a.Have(
			"the nonzero rational polynomials are countably many: each differs "+
				"from the zero sequence at finitely many indices, by a rational there",
			"countable(«polynomials»)",
			By(
				countableRationals,
				cardinal.NumCountable,
				cardinal.CountableFiniteModifications.At(
					a.TermAs[Set[Nat]]("𝕌"),
					a.TermAs[Fun[Nat, Complex]]("λi:num. &0"),
					a.TermAs[Fun2[Nat, Complex, Bool]]("λi:num. rational_image(complex_field_ops)")),
				supported,
				cardinal.CountableSubset))
		finiteRoots := a.Have(
			"a nonzero polynomial has finitely many complex roots",
			Statement{
				Binders: "∀p:(num → complex).",
				Hypotheses: []string{
					"polynomial_over(&0, rational_image(complex_field_ops), p)",
					"p ≠ vec_zero(complex_of_real(&0))",
				},
				Conclusion: "finite(polynomial_roots(complex_add, &0, complex_mul, &1, 𝕌, p))",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[Fun[Nat, Complex]]("p")
				nonzeroRational := b.Assume()
				overComplex := b.Have(
					"its coefficients are complex numbers",
					"polynomial_over(&0, 𝕌, p)",
					By(nonzeroRational, polynomial.PolynomialOverDef, set_basic.InUniv.Inst[Complex]()))
				b.Show(
					"ℂ is an integral domain, where a nonzero polynomial has at most its degree many roots",
					By(
						nonzeroRational,
						overComplex,
						polynomial_roots.RootBound.Read(complex_field.ComplexIntegralDomain).At(p)))
			}))
		countableRootSets := a.Have(
			"each root set is countable",
			"∀s:set(complex). s ∈ image(«roots», «polynomials») ⇒ countable(s)",
			Derive(func(b *Argument) {
				b.FixAs[Set[Complex]]("s")
				_, rootSet := b.UnpackAs[Fun[Nat, Complex]](
					b.Simplified(b.Assume(), Fwd(set_basic.InImage)),
					"p")
				b.Show(
					"the root set of a nonzero polynomial is finite, so countable",
					By(Normalized, rootSet, finiteRoots, cardinal.FiniteCountable))
			}))
		cover := a.Have(
			"every number of a number field in ℂ is a root of a nonzero rational polynomial",
			"{x:complex | ∃K:field_ops(complex). nf_host(K) ∧ x ∈ K.carrier} ⊆ ⋃image(«roots», «polynomials»)",
			Derive(func(b *Argument) {
				b.Do(Unfold(set_basic.SubsetDef))
				x := b.FixAs[Complex]("x")
				K, inK := b.UnpackAs[FieldOps[Complex]](b.Assume(), "K")
				algebraic := b.Have(
					"x is algebraic over ℚ",
					"algebraic_over(complex_field_ops, rational_image(complex_field_ops), x)",
					BySets(inK, At(HostElementsAlgebraic, K), algebraic_element.AlgebraicElementsDef))
				_, root := b.ObtainAs[Fun[Nat, Complex]](
					"x is a root of a nonzero polynomial p with rational coefficients",
					"∃p:(num → complex). "+
						"    polynomial_over(&0, rational_image(complex_field_ops), p) ∧ "+
						"    p ≠ vec_zero(complex_of_real(&0)) ∧ "+
						"    polynomial_eval(complex_add, &0, complex_mul, &1, p, x) = &0",
					By(
						algebraic,
						algebraic_element.AlgebraicOverDef.At(
							b.TermAs[FieldOps[Complex]]("complex_field_ops"),
							rationals,
							x),
						complex_field.ComplexFieldOpsDef))
				b.Show(
					"so x lies in the root set of p",
					BySets(root, polynomial_roots.PolynomialRootsDef, set_basic.InUniv.Inst[Complex]()))
			}))
		union := a.Have(
			"a countable union of countable sets is countable",
			"countable(⋃image(«roots», «polynomials»))",
			By(
				countablePolynomials,
				countableRootSets,
				cardinal.CountableImage.At(roots, polynomials),
				cardinal.CountableUnions.At(rootSets)))
		a.Show(
			"the numbers of the number fields in ℂ lie in that union",
			By(union, cover, cardinal.CountableSubset))
	}),
})}
