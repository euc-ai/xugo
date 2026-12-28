// constant_cost.go — a reading at a constant letter costs nothing in a context.

package cone_probe

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeConstantCost — read at a constant letter c of its port's group, a probe costs nothing in a
// context C: attached at c, the probe is its seeds with the port fixed at c beside C, so the attached
// context is the product of C with the seeds at c, of cone value C's plus theirs
// (ConeValueProduct); and the seeds at c have the seed value (ProbeFixedPortValue).
var ProbeConstantCost = probeConstantCostThm{family.Add(registry.ProofEntry{
	Name:    "ProbeConstantCost",
	Key:     "prop_368b963d60e9f287",
	Reading: "A reading of a probe at a constant letter costs nothing in a context.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀c:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"c ∈ X.carrier",
		},
		Conclusion: "probe_cost(K, p, C, F, λx:(num → num). c) = &0",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		C *Expr[ConeContext[A]],
		F *Expr[ConeProbe[A]],
		c *Expr[Nat],
		functional, context, probe, letter Fact,
	) {
		portLetter := a.Have(
			"c is a letter of the port's alphabet, the carrier of X",
			"c ∈ F.context.alphabet(0)",
			By(
				Normalized,
				ProbeGroupsAbelian.Read(probe).At(a.TermAs[Nat]("0")),
				ProbeHasPort.Read(probe),
				ProbePortGroup.Read(probe),
				letter))
		seedIndex := a.Have(
			"past the port, the seed i of a product's second factor is its variable C.arity + i - 1",
			"∀x:(num → num). "+
				"    (λi:num. COND(i = 0, c, x(C.arity + (i - 1)))) = (λi:num. COND(i = 0, c, x(C.arity + i - 1)))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				b.Do(Funext())
				b.FixAs[Nat]("i")
				b.Cases(b.TermAs[Bool]("i = 0"))
				b.When(
					"at the port both read c",
					func(d *Argument, isPort Fact) {
						d.Show(
							"the constant",
							By(isPort))
					})
				b.Otherwise(
					"past the port both read one variable",
					func(d *Argument, pastPort Fact) {
						index := d.Have(
							"the seed i is read at C.arity + i - 1",
							"C.arity + (i - 1) = C.arity + i - 1",
							ByArith(pastPort))
						d.Show(
							"x at that variable",
							By(Normalized, pastPort, index))
					})
			}))
		attached := a.Have(
			"attached at the constant c, the probe is the product of C with the seeds at c",
			"probe_attach(K, C, F, λx:(num → num). c) = cone_product(K, C, «seedsAt»(c))",
			Simp(
				Fwd(ProbeAttachDef),
				Fwd(cone_product.ConeProductDef),
				Fwd(cone_context.ConeAssignmentPullDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef),
				Fwd(cone_context.ConeSectorDef),
				Fwd(cone_context.ConeLegsDef),
				Fwd(cone_context.ConeSiteDef),
				Fwd(cone_context.ConeBodyDef)),
			By(seedIndex))
		a.Show(
			"so the attached context has C's cone value plus the seed value, and the cost is zero",
			ByArith(
				functional,
				context,
				attached,
				probe,
				letter,
				ProbeContextOn.Read(probe),
				ProbeHasPort.Read(probe),
				portLetter,
				At(ProbeFixedPortContext, K, ν, F, c),
				At(ProbeFixedPortValue, K, ν, p, X, I, F, c),
				cone_product.ConeValueProduct.At(K, ν, p, C, a.TermAs[ConeContext[A]]("«seedsAt»(c)")),
				ProbeCostDef))
	}),
})}
