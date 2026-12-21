// trace_arch_sum.go — the trace of the host number field read at its
// archimedean places.

package number_field_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// TraceArchSum — the trace of an element x of the host number field over ℚ is
// the real number Σ_u m_u·re(u(x)) over the archimedean places u, each weighted
// by its multiplicity. The trace is the sum of u(x) over the embeddings u of
// K into ℂ. Conjugation permutes the embeddings and negates imaginary parts, so the
// imaginary parts sum to 0, and the real parts, blind to conjugation, sum
// over the places with a complex place counted twice.
var TraceArchSum = traceArchSumThm{family.Add(registry.ProofEntry{
	Name: "TraceArchSum",
	Key:  "prop_92fba1d53240fef6",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ K.carrier",
		},
		Conclusion: "field_trace(K, rational_image(K), x) = " +
			"complex_of_real(Σ_{u∈nf_arch(K)} &nf_mult(u) * re(u(x)))",
		Abbrev: Abbrev{
			{Name: "sum", Text: "module_sum(complex_add, &0, nf_embeddings(K), λf:(complex → complex). f(x))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, xInK Fact) {
		type place = Fun[Complex, Complex]
		embeddings := a.TermAs[Set[place]]("nf_embeddings(K)")
		trace := a.Have(
			"the trace of x is the sum of its images under the embeddings of K",
			"field_trace(K, rational_image(K), x) = «sum»",
			By(host, xInK, number_field_places.TraceEmbeddingSum.At(K, x)))
		count := a.Have(
			"there are finitely many embeddings",
			"finite(nf_embeddings(K))",
			By(host, number_field_places.EmbeddingCount.At(K)))

		additive := comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)
		images := a.TermAs[Fun[place, Complex]]("λf:(complex → complex). f(x)")
		realPart := a.Have(
			"the real part of the sum is the sum of the real parts",
			"re(«sum») = Σ_{f∈nf_embeddings(K)} re(f(x))",
			By(
				count,
				finite_sum.ModuleSumMonoidHomomorphism.Read(additive).At(
					a.TermAs[Op[Real]]("real_add"),
					a.TermAs[Real]("&0"),
					a.TermAs[Fun[Complex, Real]]("λz:complex. re(z)"),
					embeddings,
					images),
				complex_field.PartsAdd,
				complex_field.PartsOfReal,
				complex_field.ComplexRingDef,
				set_basic.InUniv,
				real_sum.RealModuleSum.At(
					a.TermAs[Fun[place, Real]]("λf:(complex → complex). re(f(x))"), embeddings)))
		imaginaryPart := a.Have(
			"and so for the imaginary parts",
			"im(«sum») = Σ_{f∈nf_embeddings(K)} im(f(x))",
			By(
				count,
				finite_sum.ModuleSumMonoidHomomorphism.Read(additive).At(
					a.TermAs[Op[Real]]("real_add"),
					a.TermAs[Real]("&0"),
					a.TermAs[Fun[Complex, Real]]("λz:complex. im(z)"),
					embeddings,
					images),
				complex_field.PartsAdd,
				complex_field.PartsOfReal,
				complex_field.ComplexRingDef,
				set_basic.InUniv,
				real_sum.RealModuleSum.At(
					a.TermAs[Fun[place, Real]]("λf:(complex → complex). im(f(x))"), embeddings)))
		cancel := a.Have(
			"conjugation permutes the embeddings and negates imaginary parts, so these cancel",
			"Σ_{f∈nf_embeddings(K)} im(f(x)) = &0",
			By(
				real_sum.SumInvolutionCancels.At(
					embeddings,
					a.TermAs[Fun2[place, Complex, Complex]]("λu:(complex → complex). λx:complex. conj(u(x))"),
					a.TermAs[Fun[place, Real]]("λu:(complex → complex). im(u(x))")),
				number_field_places.ConjugateEmbedding,
				complex_field.ConjConj,
				complex_field.PartsConj))
		places := a.Have(
			"the real parts do not see conjugation, so they sum over the places weighted by multiplicity",
			"Σ_{f∈nf_embeddings(K)} re(f(x)) = Σ_{u∈nf_arch(K)} &nf_mult(u) * re(u(x))",
			By(
				host,
				ArchSum.At(K, a.TermAs[Fun[place, Real]]("λu:(complex → complex). re(u(x))")),
				complex_field.PartsConj))
		a.Show(
			"a complex number with these parts is the real number Σ m_u·re(u(x))",
			By(
				trace,
				realPart,
				imaginaryPart,
				cancel,
				places,
				complex_field.ComplexEq.At(
					a.TermAs[Complex]("«sum»"),
					a.TermAs[Complex]("complex_of_real(Σ_{u∈nf_arch(K)} &nf_mult(u) * re(u(x)))")),
				complex_field.PartsOfReal))
	}),
})}
