package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitListSelfSupply retains every reading of a list in the
// extended context. At each valid index the readings occur there, with
// their arguments restricted to the original variables.
var ProbeLimitListSelfSupply = probeLimitListSelfSupplyThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitListSelfSupply",
	Key:  "prop_317e07948c035760",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀X:(D → num → group_ops(num)). " +
			"∀I:(D → num → prod(real, real)). " +
			"∀k:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | «valid F»(i, k)} ∈ U",
		},
		Conclusion: "probe_limit_extension(U, K, ν, C, «after F», «identity») ∧ " +
			"(∀j:num. " +
			"    j < k ⇒ " +
			"    probe_limit_supplied(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        «after F», " +
			"        λi:D. F(i, j), " +
			"        probe_limit_carry(C, «identity», λi:D. f(i, j))))",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λv:num. v"},
			{Name: "functional", Text: "λi:D. tensor_functional(K(i), ν(i), p(i))"},
			{Name: "context", Text: "λi:D. cone_context_on(K(i), ν(i), C(i))"},
			{Name: "base", Text: "λi:D. «functional»(i) ∧ «context»(i)"},
			{Name: "valid F", Text: "λi:D. λm:num. ∀j:num. " +
				"    j < m ⇒ " +
				"    probe_on(K(i), ν(i), X(i, j), I(i, j), F(i, j)) ∧ " +
				"    probe_argument(C(i), X(i, j), I(i, j), f(i, j))"},

			{Name: "prefix", Text: "λi:D. λm:num. «base»(i) ∧ («valid F»(i, m))"},
			{Name: "after F", Text: "λi:D. probe_list_attach(K(i), C(i), F(i), f(i), k)"},
			{Name: "E", Text: "probe_list_attach(K, C, F, f, k)"},
			{Name: "old value", Text: "λx:(num → num). f(j, cone_assignment_pull(C.arity, λv:num. v, x))"},
			{Name: "carried", Text: "λj:num. probe_limit_carry(C, «identity», λi:D. f(i, j))"},
			{Name: "pointwise supply", Text: "λj:num. λi:D. " +
				"    probe_supplied(K(i), ν(i), p(i), «after F»(i), F(i, j), «carried»(j, i))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		extension := listCostExtension(ctx)
		supply := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀C:cone_context(A). " +
				"∀F:(num → cone_probe(A)). " +
				"∀f:(num → (num → num) → num). " +
				"∀X:(num → group_ops(num)). " +
				"∀I:(num → prod(real, real)). " +
				"∀k j:num.",
			Hypotheses: []string{
				"tensor_functional(K, ν, p)",
				"cone_context_on(K, ν, C)",
				"∀r:num. r < k ⇒ probe_on(K, ν, X(r), I(r), F(r)) ∧ probe_argument(C, X(r), I(r), f(r))",
				"j < k",
			},
			Conclusion: "probe_supplied(K, ν, p, «E», F(j), «old value»)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C *Expr[ConeContext[A]],
			F *Arrow[Nat, ConeProbe[A]],
			f *Arrow2[Nat, Fun[Nat, Nat], Nat],
			X *Arrow[Nat, GroupOps[Nat]],
			I *Arrow[Nat, Prod[Real, Real]],
			k, j *Expr[Nat],
			functional, context, valid, index Fact,
		) {
			valuation := a.Have(
				"The functional uses an ultrametric valuation",
				"ultrametric_log_abs(K, ν)",
				By(functional, tensor_functional.TensorFunctionalValuation))
			occurrence := a.Have(
				"The reading occurs in the attached list with its original argument",
				"probe_argument(«E», X(j), I(j), «old value») ∧ probe_occurs(K, «E», F(j), «old value»)",
				By(
					valuation,
					context,
					valid,
					index,
					probe_lattice.ProbeListAttachOccurs.At(K, ν, C, F, f, X, I, k, j)))
			a.Show(
				"An occurrence supplies the probe",
				By(
					functional,
					occurrence,
					index,
					valid.At(j),
					probe_lattice.ProbeOccurrenceSupplied.At(
						K,
						ν,
						p,
						X.Apply(j),
						I.Apply(j),
						a.TermAs[ConeContext[A]]("«E»"),
						F.Apply(j),
						a.TermAs[Fun[Fun[Nat, Nat], Nat]]("«old value»"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			F *Arrow2[D, Nat, ConeProbe[A]],
			f *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			X *Arrow2[D, Nat, GroupOps[Nat]],
			I *Arrow2[D, Nat, Prod[Real, Real]],
			k *Expr[Nat],
			system, context, valid Fact,
		) {
			ultra := a.Have(
				"The system is based on an ultrafilter",
				"ultra_on(U)",
				By(system, ProbeLimitSystemDef))
			common := a.Have(
				"The functional, context and list are valid together",
				"{i:D | «prefix»(i, k)} ∈ U",
				Derive(func(b *Argument) {
					meet := b.Have(
						"Intersect the three sets of good indices",
						"{i:D | «functional»(i)} ∩ {i:D | «context»(i)} ∩ {i:D | «valid F»(i, k)} ∈ U",
						By(
							ultra,
							system,
							context,
							valid,
							ProbeLimitSystemDef.At(U, K, ν, p),
							ProbeLimitContextDef.At(U, K, ν, C),
							ultrafilter.UltraOnDef.At(U)))
					same := b.Have(
						"These indices meet all requirements for the prefix",
						"{i:D | «functional»(i)} ∩ {i:D | «context»(i)} ∩ {i:D | «valid F»(i, k)} ⊆ {i:D | «prefix»(i, k)}",
						BySets())
					b.Show(
						"Pass to the set of valid prefixes",
						By(ultra, meet, same, ultrafilter.UltraOnDef.At(U)))
				}))
			extends := a.Have(
				"Attaching the list extends the original context",
				"probe_limit_extension(U, K, ν, C, «after F», «identity»)",
				Simp(Fwd(ProbeLimitExtensionDef)),
				Derive(func(b *Argument) {
					inside := b.Have(
						"Every valid list extends by the identity",
						"{i:D | «prefix»(i, k)} ⊆ {i:D | cone_extension(K(i), ν(i), C(i), «after F»(i), λj:num. j)}",
						BySets(extension))
					b.Show(
						"The extension holds on a large set",
						By(ultra, common, inside, ultrafilter.UltraOnDef.At(U)))
				}))
			readings := a.Have(
				"Each reading is supplied in the extended context",
				"∀j:num. j < k ⇒ probe_limit_supplied(U, K, ν, p, «after F», λi:D. F(i, j), «carried»(j))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					index := b.Assume()
					inside := b.Have(
						"On every good index this reading is supplied",
						"{i:D | «prefix»(i, k)} ⊆ {i:D | «pointwise supply»(j, i)}",
						Simp(Fwd(ProbeLimitCarryDef)),
						BySets(index, supply))
					large := b.Have(
						"The supply set is therefore large",
						"{i:D | «pointwise supply»(j, i)} ∈ U",
						By(ultra, common, inside, ultrafilter.UltraOnDef.At(U)))
					b.Show(
						"Pointwise supply passes to the limit",
						By(
							ultra,
							large,
							ProbeLimitPointwiseSupplied.At(
								U,
								K,
								ν,
								p,
								b.TermAs[Fun[D, ConeContext[A]]]("«after F»"),
								b.TermAs[Fun[D, ConeProbe[A]]]("λi:D. F(i, j)"),
								b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«carried»(j)"))))
				}))
			a.Show(
				"Keep the extension and its supplied readings together",
				By(extends, readings))
		})
	}),
})}
