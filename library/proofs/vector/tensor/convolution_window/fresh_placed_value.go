package convolution_window

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// FreshPlacedValue — each independent letter contributes the logarithm of its
// alphabet size times the sector width of its own site. Split off the last
// letter and read the resulting product along the identity on assignments.
var FreshPlacedValue = freshPlacedValueThm{family.Add(registry.ProofEntry{
	Name: "FreshPlacedValue",
	Key:  "prop_d11ae1633a4cc990",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:(num → set(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀a:(num → num → real). " +
			"∀n:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"∀i:num. i < n ⇒ finite(X(i)) ∧ X(i) ≠ ∅ ∧ fst(I(i)) < snd(I(i)) ∧ a(i) ∈ vec_plane",
		},
		Conclusion: "cone_context_on(K, ν, «placed»(n)) ∧ " +
			"cone_value(K, p, «placed»(n)) = Σ_{i<n} «cost»(i)",
		Abbrev: Abbrev{
			{Name: "placed", Text: "λm:num. cone_place(fresh_context(K, m, X, I), a)"},
			{Name: "cost", Text: "λi:num. log(&card(X(i))) * sector_width(I(i), {a(i)})"},
			{Name: "tap", Text: "cone_label(K, X(n), I(n), 1, λj:num. a(n))"},
			{Name: "joined", Text: "cone_product(K, «placed»(n), «tap»)"},
			{Name: "full", Text: "«placed»(suc(n))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		successor := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀X:(num → set(num)). " +
				"∀I:(num → prod(real, real)). " +
				"∀a:(num → num → real). " +
				"∀n:num.",
			Hypotheses: []string{"field_on(K)"},
			Conclusion: "cone_triangular(«joined», «full», λx:(num → num). x) ∧ " +
				"cone_reads_along(«joined», «full», λx:(num → num). x)",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			X *Arrow2[Nat, Nat, Bool],
			I *Arrow[Nat, Prod[Real, Real]],
			a *Arrow[Nat, Fun[Nat, Real]],
			n *Expr[Nat],
			isField field.FieldFact[on.K],
		) {
			sites := arg.Have(
				"the product puts each active leg at its prescribed site",
				"∀j:num. j < n + 1 ⇒ a(j) = COND(j < n, a(j), a(n))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					active := b.Assume()
					b.Cases(b.TermAs[Bool]("j < n"))
					b.When(
						"the prefix supplies the site",
						func(c *Argument, early Fact) {
							c.Show(
								"the prefix keeps a(j)",
								ByArith(early))
						})
					b.Otherwise(
						"the single tap supplies the site",
						func(c *Argument, late Fact) {
							c.Show(
								"the only remaining active leg is n",
								ByArith(late, active))
						})
				}))
			uniform := arg.Simplified(
				cone_translation.ConeReferenceSuccessor.Read(isField).At(X, I, a.Apply(n), n),
				Fwd(cone_reindex.ConeTriangularDef),
				Fwd(cone_context.ConeReadsAlongDef),
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(cone_product.ConeProductDef),
				Fwd(cone_translation.ConeReferenceDef),
				Fwd(cone_translation.ConeLabelDef))
			arg.Show(
				"changing sites preserves the reference assignments, sectors and tensor bodies",
				Simp(
					Fwd(cone_reindex.ConeTriangularDef),
					Fwd(cone_context.ConeReadsAlongDef),
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(cone_product.ConeProductDef),
					Fwd(cone_context.ConePlaceDef),
					Fwd(FreshContextDef),
					Fwd(cone_translation.ConeLabelDef)),
				By(sites, uniform))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			X *Arrow2[Nat, Nat, Bool],
			I *Arrow[Nat, Prod[Real, Real]],
			a *Arrow2[Nat, Nat, Real],
			functional Fact,
			n *Expr[Nat],
		) {
			sums := real_sum.BelowClauses.At(arg.TermAs[Fun[Nat, Real]]("«cost»"))
			arg.Induct(n)
			arg.Base(
				"no letters give the unit tensor",
				func(b *Argument) {
					b.Assume()
					unit := b.Have(
						"the empty word has only the empty label on every leg",
						"«placed»(0) = cone_context_of(0, X, I, 0, a, λx:(num → num). site_unit(field_ring(K)))",
						Simp(
							Fwd(cone_context.ConePlaceDef),
							Fwd(FreshContextDef),
							Fwd(site_tensor.SiteWordDef),
							Fwd(site_tensor.SiteUnitDef)),
						ByArith())
					b.Show(
						"the value of the unit is the empty sum",
						By(unit, functional, cone_value.ConeUnitValue.At(K, ν, p, X, I, a), sums))
				})
			arg.Step(
				"adjoin the last letter at a(n)",
				func(b *Argument, ih Fact) {
					data := b.Assume()
					prefix := b.Have(
						"the first n letters contribute the partial sum",
						"cone_context_on(K, ν, «placed»(n)) ∧ cone_value(K, p, «placed»(n)) = Σ_{i<n} «cost»(i)",
						ByArith(ih, data))
					last := b.Have(
						"the last alphabet, sector and site satisfy the single tap hypotheses",
						"finite(X(n)) ∧ X(n) ≠ ∅ ∧ fst(I(n)) < snd(I(n)) ∧ a(n) ∈ vec_plane",
						ByArith(data))
					oneLeg := b.Have(
						"the tap has a leg",
						"0 < 1",
						ByArith())
					singleton := b.Have(
						"its set of sites is a singleton",
						"{a(n) | j:num | j < 1} = {a(n)}",
						BySets(oneLeg))
					tap := b.Have(
						"the last letter contributes its width times its log alphabet size",
						"cone_context_on(K, ν, «tap») ∧ "+
							"cone_value(K, p, «tap») = sector_width(I(n), {a(n)}) * log(&card(X(n)))",
						By(
							singleton,
							last,
							functional,
							cone_translation.ConeLabelValue.At(
								K,
								ν,
								p,
								b.TermAs[Set[Nat]]("X(n)"),
								I.Apply(n),
								ctx.Nat(1),
								b.TermAs[Fun2[Nat, Nat, Real]]("λj:num. a(n)"))))
					product := b.Have(
						"the product adds the values of the prefix and the last tap",
						"cone_context_on(K, ν, «joined») ∧ "+
							"cone_value(K, p, «joined») = cone_value(K, p, «placed»(n)) + cone_value(K, p, «tap»)",
						By(
							functional,
							prefix,
							tap,
							cone_product.ConeValueProduct.At(
								K, ν, p, b.TermAs[ConeContext[A]]("«placed»(n)"), b.TermAs[ConeContext[A]]("«tap»"))))
					letters := b.Have(
						"placement keeps the alphabets and sectors of all n + 1 letters",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < «full».arity"},
							Conclusion: "finite(«full».alphabet(i)) ∧ " +
								"«full».alphabet(i) ≠ ∅ ∧ " +
								"fst(«full».sector(i)) < snd(«full».sector(i))",
						},
						Simp(Fwd(cone_context.ConePlaceDef), Fwd(FreshContextDef)),
						By(data))
					isField := ultrametric_log_abs.LogAbsField.Read(
						tensor_functional.TensorFunctionalValuation.Read(functional))
					reindexed := b.Have(
						"the identity on assignments transfers the product value to the full context",
						"cone_context_on(K, ν, «full») ∧ cone_value(K, p, «full») = cone_value(K, p, «joined»)",
						By(
							functional,
							product,
							letters,
							isField,
							At(successor, K, X, I, a, n),
							cone_reindex.ConeValueReindex.At(
								K,
								ν,
								p,
								b.TermAs[ConeContext[A]]("«joined»"),
								b.TermAs[ConeContext[A]]("«full»"),
								b.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("λx:(num → num). x"))))
					b.Show(
						"the last contribution completes the sum below n + 1",
						ByArith(prefix, tap, product, reindexed, sums))
				})
		})
	}),
})}
