package module_dimension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteFamilySpan — the span of a finite family of vectors is the set of
// its combinations with scalar coefficients, one coefficient per index.
// The linear extension of the family maps the free module on the indices
// onto a submodule holding every member of the family, so onto the span,
// and its value at a finitely supported coefficient function is the
// combination over all the indices; a combination of members of the span
// lies in it, the span being a submodule.
var FiniteFamilySpan = finiteFamilySpanThm{family.Add(registry.ProofEntry{
	Name: "FiniteFamilySpan",
	Key:  "prop_20c50e8cc61d607b",
	Build: module.ModuleOn.Law(Statement{
		Abbrev: Abbrev{
			{Name: "span", Text: "module_span(R, M, image(f, G))"},
			{Name: "lift", Text: "free_lift(R.zero, M.add, M.zero, M.smul, f)"},
		},
		Binders: "∀G:set(C). ∀f:(C → B). ∀x:B.",
		Hypotheses: []string{
			"finite(G)",
			"∀g:C. g ∈ G ⇒ f(g) ∈ M.carrier",
		},
		Conclusion: "x ∈ «span» ⇔ " +
			"∃c:(C → A). " +
			"    (∀g:C. g ∈ G ⇒ c(g) ∈ R.carrier) ∧ x = module_sum(M.add, M.zero, G, λg:C. c(g) • f(g))",
	}, func(
		a *Argument,
		V module.ModuleFact[on.R, on.M],
		G *Expr[Set[C]],
		f *Arrow[C, B],
		x *Expr[B],
		h Fact,
	) {
		R := a.TermAs[module_record.RingOps[A]]("R")
		M := a.TermAs[module_record.ModuleOps[A, B]]("M")
		p := a.Conjuncts(
			h,
			"the index set is finite",
			"every member of the family is a vector")
		finiteG, inside := p[0], p[1]
		gen := a.TermAs[Set[B]]("image(f, G)")
		span := a.TermAs[Set[B]]("«span»")
		generatorSet := a.Have(
			"the image consists of vectors",
			"image(f, G) ⊆ M.carrier",
			BySets(inside))
		spanSub := a.Have(
			"the span is a submodule",
			"submodule(R, M, «span»)",
			By(generatorSet, submodule.SpanSubmodule.Read(V).At(gen)))
		a.Iff()
		a.Forward(
			"the free module on the indices surjects onto the span",
			func(b *Argument, inSpan Fact) {
				free := b.TermAs[module_record.ModuleOps[A, Fun[C, A]]]("free_module_record(R, G)")
				lift := b.TermAs[Fun[Fun[C, A], B]]("«lift»")
				image := b.TermAs[Set[B]]("image(«lift», free_module_record(R, G).carrier)")
				linear := b.Have(
					"extension of the generator family is linear",
					"module_homomorphism(R, free_module_record(R, G), M, «lift»)",
					By(inside, free_module.FreeLiftHom.Read(V).At(G, f)))
				sub := b.Have(
					"its image is a submodule of the target",
					"submodule(R, M, image(«lift», free_module_record(R, G).carrier))",
					By(linear, module_homomorphism.ImageSubmodule.At(R, free, M, lift)))
				images := b.Have(
					"every indexed generator belongs to the image of the free module",
					"∀g:C. g ∈ G ⇒ f(g) ∈ image(«lift», free_module_record(R, G).carrier)",
					Derive(func(d *Argument) {
						g := d.FixAs[C]("g")
						i := d.Assume()
						delta := d.TermAs[Fun[C, A]]("delta_at(R.zero, R.one, g)")
						member := d.Have(
							"the delta coefficient is supported on the indices",
							"delta_at(R.zero, R.one, g) ∈ free_module_record(R, G).carrier",
							By(i, free_module.DeltaAtIn.Read(module.RingOn.Read(V)).At(G, g), free_module.FreeModuleRecordDef))
						value := d.Have(
							"the extension sends the delta coefficient to the indexed generator",
							"«lift»(delta_at(R.zero, R.one, g)) = f(g)",
							By(i, inside, free_module.FreeLiftDelta.Read(V).At(G, f, g)))
						d.Show(
							"use this delta function as a preimage",
							BySets(
								member,
								value,
								set_image.FunInImage.At(lift, d.TermAs[Set[Fun[C, A]]]("free_module_record(R, G).carrier"), delta)))
					}))
				generated := b.Have(
					"the image contains the generating set",
					"image(f, G) ⊆ image(«lift», free_module_record(R, G).carrier)",
					BySets(images))
				covers := b.Have(
					"the image submodule contains the span",
					"«span» ⊆ image(«lift», free_module_record(R, G).carrier)",
					By(generated, sub, submodule.SpanLeast.At(R, M, gen, image)))
				c, rep := b.ObtainAs[Fun[C, A]](
					"take a finitely supported preimage of the target",
					"∃c:(C → A). c ∈ free_module_record(R, G).carrier ∧ x = «lift»(c)",
					BySets(inSpan, covers))
				support := b.Have(
					"its support lies in the indices and its values are scalars",
					"fun_support(R.zero, c) ⊆ G ∧ (∀g:C. g ∈ G ⇒ c(g) ∈ R.carrier)",
					By(
						rep,
						free_module.FreeModuleRecordDef,
						function_module.FiniteSuppMember.At(b.TermAs[A]("R.zero"), b.TermAs[Set[A]]("R.carrier"), G, c)))
				same := b.Have(
					"the lift is computed over the entire finite index set",
					"x = module_sum(M.add, M.zero, G, λg:C. c(g) • f(g))",
					By(rep, support, inside, finiteG, free_module.FreeLiftOver.Read(V).At(G, f, c)))
				b.Show(
					"its values are the coefficients",
					Witness(c),
					By(support, same))
			})
		a.Backward(
			"a combination of members of the span lies in the span",
			func(b *Argument, combination Fact) {
				_, rep := b.UnpackAs[Fun[C, A]](combination, "c")
				terms := b.TermAs[Fun[C, B]]("λg:C. c(g) • f(g)")
				contains := b.Have(
					"every indexed generator belongs to the span",
					"∀g:C. g ∈ G ⇒ f(g) ∈ «span»",
					BySets(submodule.SubsetSpan.At(R, M, gen)))
				each := b.Have(
					"the span contains each scaled generator",
					"∀g:C. g ∈ G ⇒ c(g) • f(g) ∈ «span»",
					By(rep, contains, spanSub, submodule.SubmoduleSmul.AsFact().At(R, M, span)))
				b.Show(
					"the span contains their finite sum",
					By(
						Normalized,
						rep,
						each,
						finiteG,
						spanSub,
						submodule.SubmoduleModuleSum.Read(V).At(span, G, terms)))
			})
	}),
})}

// SpanCoordinateMembership expands a finite spanning family in a finite basis.
// Membership asks for one scalar per generator and one equality per coordinate.
var SpanCoordinateMembership = spanCoordinateMembershipThm{family.Add(registry.ProofEntry{
	Name: "SpanCoordinateMembership", Key: "prop_dbec44960c95d60c",
	Build: module.ModuleOn.Law(Statement{
		Abbrev: Abbrev{
			{Name: "comb", Text: "λc:(C→A). module_sum(M.add,M.zero,G,λg:C. M.smul(c(g),f(g)))"},
			{Name: "row", Text: "λc:(C→A). λe:B. " +
				"    module_sum(R.add,R.zero,G,λg:C. R.mul(c(g),module_basis_coordinates(R,M,E)(f(g),e)))"},
			{Name: "scalars", Text: "λc:(C→A). ∀g:C. g∈G ⇒ c(g)∈R.carrier"},
			{Name: "span", Text: "module_span(R,M,image(f,G))"},
		},
		Binders: "∀E:set(B). ∀G:set(C). ∀f:(C→B). ∀x:B.",
		Hypotheses: []string{
			"finite(E)",
			"module_basis(R,M,E)",
			"finite(G)",
			"∀g:C. g∈G ⇒ f(g)∈M.carrier",
			"x∈M.carrier",
		},
		Conclusion: "x∈«span» ⇔ " +
			"∃c:(C→A). «scalars»(c) ∧ (∀e:B. e∈E ⇒ module_basis_coordinates(R,M,E)(x,e)=«row»(c,e))",
	}, func(
		a *Argument,
		V module.ModuleFact[on.R, on.M],
		E *Expr[Set[B]],
		G *Expr[Set[C]],
		f *Arrow[C, B],
		x *Expr[B],
		h Fact,
	) {
		R := a.TermAs[module_record.RingOps[A]]("R")
		M := a.TermAs[module_record.ModuleOps[A, B]]("M")
		reg := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(R)")
		p := a.Conjuncts(
			h,
			"the basis is finite",
			"the chosen vectors form a basis",
			"the generator set is finite",
			"every indexed generator is a vector",
			"the target is a vector")
		inside := p[3]
		combinations := FiniteFamilySpan.Read(V).At(G, f, x)
		eval := a.Have(
			"evaluating a combination in one coordinate is the corresponding scalar row",
			"∀c:(C→A). «scalars»(c) ⇒ ∀e:B. e∈E ⇒ module_basis_coordinates(R,M,E)(«comb»(c),e)=«row»(c,e)",
			Derive(func(b *Argument) {
				c := b.FixAs[Fun[C, A]]("c")
				scalars := b.Assume()
				e := b.FixAs[B]("e")
				be := b.Assume()
				pi := b.TermAs[Fun[B, A]]("λy:B. module_basis_coordinates(R,M,E)(y,e)")
				linear := b.Have(
					"this basis coordinate is a linear functional",
					"module_homomorphism(R,M,regular_module(R),λy:B. module_basis_coordinates(R,M,E)(y,e))",
					By(p[0], p[1], be, BasisCoordinateLinear.Read(V).At(E, e)))
				b.Show(
					"apply the functional to the finite combination",
					By(
						inside,
						p[2],
						scalars,
						linear,
						module_homomorphism.HomCombination.At(R, M, reg, pi, G, c, f),
						module_record.RegularModuleDef.At(R)))
			}))
		a.Iff()
		a.Forward(
			"a vector of the span is a combination of the family, whose coordinates are the scalar rows",
			func(b *Argument, inSpan Fact) {
				c, rep := b.ObtainAs[Fun[C, A]](
					"x is a combination of the family",
					"∃c:(C→A). «scalars»(c) ∧ x=«comb»(c)",
					By(inSpan, p[2], inside, combinations))
				b.Show(
					"use these coefficients in every basis coordinate",
					Witness(c),
					By(Normalized, rep, eval.At(c)))
			})
		a.Backward(
			"equal coordinates yield the same vector",
			func(b *Argument, rows Fact) {
				c, rep := b.UnpackAs[Fun[C, A]](rows, "c")
				y := b.TermAs[B]("«comb»(c)")
				terms := b.TermAs[Fun[C, B]]("λg:C. M.smul(c(g),f(g))")
				vectors := b.Have(
					"the summands are vectors",
					"∀g:C. g∈G ⇒ M.smul(c(g),f(g))∈M.carrier",
					By(rep, inside, module.SmulIn.Read(V)))
				in := b.Have(
					"the combination belongs to the module",
					"«comb»(c)∈M.carrier",
					By(p[2], vectors, module.ModuleSumIn.Read(V).At(G, terms)))
				same := b.Have(
					"the two vectors have the same coordinates on the basis",
					"∀e:B. e∈E ⇒ module_basis_coordinates(R,M,E)(x,e)=module_basis_coordinates(R,M,E)(«comb»(c),e)",
					By(rep, eval.At(c)))
				ex := BasisCoordinatesSpec.Read(V).AsFact().At(E, x)
				ey := BasisCoordinatesSpec.Read(V).AsFact().At(E, y)
				mult := b.TermAs[Fun[B, B]]("λe:B. M.smul(module_basis_coordinates(R,M,E)(x,e),e)")
				other := b.TermAs[Fun[B, B]]("λe:B. M.smul(module_basis_coordinates(R,M,E)(«comb»(c),e),e)")
				targetExpansion := b.Have(
					"the target expands on the basis",
					"module_sum(M.add,M.zero,E,λe:B. M.smul(module_basis_coordinates(R,M,E)(x,e),e))=x",
					By(p[0], p[1], p[4], ex))
				sumExpansion := b.Have(
					"the column combination expands on the basis",
					"module_sum(M.add,M.zero,E,λe:B. M.smul(module_basis_coordinates(R,M,E)(«comb»(c),e),e))=«comb»(c)",
					By(p[0], p[1], in, ey))
				equality := b.Have(
					"equal coordinates give equal expansion sums",
					"module_sum(M.add,M.zero,E,λe:B. M.smul(module_basis_coordinates(R,M,E)(x,e),e))=module_sum( "+
						"    M.add,M.zero,E,λe:B. M.smul(module_basis_coordinates(R,M,E)(«comb»(c),e),e))",
					By(
						same,
						finite_sum.ModuleSumCongruence.At(b.TermAs[Op[B]]("M.add"), b.TermAs[B]("M.zero"), E, mult, other)))
				eq := b.Have(
					"the target equals the column combination",
					"x=«comb»(c)",
					By(targetExpansion, sumExpansion, equality))
				b.Show(
					"so the target is a combination of the family, which lies in its span",
					By(Normalized, eq, rep, p[2], inside, combinations))
			})
	}),
})}

// BasisCoordinatesRealized — every family of scalars on a finite basis is the coordinate family
// of a vector: the expansion with those scalars on the basis, and R.zero off it, is a vector whose
// coordinates the family is (BasisCoordinatesUnique).
var BasisCoordinatesRealized = basisCoordinatesRealizedThm{family.Add(registry.ProofEntry{
	Name: "BasisCoordinatesRealized",
	Key:  "prop_6b91dc2a0df155c2",
	Build: module.ModuleOn.Law(Statement{
		Binders: "∀E:set(B). ∀c:(B → A).",
		Hypotheses: []string{
			"finite(E)",
			"module_basis(R, M, E)",
			"∀e:B. e ∈ E ⇒ c(e) ∈ R.carrier",
		},
		Conclusion: "∃v:B. v ∈ M.carrier ∧ (∀e:B. e ∈ E ⇒ module_basis_coordinates(R, M, E, v, e) = c(e))",
	}, func(
		a *Argument,
		V module.ModuleFact[on.R, on.M],
		E *Expr[Set[B]],
		c *Arrow[B, A],
		finiteE, basisE, scalars Fact,
	) {
		R := a.TermAs[module_record.RingOps[A]]("R")
		M := a.TermAs[module_record.ModuleOps[A, B]]("M")
		padded := a.TermAs[Fun[B, A]]("λe:B. COND(e ∈ E, c(e), R.zero)")
		terms := a.TermAs[Fun[B, B]]("λe:B. M.smul(COND(e ∈ E, c(e), R.zero), e)")
		v := a.TermAs[B]("module_sum(M.add, M.zero, E, λe:B. M.smul(COND(e ∈ E, c(e), R.zero), e))")
		onBasis := a.Have(
			"the padded family is the given scalars on the basis",
			"∀e:B. e ∈ E ⇒ COND(e ∈ E, c(e), R.zero) ∈ R.carrier",
			By(scalars))
		offBasis := a.Have(
			"and R.zero off it",
			"∀e:B. e ∉ E ⇒ COND(e ∈ E, c(e), R.zero) = R.zero",
			Derive(func(b *Argument) {
				b.FixAs[B]("e")
				outside := b.Assume()
				b.Show(
					"the padding takes its zero branch",
					By(outside))
			}))
		basisIn := a.Have(
			"the basis vectors are vectors",
			"E ⊆ M.carrier",
			By(
				basisE,
				linear_independence.ModuleBasisDef.At(R, M, E),
				linear_independence.ModuleIndependentDef.At(R, M, E)))
		summands := a.Have(
			"each summand of the expansion is a vector",
			"∀e:B. e ∈ E ⇒ M.smul(COND(e ∈ E, c(e), R.zero), e) ∈ M.carrier",
			BySets(onBasis, basisIn, V, module.SmulIn.AsFact().At(R, M)))
		inM := a.Have(
			"so is their finite sum",
			"module_sum(M.add, M.zero, E, λe:B. M.smul(COND(e ∈ E, c(e), R.zero), e)) ∈ M.carrier",
			By(finiteE, V, summands, module.ModuleSumIn.At(R, M, E, terms)))
		coordinates := a.Have(
			"whose coordinates are the padded family",
			"module_basis_coordinates(R, "+
				"    M, "+
				"    E, "+
				"    module_sum(M.add, M.zero, E, λe:B. M.smul(COND(e ∈ E, c(e), R.zero), e))) = "+
				"λe:B. COND(e ∈ E, c(e), R.zero)",
			By(
				finiteE,
				basisE,
				onBasis,
				offBasis,
				BasisCoordinatesUnique.Read(V).At(E, a.MemberOf[on.M](v, inM), padded)))
		a.Show(
			"take the expansion",
			Witness(v),
			By(inM, coordinates))
	}),
})}
