package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowOriginRestriction reads the taps of D from those of C at the origin.
// Reading a leg more than once or skipping it still defines one map on words.
// The two tests use the same assignments and may have different numbers of legs.
var WindowOriginRestriction = windowOriginRestrictionThm{family.Add(registry.ProofEntry{
	Name: "WindowOriginRestriction",
	Key:  "prop_b1a91e82b88757c0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C D:window_test. ∀w:(num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"cone_context_on(K, ν, window_test_body(K, C))",
			"C.arity = D.arity",
			"C.alphabet = D.alphabet",
			"C.site = λj:num. depth_site(&0)",
			"D.site = C.site",
			"∀j:num. j < D.legs ⇒ w(j) < C.legs ∧ C.tapped(w(j)) = D.tapped(j)",
		},
		Conclusion: "truncation_restriction(K, " +
			"    ν, " +
			"    {depth_site(&0)}, " +
			"    cone_assignments(window_test_body(K, C)), " +
			"    λx:(num → num). window_test_body(K, D).body(x), " +
			"    window_test_body(K, D).site, " +
			"    λx:(num → num). window_test_body(K, C).body(x), " +
			"    window_test_body(K, C).site)",
		Abbrev: Abbrev{
			{Name: "assign", Text: "λT:window_test. " +
				"    indexed_functions({i:num | i < T.arity}, λi:num. 0, T.alphabet)"},
			{Name: "labels", Text: "λT:window_test. λj:num. " +
				"    COND(j < T.legs, " +
				"        {number_label(T.tapped(j, y)):num → num | y:num → num | y ∈ «assign»(T)}, " +
				"        {λk:num. 0})"},
			{Name: "word", Text: "λT:window_test. λx:(num → num). λj:num. " +
				"    COND(j < T.legs, number_label(T.tapped(j, x)), λk:num. 0)"},
			{Name: "project", Text: "λy:(num → num → num). λj:num. COND(j < D.legs, y(w(j)), λk:num. 0)"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			integral Fact,
			C, D *Expr[WindowTest],
			source cone_context.ConeContextFact[on.K],
			arity, alphabet, origin, sameSite Fact,
			w *Arrow[Nat, Nat],
			taps Fact,
		) {
			choice := a.Have(
				"Each assignment selects an allowed label at every index",
				"∀T:window_test. ∀x:(num → num). ∀j:num. x ∈ «assign»(T) ⇒ «word»(T, x, j) ∈ «labels»(T, j)",
				Derive(func(b *Argument) {
					b.FixAs[WindowTest]("T")
					b.FixAs[Fun[Nat, Nat]]("x")
					b.FixAs[Nat]("j")
					assignment := b.Assume()
					inRange := b.Have(
						"The assignment x witnesses membership in the range of the tap",
						"number_label(T.tapped(j, x)) ∈ {number_label(T.tapped(j, y)) | y | y ∈ «assign»(T)}",
						BySets(assignment))
					b.Show(
						"On an active leg use the tap, and elsewhere the unique padding label",
						By(inRange, set_basic.InSing))
				}))
			projection := a.Have(
				"Reading along w and padding with zero gives the word of D",
				"∀x:(num → num). «project»(«word»(C, x)) = «word»(D, x)",
				By(taps))
			alphabetC := a.Have(
				"The context of C has finite alphabets",
				"∀i:num. i < C.arity ⇒ finite(C.alphabet(i))",
				By(cone_context.ConeAlphabets.Read(source)))
			alphabetD := a.Have(
				"D uses the same finite alphabets",
				"∀i:num. i < D.arity ⇒ finite(D.alphabet(i))",
				By(alphabetC, alphabet, arity))
			finiteC := a.Have(
				"The label sets of C are finite",
				"∀j:num. finite(«labels»(C, j))",
				By(alphabetC, At(WindowTestLabelsFinite, C)))
			finiteD := a.Have(
				"The label sets of D are finite",
				"∀j:num. finite(«labels»(D, j))",
				By(alphabetD, At(WindowTestLabelsFinite, D)))
			assignments := a.Have(
				"The variables and their alphabets determine the same assignments",
				"«assign»(C) = «assign»(D)",
				alphabet.Rw(),
				arity.Rw(),
				Basic())
			beyondC := a.Have(
				"The sum of the two lengths is beyond every leg of C",
				"∀j:num. C.legs + D.legs ≤ j ⇒ «labels»(C, j) = {λk:num. 0}",
				ByArith())
			beyondD := a.Have(
				"The same bound covers D",
				"∀j:num. C.legs + D.legs ≤ j ⇒ «labels»(D, j) = {λk:num. 0}",
				ByArith())
			projected := a.Have(
				"The projected letters are allowed labels of D",
				"∀x:(num → num). ∀j:num. x ∈ «assign»(C) ⇒ «project»(«word»(C, x), j) ∈ «labels»(D, j)",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					j := b.FixAs[Nat]("j")
					assignment := b.Assume()
					b.Show(
						"Read the word of D at the same assignment",
						By(projection.At(x), choice.At(D, x, j), assignments, assignment))
				}))
			target := a.Have(
				"The projected word represents the target tensor",
				"∀x:(num → num). "+
					"    site_word(field_ring(K), «labels»(D), «word»(D, x)) = "+
					"    site_word(field_ring(K), «labels»(D), «project»(«word»(C, x)))",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					b.Do(By(projection.At(x)))
				}))
			a.Show(
				"Relabel at the common site by the same projection for every assignment",
				Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(window_product_formula.WindowTestBodyDef)),
				sameSite.Rw(),
				origin.Rw(),
				By(
					isField,
					integral,
					finiteC,
					finiteD,
					beyondC,
					beyondD,
					choice.At(C),
					projected,
					target,
					truncation_restriction.TruncationRestrictionRelabel.At(K, ν,
						a.TermAs[Fun[Nat, Real]]("depth_site(&0)"),
						a.TermAs[Fun2[Nat, Nat, Real]]("λj:num. depth_site(&0)"),
						a.TermAs[Nat]("C.legs + D.legs"),
						a.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("«labels»(C)"),
						a.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("«labels»(D)"),
						a.TermAs[Set[Fun[Nat, Nat]]]("«assign»(C)"),
						a.TermAs[Fun3[Fun[Nat, Nat], Nat, Nat, Nat]]("«word»(C)"),
						a.TermAs[Fun3[Op[Nat], Nat, Nat, Nat]]("«project»"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]](
							"λx:(num → num). site_word(field_ring(K), «labels»(D), «word»(D, x))"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]](
							"λx:(num → num). site_word(field_ring(K), «labels»(C), «word»(C, x))"))))
		}),
})}
