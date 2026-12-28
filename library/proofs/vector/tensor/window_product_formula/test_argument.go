package window_product_formula

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestArgumentOn — changing scalars leaves the mask constraints
// unchanged. For a window, reduce the integral letter read by its tap
// wherever the residue map takes all integral letters into the group.
var WindowTestArgumentOn = windowTestArgumentOnThm{family.Add(registry.ProofEntry{
	Name: "WindowTestArgumentOn",
	Key:  "prop_6ccf4fd0b78321ba",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀T:window_test. " +
			"∀j:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"nf_host(K)",
			"window_test_on(K, Θ, T)",
			"j < T.masks + T.windows",
		},
		Conclusion: "«valid» ∈ rescaled_system(V, Z).filter",
		Abbrev: Abbrev{
			{Name: "letters", Text: "{z:prod(num, D) | " +
				"    ∀x:complex. " +
				"        x ∈ nf_integers(K).carrier ⇒ " +
				"        window_residue(rescaled_system(V, Z), " +
				"            z, " +
				"            window_constant(rescaled_system(V, Z), z, x)) ∈ " +
				"        window_group(rescaled_system(V, Z), z).carrier}"},
			{Name: "valid", Text: "{z:prod(num, D) | " +
				"    probe_argument(window_test_body(window_field(rescaled_system(V, Z), z), T), " +
				"        COND(j < T.masks, T.mask_group(j), window_group(rescaled_system(V, Z), z)), " +
				"        COND(j < T.masks, T.mask_type(j), T.window_type(j - T.masks)), " +
				"        window_test_argument(V, Z, T, z, j))}"},
			{Name: "mask", Text: "T.tapped(T.mask_leg(j))"},
			{Name: "letter", Text: "λy:(num → num). T.number(j, T.tapped(T.window_leg(j), y))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		mask := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). ∀F:field_ops(A). ∀T:window_test. ∀j:num.",
			Hypotheses: []string{
				"probe_argument(window_test_body(K, T), T.mask_group(j), T.mask_type(j), «mask»)",
			},
			Conclusion: "probe_argument(window_test_body(F, T), T.mask_group(j), T.mask_type(j), «mask»)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			F *Expr[FieldOps[A]],
			T *Expr[WindowTest],
			j *Expr[Nat],
			argument Fact,
		) {
			constraints := a.Simplified(
				argument,
				Fwd(cone_probe.ProbeArgumentDef),
				Fwd(cone_context.ConeTypeDef),
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(WindowTestBodyDef))
			a.Show(
				"the assignments and sectors are independent of the field",
				Simp(
					Fwd(cone_probe.ProbeArgumentDef),
					Fwd(cone_context.ConeTypeDef),
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(WindowTestBodyDef)),
				By(constraints))
		})

		window := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). ∀S:window_system(D). ∀z:D. ∀T:window_test. ∀j:num.",
			Hypotheses: []string{
				"cone_type(window_test_body(K, T), T.window_type(j), T.tapped(T.window_leg(j)))",
				"∀y:(num → num). " +
					"    y ∈ cone_assignments(window_test_body(K, T)) ⇒ «letter»(y) ∈ nf_integers(K).carrier",
				"∀x:complex. " +
					"    x ∈ nf_integers(K).carrier ⇒ " +
					"    window_residue(S, z, window_constant(S, z, x)) ∈ window_group(S, z).carrier",
			},
			Conclusion: "probe_argument(window_test_body(window_field(S, z), T), " +
				"    window_group(S, z), " +
				"    T.window_type(j), " +
				"    λy:(num → num). window_residue(S, z, window_constant(S, z, «letter»(y))))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			T *Expr[WindowTest],
			j *Expr[Nat],
			typed, integral, letters Fact,
		) {
			residues := a.Simplified(letters, Fwd(tensor_window.WindowGroupDef))
			numbers := a.Simplified(integral, Fwd(cone_context.ConeAssignmentsDef), Fwd(WindowTestBodyDef))
			depends := a.Simplified(
				typed,
				Fwd(cone_context.ConeTypeDef),
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(WindowTestBodyDef))
			a.Show(
				"reduction preserves dependence and supplies a group value",
				Simp(
					Fwd(cone_probe.ProbeArgumentDef),
					Fwd(cone_context.ConeTypeDef),
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(WindowTestBodyDef)),
				SplitConj(Case(
					"equal taps give equal residues",
					By(depends)), Case(
					"each letter is integral",
					By(residues, numbers))))
		})

		included := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀Θ:set(real). " +
				"∀V:set(set(num)). " +
				"∀Z:(num → window_system(D)). " +
				"∀T:window_test. " +
				"∀j:num.",
			Hypotheses: []string{"window_test_on(K, Θ, T)", "j < T.masks + T.windows"},
			Conclusion: "«letters» ⊆ «valid»",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			Z *Arrow[Nat, WindowSystem[D]],
			T *Expr[WindowTest],
			j *Expr[Nat],
			test, index Fact,
		) {
			parts := a.Conjuncts(
				a.Unfolded(test, WindowTestOnDef),
				"admissible alphabets",
				"planar sites",
				"separation by the taps",
				"valid masks",
				"valid windows")
			a.Do(Unfold(set_basic.SubsetDef))
			z := a.FixAs[Prod[Nat, D]]("z")
			letters := a.Assume()
			a.Do(Simp(Fwd(WindowTestArgumentDef)))
			a.Cases(a.TermAs[Bool]("j < T.masks"))
			a.When(
				"a mask of the original test",
				func(b *Argument, inMask Fact) {
					type polynomial = Fun[Fun[Nat, Nat], Complex]
					field := b.TermAs[FieldOps[Set[Prod[polynomial, polynomial]]]](
						"window_field(rescaled_system(V, Z), z)")
					change := ctx.AtTypeVars(mask, TypeBinder.BindA[Set[Prod[polynomial, polynomial]]]())
					b.Show(
						"transport its argument to the local field",
						Simp(Fwd(inMask)),
						By(parts[3].At(j), inMask, At(change, K, field, T, j)))
				})
			a.Otherwise(
				"a window after the masks",
				func(b *Argument, past Fact) {
					b.Do(Simp(Fwd(past)))
					k := b.TermAs[Nat]("j - T.masks")
					inWindow := b.Have(
						"subtract the mask count",
						"j - T.masks < T.windows",
						ByArith(past, index))
					reduce := ctx.AtTypeVars(window, TypeBinder.BindD[Prod[Nat, D]]())
					b.Show(
						"reduce the window letter at this pair",
						By(
							inWindow,
							parts[4].At(k),
							letters,
							At(reduce, K, b.TermAs[WindowSystem[Prod[Nat, D]]]("rescaled_system(V, Z)"), z, T, k)))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			p *Expr[Nat],
			t *Arrow[Nat, Real],
			V *Expr[Set[Set[Nat]]],
			Z *Arrow[Nat, WindowSystem[D]],
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			T *Expr[WindowTest],
			j *Expr[Nat],
			limit, host, test, index Fact,
		) {
			system := a.TermAs[WindowSystem[Prod[Nat, D]]]("rescaled_system(V, Z)")
			filter := a.Have(
				"the rescaled system carries an ultrafilter",
				"ultra_on(rescaled_system(V, Z).filter)",
				By(
					limit,
					tensor_window.RescaledSystemOn.At(H, p, t, V, Z),
					tensor_window.WindowSystemOnDef.At(H, p, system)))
			ultra := a.Unfolded(filter, ultrafilter.UltraOnDef)
			letters := a.Have(
				"almost every pair admits all integral letters",
				"«letters» ∈ rescaled_system(V, Z).filter",
				By(host, limit, At(tensor_window.RescaledResidueLetters, H, p, t, V, Z, K)))
			subset := a.Have(
				"these pairs supply valid arguments",
				"«letters» ⊆ «valid»",
				By(index, test, At(included, K, Θ, V, Z, T, j)))
			a.Show(
				"pass to the larger event",
				By(letters, subset, ultra))
		})
	}),
})}
