// convolution_query_variables.go — attaching the output and power queries
// of a block to its input list changes no variable, and neither does taking
// copies of the two lists or cutting the copies of the input list to a
// multidegree block and a level.

package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_copies"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_penalty"
	"github.com/euc-ai/xugo/library/registry"
)

// QueryVariables — the attached list of a block has the variables
// of its input list, the copies of the two lists agree at every multiplicity,
// and the copies of the input list cut to a multidegree block and a level
// agree with the copies of the attached list: every query attached is a
// unary probe, and a product, a degree selection and a truncation change
// only the body of a context.
var QueryVariables = queryVariablesThm{family.Add(registry.ProofEntry{
	Name: "QueryVariables",
	Key:  "prop_87b327281d03ac59",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀n l:num. " +
			"∀d:(num → num → num).",
		Conclusion: "cone_same_variables(conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
			"    conv_attached(S, z, U, W, I₁, I₂, k, s, g)) ∧ " +
			"cone_same_variables(«cut», " +
			"    cone_copies(window_field(S, z), conv_attached(S, z, U, W, I₁, I₂, k, s, g), n)) ∧ " +
			"(∀t:num. " +
			"    cone_same_variables( " +
			"        cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), t), " +
			"        cone_copies(window_field(S, z), conv_attached(S, z, U, W, I₁, I₂, k, s, g), t)))",
		Abbrev: Abbrev{
			// The copies of the input list, cut to the multidegree block whose
			// degree sets are the power legs of the input queries and to the level l.
			{Name: "cut", Text: "cone_truncate(window_field(S, z), " +
				"    l, " +
				"    multidegree_block(window_field(S, z), " +
				"        cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n), " +
				"        λq:num. {c * conv_leg_count(k, s) + 2 * k + 3 * q + 1 | c:num | c < n}, " +
				"        λq:num. d(div(q, s + 1), rem(q, s + 1)), " +
				"        conv_query_count(k, s)))"},
			// The output queries attached to the input list, and the power
			// queries of the ratios W/U attached after them.
			{Name: "outputs", Text: "probe_list_attach(window_field(S, z), " +
				"    conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
				"    λr:num. conv_query(S, z, W, I₁, I₂, s, g, r), " +
				"    λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y), " +
				"    conv_output_count(k, s))"},
			{Name: "ratio", Text: "λr:num. " +
				"    power_query(window_field(S, z), " +
				"        window_group(S, z), " +
				"        conv_sector(k, I₁, I₂, div(r, s)), " +
				"        λx:num. window_field(S, z).zero, " +
				"        window_field(S, z).mul(W(rem(r, s), z), window_field(S, z).inv(U(rem(r, s), z))), " +
				"        S.modulus(z), " +
				"        depth_site(&0), " +
				"        conv_depth(g, rem(r, s)))"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U, W *Arrow2[Nat, D, blockScalar],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s *Expr[Nat],
		g *Expr[Real],
		n, l *Expr[Nat],
		d *Arrow2[Nat, Nat, Nat],
	) {
		type context = ConeContext[blockScalar]
		inputs := a.TermAs[context]("conv_inputs(S, z, U, I₁, I₂, k, s, g)")
		attached := a.TermAs[context]("conv_attached(S, z, U, W, I₁, I₂, k, s, g)")
		outputs := a.TermAs[context]("«outputs»")
		attach := a.Have(
			"A list of unary probes introduces no new variables",
			Statement{
				Binders: "∀C:cone_context(rational_function(complex)). " +
					"∀P:(num → cone_probe(rational_function(complex))). " +
					"∀f:(num → (num → num) → num).",
				Hypotheses: []string{"∀i:num. P(i).context.arity = 1"},
				Conclusion: "∀t:num. cone_same_variables(C, probe_list_attach(window_field(S, z), C, P, f, t))",
			},
			Derive(func(b *Argument) {
				b.FixAs[context]("C")
				b.FixAs[Fun[Nat, ConeProbe[blockScalar]]]("P")
				b.FixAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("f")
				unaryProbes := b.Assume()
				b.Induct("t")
				b.Base(
					"The empty list changes nothing",
					Simp(
						Fwd(cone_context.ConeSameVariablesDef),
						Fwd(probe_lattice.ProbeListAttachDef),
						Fwd(cone_context.ConeArityDef),
						Fwd(cone_context.ConeAlphabetDef),
						Fwd(cone_context.ConeSectorDef)),
					ByArith())
				b.Step(
					"Adjoin the last unary probe",
					func(c *Argument, previous Fact) {
						c.Do(Simp(
							Fwd(cone_context.ConeSameVariablesDef),
							Fwd(probe_lattice.ProbeListAttachDef),
							Fwd(cone_probe.ProbeAttachData),
							Fwd(unaryProbes),
							Fwd(cone_context.ConeArityDef),
							Fwd(cone_context.ConeAlphabetDef),
							Fwd(cone_context.ConeSectorDef)))
						before := c.Conjuncts(
							c.Unfolded(previous, cone_context.ConeSameVariablesDef),
							"The preceding arity agrees",
							"The preceding alphabets and sectors agree")
						c.Do(before[0].Rw())
						i := c.FixAs[Nat]("i")
						c.Fix("y")
						c.Do(SplitConjAll(Case(
							"The arity stays fixed",
							ByArith()), Case(
							"The alphabets coincide",
							By(before[1].At(i))), Case(
							"The sectors coincide",
							By(At(before[1], c.Term("y"))))))
					})
			}))
		copies := a.Have(
			"Taking equal numbers of copies preserves agreement",
			Statement{
				Binders:    "∀C Dd:cone_context(rational_function(complex)).",
				Hypotheses: []string{"cone_same_variables(C, Dd)"},
				Conclusion: "∀t:num. " +
					"    cone_same_variables(cone_copies(window_field(S, z), C, t), " +
					"        cone_copies(window_field(S, z), Dd, t))",
			},
			Derive(func(b *Argument) {
				b.FixAs[context]("C")
				b.FixAs[context]("Dd")
				matching := b.Assume()
				b.Induct("t")
				b.Base(
					"Both empty products have no variables",
					Simp(
						Fwd(cone_context.ConeSameVariablesDef),
						Fwd(cone_copies.ConeCopiesDef),
						Fwd(cone_context.ConeArityDef),
						Fwd(cone_context.ConeAlphabetDef),
						Fwd(cone_context.ConeSectorDef)),
					ByArith())
				b.Step(
					"Separate the last copy from the preceding product",
					func(c *Argument, previous Fact) {
						c.Do(Simp(
							Fwd(cone_context.ConeSameVariablesDef),
							Fwd(cone_copies.ConeCopiesDef),
							Fwd(cone_product.ConeProductFields),
							Fwd(cone_context.ConeArityDef),
							Fwd(cone_context.ConeAlphabetDef),
							Fwd(cone_context.ConeSectorDef)))
						last := c.Conjuncts(
							c.Unfolded(matching, cone_context.ConeSameVariablesDef),
							"The last arity agrees",
							"The last alphabets and sectors agree")
						c.Do(last[0].Rw())
						before := c.Conjuncts(
							c.Unfolded(previous, cone_context.ConeSameVariablesDef),
							"The preceding arity agrees",
							"The preceding alphabets and sectors agree")
						c.Do(before[0].Rw())
						i := c.FixAs[Nat]("i")
						x := c.FixAs[Nat]("x")
						c.Do(SplitConj(Case(
							"Compare the alphabets",
							Derive(func(d *Argument) {
								d.Cases(d.TermAs[Bool]("i < cone_copies(window_field(S, z), C, t).arity"))
								d.When(
									"Use the preceding alphabets",
									func(f *Argument, position Fact) {
										f.Show(
											"The index lies in the preceding copies",
											By(before[1].At(i), position))
									})
								d.Otherwise(
									"Use the alphabet in the last copy",
									func(f *Argument, position Fact) {
										offset := f.Have(
											"Subtract the size of the preceding copies",
											Statement{
												Hypotheses: []string{"i < cone_copies(window_field(S, z), C, t).arity + C.arity"},
												Conclusion: "i - cone_copies(window_field(S, z), C, t).arity < C.arity",
											},
											ByArith(position))
										f.Show(
											"The shifted index lies in the last copy",
											By(position, last[1].At(f.TermAs[Nat]("i - cone_copies(window_field(S, z), C, t).arity")), offset))
									})
							})), Case(
							"Compare the sectors",
							Derive(func(d *Argument) {
								d.Cases(d.TermAs[Bool]("x < cone_copies(window_field(S, z), C, t).arity"))
								d.When(
									"Use the preceding sectors",
									func(f *Argument, position Fact) {
										f.Show(
											"The index lies in the preceding copies",
											By(before[1].At(x), position))
									})
								d.Otherwise(
									"Use the sector in the last copy",
									func(f *Argument, position Fact) {
										offset := f.Have(
											"The remaining index lies in the last copy",
											Statement{
												Hypotheses: []string{"x < cone_copies(window_field(S, z), C, t).arity + C.arity"},
												Conclusion: "x - cone_copies(window_field(S, z), C, t).arity < C.arity",
											},
											ByArith(position))
										f.Show(
											"The shifted index lies in the last copy",
											By(position, last[1].At(f.TermAs[Nat]("x - cone_copies(window_field(S, z), C, t).arity")), offset))
									})
							}))))
					})
			}))
		cuts := a.Have(
			"A degree constraint and a level cut affect only the body",
			"∀C:cone_context(rational_function(complex)). ∀M:(num → set(num)). ∀b:(num → num). ∀t:num. "+
				"    cone_same_variables(cone_truncate(window_field(S, z), "+
				"            l, "+
				"            multidegree_block(window_field(S, z), C, M, b, t)), "+
				"        C)",
			Derive(func(b *Argument) {
				b.Induct("t")
				b.Base(
					"Truncation leaves the variables fixed",
					Simp(
						Fwd(cone_context.ConeSameVariablesDef),
						Fwd(window_penalty.MultidegreeBlockDef),
						Fwd(cone_context.ConeTruncateFields),
						Fwd(cone_context.ConeArityDef),
						Fwd(cone_context.ConeAlphabetDef),
						Fwd(cone_context.ConeSectorDef)),
					ByArith())
				b.Step(
					"One more degree selection changes only the body",
					func(c *Argument, previous Fact) {
						c.Do(Simp(
							Fwd(cone_context.ConeSameVariablesDef),
							Fwd(window_penalty.MultidegreeBlockDef),
							Fwd(window_penalty.DegreeBlockDef),
							Fwd(cone_context.ConeTruncateFields),
							Fwd(cone_context.ConeArityDef),
							Fwd(cone_context.ConeAlphabetDef),
							Fwd(cone_context.ConeSectorDef)))
						reduced := c.Simplified(
							previous,
							Fwd(cone_context.ConeSameVariablesDef),
							Fwd(cone_context.ConeTruncateFields))
						c.Show(
							"The variables are those of the preceding selection",
							By(reduced))
					})
			}))
		transitive := a.Have(
			"Agreement of variables is transitive",
			Statement{
				Binders:    "∀Ca Cb Cc:cone_context(rational_function(complex)).",
				Hypotheses: []string{"cone_same_variables(Ca, Cb)", "cone_same_variables(Cb, Cc)"},
				Conclusion: "cone_same_variables(Ca, Cc)",
			},
			By(cone_context.ConeSameVariablesDef))
		unary := a.Have(
			"Each output query is unary",
			"∀i:num. conv_query(S, z, W, I₁, I₂, s, g, i).context.arity = 1",
			Simp(
				Fwd(ConvQueryDef),
				Fwd(tensor_window.WindowQueryDef),
				Fwd(power_query.PowerQueryDef),
				Fwd(cone_probe.ProbeContextDef),
				Fwd(cone_context.ConeArityDef)),
			Basic())
		first := a.Have(
			"Attaching the output queries preserves the input variables",
			"cone_same_variables(conv_inputs(S, z, U, I₁, I₂, k, s, g), «outputs»)",
			By(
				At(
					attach,
					inputs,
					a.TermAs[Fun[Nat, ConeProbe[blockScalar]]]("λr:num. conv_query(S, z, W, I₁, I₂, s, g, r)"),
					a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]](
						"λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y)")),
				unary))
		correction := a.Have(
			"Each power query of a ratio is unary",
			"∀i:num. «ratio»(i).context.arity = 1",
			Simp(
				Fwd(power_query.PowerQueryDef),
				Fwd(cone_probe.ProbeContextDef),
				Fwd(cone_context.ConeArityDef)),
			Basic())
		attachedList := a.Have(
			"The attached list adds the power queries of the ratios to the output list",
			"conv_attached(S, z, U, W, I₁, I₂, k, s, g) = "+
				"probe_list_attach(window_field(S, z), "+
				"    «outputs», "+
				"    «ratio», "+
				"    λr:num. λy:(num → num). S.ring(z).zero, "+
				"    2 * k * s)",
			Simp(Fwd(ConvAttachedDef), Fwd(ConvSectorDef), Fwd(ConvDepthDef)),
			Refl())
		second := a.Have(
			"Attaching the power queries preserves the variables as well",
			"cone_same_variables(«outputs», conv_attached(S, z, U, W, I₁, I₂, k, s, g))",
			By(
				attachedList,
				At(
					attach,
					outputs,
					a.TermAs[Fun[Nat, ConeProbe[blockScalar]]]("«ratio»"),
					a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λr:num. λy:(num → num). S.ring(z).zero")),
				correction))
		both := a.Have(
			"The attached list has the variables of the input list",
			"cone_same_variables(conv_inputs(S, z, U, I₁, I₂, k, s, g), "+
				"    conv_attached(S, z, U, W, I₁, I₂, k, s, g))",
			By(transitive.At(inputs, outputs, attached), first, second))
		allCopies := a.Have(
			"The copies of the two lists agree at every multiplicity",
			"∀t:num. "+
				"    cone_same_variables( "+
				"        cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), t), "+
				"        cone_copies(window_field(S, z), conv_attached(S, z, U, W, I₁, I₂, k, s, g), t))",
			By(copies.At(inputs, attached), both))
		block := a.Have(
			"Cutting the copies of the input list to the block preserves their variables",
			"cone_same_variables(«cut», "+
				"    cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n))",
			By(cuts.At(
				a.TermAs[context]("cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n)"),
				a.TermAs[Fun[Nat, Set[Nat]]](
					"λq:num. {c * conv_leg_count(k, s) + 2 * k + 3 * q + 1 | c:num | c < n}"),
				a.TermAs[Fun[Nat, Nat]]("λq:num. d(div(q, s + 1), rem(q, s + 1))"),
				a.TermAs[Nat]("conv_query_count(k, s)"))))
		a.Show(
			"Chain the cut copies of the input list to the copies of the attached list",
			By(
				transitive.At(
					a.TermAs[context]("«cut»"),
					a.TermAs[context]("cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n)"),
					a.TermAs[context](
						"cone_copies(window_field(S, z), conv_attached(S, z, U, W, I₁, I₂, k, s, g), n)")),
				both,
				allCopies,
				allCopies.At(n),
				block))
	}),
})}
