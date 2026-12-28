package simultaneous_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionRows applies a common finite integral sum at each
// output label of one site. Indices may select the same input label. Adding
// their weights on each fibre gives a single matrix for the whole family.
var SimultaneousRestrictionRows = simultaneousRestrictionRowsThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionRows",
	Key:  "prop_4f9fe83299cae5f9",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀s:B. " +
			"∀L:set(num → num). " +
			"∀X Y:(D → site_tensor(A, B)). " +
			"∀R:((num → num) → set(C)). " +
			"∀φ:((num → num) → C → num → num). " +
			"∀w:((num → num) → C → A).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"s ∈ S",
			"finite(L)",
			"∀e:D. " +
				"    e ∈ E ⇒ " +
				"    site_tensor_on(field_ring(K), S, X(e)) ∧ " +
				"    site_tensor_on(field_ring(K), S, Y(e)) ∧ " +
				"    (∀t:B. X(e).labels(t) = COND(t = s, L, Y(e).labels(t)))",
			"∀u:(num → num). " +
				"    u ∈ L ⇒ " +
				"    finite(R(u)) ∧ " +
				"    (∀j:C. j ∈ R(u) ⇒ w(u, j) ∈ «integral» ∧ (∀e:D. e ∈ E ⇒ φ(u, j) ∈ Y(e).labels(s)))",
			"∀e:D. ∀y:(B → num → num). " +
				"    e ∈ E ∧ y ∈ «words»(X(e)) ⇒ X(e).coeff(y) = «sum»(R(y(s)), «weighted»(e, y))",
		},
		Conclusion: "simultaneous_restriction(K, ν, S, E, X, Y)",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λU:set(C). λh:(C → A). module_sum(K.add, K.zero, U, h)"},
			{Name: "words", Text: "λT:site_tensor(A, B). indexed_functions(S, λt:B. λr:num. 0, T.labels)"},
			{Name: "update", Text: "λy:(B → num → num). λv:(num → num). λt:B. COND(t = s, v, y(t))"},
			{Name: "source", Text: "λe:D. λy:(B → num → num). λv:(num → num). Y(e).coeff(«update»(y, v))"},
			{Name: "weighted", Text: "λe:D. λy:(B → num → num). λj:C. " +
				"    K.mul(w(y(s), j), «source»(e, y, φ(y(s), j)))"},

			// The matrix sees only the row data. Its action on a tensor also uses the input word.
			{Name: "row", Text: "λu v:(num → num). {j:C | j ∈ R(u) ∧ φ(u, j) = v}"},
			{Name: "matrix", Text: "λu v:(num → num). COND(u ∈ L, «sum»(«row»(u, v), w(u)), K.zero)"},
			{Name: "entry", Text: "λe:D. λy:(B → num → num). λv:(num → num). " +
				"    K.mul(«matrix»(y(s), v), «source»(e, y, v))"},
			{Name: "map", Text: "λe:D. site_map(field_ring(K), s, L, «matrix», Y(e))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type label = Fun[Nat, Nat]
			type word = Fun[B, label]
			type tensor = SiteTensor[A, B]

			// Group the weighted sum by the input label f(j) and factor out its value.
			group := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀J:set(C). " +
					"∀T:set(num → num). " +
					"∀f:(C → num → num). " +
					"∀a:(C → A). " +
					"∀g:((num → num) → A).",
				Hypotheses: []string{
					"field_on(K)",
					"finite(J)",
					"finite(T)",
					"∀j:C. j ∈ J ⇒ a(j) ∈ K.carrier ∧ f(j) ∈ T",
					"∀v:(num → num). v ∈ T ⇒ g(v) ∈ K.carrier",
				},
				Conclusion: "«sum»(J, «value») = «dot»(λv:(num → num). K.mul(«mass»(v), g(v)))",
				Abbrev: Abbrev{
					{Name: "fibre", Text: "λv:(num → num). {j:C | j ∈ J ∧ f(j) = v}"},
					{Name: "value", Text: "λj:C. K.mul(a(j), g(f(j)))"},
					{Name: "mass", Text: "λv:(num → num). «sum»(«fibre»(v), a)"},
					{Name: "dot", Text: "λh:((num → num) → A). module_sum(K.add, K.zero, T, h)"},
				},
			}, func(
				arg *Argument,
				K *Expr[FieldOps[A]],
				J *Expr[Set[C]],
				T *Expr[Set[label]],
				f *Arrow[C, label],
				a *Arrow[C, A],
				g *Arrow[label, A],
				isField field.FieldFact[on.K],
				finiteJ, finiteT, rows, values Fact,
			) {
				ringFact := field.RingOn.Read(isField)
				inside := arg.Have(
					"Every index selects a label in T",
					"image(f, J) ⊆ T",
					BySets(rows))
				terms := arg.Have(
					"Each weighted value belongs to the field",
					"∀j:C. j ∈ J ⇒ «value»(j) ∈ K.carrier",
					By(rows, values, comm_ring.MulIn.Read(ringFact)))
				fibreSum := arg.Have(
					"Each fibre contributes its total weight times the value at its label",
					"∀v:(num → num). v ∈ T ⇒ «sum»(«fibre»(v), «value») = «mass»(v) * g(v)",
					Derive(func(b *Argument) {
						v := b.FixAs[label]("v")
						belongs := b.Assume()
						subset := b.Have(
							"The fibre lies in J",
							"«fibre»(v) ⊆ J",
							BySets())
						finite := b.Have(
							"The fibre is finite",
							"finite(«fibre»(v))",
							By(finiteJ, subset, finite_set.FiniteSubset))
						common := b.Have(
							"All terms in the fibre use the same value",
							"∀j:C. j ∈ «fibre»(v) ⇒ a(j) ∈ K.carrier ∧ «value»(j) = a(j) * g(v)",
							Derive(func(c *Argument) {
								j := c.FixAs[C]("j")
								member := c.Assume()
								c.Show(
									"On the fibre f(j) equals v",
									By(Normalized, member, rows.At(j)))
							}))
						b.Show(
							"Collect the coefficients of g(v)",
							CalcEq(
								Leg(
									b.TermAs[A]("«sum»(«fibre»(v), λj:C. a(j) * g(v))"),
									"Replace the value in every term",
									By(common, finite_sum.ModuleSumCongruence)),
								FinalLeg(
									"Use right distributivity over the finite sum",
									Symm(),
									By(
										finite,
										common,
										values.At(v),
										belongs,
										ring.RightDistribSumOn.Read(comm_ring.RingOn.Read(ringFact)).AsFact().At(
											b.TermAs[Set[C]]("«fibre»(v)"), g.Apply(v), a)))))
					}))
				arg.Show(
					"Sum the contributions of all labels",
					CalcEq(
						Leg(
							arg.TermAs[A]("«dot»(λv:(num → num). «sum»(«fibre»(v), «value»))"),
							"Partition J into fibres over T",
							By(
								finiteJ,
								finiteT,
								terms,
								inside,
								finite_sum.ModuleSumFibres.Read(comm_ring.AddMonoidOn.Read(ringFact)).At(
									J, T, f, arg.TermAs[Fun[C, A]]("«value»")))),
						FinalLeg(
							"Insert the evaluation of each fibre sum",
							By(fibreSum, finite_sum.ModuleSumCongruence))))
			})

			// Agreement on admissible choices determines the tensor since it vanishes elsewhere.
			realize := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀S:set(B). " +
					"∀s:B. " +
					"∀L:set(num → num). " +
					"∀M:((num → num) → (num → num) → A). " +
					"∀U V:site_tensor(A, B).",
				Hypotheses: []string{
					"field_on(K)",
					"s ∈ S",
					"finite(L)",
					"∀u v:(num → num). M(u, v) ∈ K.carrier",
					"site_tensor_on(field_ring(K), S, U)",
					"site_tensor_on(field_ring(K), S, V)",
					"∀t:B. U.labels(t) = COND(t = s, L, V.labels(t))",
					"∀y:(B → num → num). y ∈ «words»(U) ⇒ U.coeff(y) = «apply»(y)",
				},
				Conclusion: "U = «image»",
				Abbrev: Abbrev{
					{Name: "image", Text: "site_map(field_ring(K), s, L, M, V)"},
					{Name: "apply", Text: "λy:(B → num → num). " +
						"    module_sum(K.add, " +
						"        K.zero, " +
						"        V.labels(s), " +
						"        λv:(num → num). K.mul(M(y(s), v), V.coeff(«update»(y, v))))"},
				},
			}, func(
				a *Argument,
				K *Expr[FieldOps[A]],
				S *Expr[Set[B]],
				s *Expr[B],
				L *Expr[Set[label]],
				M *Arrow2[label, label, A],
				U, V *Expr[tensor],
				isField field.FieldFact[on.K],
				site, finiteL, entries, onU, onV, labels, apply Fact,
			) {
				R := a.TermAs[module_record.RingOps[A]]("field_ring(K)")
				image := a.TermAs[tensor]("«image»")
				mapped := a.Have(
					"The matrix sends V to a tensor on S",
					"site_tensor_on(field_ring(K), S, «image»)",
					By(
						finiteL,
						entries,
						site,
						onV,
						site_tensor.MapOn.Read(field.RingOn.Read(isField)).At(S, s, L, M, V)))
				sameLabels := a.Have(
					"Only the labels at s change",
					"U.labels = «image».labels",
					Funext(),
					By(labels, site_tensor.SiteMapLabels.At(R, s, L, M, V)))
				sameValues := a.Have(
					"The coefficients agree on all words",
					"∀y:(B → num → num). U.coeff(y) = «image».coeff(y)",
					Derive(func(b *Argument) {
						y := b.FixAs[word]("y")
						valid := b.Have(
							"Both tensors admit the same choices",
							"y ∈ «words»(U) ⇔ y ∈ «words»(«image»)",
							sameLabels.Rw(),
							Basic())
						b.Cases(b.TermAs[Bool]("y ∈ «words»(U)"))
						b.When(
							"The word is admissible",
							func(c *Argument, inside Fact) {
								c.Show(
									"The prescribed sum is the coefficient of the image",
									By(apply.At(y), valid, site, inside, onV, site_tensor.SiteMapCoefficient.At(R, S, V, s, L, M, y)))
							})
						b.Otherwise(
							"The word is inadmissible",
							func(c *Argument, outside Fact) {
								c.Show(
									"Both coefficients vanish",
									By(
										outside,
										valid,
										onU,
										mapped,
										site_tensor.OnOffChoiceZero.At(R, S, U, y),
										site_tensor.OnOffChoiceZero.At(R, S, image, y)))
							})
					}))
				a.Show(
					"Labels and coefficients determine the tensor",
					By(sameValues, sameLabels, At(site_tensor.SiteTensorData.Ext, U, image)))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				K *Expr[FieldOps[A]],
				ν *Arrow[A, Real],
				S *Expr[Set[B]],
				E *Expr[Set[D]],
				s *Expr[B],
				L *Expr[Set[label]],
				X, Y *Arrow[D, tensor],
				R *Arrow[label, Set[C]],
				φ *Arrow2[label, C, label],
				w *Arrow2[label, C, A],
				valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
				site, finiteL, formats, rows, coefficients Fact,
			) {
				matrix := a.TermAs[Fun2[label, label, A]]("«matrix»")
				integers := ultrametric_log_abs.IntegralElementsRing.Read(valuation)
				isField := ultrametric_log_abs.LogAbsField.Read(valuation)
				ringFact := field.RingOn.Read(isField)

				integral := a.Have(
					"The common matrix has integral entries",
					"∀u v:(num → num). «matrix»(u, v) ∈ «integral»",
					Derive(func(b *Argument) {
						u := b.FixAs[label]("u")
						b.FixAs[label]("v")
						kept := b.Assuming(
							b.TermAs[Bool]("u ∈ L"),
							"Extend the matrix by zero off L",
							Given(func(c *Argument, omitted Fact) {
								c.Show(
									"Zero is integral",
									By(omitted, comm_ring.ZeroIn.Read(integers)))
							}))
						fibre := b.TermAs[Set[C]]("«row»(u, v)")
						subset := b.Have(
							"The indices selecting v belong to the row at u",
							"«row»(u, v) ⊆ R(u)",
							BySets())
						finite := b.Have(
							"Each fibre carries finitely many integral weights",
							"finite(«row»(u, v)) ∧ (∀j:C. j ∈ «row»(u, v) ⇒ w(u, j) ∈ «integral»)",
							By(rows.At(u), kept, subset, finite_set.FiniteSubset.At(fibre, R.Apply(u))))
						b.Show(
							"Take the sum in the ring of integral elements",
							By(
								kept,
								finite,
								finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(integers)).At(
									fibre, b.TermAs[Fun[C, A]]("w(u)"))))
					}))

				maps := a.Have(
					"The same matrix sends each input tensor to its prescribed output",
					"∀e:D. e ∈ E ⇒ X(e) = «map»(e)",
					Derive(func(b *Argument) {
						e := b.FixAs[D]("e")
						member := b.Assume()
						format := formats.At(e)
						input := Y.Apply(e)
						values := b.Have(
							"On admissible words the row sum is the matrix coefficient",
							Statement{
								Binders:    "∀y:(B → num → num).",
								Hypotheses: []string{"y ∈ «words»(X(e))"},
								Conclusion: "X(e).coeff(y) = module_sum(K.add, K.zero, Y(e).labels(s), «entry»(e, y))",
							},
							Derive(func(c *Argument) {
								y := c.FixAs[word]("y")
								valid := c.Assume()
								inL := c.Have(
									"The word selects a row in L",
									"y(s) ∈ L",
									ByIndex(format, site, member, valid))
								u := c.TermAs[label]("y(s)")
								row := rows.At(u)
								data := c.Have(
									"The row selects input labels with weights in the field",
									"∀j:C. j ∈ R(y(s)) ⇒ w(y(s), j) ∈ K.carrier ∧ φ(y(s), j) ∈ Y(e).labels(s)",
									By(member, inL, row))
								source := c.Have(
									"Each input coefficient belongs to the field",
									"∀v:(num → num). v ∈ Y(e).labels(s) ⇒ «source»(e, y, v) ∈ K.carrier",
									Derive(func(d *Argument) {
										d.FixAs[label]("v")
										d.Assume()
										d.Show(
											"Read the coefficient at the word updated at s",
											By(
												member,
												format,
												site_tensor.OnCoeffIn.Read(ringFact).At(
													S, input, d.TermAs[word]("«update»(y, v)"))))
									}))
								c.Show(
									"Group all occurrences of the same input coefficient",
									CalcEq(
										Leg(
											c.TermAs[A]("«sum»(R(y(s)), «weighted»(e, y))"),
											"Start with the prescribed sum",
											By(member, valid, coefficients.At(e, y))),
										FinalLeg(
											"The total weight at each input label is its matrix entry",
											By(
												data,
												source,
												member,
												inL,
												format,
												row,
												isField,
												site_tensor.OnLabelsFinite.At(
													c.TermAs[module_record.RingOps[A]]("field_ring(K)"), S, input, s),
												At(group, K, R.Apply(u),
													c.TermAs[Set[label]]("Y(e).labels(s)"),
													c.TermAs[Fun[C, label]]("φ(y(s))"),
													c.TermAs[Fun[C, A]]("w(y(s))"),
													c.TermAs[Fun[label, A]]("«source»(e, y)"))))))
							}))
						b.Show(
							"The labels and the coefficients on admissible words identify the image",
							By(
								finiteL,
								values,
								integral,
								site,
								member,
								format,
								isField,
								At(realize, K, S, s, L, matrix, X.Apply(e), input)))
					}))
				a.Show(
					"Apply this integral matrix at s to the entire family",
					By(
						finiteL,
						maps,
						formats,
						integral,
						site,
						SimultaneousRestrictionRefl.At(K, ν, S, E, Y, Y),
						SimultaneousRestrictionMap.At(K, ν, S, E, s, L, matrix, X, Y, Y)))
			})
		}),
})}
