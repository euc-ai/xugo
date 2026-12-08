package rational_point_ideal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartCharacterTable — for a chart finite free over k[t], the basis values
// of a k-character above a given coordinate are determined by the unit and
// multiplication equations after specializing the scalars at that coordinate.
var ChartCharacterTable = chartCharacterTableThm{family.Add(registry.ProofEntry{
	Name: "ChartCharacterTable",
	Key:  "prop_3b571736cf0028d6",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "line", Text: "polynomial_image(field_ring(L),k,t)"},
			{Name: "baseRing", Text: "restrict_ring(field_ring(L),«line»)"},
			{Name: "chartRing", Text: "restrict_ring(field_ring(L),U)"},
			{Name: "scalars", Text: "restrict_ring(field_ring(L),k)"},
			{Name: "vectors", Text: "restrict_module(regular_module(field_ring(L)),U)"},
			{Name: "coeff", Text: "module_basis_coordinates(«baseRing»,«vectors»,E)"},
			{Name: "atValue", Text: "λj:(A → A). λw:(A → A). λx:A. " +
				"    module_sum(L.add,L.zero,E,λe:A. L.mul(j(«coeff»(x,e)),w(e)))"},
			{Name: "above", Text: "λh:(A → A). (∀a:A. a ∈ k ⇒ h(a)=a) ∧ h(t)=c"},
			{Name: "table", Text: "λj:(A → A). λw:(A → A). " +
				"    «atValue»(j,w,L.one)=L.one ∧ " +
				"    (∀e f:A. e ∈ E ∧ f ∈ E ⇒ «atValue»(j,w,L.mul(e,f))=L.mul(w(e),w(f)))"},
		},
		Binders: "∀L:field_on(A). ∀k U E:set(A). ∀t c:A.",
		Hypotheses: []string{
			"subfield(L,k)",
			"subring(field_ring(L),U)",
			"t ∈ L.carrier",
			"¬algebraic_over(L,k,t)",
			"«line» ⊆ U",
			"finite(E)",
			"module_basis(«baseRing»,«vectors»,E)",
			"c ∈ k",
		},
		Conclusion: "∃j:(A → A). " +
			"    ring_homomorphism(«baseRing»,«scalars»,j) ∧ " +
			"    «above»(j) ∧ " +
			"    (∀w:(A → A). " +
			"        (∀e:A. e ∈ E ⇒ w(e) ∈ k) ⇒ " +
			"        ((∃h:(A → A). " +
			"                ring_homomorphism(«chartRing»,«scalars»,h) ∧ " +
			"                «above»(h) ∧ " +
			"                (∀e:A. e ∈ E ⇒ h(e)=w(e))) ⇔ " +
			"            «table»(j,w)))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, U, E *Expr[Set[A]],
		t, c *Expr[A],
		ks, us, tIn, trans, inc, finite, basis, cIn Fact,
	) {
		l := a.TermAs[FieldOps[A]]("L")
		R := a.TermAs[RingOps[A]]("field_ring(L)")
		B := a.TermAs[RingOps[A]]("«baseRing»")
		S := a.TermAs[RingOps[A]]("«chartRing»")
		K := a.TermAs[RingOps[A]]("«scalars»")
		line := a.TermAs[Set[A]]("«line»")
		id := a.TermAs[Fun[A, A]]("λa:A. a")
		parts := a.Have(
			"the polynomial line contains the constants and its coordinate",
			"subring(field_ring(L),«line») ∧ k ⊆ «line» ∧ t ∈ «line»",
			By(L, ks, tIn, algebraic_element.PolynomialImageRing.At(l, k, t)))
		maps := a.Have(
			"the line is a subring of the chart and the constants form a ring",
			"comm_ring_on(«chartRing») ∧ "+
				"comm_ring_on(«scalars») ∧ "+
				"subring(«chartRing»,«line») ∧ "+
				"subring(field_ring(L),k)",
			By(
				parts,
				ks,
				us,
				inc,
				L,
				field.RingOn.Read(L),
				field.SubfieldCommRing.Read(L).At(k),
				field.SubfieldSubring.Read(L).At(k),
				comm_ring.SubringRingOn.At(R, U),
				comm_ring.SubringRestrict.At(R, line, U)))
		repr := a.Have(
			"restricting the chart to the line gives the original base ring",
			"restrict_ring(«chartRing»,«line»)=«baseRing» ∧ «scalars».carrier=k",
			By(module_record.RestrictRingTwice.At(R, U, line), module_record.RestrictRingDef.At(R, k)))
		inclusion := a.Have(
			"the line embeds into the chart by inclusion",
			"ring_homomorphism(«baseRing»,«chartRing»,λa:A. a)",
			By(maps, repr, ring_homomorphism.SubringInclusionHom.At(S, line)))
		source := a.Have(
			"the scalar restriction describes the usual module of the chart",
			"scalar_restriction(λa:A. a,regular_module(«chartRing»))=«vectors»",
			By(
				module_record.RegularModuleRestrict.At(R, U),
				module_record.ScalarRestrictionIdentity.At(
					a.TermAs[module_record.ModuleOps[A, A]]("regular_module(«chartRing»)"))))
		j, ev := a.ObtainAs[Fun[A, A]](
			"specialize the polynomial line at c",
			"∃j:(A → A). ring_homomorphism(«baseRing»,«scalars»,j) ∧ «above»(j)",
			By(
				L,
				maps,
				repr,
				tIn,
				trans,
				cIn,
				ring_homomorphism.RingHomIdentity.At(K),
				algebraic_element.TranscendentalLift.At(l, K, k, id, t, c)),
			Named("j"))
		a.Take(j)
		criterion := a.Have(
			"the multiplication table tests exactly the characters above c",
			Statement{
				Binders: "∀w:(A → A).",
				Hypotheses: []string{
					"∀e:A. e ∈ E ⇒ w(e) ∈ k",
				},
				Conclusion: "(∃h:(A → A). " +
					"    ring_homomorphism(«chartRing», «scalars», h) ∧ «above»(h) ∧ (∀e:A. e ∈ E ⇒ h(e) = w(e))) ⇔ " +
					"«table»(j, w)",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Fun[A, A]]("w")
				valid := b.Assume()
				equiv := b.Have(
					"a character above c restricts to the chosen evaluation on the line",
					Statement{
						Binders: "∀h:(A → A).",
						Hypotheses: []string{
							"ring_homomorphism(«chartRing», «scalars», h)",
						},
						Conclusion: "«above»(h) ⇔ ∀x:A. x ∈ «line» ⇒ h(x) = j(x)",
					},
					Derive(func(d *Argument) {
						h := d.FixAs[Fun[A, A]]("h")
						hom := d.Assume()
						onLine := d.Have(
							"restrict the character to the polynomial line",
							"ring_homomorphism(«baseRing»,«scalars»,h)",
							By(maps, repr, hom, ring_homomorphism.RingHomRestrictSource.At(S, K, h, line)))
						same := d.Have(
							"the two maps agree on every polynomial when they agree on t and k",
							"«above»(h) ⇒ (∀x:A. x ∈ «line» ⇒ h(x)=j(x))",
							Derive(func(z *Argument) {
								above := z.Assume()
								x := z.FixAs[A]("x")
								inside := z.Assume()
								z.Show(
									"evaluate a representative of x under both maps",
									By(
										L,
										ks,
										tIn,
										inside,
										cIn,
										above,
										onLine,
										ev,
										At(algebraic_element.PolynomialImageSpecializations, l, k, t, x)))
							}))
						d.Show(
							"the line contains k and t, so restriction is equivalent to passing through c",
							BySets(same, parts, ev))
					}))
				base := b.Have(
					"the algebra basis uses the inclusion of the scalar ring",
					"module_basis(«baseRing»,scalar_restriction(λa:A. a,regular_module(«chartRing»)),E)",
					By(source, basis))
				values := b.Have(
					"the prescribed values lie in the constant ring",
					"∀e:A. e ∈ E ⇒ w(e) ∈ «scalars».carrier",
					By(repr, valid))
				ops := b.Have(
					"the restricted rings retain the field operations",
					"«baseRing».carrier=«line» ∧ "+
						"«scalars».add=L.add ∧ "+
						"«scalars».zero=L.zero ∧ "+
						"«scalars».one=L.one ∧ "+
						"«scalars».mul=L.mul ∧ "+
						"«chartRing».one=L.one ∧ "+
						"«chartRing».mul=L.mul",
					Simp(Fwd(module_record.RestrictRingDef), Fwd(field.FieldRingDef)),
					Basic())
				stored := GroupPremises(
					inclusion,
					ev,
					finite,
					base,
					values,
					At(module_dimension.BasisCharacterCriterion, B, S, K, id, j, E, w))
				tab := b.Have(
					"the free algebra character criterion gives the table",
					"(∃h:(A → A). "+
						"    ring_homomorphism(«chartRing»,«scalars»,h) ∧ "+
						"    (∀x:A. x ∈ «line» ⇒ h(x)=j(x)) ∧ "+
						"    (∀e:A. e ∈ E ⇒ h(e)=w(e))) ⇔ "+
						"«table»(j,w)",
					By(ops, source, stored))
				fromPoint := b.Have(
					"transport the conditions on a chosen character",
					Statement{
						Hypotheses: []string{
							"∃h:(A → A). " +
								"    ring_homomorphism(«chartRing», «scalars», h) ∧ «above»(h) ∧ (∀e:A. e ∈ E ⇒ h(e) = w(e))",
						},
						Conclusion: "∃h:(A → A). " +
							"    ring_homomorphism(«chartRing», «scalars», h) ∧ " +
							"    (∀x:A. x ∈ «line» ⇒ h(x) = j(x)) ∧ " +
							"    (∀e:A. e ∈ E ⇒ h(e) = w(e))",
					},
					Derive(func(d *Argument) {
						given := d.Assume()
						h, conditions := d.UnpackAs[Fun[A, A]](given, "h")
						d.Take(h)
						d.Show(
							"the character has the required restriction and basis values",
							By(conditions, equiv.At(h)))
					}))
				toPoint := b.Have(
					"transport the conditions on a chosen character",
					Statement{
						Hypotheses: []string{
							"∃h:(A → A). " +
								"    ring_homomorphism(«chartRing», «scalars», h) ∧ " +
								"    (∀x:A. x ∈ «line» ⇒ h(x) = j(x)) ∧ " +
								"    (∀e:A. e ∈ E ⇒ h(e) = w(e))",
						},
						Conclusion: "∃h:(A → A). " +
							"    ring_homomorphism(«chartRing», «scalars», h) ∧ «above»(h) ∧ (∀e:A. e ∈ E ⇒ h(e) = w(e))",
					},
					Derive(func(d *Argument) {
						given := d.Assume()
						h, conditions := d.UnpackAs[Fun[A, A]](given, "h")
						d.Take(h)
						d.Show(
							"the character has the required restriction and basis values",
							By(conditions, equiv.At(h)))
					}))
				b.Show(
					"agreement of character restrictions identifies the two tests",
					By(fromPoint, toPoint, tab))
			}))
		a.Show(
			"the chosen evaluation works for every set of basis values",
			By(ev, criterion))
	}),
})}
