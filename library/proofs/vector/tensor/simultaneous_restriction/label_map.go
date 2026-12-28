package simultaneous_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionLabelMap — of two families of tensors on S, each with common labels, the
// first is a simultaneous integral restriction of the second when a map φ sends each label of the first at
// a site of S to a label of the second there, and every member of the first family has at each
// choice of its labels the coefficient its partner has at the labels φ sends them to. With no
// index there is nothing to restrict. Otherwise one copy matrix at each site, entry one where the
// second label is the image of the first and zero elsewhere, serves every member at once, the
// labels being the same for all: copying at one more site s, outside the sites P already copied, is
// that matrix at s, whose row at a label keeps the one term at its image. By induction on the
// finite set of copied sites the copy at all of S, which is the first family on its index set,
// restricts from the second.
var SimultaneousRestrictionLabelMap = simultaneousRestrictionLabelMapThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionLabelMap",
	Key:  "prop_539261e40cd17314",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, B)). " +
			"∀φ:(B → (num → num) → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, X(e)) ∧ site_tensor_on(field_ring(K), S, Y(e))",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ X(d).labels = X(e).labels ∧ Y(d).labels = Y(e).labels",
			"∀e:D. ∀s:B. ∀u:(num → num). e ∈ E ∧ s ∈ S ∧ u ∈ X(e).labels(s) ⇒ φ(s, u) ∈ Y(e).labels(s)",
			"∀e:D. ∀y:(B → num → num). " +
				"    e ∈ E ∧ y ∈ indexed_functions(S, λs:B. λk:num. 0, X(e).labels) ⇒ " +
				"    X(e).coeff(y) = Y(e).coeff(λs:B. COND(s ∈ S, φ(s, y(s)), λk:num. 0))",
		},
		Conclusion: "simultaneous_restriction(K, ν, S, E, X, Y)",
		Abbrev: Abbrev{
			// The labels of the e-th member with X's at the sites of P and Y's elsewhere, and Y(e) with
			// its labels at the sites of P renamed back from X's: a choice reading those labels has the
			// coefficient Y(e) has where φ sends its labels on P.
			{Name: "within", Text: "λP:set(B). λe:D. λt:B. COND(t ∈ P, X(e).labels(t), Y(e).labels(t))"},
			{Name: "copied", Text: "λP:set(B). λe:D. " +
				"    site_tensor_of(«within»(P, e), " +
				"        λy:(B → num → num). " +
				"            COND(∀t:B. y(t) ∈ «within»(P, e, t), " +
				"                Y(e).coeff(λt:B. COND(t ∈ P, φ(t, y(t)), y(t))), " +
				"                K.zero))"},
			// The copy matrix at s: one where the second label is the image of the first.
			{Name: "copy", Text: "λs:B. λv u:(num → num). COND(u = φ(s, v), K.one, K.zero)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		oneIntegral Fact,
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, B]],
		φ *Arrow2[B, Fun[Nat, Nat], Fun[Nat, Nat]],
		onBoth, sameLabels, labelsMapped, coefficients Fact,
	) {
		ring := field.RingOn.Read(isField)
		nonempty := a.Unless(
			a.TermAs[Bool]("E = ∅"),
			"with no index there is nothing to restrict",
			Given(func(b *Argument, empty Fact) {
				b.Show(
					"no member to place on S, and no member for a step to change",
					By(empty, set_basic.NotInEmpty, At(SimultaneousRestrictionRefl, K, ν, S, E, X, Y)))
			}))
		d, member := a.ObtainAs[D](
			"E has a member d",
			"∃d:D. d ∈ E",
			BySets(nonempty))
		oneTerm := a.Have(
			"against the copy at P, the row of the copy matrix at y(s) keeps the one term at its image",
			Statement{
				Binders: "∀P:set(B). ∀s:B. ∀e:D. ∀y:(B → num → num).",
				Hypotheses: []string{
					"s ∉ P",
					"s ∈ S",
					"e ∈ E",
					"∀t:B. y(t) ∈ «within»(insert(s, P), e, t)",
				},
				Conclusion: "module_sum(K.add, " +
					"    K.zero, " +
					"    Y(e).labels(s), " +
					"    λu:(num → num). «copy»(s, y(s), u) * «copied»(P, e).coeff(λt:B. COND(t = s, u, y(t)))) = " +
					"Y(e).coeff(λt:B. COND(t ∈ insert(s, P), φ(t, y(t)), y(t)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[B]]()
				s := b.FixAs[B]()
				e := b.FixAs[D]()
				b.FixAs[Fun[B, Fun[Nat, Nat]]]()
				given := b.Conjuncts(
					b.Assume(),
					"s is not in P",
					"s is a site of S",
					"e is an index",
					"y reads the labels of the copy at insert(s, P)")
				fresh, inS, inE, inside := given[0], given[1], given[2], given[3]
				onE := b.Conjuncts(
					GroupPremises(inE, onBoth.At(e)),
					"X(e) is a tensor on S",
					"and so is Y(e)")
				onY := onE[1]
				labelled := b.Have(
					"y's label at s is one of X(e)'s there, and φ sends it to one of Y(e)'s",
					"y(s) ∈ X(e).labels(s) ∧ φ(s, y(s)) ∈ Y(e).labels(s)",
					By(
						inside.At(s),
						labelsMapped.At(e, s, b.TermAs[Fun[Nat, Nat]]("y(s)")),
						inS,
						inE,
						set_basic.InInsert))
				updated := b.Have(
					"y with the image of its label put at s reads the labels of the copy at P",
					"∀t:B. COND(t = s, φ(s, y(s)), y(t)) ∈ «within»(P, e, t)",
					By(inside, labelled, fresh, set_basic.InInsert))
				renamed := b.Have(
					"copying the updated choice on P is copying y on insert(s, P)",
					"(λt:B. COND(t ∈ P, φ(t, COND(t = s, φ(s, y(s)), y(t))), COND(t = s, φ(s, y(s)), y(t)))) = "+
						"(λt:B. COND(t ∈ insert(s, P), φ(t, y(t)), y(t)))",
					Funext(),
					By(fresh, set_basic.InInsert))
				inField := b.Have(
					"every coefficient of the copy at P is one of Y(e)'s or zero, so lies in K",
					"∀z:(B → num → num). «copied»(P, e).coeff(z) ∈ K.carrier",
					By(onY, site_tensor.OnCoeffIn.Read(ring), comm_ring.ZeroIn.Read(ring), site_tensor.SiteCoeffDef))
				kept := b.Have(
					"at the image the entry is one, and the copy's coefficient there is Y(e)'s at the copy of y",
					"«copy»(s, y(s), φ(s, y(s))) * «copied»(P, e).coeff(λt:B. COND(t = s, φ(s, y(s)), y(t))) = "+
						"Y(e).coeff(λt:B. COND(t ∈ insert(s, P), φ(t, y(t)), y(t)))",
					By(
						updated,
						renamed,
						onY,
						site_tensor.OnCoeffIn.Read(ring),
						site_tensor.SiteCoeffDef,
						comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(ring))))
				terms := b.Have(
					"each term lies in K, and away from the image its entry and so the term is zero",
					"∀u:(num → num). "+
						"    «copy»(s, y(s), u) * «copied»(P, e).coeff(λt:B. COND(t = s, u, y(t))) ∈ K.carrier ∧ "+
						"    (u ≠ φ(s, y(s)) ⇒ "+
						"        «copy»(s, y(s), u) * «copied»(P, e).coeff(λt:B. COND(t = s, u, y(t))) = K.zero)",
					By(
						inField,
						comm_ring.MulIn.Read(ring),
						comm_ring.OneIn.Read(ring),
						comm_ring.ZeroIn.Read(ring),
						comm_ring.MulLeftZeroOn.Read(ring)))
				b.Show(
					"only the image of y(s) contributes to the sum over Y(e)'s finitely many labels at s",
					By(
						terms,
						kept,
						labelled,
						site_tensor.OnLabelsFinite.Read(onY),
						finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(ring)).At(
							b.TermAs[Set[Fun[Nat, Nat]]]("Y(e).labels(s)"),
							b.TermAs[Fun[Nat, Nat]]("φ(s, y(s))"),
							b.TermAs[Fun[Fun[Nat, Nat], A]](
								"λu:(num → num). «copy»(s, y(s), u) * «copied»(P, e).coeff(λt:B. COND(t = s, u, y(t)))"))))
			}))
		mapStep := a.Have(
			"copying at one more site s is the copy matrix at s applied to the copy at P",
			Statement{
				Binders:    "∀P:set(B). ∀s:B. ∀e:D.",
				Hypotheses: []string{"s ∉ P", "s ∈ S", "e ∈ E"},
				Conclusion: "«copied»(insert(s, P), e) = " +
					"site_map(field_ring(K), s, X(e).labels(s), «copy»(s), «copied»(P, e))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Set[B]]()
				s := b.FixAs[B]()
				e := b.FixAs[D]()
				given := b.Conjuncts(
					b.Assume(),
					"s is not in P",
					"s is a site of S",
					"e is an index")
				fresh, inS, inE := given[0], given[1], given[2]
				labels := b.Have(
					"the two sides have the same labels: X(e)'s at s, the copy's at P elsewhere",
					"∀t:B. «within»(insert(s, P), e, t) = COND(t = s, X(e).labels(s), «within»(P, e, t))",
					By(fresh, set_basic.InInsert))
				coefficients := b.Have(
					"and the same coefficients",
					"∀y:(B → num → num). "+
						"    COND(∀t:B. y(t) ∈ «within»(insert(s, P), e, t), "+
						"        Y(e).coeff(λt:B. COND(t ∈ insert(s, P), φ(t, y(t)), y(t))), "+
						"        K.zero) = "+
						"    COND(y(s) ∈ X(e).labels(s) ∧ (∀t:B. t ≠ s ⇒ y(t) ∈ «within»(P, e, t)), "+
						"        module_sum(K.add, "+
						"            K.zero, "+
						"            «within»(P, e, s), "+
						"            λu:(num → num). "+
						"                «copy»(s, y(s), u) * «copied»(P, e).coeff(λt:B. COND(t = s, u, y(t)))), "+
						"        K.zero)",
					Derive(func(c *Argument) {
						y := c.FixAs[Fun[B, Fun[Nat, Nat]]]()
						c.Cases(c.TermAs[Bool]("y(s) ∈ X(e).labels(s) ∧ (∀t:B. t ≠ s ⇒ y(t) ∈ «within»(P, e, t))"))
						c.When(
							"where y reads X(e)'s label at s and the copy's at P elsewhere, the row keeps its one term",
							func(d *Argument, keeps Fact) {
								inNew := d.Have(
									"y reads the labels of the copy at insert(s, P)",
									"∀t:B. y(t) ∈ «within»(insert(s, P), e, t)",
									By(keeps, labels))
								d.Show(
									"both sides are Y(e)'s coefficient at the copy of y, the labels at s being Y(e)'s",
									By(inNew, keeps, fresh, inS, inE, oneTerm.At(P, s, e, y)))
							})
						c.Otherwise(
							"elsewhere both sides are zero",
							func(d *Argument, misses Fact) {
								d.Show(
									"y leaves the labels of the copy at insert(s, P)",
									By(misses, labels))
							})
					}))
				b.Show(
					"tensors with the same labels and coefficients are equal",
					By(
						labels,
						coefficients,
						site_tensor.SiteTensorData.Ext,
						site_tensor.SiteMapDef,
						site_tensor.SiteLabelsDef,
						site_tensor.SiteCoeffDef))
			}))
		atNone := a.Have(
			"copied at no site, each member of the second family is left as it is",
			"∀e:D. e ∈ E ⇒ «copied»(∅, e) = Y(e)",
			Derive(func(b *Argument) {
				e := b.FixAs[D]()
				inE := b.Assume()
				support := b.Have(
					"Y(e) vanishes at a choice that leaves its labels",
					"∀y:(B → num → num). (∀t:B. y(t) ∈ Y(e).labels(t)) ∨ Y(e).coeff(y) = K.zero",
					By(onBoth.At(e), inE, site_tensor.NonzeroAtLabels))
				b.Show(
					"its labels and coefficients are Y(e)'s",
					Simp(
						Fwd(site_tensor.SiteTensorData.Ext),
						Fwd(site_tensor.SiteLabelsDef),
						Fwd(site_tensor.SiteCoeffDef)),
					By(support, set_basic.NotInEmpty))
			}))
		atAll := a.Have(
			"copied at every site of S, each member of the second family becomes its partner",
			"∀e:D. e ∈ E ⇒ «copied»(S, e) = X(e)",
			Derive(func(b *Argument) {
				e := b.FixAs[D]()
				inE := b.Assume()
				onE := b.Conjuncts(
					GroupPremises(inE, onBoth.At(e)),
					"X(e) is a tensor on S",
					"and so is Y(e)")
				onX, onY := onE[0], onE[1]
				whole := b.Have(
					"at the sites of S the copy takes X(e)'s labels, and off S both carry the one label",
					"∀t:B. «within»(S, e, t) = X(e).labels(t)",
					By(onX, onY, site_tensor.OnOutside))
				choices := b.Have(
					"a choice of X(e)'s labels is one on S, which off S reads λk. 0",
					Statement{
						Binders:    "∀y:(B → num → num).",
						Hypotheses: []string{"∀t:B. y(t) ∈ X(e).labels(t)"},
						Conclusion: "y ∈ indexed_functions(S, λs:B. λk:num. 0, X(e).labels) ∧ " +
							"(λt:B. COND(t ∈ S, φ(t, y(t)), y(t))) = (λt:B. COND(t ∈ S, φ(t, y(t)), λk:num. 0))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Fun[B, Fun[Nat, Nat]]]()
						reads := c.Assume()
						c.Show(
							"off S X(e) has the one label λk. 0",
							SplitConj(
								Case(
									"y is a choice of X(e)'s labels on S",
									Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
									BySets(reads, onX, site_tensor.OnOutside)),
								Case(
									"so copying y on S leaves λk. 0 off S",
									Funext(),
									BySets(reads, onX, site_tensor.OnOutside))))
					}))
				support := b.Have(
					"X(e) vanishes at a choice that leaves its labels",
					"∀y:(B → num → num). (∀t:B. y(t) ∈ X(e).labels(t)) ∨ X(e).coeff(y) = K.zero",
					By(onX, site_tensor.NonzeroAtLabels))
				b.Show(
					"its labels are X(e)'s, and so are its coefficients, by the hypothesis on the copies",
					Simp(
						Fwd(site_tensor.SiteTensorData.Ext),
						Fwd(site_tensor.SiteLabelsDef),
						Fwd(site_tensor.SiteCoeffDef)),
					By(whole, choices, support, coefficients.At(e), inE))
			}))
		sourceOn := a.Have(
			"the members of the second family are tensors on S",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, Y(e))",
			By(onBoth))
		finiteAtD := a.Have(
			"X(d) has finitely many labels at each site, and S is finite",
			"(∀s:B. finite(X(d).labels(s))) ∧ finite(S)",
			By(onBoth.At(d), member, site_tensor.OnLabelsFinite, site_tensor.OnFinite))
		integral := a.Have(
			"the entries of a copy matrix, one and zero, are integral",
			"∀s:B. ∀v u:(num → num). "+
				"    «copy»(s, v, u) ∈ K.carrier ∧ («copy»(s, v, u) = K.zero ∨ ν(«copy»(s, v, u)) ≤ &0)",
			By(oneIntegral, comm_ring.OneIn.Read(ring), comm_ring.ZeroIn.Read(ring)))
		chain := a.Have(
			"the copy at a finite set of sites of S restricts from the second family",
			"∀P:set(B). finite(P) ⇒ (P ⊆ S ⇒ simultaneous_restriction(K, ν, S, E, «copied»(P), Y))",
			Derive(func(b *Argument) {
				b.FixAs[Set[B]]("P")
				finiteP := b.Assume()
				b.Show(
					"by induction on the finite set of copied sites",
					ByInduction(
						finite_set.FiniteInductFresh,
						finiteP,
						Case(
							"at no site the copy is the second family on E",
							Derive(func(c *Argument) {
								c.Assume()
								c.Show(
									"which restricts from itself",
									By(
										sourceOn,
										atNone,
										At(
											SimultaneousRestrictionRefl,
											K,
											ν,
											S,
											E,
											c.TermAs[Fun[D, SiteTensor[A, B]]]("«copied»(∅)"),
											Y)))
							})),
						Case(
							"one more site x, outside the sites J already copied, is one more integral map",
							Derive(func(c *Argument) {
								x := c.FixAs[B]("x")
								c.FixAs[Set[B]]("J")
								step := c.Conjuncts(
									c.Assume(),
									"the copy at J restricts from the second family, where J lies in S",
									"x is a new site",
									"J is finite")
								earlier, fresh := step[0], step[1]
								within := c.Assume()
								inS := c.Have(
									"x is a site of S",
									"x ∈ S",
									BySets(within))
								smaller := c.Have(
									"and J lies in S",
									"J ⊆ S",
									BySets(within))
								atJ := c.Have(
									"so the copy at J restricts from the second family",
									"simultaneous_restriction(K, ν, S, E, «copied»(J), Y)",
									By(smaller, earlier))
								oneMap := c.Have(
									"the copy at J with x is the copy matrix at x applied to every member of the copy at J",
									Statement{
										Binders:    "∀e:D.",
										Hypotheses: []string{"e ∈ E"},
										Conclusion: "«copied»(insert(x, J), e) = " +
											"site_map(field_ring(K), x, X(d).labels(x), «copy»(x), «copied»(J, e))",
									},
									By(fresh, inS, mapStep, sameLabels, member))
								c.Show(
									"X(d)'s finitely many labels at x are every member's, and the copy matrix is integral",
									By(
										atJ,
										inS,
										finiteAtD,
										integral.At(x),
										oneMap,
										At(
											SimultaneousRestrictionMap,
											K,
											ν,
											S,
											E,
											x,
											c.TermAs[Set[Fun[Nat, Nat]]]("X(d).labels(x)"),
											c.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«copy»(x)"),
											c.TermAs[Fun[D, SiteTensor[A, B]]]("«copied»(insert(x, J))"),
											c.TermAs[Fun[D, SiteTensor[A, B]]]("«copied»(J)"),
											Y)))
							}))))
			}))
		all := a.Have(
			"so the copy at all of S restricts from the second family",
			"simultaneous_restriction(K, ν, S, E, «copied»(S), Y)",
			By(chain.At(S), finiteAtD, set_order.SubsetRefl))
		a.Show(
			"and the first family is that copy on E",
			By(
				all,
				atAll,
				SimultaneousRestrictionOnIndexSet.At(
					K,
					ν,
					S,
					E,
					a.TermAs[Fun[D, SiteTensor[A, B]]]("«copied»(S)"),
					Y,
					X,
					Y)))
	}),
})}
