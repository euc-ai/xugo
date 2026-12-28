package simultaneous_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionSublabels — a tensor T on S that is a cut of U, its
// labels at each site among U's and its coefficient at each choice of its
// labels U's, is an integral restriction of U: cutting U down to T's labels
// one site at a time is the map at that site whose matrix is the identity on
// T's labels, with entries one and zero, so by induction on the finite set of
// sites already cut the cut at all of S, which is T, is reached from U.
var SimultaneousRestrictionSublabels = simultaneousRestrictionSublabelsThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionSublabels",
	Key:  "prop_b8e24caeccf5bbd7",
	Reading: "Projecting a tensor onto some of its labels at every site is " +
		"an integral restriction, the entries of a projection being one and zero.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"site_tensor_on(field_ring(K), S, T)",
			"site_tensor_on(field_ring(K), S, U)",
			"site_cut(T, U)",
		},
		Conclusion: "simultaneous_restriction(K, ν, S, {0}, λe:num. T, λe:num. U)",
		Abbrev: Abbrev{
			{Name: "within", Text: "λP:set(B). λt:B. COND(t ∈ P, T.labels(t), U.labels(t))"},
			{Name: "trim", Text: "λP:set(B). " +
				"    site_tensor_of(«within»(P), " +
				"        λy:(B → num → num). COND(∀t:B. y(t) ∈ «within»(P, t), U.coeff(y), K.zero))"},
			{Name: "delta", Text: "λv u:(num → num). COND(v = u, K.one, K.zero)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		oneIntegral Fact,
		S *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		onT, onU, cut Fact,
	) {
		ring := field.RingOn.Read(isField)
		cutParts := a.Conjuncts(
			a.Unfolded(cut, site_tensor.SiteCutDef),
			"at each site T's labels are among U's",
			"and T's coefficient at each choice of its labels is U's")
		below, agree := cutParts[0], cutParts[1]
		coeffs := a.Have(
			"every coefficient of U lies in K",
			"∀w:(B → num → num). U.coeff(w) ∈ K.carrier",
			By(onU, site_tensor.OnCoeffIn.Read(ring)))
		entries := a.Have(
			"the entries of the identity matrix, one and zero, lie in K and are integral",
			"∀u v:(num → num). «delta»(u, v) ∈ K.carrier ∧ («delta»(u, v) = K.zero ∨ ν(«delta»(u, v)) ≤ &0)",
			By(oneIntegral, comm_ring.OneIn.Read(ring), comm_ring.ZeroIn.Read(ring)))
		putBack := a.Have(
			"putting back at s the label y has there leaves y as it was",
			"∀s:B. ∀y:(B → num → num). (λt:B. COND(t = s, y(s), y(t))) = y",
			Derive(func(b *Argument) {
				s := b.FixAs[B]()
				b.Fix()
				b.Do(Funext())
				t := b.FixAs[B]()
				b.Fix()
				b.Cases(Equal(t, s))
				b.When(
					"at s the label put back is y's",
					func(c *Argument, atS Fact) {
						c.Show(
							"so both sides read y at s",
							By(Normalized, atS))
					})
				b.Otherwise(
					"away from s nothing is changed",
					func(c *Argument, away Fact) {
						c.Show(
							"so both sides read y at t",
							By(away))
					})
			}))
		oneTerm := a.Have(
			"against the cut at P, the row of the identity at y(s) keeps U's coefficient at y alone",
			Statement{
				Binders:    "∀P:set(B). ∀s:B. ∀y:(B → num → num).",
				Hypotheses: []string{"s ∉ P", "∀t:B. y(t) ∈ «within»(P, t)"},
				Conclusion: "module_sum(K.add, " +
					"    K.zero, " +
					"    U.labels(s), " +
					"    λu:(num → num). «delta»(y(s), u) * «trim»(P).coeff(λt:B. COND(t = s, u, y(t)))) = " +
					"U.coeff(y)",
			},
			Derive(func(b *Argument) {
				b.Fix()
				s := b.FixAs[B]()
				y := b.FixAs[Fun[B, Fun[Nat, Nat]]]()
				inside := b.Assume()
				terms := b.Have(
					"each term lies in K, and away from y(s) its entry is zero and so is the term",
					"∀u:(num → num). "+
						"    «delta»(y(s), u) * «trim»(P).coeff(λt:B. COND(t = s, u, y(t))) ∈ K.carrier ∧ "+
						"    (u ≠ y(s) ⇒ «delta»(y(s), u) * «trim»(P).coeff(λt:B. COND(t = s, u, y(t))) = K.zero)",
					By(
						coeffs,
						comm_ring.MulIn.Read(ring),
						comm_ring.OneIn.Read(ring),
						comm_ring.ZeroIn.Read(ring),
						comm_ring.MulLeftZeroOn.Read(ring),
						site_tensor.SiteCoeffDef))
				kept := b.Have(
					"at y(s) the term is one times the cut's coefficient at y, which is U's",
					"«delta»(y(s), y(s)) * «trim»(P).coeff(λt:B. COND(t = s, y(s), y(t))) = U.coeff(y)",
					putBack.At(s, y).Rw(),
					By(inside, coeffs, comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(ring))))
				b.Show(
					"only y(s) can contribute to the sum, and it is a label of U there since s is not in P",
					By(
						terms,
						kept,
						inside,
						site_tensor.OnLabelsFinite.Read(onU),
						finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(ring)).At(
							b.TermAs[Set[Fun[Nat, Nat]]]("U.labels(s)"),
							b.TermAs[Fun[Nat, Nat]]("y(s)"),
							b.TermAs[Fun[Fun[Nat, Nat], A]](
								"λu:(num → num). «delta»(y(s), u) * «trim»(P).coeff(λt:B. COND(t = s, u, y(t)))"))))
			}))
		mapStep := a.Have(
			"cutting at one more site s is the map at s whose matrix is the identity on T's labels there",
			Statement{
				Binders:    "∀P:set(B). ∀s:B.",
				Hypotheses: []string{"s ∉ P"},
				Conclusion: "«trim»(insert(s, P)) = site_map(field_ring(K), s, T.labels(s), «delta», «trim»(P))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Set[B]]()
				s := b.FixAs[B]()
				fresh := b.Assume()
				labels := b.Have(
					"the two sides have the same labels: T's at s, the cut's at P elsewhere",
					"∀t:B. «within»(insert(s, P), t) = COND(t = s, T.labels(s), «within»(P, t))",
					By(fresh, set_basic.InInsert))
				coefficients := b.Have(
					"and the same coefficients",
					"∀y:(B → num → num). "+
						"    COND(∀t:B. y(t) ∈ «within»(insert(s, P), t), U.coeff(y), K.zero) = "+
						"    COND(y(s) ∈ T.labels(s) ∧ (∀t:B. t ≠ s ⇒ y(t) ∈ «within»(P, t)), "+
						"        module_sum(K.add, "+
						"            K.zero, "+
						"            «within»(P, s), "+
						"            λu:(num → num). «delta»(y(s), u) * «trim»(P).coeff(λt:B. COND(t = s, u, y(t)))), "+
						"        K.zero)",
					Derive(func(c *Argument) {
						y := c.FixAs[Fun[B, Fun[Nat, Nat]]]()
						c.Cases(c.Term("y(s) ∈ T.labels(s) ∧ (∀t:B. t ≠ s ⇒ y(t) ∈ «within»(P, t))"))
						c.When(
							"where y reads T's labels at s and the cut's at P elsewhere, both are U's coefficient",
							func(d *Argument, keeps Fact) {
								inNew := d.Have(
									"y lies within the labels of the cut at insert(s, P)",
									"∀t:B. y(t) ∈ «within»(insert(s, P), t)",
									By(keeps, labels))
								inOld := d.Have(
									"and within those of the cut at P, T's labels at s being among U's",
									"∀t:B. y(t) ∈ «within»(P, t)",
									Derive(func(e *Argument) {
										t := e.FixAs[B]()
										e.Cases(Equal(t, s))
										e.When(
											"at s the cut at P has U's labels, which hold T's",
											func(f *Argument, atS Fact) {
												f.Show(
													"y's label at s is one of T's",
													BySets(fresh, below, atS, keeps))
											})
										e.Otherwise(
											"away from s, y reads the cut's labels at P",
											func(f *Argument, away Fact) {
												f.Show(
													"by the choice of y",
													By(away, keeps))
											})
									}))
								sum := d.Have(
									"the sum keeps U's coefficient at y",
									"module_sum(K.add, "+
										"    K.zero, "+
										"    «within»(P, s), "+
										"    λu:(num → num). «delta»(y(s), u) * «trim»(P).coeff(λt:B. COND(t = s, u, y(t)))) = "+
										"U.coeff(y)",
									By(fresh, inOld, oneTerm.At(P, s, y)))
								d.Show(
									"both conditions hold",
									By(inNew, sum, keeps))
							})
						c.Otherwise(
							"elsewhere both sides are zero",
							func(d *Argument, misses Fact) {
								outNew := d.Have(
									"y leaves the labels of the cut at insert(s, P)",
									"¬(∀t:B. y(t) ∈ «within»(insert(s, P), t))",
									By(misses, labels))
								d.Show(
									"neither condition holds",
									By(outNew, misses))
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
		supportU := a.Have(
			"U vanishes at a choice that leaves its labels",
			"∀y:(B → num → num). (∀t:B. y(t) ∈ U.labels(t)) ∨ U.coeff(y) = K.zero",
			By(onU, site_tensor.NonzeroAtLabels))
		supportT := a.Have(
			"and so does T",
			"∀y:(B → num → num). (∀t:B. y(t) ∈ T.labels(t)) ∨ T.coeff(y) = K.zero",
			By(onT, site_tensor.NonzeroAtLabels))
		atNone := a.Have(
			"cut at no site, U is left as it is",
			"«trim»(∅) = U",
			Simp(
				Fwd(site_tensor.SiteTensorData.Ext),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef)),
			By(supportU, set_basic.NotInEmpty))
		whole := a.Have(
			"at the sites of S the cut takes T's labels, and off S T's labels are U's, the one label",
			"∀t:B. «within»(S, t) = T.labels(t)",
			By(onT, onU, site_tensor.OnOutside))
		atAll := a.Have(
			"cut at every site of S, U becomes T",
			"«trim»(S) = T",
			Simp(
				Fwd(site_tensor.SiteTensorData.Ext),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef)),
			By(whole, agree, supportT))
		finiteLabels := site_tensor.OnLabelsFinite.Read(onT)
		chain := a.Have(
			"the cut at a finite set of sites of S is reached from U by integral maps at those sites",
			Statement{
				Binders:    "∀P:set(B).",
				Hypotheses: []string{"finite(P)"},
				Conclusion: "P ⊆ S ⇒ reflexive_transitive_closure(«singletonStep», λe:num. «trim»(P), λe:num. U)",
			},
			Derive(func(b *Argument) {
				b.Fix()
				finiteP := b.Assume()
				b.Show(
					"by induction on the finite set of sites",
					ByInduction(
						finite_set.FiniteInduct,
						finiteP,
						Case(
							"at no site the cut is U, reached in no step",
							By(atNone, closure.ReflexiveTransitiveClosureStep)),
						Case(
							"one site more is one map more, or none where the site is already cut",
							Derive(func(c *Argument) {
								x := c.FixAs[B]()
								s := c.FixAs[Set[B]]()
								earlier := c.Assume()
								inS := c.Assume()
								smaller := c.Have(
									"x is a site of S, and s lies in S",
									"x ∈ S ∧ s ⊆ S",
									BySets(inS))
								c.Cases(c.Term("x ∈ s"))
								c.When(
									"x is already cut: insert(x, s) is s",
									func(d *Argument, old Fact) {
										same := d.Have(
											"inserting a member changes nothing",
											"insert(x, s) = s",
											By(old, set_algebra.InsertAbsorb.At(s, x)))
										d.Show(
											"the cut at s is reached from U",
											By(same, smaller, earlier))
									})
								c.Otherwise(
									"x is a new site: the cut at insert(x, s) is one map at x from the cut at s",
									func(d *Argument, fresh Fact) {
										oneMap := d.Have(
											"the identity matrix on T's labels at x, a finite "+
												"set, takes the cut at s to the cut at insert(x, s)",
											"«singletonStep»(λe:num. «trim»(insert(x, s)), λe:num. «trim»(s))",
											Derive(func(e *Argument) {
												e.Do(Right())
												e.Take(x)
												e.Take(e.TermAs[Set[Fun[Nat, Nat]]]("T.labels(x)"))
												e.Take(e.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«delta»"))
												e.Show(
													"x lies in S, and the map at x is the cut",
													By(finiteLabels, fresh, mapStep, entries, smaller))
											}))
										oneStep := d.Have(
											"so the cut at insert(x, s) is reached from the cut at s",
											"reflexive_transitive_closure(«singletonStep», λe:num. «trim»(insert(x, s)), λe:num. «trim»(s))",
											By(oneMap, closure.ReflexiveTransitiveClosureStep))
										d.Show(
											"that step after the stretch from U to the cut at s",
											By(smaller, earlier, oneStep, closure.ReflexiveTransitiveClosureTransitive))
									})
							}))))
			}))
		a.Show(
			"U is a tensor on S, and the cut at all of S, which is T, is reached from U",
			Unfold(SimultaneousRestrictionDef),
			By(onU, atAll, chain.At(S), site_tensor.OnFinite.Read(onU), set_order.SubsetRefl))
	}),
})}

// SimultaneousRestrictionSublabelsFamily — two families of tensors on S, each with common labels, each
// member of the first a cut of its partner in the second, carrying at each site some of its labels,
// with the same coefficient at every choice of the first's labels: the first restricts
// simultaneously to the second. The renaming that keeps each label (SimultaneousRestrictionLabelMap)
// carries a choice of the first's labels on S, which off S already reads λk. 0, to itself.
var SimultaneousRestrictionSublabelsFamily = simultaneousRestrictionSublabelsFamilyThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionSublabelsFamily",
	Key:  "prop_76dfb2af3f45b581",
	Reading: "Projecting every member of a family of one format onto some " +
		"of its labels, the same for all, is a simultaneous integral restriction.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀E:set(D). ∀X Y:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, X(e)) ∧ site_tensor_on(field_ring(K), S, Y(e))",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ X(d).labels = X(e).labels ∧ Y(d).labels = Y(e).labels",
			"∀e:D. e ∈ E ⇒ site_cut(X(e), Y(e))",
		},
		Conclusion: "simultaneous_restriction(K, ν, S, E, X, Y)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		oneIntegral Fact,
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, B]],
		onBoth, sameLabels, cuts Fact,
	) {
		ops := a.TermAs[module_record.RingOps[A]]("field_ring(K)")
		cutFacts := a.Unfolded(cuts, site_tensor.SiteCutDef)
		kept := a.Have(
			"a choice of the first's labels on S is itself off "+
				"S, and the second's coefficient there is the first's",
			Statement{
				Binders:    "∀e:D. ∀y:(B → num → num).",
				Hypotheses: []string{"e ∈ E", "y ∈ indexed_functions(S, λs:B. λk:num. 0, X(e).labels)"},
				Conclusion: "X(e).coeff(y) = Y(e).coeff(λs:B. COND(s ∈ S, y(s), λk:num. 0))",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[D]()
				y := b.FixAs[Fun[B, Fun[Nat, Nat]]]()
				given := b.Conjuncts(
					b.Assume(),
					"e is an index",
					"y is a choice of X(e)'s labels on S")
				inE, choiceY := given[0], given[1]
				onE := b.Conjuncts(
					GroupPremises(inE, onBoth.At(e)),
					"X(e) is a tensor on S",
					"and so is Y(e)")
				onX := onE[0]
				cutAtE := b.Conjuncts(
					GroupPremises(inE, cutFacts.At(e)),
					"X(e) carries at each site some of Y(e)'s labels",
					"with Y(e)'s coefficient at each choice of its own")
				agreeAtE := cutAtE[1]
				same := b.Have(
					"off S the choice already reads λk. 0",
					"(λs:B. COND(s ∈ S, y(s), λk:num. 0)) = y",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[B]("s")
						c.FixAs[Nat]()
						c.Cases(c.TermAs[Bool]("s ∈ S"))
						c.When(
							"at a site of S the choice is kept",
							func(d *Argument, inS Fact) {
								d.Show(
									"the condition holds",
									By(inS))
							})
						c.Otherwise(
							"off S it is λk. 0",
							func(d *Argument, off Fact) {
								d.Show(
									"y's coordinate there",
									ByIndex(Normalized, off, choiceY))
							})
					}))
				b.Show(
					"the choice reads the first's labels at every site, where the two agree",
					same.Rw(),
					By(
						agreeAtE.At(y),
						At(site_tensor.WordLabelAtSite, ops, S, b.TermAs[SiteTensor[A, B]]("X(e)"), y),
						onX,
						choiceY))
			}))
		within := a.Have(
			"a label of the first at a site is one of the second there",
			"∀e:D. ∀s:B. ∀u:(num → num). e ∈ E ∧ s ∈ S ∧ u ∈ X(e).labels(s) ⇒ u ∈ Y(e).labels(s)",
			BySets(cutFacts))
		a.Show(
			"keep every label: the renaming at each site is the identity on the first's labels",
			By(
				isField,
				oneIntegral,
				onBoth,
				sameLabels,
				within,
				kept,
				At(
					SimultaneousRestrictionLabelMap,
					K,
					ν,
					S,
					E,
					X,
					Y,
					a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. λu:(num → num). u"))))
	}),
})}
