// truncation_monotone.go — the value of the truncations of a context at a
// radius does not decrease with the level. The tensor with rear taps at a
// lower level is the one at a higher level cut down to its labels, since
// truncating, grouping at sites, multiplying by one tensor and summing a
// family of one format all keep such a cut; at both levels it is a nonzero
// tensor on the finitely many sites of the legs, the rear points of the
// sectors and the origin; and a projection onto sub-labels at the sites of a
// finite set is an integral restriction, where the functional does not
// increase.

package cone_value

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
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionSublabels — a tensor T on S whose labels at each
// site are among U's, and whose coefficient at each choice of its labels is
// U's, is an integral restriction of U: cutting U down to T's labels one
// site at a time is the map at that site whose matrix is the identity on
// T's labels, with entries one and zero, so by induction on the finite set
// of sites already cut the cut at all of S, which is T, is reached from U.
var SimultaneousRestrictionSublabels = simultaneousRestrictionSublabelsThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionSublabels",
	Key:  "prop_be115cb174c97222",
	Reading: "Projecting a tensor onto some of its labels at every site is " +
		"an integral restriction, the entries of a projection being one and zero.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"site_tensor_on(field_ring(K), S, T)",
			"site_tensor_on(field_ring(K), S, U)",
			"∀s:B. T.labels(s) ⊆ U.labels(s)",
			"∀y:(B → num → num). (∀s:B. y(s) ∈ T.labels(s)) ⇒ T.coeff(y) = U.coeff(y)",
		},
		Conclusion: "simultaneous_restriction(K, ν, S, {0}, λe:num. T, λe:num. U)",
		Abbrev: Abbrev{
			{Name: "step", Text: "λX Y:(num → site_tensor(A, B)). " +
				"    (∀e:num. e ∈ {0} ⇒ X(e) = Y(e)) ∨ " +
				"    (∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). " +
				"        s ∈ S ∧ " +
				"        finite(L) ∧ " +
				"        (∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)) ∧ " +
				"        (∀e:num. e ∈ {0} ⇒ X(e) = site_map(field_ring(K), s, L, M, Y(e))))"},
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
		onT, onU, below, agree Fact,
	) {
		ring := field.RingOn.Read(isField)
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
					"a finite sum whose one nonzero term is at y(s), a label of U there since s is not in P",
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
				Conclusion: "P ⊆ S ⇒ reflexive_transitive_closure(«step», λe:num. «trim»(P), λe:num. U)",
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
											"«step»(λe:num. «trim»(insert(x, s)), λe:num. «trim»(s))",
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
											"reflexive_transitive_closure(«step», λe:num. «trim»(insert(x, s)), λe:num. «trim»(s))",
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

// ConeTruncateOnLegs — at every level the truncated bodies of a context at its assignments are
// tensors on the legs: they are from some level N on, so at the level n + N, and lowering the
// level keeps a truncation a tensor on the legs, the infinite legs being legs.
var ConeTruncateOnLegs = coneTruncateOnLegsThm{family.Add(registry.ProofEntry{
	Name: "ConeTruncateOnLegs",
	Key:  "prop_5a7d376db06e2aec",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀n:num. ∀x:(num → num).",
		Hypotheses: []string{"cone_context_on(K, ν, C)", "x ∈ cone_assignments(C)"},
		Conclusion: "site_tensor_on(field_ring(K), " +
			"    {j:num | j < C.legs}, " +
			"    site_truncate(field_ring(K), n, C.body(x)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		n *Expr[Nat],
		x *Arrow[Nat, Nat],
		context, isAssignment Fact,
	) {
		clauses := a.Conjuncts(
			a.Unfolded(context, ConeContextOnDef),
			"each variable has a finite nonempty alphabet and a sector of positive length",
			"the legs stand in the plane",
			"the body has one format at all assignments",
			"the infinite legs are legs",
			"from some level on the truncated bodies are nonzero tensors on the legs",
			"there are separating taps",
			"the coefficients decay along the infinite legs")
		_, level := a.UnpackAs[Nat](clauses[4], "N")
		high := a.TermAs[Nat]("n + N")
		above := a.Have(
			"the truncated body is one at the level n + N, at least N",
			"site_tensor_on(field_ring(K), "+
				"    {j:num | j < C.legs}, "+
				"    site_truncate(field_ring(K), n + N, C.body(x)))",
			ByArith(level.At(high, x), isAssignment))
		a.Show(
			"and so at the level n below it, its infinite legs being legs",
			ByArith(
				above,
				clauses[3].At(x),
				isAssignment,
				At(
					SiteTruncateOnBelow,
					a.TermAs[RingOps[A]]("field_ring(K)"),
					a.TermAs[Set[Nat]]("{j:num | j < C.legs}"),
					n,
					high,
					a.TermAs[SiteTensor[A, Nat]]("C.body(x)"))))
	}),
})}

// SectorRearPointsFinite — a sector has finitely many rear points at every
// radius. On a side of the square the points of the plane are told apart by
// their other coordinate. An end point of the part of a side in the rear cone
// has no point of that part beyond it on one of the two sides: with a point
// below it and a point above it, it would lie strictly between two distinct
// points of the part. So the end points of a side are its highest or its
// lowest points, at most one of each, and there are four sides.
var SectorRearPointsFinite = sectorRearPointsFiniteThm{family.Add(registry.ProofEntry{
	Name: "SectorRearPointsFinite",
	Key:  "prop_5f1db5181680ad5c",
	Reading: "The rear points of a sector at a radius are " +
		"finitely many: at most two on each side of the square.",
	Build: family.Sections(Statement{
		Binders:    "∀I:prod(real, real). ∀r:real.",
		Conclusion: "finite(sector_rear_points(I, r))",
		Abbrev: Abbrev{
			{Name: "ends", Text: "λi:num. λc:real. " +
				"    {v:num → real | " +
				"        v ∈ sector_rear_side(I, r, i, c) ∧ " +
				"        (∀u w:(num → real). ∀t:real. " +
				"            u ∈ sector_rear_side(I, r, i, c) ∧ " +
				"            w ∈ sector_rear_side(I, r, i, c) ∧ " +
				"            &0 < t ∧ " +
				"            t < &1 ∧ " +
				"            (∀k:num. v(k) = (&1 - t) * u(k) + t * w(k)) ⇒ " +
				"            u = w)}"},
			{Name: "highest", Text: "λi:num. λc:real. " +
				"    {v:num → real | " +
				"        v ∈ sector_rear_side(I, r, i, c) ∧ " +
				"        (∀u:(num → real). u ∈ sector_rear_side(I, r, i, c) ⇒ u(1 - i) ≤ v(1 - i))}"},
			{Name: "lowest", Text: "λi:num. λc:real. " +
				"    {v:num → real | " +
				"        v ∈ sector_rear_side(I, r, i, c) ∧ " +
				"        (∀u:(num → real). u ∈ sector_rear_side(I, r, i, c) ⇒ v(1 - i) ≤ u(1 - i))}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		between := ctx.Lemma(Statement{
			Binders: "∀i:num. ∀c:real. ∀u v w:(num → real).",
			Hypotheses: []string{
				"i < 2",
				"u ∈ vec_plane",
				"v ∈ vec_plane",
				"w ∈ vec_plane",
				"u(i) = c",
				"v(i) = c",
				"w(i) = c",
				"u(1 - i) < v(1 - i)",
				"v(1 - i) < w(1 - i)",
			},
			Conclusion: "∃t:real. &0 < t ∧ t < &1 ∧ ∀k:num. v(k) = (&1 - t) * u(k) + t * w(k)",
		}, func(
			a *Argument,
			i *Expr[Nat],
			c *Expr[Real],
			u, v, w *Arrow[Nat, Real],
			index, uPlane, vPlane, wPlane, uLine, vLine, wLine, below, above Fact,
		) {
			t, share := a.LetAs[Real]("t", "(v(1 - i) - u(1 - i)) / (w(1 - i) - u(1 - i))")
			a.Take(t)
			bounds := a.Have(
				"v lies strictly between u and w, so t lies strictly between 0 and 1",
				"&0 < t ∧ t < &1",
				ByArith(share, below, above))
			pointwise := a.Have(
				"v is the point at t of the segment from u to w, coordinate by coordinate",
				"∀k:num. v(k) = (&1 - t) * u(k) + t * w(k)",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]()
					b.Cases(Equal(k, i))
					b.When(
						"at the coordinate i the three points read c",
						func(d *Argument, atI Fact) {
							d.Show(
								"and so does the point at t",
								atI.Rw(),
								ByArith(uLine, vLine, wLine))
						})
					b.Otherwise(
						"at another coordinate",
						func(d *Argument, offI Fact) {
							d.Cases(d.Term("k = 1 - i"))
							d.When(
								"at the coordinate 1 - i, t is the share of the way from u to w",
								func(e *Argument, other Fact) {
									e.Show(
										"which places v",
										other.Rw(),
										ByArith(share, below, above))
								})
							d.Otherwise(
								"past the two coordinates of the plane",
								func(e *Argument, past Fact) {
									zero := e.Have(
										"the three points vanish",
										"u(k) = &0 ∧ v(k) = &0 ∧ w(k) = &0",
										ByArith(offI, past, index, uPlane, vPlane, wPlane, vec_space.VecDef))
									e.Show(
										"and so does the point at t",
										ByArith(zero))
								})
						})
				}))
			a.Show(
				"both",
				By(bounds, pointwise))
		})
		sameCoordinate := ctx.Lemma(Statement{
			Binders: "∀i:num. ∀c:real. ∀u v:(num → real).",
			Hypotheses: []string{
				"i < 2",
				"u ∈ vec_plane",
				"v ∈ vec_plane",
				"u(i) = c",
				"v(i) = c",
				"u(1 - i) = v(1 - i)",
			},
			Conclusion: "u = v",
		}, func(
			a *Argument,
			i *Expr[Nat],
			c *Expr[Real],
			u, v *Arrow[Nat, Real],
			index, uPlane, vPlane, uLine, vLine, other Fact,
		) {
			a.Do(Funext())
			k := a.FixAs[Nat]("k")
			a.Cases(Equal(k, i))
			a.When(
				"at the coordinate i both read c",
				func(b *Argument, atI Fact) {
					b.Show(
						"so they agree",
						atI.Rw(),
						ByArith(uLine, vLine))
				})
			a.Otherwise(
				"at another coordinate",
				func(b *Argument, offI Fact) {
					b.Cases(b.Term("k = 1 - i"))
					b.When(
						"at the coordinate 1 - i they agree by assumption",
						func(d *Argument, atOther Fact) {
							d.Show(
								"so they agree",
								atOther.Rw(),
								ByArith(other))
						})
					b.Otherwise(
						"past the two coordinates of the plane both vanish",
						func(d *Argument, past Fact) {
							zero := d.Have(
								"u and v vanish there",
								"u(k) = &0 ∧ v(k) = &0",
								ByArith(offI, past, index, uPlane, vPlane, vec_space.VecDef))
							d.Show(
								"so they agree",
								ByArith(zero))
						})
				})
		})
		return ctx.Theorem(headline, func(a *Argument, I *Expr[Prod[Real, Real]], r *Expr[Real]) {
			sidePoints := a.Have(
				"a point of a side lies in the plane and has the side's coordinate",
				"∀i:num. ∀c:real. ∀v:(num → real). v ∈ sector_rear_side(I, r, i, c) ⇒ v ∈ vec_plane ∧ v(i) = c",
				Simp(Fwd(SectorRearSideDef), Fwd(SectorRearConeDef)),
				BySets())
			extreme := a.Have(
				"an end point of a side is a highest or a lowest point of it",
				Statement{
					Binders:    "∀i:num. ∀c:real. ∀v:(num → real).",
					Hypotheses: []string{"i < 2", "v ∈ «ends»(i, c)"},
					Conclusion: "v ∈ «highest»(i, c) ∨ v ∈ «lowest»(i, c)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]()
					c := b.FixAs[Real]()
					v := b.FixAs[Fun[Nat, Real]]()
					endPoint := b.Assume()
					parts := b.Conjuncts(
						endPoint,
						"i is a coordinate of the plane",
						"v is an end point")
					index := parts[0]
					unpacked := b.Have(
						"v is a point of the side strictly between no two distinct points of it",
						"v ∈ sector_rear_side(I, r, i, c) ∧ "+
							"(∀u w:(num → real). ∀t:real. "+
							"    u ∈ sector_rear_side(I, r, i, c) ∧ "+
							"    w ∈ sector_rear_side(I, r, i, c) ∧ "+
							"    &0 < t ∧ "+
							"    t < &1 ∧ "+
							"    (∀k:num. v(k) = (&1 - t) * u(k) + t * w(k)) ⇒ "+
							"    u = w)",
						BySets(parts[1]))
					b.Cases(b.Term("∀u:(num → real). u ∈ sector_rear_side(I, r, i, c) ⇒ u(1 - i) ≤ v(1 - i)"))
					b.When(
						"no point of the side lies above v",
						func(d *Argument, top Fact) {
							d.Show(
								"so v is a highest point",
								BySets(top, unpacked))
						})
					b.Otherwise(
						"some point w of the side lies above v",
						func(d *Argument, notTop Fact) {
							w, above := d.ObtainAs[Fun[Nat, Real]](
								"a point of the side above v",
								"∃w:(num → real). w ∈ sector_rear_side(I, r, i, c) ∧ ¬(w(1 - i) ≤ v(1 - i))",
								By(notTop),
								Named("w"))
							strictly := d.Have(
								"w lies strictly above v",
								"v(1 - i) < w(1 - i)",
								ByArith(above))
							low := d.Have(
								"then no point of the side lies below v",
								"∀u:(num → real). u ∈ sector_rear_side(I, r, i, c) ⇒ v(1 - i) ≤ u(1 - i)",
								Derive(func(e *Argument) {
									u := e.FixAs[Fun[Nat, Real]]()
									inSide := e.Assume()
									e.Cases(e.Term("u(1 - i) < v(1 - i)"))
									e.When(
										"a point u below v would put v strictly between u and w",
										func(f *Argument, belowV Fact) {
											same := f.Have(
												"so u and w are one point",
												"u = w",
												By(
													sidePoints.At(i, c, u),
													sidePoints.At(i, c, v),
													sidePoints.At(i, c, w),
													index,
													inSide,
													belowV,
													above,
													strictly,
													unpacked,
													At(between, i, c, u, v, w)))
											f.Show(
												"and u lies above v as w does",
												same.Rw(),
												ByArith(strictly))
										})
									e.Otherwise(
										"u is not below v",
										func(f *Argument, notBelow Fact) {
											f.Show(
												"so it lies above or at v",
												ByArith(notBelow))
										})
								}))
							d.Show(
								"so v is a lowest point",
								BySets(low, unpacked))
						})
				}))
			single := a.Have(
				"a set of points of a side with one other coordinate has at most one point",
				Statement{
					Binders: "∀i:num. ∀c:real. ∀X:set(num → real).",
					Hypotheses: []string{
						"i < 2",
						"X ⊆ sector_rear_side(I, r, i, c)",
						"∀a b:(num → real). a ∈ X ∧ b ∈ X ⇒ a(1 - i) = b(1 - i)",
					},
					Conclusion: "finite(X)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]()
					c := b.FixAs[Real]()
					b.FixAs[Set[Fun[Nat, Real]]]()
					assumed := b.Assume()
					parts := b.Conjuncts(
						assumed,
						"i is a coordinate of the plane",
						"X lies on the side",
						"the points of X share the other coordinate")
					b.Cases(b.Term("X = ∅"))
					b.When(
						"the empty set is finite",
						func(d *Argument, empty Fact) {
							d.Show(
								"X is empty",
								By(Normalized, empty, finite_set.FiniteRules))
						})
					b.Otherwise(
						"X has a point a",
						func(d *Argument, nonempty Fact) {
							p, inX := d.ObtainAs[Fun[Nat, Real]](
								"a point of X",
								"∃a:(num → real). a ∈ X",
								BySets(nonempty),
								Named("a"))
							only := d.Have(
								"every point of X is a, the two sharing both coordinates",
								"∀b:(num → real). b ∈ X ⇒ b = a",
								Derive(func(e *Argument) {
									q := e.FixAs[Fun[Nat, Real]]()
									qInX := e.Assume()
									onSide := e.Have(
										"a and b lie on the side",
										"a ∈ sector_rear_side(I, r, i, c) ∧ b ∈ sector_rear_side(I, r, i, c)",
										BySets(inX, qInX, parts[1]))
									e.Show(
										"b and a share both coordinates",
										By(
											parts[2].At(q, p),
											sidePoints.At(i, c, p),
											sidePoints.At(i, c, q),
											parts[0],
											inX,
											qInX,
											onSide,
											At(sameCoordinate, i, c, q, p)))
								}))
							within := d.Have(
								"so X lies in {a}",
								"X ⊆ {a}",
								BySets(only))
							d.Show(
								"a subset of a singleton is finite",
								By(within, finite_set.FiniteSing, finite_set.FiniteSubset))
						})
				}))
			finiteEnds := a.Have(
				"each side has finitely many end points",
				"∀i:num. ∀c:real. i < 2 ⇒ finite(«ends»(i, c))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]()
					c := b.FixAs[Real]()
					index := b.Assume()
					highest := b.TermAs[Set[Fun[Nat, Real]]]("«highest»(i, c)")
					lowest := b.TermAs[Set[Fun[Nat, Real]]]("«lowest»(i, c)")
					highOrder := b.Have(
						"two highest points lie each at or above the other",
						Statement{
							Binders: "∀a b:(num → real).",
							Hypotheses: []string{
								"a ∈ «highest»(i, c)",
								"b ∈ «highest»(i, c)",
							},
							Conclusion: "b(1 - i) ≤ a(1 - i) ∧ a(1 - i) ≤ b(1 - i)",
						},
						BySets())
					highLevel := b.Have(
						"so they share the other coordinate",
						"∀a b:(num → real). a ∈ «highest»(i, c) ∧ b ∈ «highest»(i, c) ⇒ a(1 - i) = b(1 - i)",
						Derive(func(d *Argument) {
							p := d.FixAs[Fun[Nat, Real]]()
							q := d.FixAs[Fun[Nat, Real]]()
							both := d.Assume()
							d.Show(
								"each at or above the other",
								ByArith(highOrder.At(p, q), both))
						}))
					lowOrder := b.Have(
						"two lowest points lie each at or below the other",
						Statement{
							Binders: "∀a b:(num → real).",
							Hypotheses: []string{
								"a ∈ «lowest»(i, c)",
								"b ∈ «lowest»(i, c)",
							},
							Conclusion: "a(1 - i) ≤ b(1 - i) ∧ b(1 - i) ≤ a(1 - i)",
						},
						BySets())
					lowLevel := b.Have(
						"so they share the other coordinate",
						"∀a b:(num → real). a ∈ «lowest»(i, c) ∧ b ∈ «lowest»(i, c) ⇒ a(1 - i) = b(1 - i)",
						Derive(func(d *Argument) {
							p := d.FixAs[Fun[Nat, Real]]()
							q := d.FixAs[Fun[Nat, Real]]()
							both := d.Assume()
							d.Show(
								"each at or below the other",
								ByArith(lowOrder.At(p, q), both))
						}))
					highFinite := b.Have(
						"a side has at most one highest point",
						"finite(«highest»(i, c))",
						BySets(highLevel, single.At(i, c, highest), index))
					lowFinite := b.Have(
						"and at most one lowest point",
						"finite(«lowest»(i, c))",
						BySets(lowLevel, single.At(i, c, lowest), index))
					split := b.Have(
						"its end points are highest or lowest points",
						"«ends»(i, c) ⊆ «highest»(i, c) ∪ «lowest»(i, c)",
						Simp(Fwd(set_basic.SubsetDef)),
						Derive(func(d *Argument) {
							v := d.FixAs[Fun[Nat, Real]]()
							end := d.Assume()
							d.Show(
								"by the extreme property of an end point",
								BySets(extreme.At(i, c, v), index, end))
						}))
					b.Show(
						"so they are finitely many",
						By(highFinite, lowFinite, split, finite_set.FiniteUnionImp, finite_set.FiniteSubset))
				}))
			sides := a.Have(
				"the end point sets of the four sides are finitely many",
				"finite({«ends»(i, c) | i, c | i ∈ {j:num | j < 2} ∧ c ∈ {r, -r}})",
				By(
					At(finite_set.FiniteProductDependent,
						a.TermAs[Fun2[Nat, Real, Set[Fun[Nat, Real]]]]("«ends»"),
						a.TermAs[Set[Nat]]("{j:num | j < 2}"),
						a.TermAs[Fun[Nat, Set[Real]]]("λi:num. {r, -r}")),
					num_segment.FiniteBelowStrict,
					finite_set.FiniteRules,
					finite_set.FiniteSing))
			eachFinite := a.Have(
				"and each is finite",
				"∀E:set(num → real). E ∈ {«ends»(i, c) | i, c | i ∈ {j:num | j < 2} ∧ c ∈ {r, -r}} ⇒ finite(E)",
				Derive(func(b *Argument) {
					b.FixAs[Set[Fun[Nat, Real]]]()
					member := b.Assume()
					i, c, named := b.Obtain2As[Nat, Real](
						"E is the set of end points of a side",
						"∃i:num. ∃c:real. i < 2 ∧ E = «ends»(i, c)",
						By(member),
						Named("i", "c"))
					b.Show(
						"which is finite",
						By(finiteEnds.At(i, c), named))
				}))
			cover := a.Have(
				"a rear point is an end point of one of the four sides",
				"sector_rear_points(I, r) ⊆ ⋃{«ends»(i, c) | i, c | i ∈ {j:num | j < 2} ∧ c ∈ {r, -r}}",
				Simp(Fwd(SectorRearPointsDef), Fwd(set_basic.SubsetDef)),
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]()
					rear := b.Assume()
					side := b.Have(
						"x is an end point of a side",
						"∃i:num. ∃c:real. i < 2 ∧ (c = r ∨ c = -r) ∧ x ∈ «ends»(i, c)",
						BySets(rear))
					b.Show(
						"so it lies in the union",
						BySets(side))
				}))
			a.Show(
				"a subset of a finite union of finite sets",
				By(sides, eachFinite, cover, finite_set.FiniteUnions, finite_set.FiniteSubset))
		})
	}),
})}

// ConeBackedTruncation — the tensor with rear taps of a truncation of a
// context: the truncation keeps the variables, alphabets, sectors and sites,
// so it has the assignments and the rear taps of the context, and its term at
// an assignment is the truncated body grouped at the sites.
var ConeBackedTruncation = coneBackedTruncationThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedTruncation",
	Key:  "prop_acea47f28000e3d8",
	Reading: "The tensor with rear taps of the truncation at level k is the sum over the " +
		"assignments of the truncated body grouped at the sites, times the basis tensor of its rear taps.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀C:cone_context(A). ∀k:num. ∀r:real.",
		Conclusion: "cone_backed(K, cone_truncate(K, k, C), r) = " +
			"site_family_sum(field_ring(K), " +
			"    cone_assignments(C), " +
			"    λx:(num → num). " +
			"        site_product(field_ring(K), " +
			"            site_group(field_ring(K), site_truncate(field_ring(K), k, C.body(x)), C.site), " +
			"            site_word(field_ring(K), «word», cone_rear_word(C, r, x))))",
		Abbrev: Abbrev{
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		k *Expr[Nat],
		r *Expr[Real],
	) {
		a.Show(
			"both sides are the same sum once the truncation's fields are read",
			Simp(
				Fwd(ConeBackedDef),
				Fwd(ConeTruncateDef),
				Fwd(ConeTermDef),
				Fwd(ConeAssignmentsDef),
				Fwd(ConeRearWordDef),
				Fwd(ConeArityDef),
				Fwd(ConeAlphabetDef),
				Fwd(ConeSectorDef),
				Fwd(ConeSiteDef),
				Fwd(ConeBodyDef)),
			Refl())
	}),
})}

// ConeBackedValueTruncation — the value of a truncation of a context is p at its tensor with rear
// taps less the rear reference of the context: the truncation keeps the variables, their
// alphabets and their sectors.
var ConeBackedValueTruncation = coneBackedValueTruncationThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedValueTruncation",
	Key:  "prop_aeabbfb3a2fba747",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀n:num. " +
			"∀r:real.",
		Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, C), r) = " +
			"p(cone_backed(K, cone_truncate(K, n, C), r)) - «rear»",
		Abbrev: Abbrev{
			{Name: "rear", Text: "Σ_{i<C.arity} log(&card(C.alphabet(i))) * " +
				"plane_width({λk:num. &0} ∪ sector_rear_points(C.sector(i), r))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		n *Expr[Nat],
		r *Expr[Real],
	) {
		a.Show(
			"the truncation keeps the variables, alphabets and sectors",
			Simp(
				Fwd(ConeBackedValueDef),
				Fwd(ConeTruncateDef),
				Fwd(ConeArityDef),
				Fwd(ConeAlphabetDef),
				Fwd(ConeSectorDef)),
			Basic())
	}),
})}

// SiteGroupCut — grouping legs at sites keeps a tensor cut down to some of
// another's labels: a choice of T's labels at the legs placed at a site is
// one of U's, and on a choice of the grouped T's labels both groupings read
// T and U at the same choice of labels, a choice of T's labels, where they
// agree.
var SiteGroupCut = siteGroupCutThm{family.Add(registry.ProofEntry{
	Name: "SiteGroupCut",
	Key:  "prop_e303bd7221f28458",
	Reading: "If T's labels are among U's and the two agree on T's labels, " +
		"the same holds of the two tensors grouped at sites by one placement.",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T U:site_tensor(A, num). ∀x:(num → B).",
		Hypotheses: []string{
			"∀j:num. T.labels(j) ⊆ U.labels(j)",
			"∀y:(num → num → num). (∀j:num. y(j) ∈ T.labels(j)) ⇒ T.coeff(y) = U.coeff(y)",
		},
		Conclusion: "(∀b:B. site_group(R, T, x).labels(b) ⊆ site_group(R, U, x).labels(b)) ∧ " +
			"(∀z:(B → num → num). " +
			"    (∀b:B. z(b) ∈ site_group(R, T, x).labels(b)) ⇒ " +
			"    site_group(R, T, x).coeff(z) = site_group(R, U, x).coeff(z))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T, U *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		fewer, agree Fact,
	) {
		choices := a.Have(
			"a choice of T's labels at the legs placed at b is a choice of U's",
			"∀b:B. "+
				"    indexed_functions({i:num | x(i) = b}, λi:num. λk:num. 0, T.labels) ⊆ "+
				"    indexed_functions({i:num | x(i) = b}, λi:num. λk:num. 0, U.labels)",
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(fewer))
		labels := a.Have(
			"so the packed labels of T at each site are among U's",
			"∀b:B. site_group(R, T, x).labels(b) ⊆ site_group(R, U, x).labels(b)",
			Simp(Fwd(index_placement.SiteGroupDef), Fwd(site_tensor.SiteLabelsDef)),
			BySets(choices))
		coefficients := a.Have(
			"on a choice of the grouped T's labels the groupings agree",
			Statement{
				Binders: "∀z:(B → num → num).",
				Hypotheses: []string{
					"∀b:B. z(b) ∈ site_group(R, T, x).labels(b)",
				},
				Conclusion: "site_group(R, T, x).coeff(z) = site_group(R, U, x).coeff(z)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[B, Fun[Nat, Nat]]]()
				packed := b.Assume()
				unpacked := b.Have(
					"at each site z carries the packing of a choice of T's labels at the legs placed there",
					"∀b:B. ∃y:(num → num → num). "+
						"    y ∈ indexed_functions({i:num | x(i) = b}, λi:num. λk:num. 0, T.labels) ∧ z(b) = label_pack(y)",
					BySets(packed))
				reads := b.Have(
					"so at each leg z reads a label of T",
					"∀i:num. (λj:num. z(x(i), num_pair(i, j))) ∈ T.labels(i)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]()
						_, chosen := c.ObtainAs[Fun[Nat, Fun[Nat, Nat]]](
							"the choice packed at the site of i",
							"∃y:(num → num → num). "+
								"    y ∈ indexed_functions({l:num | x(l) = x(i)}, λi:num. λk:num. 0, T.labels) ∧ "+
								"    z(x(i)) = label_pack(y)",
							By(unpacked.At(c.TermAs[B]("x(i)"))),
							Named("y"))
						same := c.Have(
							"the label z reads at i is y's",
							"(λj:num. z(x(i), num_pair(i, j))) = y(i)",
							Derive(func(d *Argument) {
								d.Do(Funext())
								d.FixAs[Nat]("j")
								d.Show(
									"unpacking at the pair (i, j)",
									By(chosen, index_placement.LabelPackEval))
							}))
						c.Show(
							"y reads a label of T at i, a leg placed at x(i)",
							By(same, chosen, indexed_functions.IndexedFunctionsCoordinate))
					}))
				onU := b.Have(
					"z carries at each site the packing of a choice of U's labels too",
					"∀b:B. ∃y:(num → num → num). "+
						"    y ∈ indexed_functions({i:num | x(i) = b}, λi:num. λk:num. 0, U.labels) ∧ z(b) = label_pack(y)",
					BySets(unpacked, choices))
				read := b.TermAs[Fun[Nat, Fun[Nat, Nat]]]("λi:num. λj:num. z(x(i), num_pair(i, j))")
				agreeAt := b.Have(
					"T and U agree at the choice z reads",
					"T.coeff(λi:num. λj:num. z(x(i), num_pair(i, j))) = "+
						"U.coeff(λi:num. λj:num. z(x(i), num_pair(i, j)))",
					By(agree.At(read), reads))
				b.Show(
					"so the groupings agree at z",
					Simp(Fwd(index_placement.SiteGroupDef), Fwd(site_tensor.SiteCoeffDef)),
					By(unpacked, onU, agreeAt))
			}))
		a.Show(
			"both",
			By(labels, coefficients))
	}),
})}

// SiteProductCut — a product keeps a tensor cut down to some of another's
// labels: the pairs of T's labels with W's are among the pairs of U's with
// W's, and on such a pair the products read T and U at its even half, a
// choice of T's labels, where they agree.
var SiteProductCut = siteProductCutThm{family.Add(registry.ProofEntry{
	Name: "SiteProductCut",
	Key:  "prop_e7db17859a4f13df",
	Reading: "If T's labels are among U's and the two agree on T's " +
		"labels, the same holds of their products with one tensor W.",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T U W:site_tensor(A, B).",
		Hypotheses: []string{
			"∀s:B. T.labels(s) ⊆ U.labels(s)",
			"∀y:(B → num → num). (∀s:B. y(s) ∈ T.labels(s)) ⇒ T.coeff(y) = U.coeff(y)",
		},
		Conclusion: "(∀s:B. site_product(R, T, W).labels(s) ⊆ site_product(R, U, W).labels(s)) ∧ " +
			"(∀z:(B → num → num). " +
			"    (∀s:B. z(s) ∈ site_product(R, T, W).labels(s)) ⇒ " +
			"    site_product(R, T, W).coeff(z) = site_product(R, U, W).coeff(z))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T, U, W *Expr[SiteTensor[A, B]],
		fewer, agree Fact,
	) {
		labels := a.Have(
			"pairs of T's labels with W's are pairs of U's labels with W's",
			"∀s:B. site_product(R, T, W).labels(s) ⊆ site_product(R, U, W).labels(s)",
			Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef)),
			BySets(fewer))
		coefficients := a.Have(
			"on a choice of the pairs of T's labels with W's the products agree",
			Statement{
				Binders: "∀z:(B → num → num).",
				Hypotheses: []string{
					"∀s:B. z(s) ∈ site_product(R, T, W).labels(s)",
				},
				Conclusion: "site_product(R, T, W).coeff(z) = site_product(R, U, W).coeff(z)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[B, Fun[Nat, Nat]]]()
				paired := b.Assume()
				pairs := b.Have(
					"at each site z is a pair of a label of T and one of W",
					"∀s:B. ∃u v:(num → num). u ∈ T.labels(s) ∧ v ∈ W.labels(s) ∧ z(s) = label_pair(u, v)",
					BySets(paired))
				evenHalf := b.Have(
					"so its even half reads a label of T at each site",
					"∀s:B. (λk:num. z(s, 2 * k)) ∈ T.labels(s)",
					By(paired, site_tensor.PairLabelProjections, site_tensor.SiteProductDef, site_tensor.SiteLabelsDef))
				pairsU := b.Have(
					"and z is a pair of a label of U and one of W too",
					"∀s:B. ∃u v:(num → num). u ∈ U.labels(s) ∧ v ∈ W.labels(s) ∧ z(s) = label_pair(u, v)",
					BySets(pairs, fewer))
				agreeAt := b.Have(
					"T and U agree at the even half",
					"T.coeff(λs:B. λk:num. z(s, 2 * k)) = U.coeff(λs:B. λk:num. z(s, 2 * k))",
					By(evenHalf, agree.At(b.TermAs[Fun[B, Fun[Nat, Nat]]]("λs:B. λk:num. z(s, 2 * k)"))))
				b.Show(
					"so the products agree at z",
					Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteCoeffDef)),
					By(pairs, pairsU, agreeAt))
			}))
		a.Show(
			"both",
			By(labels, coefficients))
	}),
})}

// ConeBackedCut — between two levels of truncation, the tensor with rear taps
// at the lower level is the one at the higher level cut down to its labels:
// at each assignment the truncated body at the lower level is the one at the
// higher level cut down to its labels, and grouping at the sites and the
// product with the basis tensor of the rear taps keep that; the terms at the
// lower level share one format, the bodies having one, so the sums over the
// assignments keep it too.
var ConeBackedCut = coneBackedCutThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedCut",
	Key:  "prop_b256bd2e96d636c7",
	Reading: "For n ≤ m the tensor with rear taps of the truncation at n has its " +
		"labels among those at m and agrees with it on them, the body having one format.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀C:cone_context(A). ∀n m:num. ∀r:real.",
		Hypotheses: []string{
			"n ≤ m",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ⇒ C.body(x).labels = C.body(y).labels",
		},
		Conclusion: "(∀s:(num → real). «backed»(n).labels(s) ⊆ «backed»(m).labels(s)) ∧ " +
			"(∀y:((num → real) → num → num). " +
			"    (∀s:(num → real). y(s) ∈ «backed»(n).labels(s)) ⇒ " +
			"    «backed»(n).coeff(y) = «backed»(m).coeff(y))",
		Abbrev: Abbrev{
			{Name: "backed", Text: "λk:num. cone_backed(K, cone_truncate(K, k, C), r)"},
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}"},
			{Name: "term", Text: "λk:num. λx:(num → num). " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), site_truncate(field_ring(K), k, C.body(x)), C.site), " +
				"        site_word(field_ring(K), «word», cone_rear_word(C, r, x)))"},
			{Name: "sum", Text: "λk:num. site_family_sum(field_ring(K), cone_assignments(C), «term»(k))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		n, m *Expr[Nat],
		r *Expr[Real],
		lower, format Fact,
	) {
		F := a.TermAs[RingOps[A]]("field_ring(K)")
		uniform := a.Have(
			"at the lower level the terms share one format, the bodies having one",
			Statement{
				Binders: "∀x y:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "«term»(n, x).labels = «term»(n, y).labels",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]()
				y := b.FixAs[Fun[Nat, Nat]]()
				both := b.Assume()
				same := b.Have(
					"the bodies at x and y have the same labels",
					"C.body(x).labels = C.body(y).labels",
					By(format.At(x, y), both))
				b.Show(
					"a term's labels read its body's labels only",
					Simp(
						Fwd(site_tensor.SiteProductDef),
						Fwd(index_placement.SiteGroupDef),
						Fwd(SiteWordDef),
						Fwd(SiteTruncateDef),
						Fwd(site_tensor.SiteLabelsDef)),
					same.Rw(),
					Basic())
			}))
		perTerm := a.Have(
			"at each assignment the term at n is the term at m cut down to its labels",
			"∀x:(num → num). "+
				"    (∀s:(num → real). «term»(n, x).labels(s) ⊆ «term»(m, x).labels(s)) ∧ "+
				"    (∀y:((num → real) → num → num). "+
				"        (∀s:(num → real). y(s) ∈ «term»(n, x).labels(s)) ⇒ "+
				"        «term»(n, x).coeff(y) = «term»(m, x).coeff(y))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]()
				low := b.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), n, C.body(x))")
				high := b.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), m, C.body(x))")
				truncated := b.Have(
					"the body truncated at n is the body truncated at m cut down to its labels",
					"(∀j:num. "+
						"    site_truncate(field_ring(K), n, C.body(x)).labels(j) ⊆ "+
						"    site_truncate(field_ring(K), m, C.body(x)).labels(j)) ∧ "+
						"(∀y:(num → num → num). "+
						"    (∀j:num. y(j) ∈ site_truncate(field_ring(K), n, C.body(x)).labels(j)) ⇒ "+
						"    site_truncate(field_ring(K), n, C.body(x)).coeff(y) = "+
						"    site_truncate(field_ring(K), m, C.body(x)).coeff(y))",
					By(lower, At(SiteTruncateCut, F, n, m, b.TermAs[SiteTensor[A, Nat]]("C.body(x)"))))
				grouped := b.Have(
					"so is its grouping at the sites",
					"(∀s:(num → real). "+
						"    site_group(field_ring(K), site_truncate(field_ring(K), n, C.body(x)), C.site).labels(s) ⊆ "+
						"    site_group(field_ring(K), site_truncate(field_ring(K), m, C.body(x)), C.site).labels(s)) ∧ "+
						"(∀z:((num → real) → num → num). "+
						"    (∀s:(num → real). "+
						"        z(s) ∈ "+
						"        site_group(field_ring(K), site_truncate(field_ring(K), n, C.body(x)), C.site).labels( "+
						"            s)) ⇒ "+
						"    site_group(field_ring(K), site_truncate(field_ring(K), n, C.body(x)), C.site).coeff(z) = "+
						"    site_group(field_ring(K), site_truncate(field_ring(K), m, C.body(x)), C.site).coeff(z))",
					By(truncated, At(SiteGroupCut, F, low, high, b.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"))))
				b.Show(
					"and so is its product with the basis tensor of the rear taps",
					By(
						grouped,
						At(SiteProductCut,
							F,
							b.TermAs[SiteTensor[A, Fun[Nat, Real]]](
								"site_group(field_ring(K), site_truncate(field_ring(K), n, C.body(x)), C.site)"),
							b.TermAs[SiteTensor[A, Fun[Nat, Real]]](
								"site_group(field_ring(K), site_truncate(field_ring(K), m, C.body(x)), C.site)"),
							b.TermAs[SiteTensor[A, Fun[Nat, Real]]](
								"site_word(field_ring(K), «word», cone_rear_word(C, r, x))"))))
			}))
		sums := a.Have(
			"so the sums of the terms over the assignments keep it",
			"(∀s:(num → real). «sum»(n).labels(s) ⊆ «sum»(m).labels(s)) ∧ "+
				"(∀y:((num → real) → num → num). "+
				"    (∀s:(num → real). y(s) ∈ «sum»(n).labels(s)) ⇒ «sum»(n).coeff(y) = «sum»(m).coeff(y))",
			By(
				uniform,
				perTerm,
				At(SiteFamilySumCut,
					F,
					a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«term»(n)"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«term»(m)"))))
		a.Show(
			"and these sums are the tensors with rear taps of the truncations",
			By(sums, ConeBackedTruncation))
	}),
})}

// ConeTapsSeparate — two assignments of a context whose truncated bodies are both nonzero at one
// choice t of labels are the same: on every separating tap t carries the label of each of them,
// and the labels on the taps tell the assignments apart.
var ConeTapsSeparate = coneTapsSeparateThm{family.Add(registry.ProofEntry{
	Name: "ConeTapsSeparate",
	Key:  "prop_6d6bc71ea9d60b28",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀n:num. " +
			"∀x y:(num → num). " +
			"∀t:(num → num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"x ∈ cone_assignments(C)",
			"y ∈ cone_assignments(C)",
			"«truncated»(x).coeff(t) ≠ K.zero",
			"«truncated»(y).coeff(t) ≠ K.zero",
		},
		Conclusion: "x = y",
		Abbrev: Abbrev{
			{Name: "truncated", Text: "λx:(num → num). site_truncate(field_ring(K), n, C.body(x))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		n *Expr[Nat],
		x, y *Arrow[Nat, Nat],
		t *Arrow2[Nat, Nat, Nat],
		context, inX, inY, nonzeroX, nonzeroY Fact,
	) {
		F := a.TermAs[RingOps[A]]("field_ring(K)")
		clauses := a.Conjuncts(
			a.Unfolded(context, ConeContextOnDef),
			"each variable has a finite nonempty alphabet and a sector of positive length",
			"the legs stand in the plane",
			"the body has one format at all assignments",
			"the infinite legs are legs",
			"from some level on the truncated bodies are nonzero tensors on the legs",
			"there are separating taps",
			"the coefficients decay along the infinite legs")
		_, _, taps := a.Unpack2As[Set[Nat], Fun2[Nat, Fun[Nat, Nat], Fun[Nat, Nat]]](clauses[5], "J", "l")
		tap := a.Conjuncts(
			taps,
			"the taps are legs",
			"the taps have finitely many labels",
			"a nonzero coefficient of the body at x carries the label l(j, x) at the tap j",
			"the labels at the taps tell the assignments apart")
		bodies := a.Have(
			"the bodies at x and at y are not zero at t, where their truncations keep their coefficients",
			"C.body(x).coeff(t) ≠ K.zero ∧ C.body(y).coeff(t) ≠ K.zero",
			By(
				nonzeroX,
				nonzeroY,
				At(SiteTruncateCoeff, F, n, a.TermAs[SiteTensor[A, Nat]]("C.body(x)"), t),
				At(SiteTruncateCoeff, F, n, a.TermAs[SiteTensor[A, Nat]]("C.body(y)"), t)))
		agree := a.Have(
			"so on every tap t carries the label of x and the label of y",
			"∀j:num. j ∈ J ⇒ l(j, x) = l(j, y)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]()
				inJ := b.Assume()
				b.Show(
					"both are t(j)",
					By(tap[2].At(j, x, t), tap[2].At(j, y, t), inJ, inX, inY, bodies))
			}))
		a.Show(
			"and the taps tell x from y",
			By(tap[3].At(x, y), agree, inX, inY))
	}),
})}

// ConeBackedTapCoefficient — the tensor with rear taps of a truncation reads, at the tap of an
// assignment x and a choice t of labels where the truncated body at x is not zero, that
// coefficient. The tensor is the sum over the assignments of the truncated bodies grouped at the
// sites times the basis tensors of their rear taps; at the tap of x and t each term is the
// truncated body's coefficient at t times the basis coefficient at x's rear taps, t being a choice
// of the labels of every truncated body, all of one format. Every other assignment's truncated
// body vanishes at t, the taps telling it from x, and x's basis coefficient there is one.
var ConeBackedTapCoefficient = coneBackedTapCoefficientThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedTapCoefficient",
	Key:  "prop_3a48096533601cae",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀r:real. " +
			"∀n:num. " +
			"∀x:(num → num). " +
			"∀t:(num → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"x ∈ cone_assignments(C)",
			"«truncated»(x).coeff(t) ≠ K.zero",
		},
		Conclusion: "«backed».coeff(«tap»(x, t)) = «truncated»(x).coeff(t)",
		Abbrev: Abbrev{
			{Name: "truncated", Text: "λx:(num → num). site_truncate(field_ring(K), n, C.body(x))"},
			{Name: "backed", Text: "cone_backed(K, cone_truncate(K, n, C), r)"},
			{Name: "tap", Text: "λx:(num → num). λt:(num → num → num). λs:(num → real). " +
				"    label_pair(label_pack(λi:num. COND(C.site(i) = s, t(i), λk:num. 0)), " +
				"        cone_rear_word(C, r, x, s))"},
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}"},
			{Name: "group", Text: "λx:(num → num). site_group(field_ring(K), «truncated»(x), C.site)"},
			{Name: "rear", Text: "λx:(num → num). site_word(field_ring(K), «word», cone_rear_word(C, r, x))"},
			{Name: "cut", Text: "λs:(num → real). override_on({i:num | C.site(i) = s}, t, λi:num. λk:num. 0)"},
			{Name: "packed", Text: "λs:(num → real). " +
				"    label_pair(label_pack(«cut»(s)), cone_rear_word(C, r, x, s))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		r *Expr[Real],
		n *Expr[Nat],
		x *Arrow[Nat, Nat],
		t *Arrow2[Nat, Nat, Nat],
		isField field.FieldFact[on.K],
		context, inA, nonzeroAt Fact,
	) {
		ring := field.RingOn.Read(isField)
		F := a.TermAs[RingOps[A]]("field_ring(K)")
		assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
		parts := a.Conjuncts(
			a.Unfolded(context, ConeContextOnDef),
			"each variable has a finite nonempty alphabet and a sector of positive length",
			"the legs stand in the plane",
			"the body has one format",
			"an infinite leg is a leg",
			"from some level on the truncated terms are nonzero tensors on the legs",
			"there are separating taps",
			"the coefficients decay along the infinite legs")
		format := parts[2]
		onLegs := a.Have(
			"at every assignment the truncated body is a tensor on the legs",
			Statement{
				Binders: "∀y:(num → num).",
				Hypotheses: []string{
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncated»(y))",
			},
			By(context, ConeTruncateOnLegs))
		separate := a.Have(
			"the taps tell x from every other assignment, so the truncated body there vanishes at t",
			"∀y:(num → num). y ∈ cone_assignments(C) ∧ y ≠ x ⇒ «truncated»(y).coeff(t) = K.zero",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]()
				other := b.Assume()
				notZero := b.SupposeNot()
				b.Show(
					"then the taps would read x and y as one assignment",
					By(other, notZero, nonzeroAt, inA, context, At(ConeTapsSeparate, K, ν, C, n, y, x, t)))
			}))
		onLabels := a.Have(
			"t reads the labels of the truncated body at x",
			"∀j:num. t(j) ∈ «truncated»(x).labels(j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]()
				b.Show(
					"a nonzero coefficient of a tensor on the legs sits on its labels",
					By(
						nonzeroAt,
						onLegs.At(x),
						inA,
						field.FieldRingDef,
						module_record.RingZeroDef,
						At(site_tensor.NonzeroAtLabels,
							F,
							b.TermAs[Set[Nat]]("{j:num | j < C.legs}"),
							b.TermAs[SiteTensor[A, Nat]]("«truncated»(x)"),
							t,
							j)))
			}))
		sameLabels := a.Have(
			"the truncated bodies share the labels of the one at x, the bodies having one format",
			"∀y:(num → num). y ∈ cone_assignments(C) ⇒ «truncated»(y).labels = «truncated»(x).labels",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]()
				inAy := b.Assume()
				bodies := b.Have(
					"the bodies at y and x have the same labels",
					"C.body(y).labels = C.body(x).labels",
					By(format.At(y, x), inAy, inA))
				b.Show(
					"a truncation's labels read its body's labels only",
					Simp(Fwd(SiteTruncateDef), Fwd(site_tensor.SiteLabelsDef)),
					bodies.Rw(),
					Basic())
			}))
		packedChoice := a.Have(
			"t cut to the legs at a site is a choice of the labels there of every truncated body",
			Statement{
				Binders: "∀y:(num → num). ∀b:(num → real).",
				Hypotheses: []string{
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "«cut»(b) ∈ " +
					"indexed_functions({i:num | C.site(i) = b}, λi:num. λk:num. 0, «truncated»(y).labels)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]()
				b.FixAs[Fun[Nat, Real]]()
				inAy := b.Assume()
				b.Show(
					"t reads labels of the truncated body at y, which are those at x",
					By(sameLabels.At(y), inAy, onLabels, indexed_functions.OverrideIndexedFunctions))
			}))
		readBack := a.Have(
			"reading at each leg the cut at the leg's site gives t back",
			"(λi:num. override_on({l:num | C.site(l) = C.site(i)}, t, λi:num. λk:num. 0, i)) = t",
			Simp(Fwd(functions.OverrideOnDef)),
			BySets())
		groupCoeff := a.Have(
			"each grouped body reads at the packing of t its coefficient at t",
			Statement{
				Binders: "∀y:(num → num).",
				Hypotheses: []string{
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "«group»(y).coeff(λb:(num → real). label_pack(«cut»(b))) = «truncated»(y).coeff(t)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]()
				inAy := b.Assume()
				b.Show(
					"the packing of a choice of labels at each site",
					By(
						packedChoice.At(y),
						readBack,
						inAy,
						At(index_placement.GroupCoeffPacking,
							F,
							b.TermAs[SiteTensor[A, Nat]]("«truncated»(y)"),
							b.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"),
							b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Fun[Nat, Nat]]]]("«cut»"))))
			}))
		groupLabels := a.Have(
			"and that packing is a label of each grouped body at each site",
			Statement{
				Binders: "∀y:(num → num). ∀b:(num → real).",
				Hypotheses: []string{
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "label_pack(«cut»(b)) ∈ «group»(y).labels(b)",
			},
			Derive(func(c *Argument) {
				y := c.FixAs[Fun[Nat, Nat]]()
				s := c.FixAs[Fun[Nat, Real]]()
				inAy := c.Assume()
				labelsAt := c.Have(
					"the labels of the grouped body at b are the packings of the choices at the legs there",
					"«group»(y).labels(b) = "+
						"{label_pack(z) | "+
						"    z | "+
						"    z ∈ indexed_functions({i:num | C.site(i) = b}, λi:num. λk:num. 0, «truncated»(y).labels)}",
					Simp(Fwd(index_placement.SiteGroupDef), Fwd(site_tensor.SiteLabelsDef)),
					Refl())
				c.Show(
					"the cut of t at b is one of these choices",
					By(packedChoice.At(y, s), labelsAt, inAy))
			}))
		rearLabels := a.Have(
			"the rear taps of x are labels of every basis tensor of rear taps",
			"∀y:(num → num). ∀s:(num → real). cone_rear_word(C, r, x, s) ∈ «rear»(y).labels(s)",
			BySets(inA, SiteWordDef, site_tensor.SiteLabelsDef))
		productCoeff := a.Have(
			"so each term reads at the pair of these labels the product of the two coefficients",
			Statement{
				Binders: "∀y:(num → num).",
				Hypotheses: []string{
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "site_product(field_ring(K), «group»(y), «rear»(y)).coeff(«packed») = " +
					"«truncated»(y).coeff(t) * «rear»(y).coeff(cone_rear_word(C, r, x))",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]()
				inAy := b.Assume()
				b.Show(
					"a product read at a pair of labels",
					By(
						rearLabels.At(y),
						groupLabels.At(y),
						groupCoeff.At(y),
						inAy,
						At(site_tensor.ProductCoeffPairing,
							F,
							b.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«group»(y)"),
							b.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«rear»(y)"),
							b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]("λb:(num → real). label_pack(«cut»(b))"),
							b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]("cone_rear_word(C, r, x)"))))
			}))
		termValues := a.Have(
			"these coefficients lie in K, and vanish away from x",
			Statement{
				Binders: "∀y:(num → num).",
				Hypotheses: []string{
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "site_product(field_ring(K), «group»(y), «rear»(y)).coeff(«packed») ∈ K.carrier ∧ " +
					"(y ≠ x ⇒ site_product(field_ring(K), «group»(y), «rear»(y)).coeff(«packed») = K.zero)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]()
				inAy := b.Assume()
				truncatedIn := b.Have(
					"the truncated body's coefficient lies in K",
					"«truncated»(y).coeff(t) ∈ K.carrier",
					By(onLegs.At(y), inAy, site_tensor.OnCoeffIn.Read(ring)))
				rearIn := b.Have(
					"and so does the coefficient of the rear taps, one or zero",
					"«rear»(y).coeff(cone_rear_word(C, r, x)) ∈ K.carrier",
					By(
						SiteWordDef,
						site_tensor.SiteCoeffDef,
						field.FieldRingDef,
						module_record.RingOneDef,
						module_record.RingZeroDef,
						comm_ring.OneIn.Read(ring),
						comm_ring.ZeroIn.Read(ring)))
				b.Show(
					"a product of elements of K, with a zero factor away from x",
					By(
						productCoeff.At(y),
						separate.At(y),
						truncatedIn,
						rearIn,
						inAy,
						comm_ring.MulIn.Read(ring),
						comm_ring.MulLeftZeroOn.Read(ring)))
			}))
		rearOne := a.Have(
			"the rear taps of x read one at their own labels",
			"«rear»(x).coeff(cone_rear_word(C, r, x)) = K.one",
			By(SiteWordDef, site_tensor.SiteCoeffDef, field.FieldRingDef, module_record.RingOneDef))
		sum := a.Have(
			"the tensor with rear taps is the sum of the terms over the assignments",
			"«backed» = "+
				"site_family_sum(field_ring(K), "+
				"    cone_assignments(C), "+
				"    λy:(num → num). site_product(field_ring(K), «group»(y), «rear»(y)))",
			By(At(ConeBackedTruncation, K, C, n, r)))
		sumCoeff := a.Have(
			"at the packing of t beside the rear taps of x the sum adds the terms of all the assignments",
			"«backed».coeff(«packed») = "+
				"module_sum(field_ring(K).add, "+
				"    field_ring(K).zero, "+
				"    cone_assignments(C), "+
				"    λy:(num → num). site_product(field_ring(K), «group»(y), «rear»(y)).coeff(«packed»))",
			sum.Rw(),
			By(
				At(SiteFamilySumDef,
					F,
					assignments,
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
						"λy:(num → num). site_product(field_ring(K), «group»(y), «rear»(y))")),
				site_tensor.SiteCoeffDef))
		onlyX := a.Have(
			"of which only x's is not zero, the assignments being finitely many",
			"«backed».coeff(«packed») = site_product(field_ring(K), «group»(x), «rear»(x)).coeff(«packed»)",
			By(
				context,
				At(ConeAssignmentsFinite, K, ν, C),
				sumCoeff,
				inA,
				termValues,
				finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(ring)).At(
					assignments,
					x,
					a.TermAs[Fun[Fun[Nat, Nat], A]](
						"λy:(num → num). site_product(field_ring(K), «group»(y), «rear»(y)).coeff(«packed»)"))))
		truncatedIn := a.Have(
			"the coefficient of the truncated body at x lies in K",
			"«truncated»(x).coeff(t) ∈ K.carrier",
			By(onLegs.At(x), inA, site_tensor.OnCoeffIn.Read(ring)))
		value := a.Have(
			"so the sum reads there the coefficient at t of the truncated body at x, times one",
			"«backed».coeff(«packed») = «truncated»(x).coeff(t)",
			ByArith(isField, onlyX, productCoeff.At(x), inA, rearOne, truncatedIn))
		tapForm := a.Have(
			"and that pair of labels is the tap of x and t",
			"«tap»(x, t) = «packed»",
			Simp(Fwd(functions.OverrideOnDef)),
			BySets())
		a.Show(
			"the coefficient at the tap of x and t",
			tapForm.Rw(),
			By(value))
	}),
})}

// ConeBackedOnSites — the tensor with rear taps of a truncation whose terms
// are nonzero tensors on the legs is a nonzero tensor on the sites of the
// legs, the rear points of the sectors and the origin. The sites are finitely
// many, the rear points of each sector being finite. Each term grouped at its
// sites is a tensor on the sites of the legs; the basis tensor of the rear
// taps is one on all the sites, since off them every rear tap is the empty
// pack; their products are tensors on the sites, and so is the sum over the
// finitely many assignments. At the tap of an assignment x₀ and a choice t₀
// of labels where the truncated term at x₀ is not zero, the sum reads that
// coefficient.
var ConeBackedOnSites = coneBackedOnSitesThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedOnSites",
	Key:  "prop_33e9f80fd198087",
	Reading: "The tensor with rear taps of a truncation whose terms are nonzero tensors on the legs " +
		"is a nonzero tensor on the sites of the legs, the rear points of the sectors and the origin.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀n:num. ∀r:real.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ " +
				"    site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncated»(x)) ∧ " +
				"    site_nonzero(field_ring(K), «truncated»(x))",
		},
		Conclusion: "site_tensor_on(field_ring(K), «sites», «backed») ∧ " +
			"site_nonzero(field_ring(K), «backed»)",
		Abbrev: Abbrev{
			{Name: "truncated", Text: "λx:(num → num). site_truncate(field_ring(K), n, C.body(x))"},
			{Name: "sites", Text: "{C.site(j) | j | j < C.legs} ∪ " +
				"{v:num → real | ∃i:num. i < C.arity ∧ v ∈ sector_rear_points(C.sector(i), r)} ∪ " +
				"{λk:num. &0}"},
			{Name: "backed", Text: "cone_backed(K, cone_truncate(K, n, C), r)"},
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}"},
			{Name: "group", Text: "λx:(num → num). site_group(field_ring(K), «truncated»(x), C.site)"},
			{Name: "rear", Text: "λx:(num → num). site_word(field_ring(K), «word», cone_rear_word(C, r, x))"},
			{Name: "tap", Text: "λx:(num → num). λt:(num → num → num). λs:(num → real). " +
				"    label_pair(label_pack(λi:num. COND(C.site(i) = s, t(i), λk:num. 0)), " +
				"        cone_rear_word(C, r, x, s))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		n *Expr[Nat],
		r *Expr[Real],
		isField field.FieldFact[on.K],
		context, terms Fact,
	) {
		ring := field.RingOn.Read(isField)
		assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")

		// The assignments and the sites.
		counted := a.Conjuncts(
			a.Have(
				"there are finitely many assignments, and at least one",
				"finite(cone_assignments(C)) ∧ cone_assignments(C) ≠ ∅",
				By(context, At(ConeAssignmentsFinite, K, ν, C))),
			"finitely many",
			"at least one")
		finitelyMany, nonempty := counted[0], counted[1]
		x0, inA := a.ObtainAs[Fun[Nat, Nat]](
			"an assignment x₀",
			"∃x:(num → num). x ∈ cone_assignments(C)",
			BySets(nonempty),
			Named("x₀"))
		legSites := a.Have(
			"the legs have finitely many sites",
			"finite({C.site(j) | j | j < C.legs})",
			By(
				At(set_image.SimpleImageGen,
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"),
					a.TermAs[Fun[Nat, Bool]]("λj:num. j < C.legs")),
				At(finite_set.FiniteImage,
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"),
					a.TermAs[Set[Nat]]("{j:num | j < C.legs}")),
				num_segment.FiniteBelowStrict))
		rearUnion := a.Have(
			"the rear points of the sectors are the union of the rear points of each",
			"{v:num → real | ∃i:num. i < C.arity ∧ v ∈ sector_rear_points(C.sector(i), r)} = "+
				"⋃image(λi:num. sector_rear_points(C.sector(i), r), {i:num | i < C.arity})",
			Simp(Fwd(set_image.UnionsImage)),
			BySets())
		eachRear := a.Have(
			"each sector has finitely many rear points",
			Statement{
				Binders: "∀t:set(num → real).",
				Hypotheses: []string{
					"t ∈ image(λi:num. sector_rear_points(C.sector(i), r), {i:num | i < C.arity})",
				},
				Conclusion: "finite(t)",
			},
			Simp(Fwd(set_image.ForallInImage)),
			By(SectorRearPointsFinite))
		rearSites := a.Have(
			"so the rear points of the sectors are finitely many",
			"finite({v:num → real | ∃i:num. i < C.arity ∧ v ∈ sector_rear_points(C.sector(i), r)})",
			By(
				rearUnion,
				eachRear,
				finite_set.FiniteUnions,
				At(finite_set.FiniteImage,
					a.TermAs[Fun[Nat, Set[Fun[Nat, Real]]]]("λi:num. sector_rear_points(C.sector(i), r)"),
					a.TermAs[Set[Nat]]("{i:num | i < C.arity}")),
				num_segment.FiniteBelowStrict))
		finiteSites := a.Have(
			"the sites are finitely many",
			"finite(«sites»)",
			By(legSites, rearSites, finite_set.FiniteUnion, finite_set.FiniteSing))

		// The factors and the terms are tensors on the sites.
		legsInSites := a.Have(
			"the sites of the legs are sites",
			"image(C.site, {j:num | j < C.legs}) ⊆ «sites»",
			BySets(set_image.ImageSubsetIff))
		groupOn := a.Have(
			"each truncated term grouped at its sites is a tensor on the sites",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_tensor_on(field_ring(K), «sites», «group»(x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]()
				inAx := b.Assume()
				b.Show(
					"it is one on the sites of the legs",
					By(
						finiteSites,
						terms.At(x),
						inAx,
						legsInSites,
						index_placement.GroupOn.Read(ring).At(
							b.TermAs[Set[Nat]]("{j:num | j < C.legs}"),
							b.TermAs[SiteTensor[A, Nat]]("«truncated»(x)"),
							b.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site")),
						site_tensor.OnMono))
			}))
		offWord := a.Have(
			"off the sites no variable has a rear tap, so every rear word is the empty pack",
			"∀d:(num → real). ∀y:(num → num). d ∉ «sites» ⇒ cone_rear_word(C, r, y, d) = λk:num. 0",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]()
				b.FixAs[Fun[Nat, Nat]]()
				off := b.Assume()
				noTap := b.Have(
					"d is a rear point of no sector",
					"∀i:num. ¬(i < C.arity ∧ d ∈ sector_rear_points(C.sector(i), r))",
					BySets(off))
				empty := b.Have(
					"so each variable packs the empty label",
					"(λi:num. "+
						"    COND(i < C.arity ∧ d ∈ sector_rear_points(C.sector(i), r), "+
						"        number_label(y(i)), "+
						"        λk:num. 0)) = "+
						"(λi:num. λk:num. 0)",
					Derive(func(c *Argument) {
						c.Do(Funext())
						i := c.FixAs[Nat]("i")
						c.FixAs[Nat]("k")
						c.Show(
							"no tap at i",
							By(noTap.At(i)))
					}))
				b.Show(
					"and the pack of empty labels is empty",
					Simp(Fwd(ConeRearWordDef)),
					By(empty, index_placement.LabelPackZero))
			}))
		wordOff := a.Have(
			"so off the sites the rear words form the one label λk. 0",
			"∀d:(num → real). d ∉ «sites» ⇒ «word»(d) = {λk:num. 0}",
			Derive(func(b *Argument) {
				d := b.FixAs[Fun[Nat, Real]]()
				off := b.Assume()
				each := b.Have(
					"every rear word there is the empty pack",
					"∀y:(num → num). cone_rear_word(C, r, y, d) = λk:num. 0",
					By(offWord.At(d), off))
				b.Show(
					"and there is an assignment",
					BySets(each, inA))
			}))
		wordFinite := a.Have(
			"at each site the rear words of the finitely many assignments are finitely many",
			"∀d:(num → real). finite(«word»(d))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]()
				reading := b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λy:(num → num). cone_rear_word(C, r, y, d)")
				b.Show(
					"the image of the assignments",
					By(
						finitelyMany,
						At(set_image.SimpleImage, reading, assignments),
						At(finite_set.FiniteImage, reading, assignments)))
			}))
		rearChoice := a.Have(
			"the rear taps of an assignment are a choice of the rear words on the sites",
			Statement{
				Binders: "∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "cone_rear_word(C, r, x) ∈ " +
					"indexed_functions(«sites», λs:(num → real). λk:num. 0, «word»)",
			},
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]()
				inAx := b.Assume()
				eachSite := b.Have(
					"at each site its rear word is one of the rear words there",
					"∀i:(num → real). cone_rear_word(C, r, x, i) ∈ «word»(i)",
					BySets(inAx))
				b.Show(
					"and off the sites it is the empty pack",
					BySets(offWord, eachSite))
			}))
		rearOn := a.Have(
			"the basis tensor of an assignment's rear taps is a tensor on the sites",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_tensor_on(field_ring(K), «sites», «rear»(x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]()
				inAx := b.Assume()
				b.Show(
					"its labels are the rear words, and its one nonzero coefficient, one, sits at a choice of them",
					Simp(
						Fwd(site_tensor.SiteTensorOnDef),
						Fwd(SiteWordDef),
						Fwd(site_tensor.SiteLabelsDef),
						Fwd(site_tensor.SiteCoeffDef)),
					By(
						finiteSites,
						rearChoice.At(x),
						wordFinite,
						wordOff,
						inAx,
						comm_ring.OneIn.Read(ring),
						comm_ring.ZeroIn.Read(ring)))
			}))
		termOn := a.Have(
			"so each term times its rear taps is a tensor on the sites",
			Statement{
				Binders: "∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "site_tensor_on(field_ring(K), " +
					"    «sites», " +
					"    site_product(field_ring(K), «group»(x), «rear»(x)))",
			},
			By(groupOn, rearOn, site_tensor.ProductOn.Read(ring)))
		sum := a.Have(
			"the tensor with rear taps is the sum of these over the assignments",
			"«backed» = "+
				"site_family_sum(field_ring(K), "+
				"    cone_assignments(C), "+
				"    λx:(num → num). site_product(field_ring(K), «group»(x), «rear»(x)))",
			By(At(ConeBackedTruncation, K, C, n, r)))
		backedOn := a.Have(
			"so it is a tensor on the sites",
			"site_tensor_on(field_ring(K), «sites», «backed»)",
			By(
				sum,
				finitelyMany,
				nonempty,
				termOn,
				Read(SiteFamilySumOn, ring).At(
					a.TermAs[Set[Fun[Nat, Real]]]("«sites»"),
					assignments,
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
						"λx:(num → num). site_product(field_ring(K), «group»(x), «rear»(x))"))))

		// A coefficient the tensor reads from the truncated body at x₀ alone.
		t0, nonzeroAt := a.ObtainAs[Fun[Nat, Fun[Nat, Nat]]](
			"the truncated term at x₀ has a nonzero coefficient",
			"∃t:(num → num → num). «truncated»(x₀).coeff(t) ≠ K.zero",
			By(terms.At(x0), inA, site_tensor.SiteNonzeroDef, field.FieldRingDef, module_record.RingZeroDef),
			Named("t₀"))
		value := a.Have(
			"at the tap of x₀ and t₀ the tensor with rear taps reads that coefficient",
			"«backed».coeff(«tap»(x₀, t₀)) = «truncated»(x₀).coeff(t₀)",
			By(isField, context, inA, nonzeroAt, At(ConeBackedTapCoefficient, K, ν, C, r, n, x0, t0)))
		a.Show(
			"a tensor on the sites, not zero at that tap",
			By(
				backedOn,
				value,
				nonzeroAt,
				site_tensor.SiteNonzeroDef,
				field.FieldRingDef,
				module_record.RingZeroDef))
	}),
})}

// ConeBackedValueMonotone — between two levels, the lower one keeping the
// truncated terms nonzero, the value of the truncation at a radius does not
// decrease with the level. Below and above the level from which the context
// makes its truncated terms tensors on the legs, every truncated term is one;
// a nonzero coefficient at the lower level is kept at the higher. So at both
// levels the tensor with rear taps is a nonzero tensor on the sites, a finite
// nonempty set of the plane, and the one at the lower level is the one at the
// higher level cut down to its labels, an integral restriction of it, where
// the functional does not increase; the two values subtract the same rear
// reference.
var ConeBackedValueMonotone = coneBackedValueMonotoneThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedValueMonotone",
	Key:  "prop_c2cd547811d1a9a8",
	Reading: "The values of the truncations of a context at a radius do not " +
		"decrease with the level, from a level at which the truncated terms are nonzero.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀n m:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"n ≤ m",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(n, x))",
		},
		Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, C), r) ≤ " +
			"cone_backed_value(K, p, cone_truncate(K, m, C), r)",
		Abbrev: Abbrev{
			{Name: "truncated", Text: "λk:num. λx:(num → num). site_truncate(field_ring(K), k, C.body(x))"},
			{Name: "sites", Text: "{C.site(j) | j | j < C.legs} ∪ " +
				"{v:num → real | ∃i:num. i < C.arity ∧ v ∈ sector_rear_points(C.sector(i), r)} ∪ " +
				"{λk:num. &0}"},
			{Name: "backed", Text: "λk:num. cone_backed(K, cone_truncate(K, k, C), r)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		n, m *Expr[Nat],
		r *Expr[Real],
		functional, context, lower, nonzeroN Fact,
	) {
		F := a.TermAs[RingOps[A]]("field_ring(K)")
		legs := a.TermAs[Set[Nat]]("{j:num | j < C.legs}")
		parts := a.Conjuncts(
			a.Unfolded(context, ConeContextOnDef),
			"each variable has a finite nonempty alphabet and a sector of positive length",
			"the legs stand in the plane",
			"the body has one format",
			"an infinite leg is a leg",
			"from some level on the truncated terms are nonzero tensors on the legs",
			"there are separating taps",
			"the coefficients decay along the infinite legs")
		onLegs := a.Have(
			"at every level the truncated terms are tensors on the legs",
			Statement{
				Binders: "∀k:num. ∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncated»(k, x))",
			},
			By(context, ConeTruncateOnLegs))
		nonzeroM := a.Have(
			"a nonzero truncated term at n stays nonzero at m",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(m, x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]()
				inA := b.Assume()
				body := b.TermAs[SiteTensor[A, Nat]]("C.body(x)")
				t, nonzeroAt := b.ObtainAs[Fun[Nat, Fun[Nat, Nat]]](
					"the truncated term at n has a nonzero coefficient t",
					"∃t:(num → num → num). «truncated»(n, x).coeff(t) ≠ field_ring(K).zero",
					By(nonzeroN.At(x), inA, site_tensor.SiteNonzeroDef),
					Named("t"))
				onLabels := b.Have(
					"t reads the labels of the truncated term at n",
					"∀j:num. t(j) ∈ «truncated»(n, x).labels(j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]()
						c.Show(
							"a nonzero coefficient of a tensor on the legs sits on its labels",
							By(
								nonzeroAt,
								onLegs.At(n, x),
								inA,
								At(site_tensor.NonzeroAtLabels,
									F,
									legs,
									c.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)"),
									t,
									j)))
					}))
				kept := b.Have(
					"so the truncation at m keeps that coefficient",
					"«truncated»(n, x).coeff(t) = «truncated»(m, x).coeff(t)",
					By(onLabels, lower, At(SiteTruncateCut, F, n, m, body)))
				b.Show(
					"a nonzero coefficient at m",
					By(nonzeroAt, kept, site_tensor.SiteNonzeroDef))
			}))
		unit := a.Conjuncts(
			a.Have(
				"K is a field and ν vanishes at one",
				"field_on(K) ∧ ν(K.one) = &0",
				By(functional, At(TensorFunctionalUnitValue, K, ν, p))),
			"K is a field",
			"ν vanishes at one")
		isField := unit[0]
		integralOne := a.Have(
			"so one is integral",
			"ν(K.one) ≤ &0",
			ByArith(unit[1]))
		atN := a.Conjuncts(
			a.Have(
				"at n the tensor with rear taps is a nonzero tensor on the sites",
				"site_tensor_on(field_ring(K), «sites», «backed»(n)) ∧ site_nonzero(field_ring(K), «backed»(n))",
				By(isField, context, onLegs, nonzeroN, At(ConeBackedOnSites, K, ν, C, n, r))),
			"a tensor on the sites",
			"not zero")
		atM := a.Conjuncts(
			a.Have(
				"and so is it at m",
				"site_tensor_on(field_ring(K), «sites», «backed»(m)) ∧ site_nonzero(field_ring(K), «backed»(m))",
				By(isField, context, onLegs, nonzeroM, At(ConeBackedOnSites, K, ν, C, m, r))),
			"a tensor on the sites",
			"not zero")
		cut := a.Conjuncts(
			a.Have(
				"the one at n is the one at m cut down to its labels",
				"(∀s:(num → real). «backed»(n).labels(s) ⊆ «backed»(m).labels(s)) ∧ "+
					"(∀y:((num → real) → num → num). "+
					"    (∀s:(num → real). y(s) ∈ «backed»(n).labels(s)) ⇒ "+
					"    «backed»(n).coeff(y) = «backed»(m).coeff(y))",
				By(lower, parts[2], At(ConeBackedCut, K, C, n, m, r))),
			"its labels are among those at m",
			"and it agrees with the one at m on them")
		restriction := a.Have(
			"so it is an integral restriction of the one at m",
			"simultaneous_restriction(K, ν, «sites», {0}, λe:num. «backed»(n), λe:num. «backed»(m))",
			By(
				isField,
				integralOne,
				atN[0],
				atM[0],
				cut[0],
				cut[1],
				At(SimultaneousRestrictionSublabels,
					K,
					ν,
					a.TermAs[Set[Fun[Nat, Real]]]("«sites»"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backed»(n)"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backed»(m)"))))
		rearPlane := a.Have(
			"a rear point lies in the rear cone of its sector, in the plane",
			"∀I:prod(real, real). ∀v:(num → real). v ∈ sector_rear_points(I, r) ⇒ v ∈ vec_plane",
			Simp(Fwd(SectorRearPointsDef), Fwd(SectorRearSideDef), Fwd(SectorRearConeDef)),
			BySets())
		origin := a.Have(
			"the origin lies in the plane",
			"(λk:num. &0) ∈ vec_plane",
			ByArith(euclidean.VecPlaneDef, vec_space.VecDef))
		legSites := a.Have(
			"the sites of the legs lie in the plane",
			"{C.site(j) | j | j < C.legs} ⊆ vec_plane",
			BySets(parts[1]))
		rearSites := a.Have(
			"and so do the rear points of the sectors",
			"{v:num → real | ∃i:num. i < C.arity ∧ v ∈ sector_rear_points(C.sector(i), r)} ⊆ vec_plane",
			BySets(rearPlane))
		inPlane := a.Have(
			"so the sites lie in the plane",
			"«sites» ⊆ vec_plane",
			BySets(legSites, rearSites, origin))
		notEmpty := a.Have(
			"and the origin is one of them",
			"«sites» ≠ ∅",
			BySets())
		clauses := a.Conjuncts(
			a.Unfolded(functional, TensorFunctionalDef),
			"K is a field",
			"ν adds on products of nonzero elements and is ultrametric",
			"p is ν on scalars",
			"p adds on products, falls under integral restrictions and is a soft maximum on direct sums")
		monotone := a.Have(
			"p does not increase under an integral restriction of "+
				"nonzero tensors on a finite nonempty set of the plane",
			"p(«backed»(n)) ≤ p(«backed»(m))",
			By(
				clauses[3].At(
					a.TermAs[Set[Fun[Nat, Real]]]("«sites»"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backed»(n)"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backed»(m)")),
				inPlane,
				notEmpty,
				atN[0],
				atN[1],
				atM[0],
				atM[1],
				restriction))
		a.Show(
			"so the value at n is at most the value at m",
			ByArith(
				At(ConeBackedValueTruncation, K, p, C, n, r),
				At(ConeBackedValueTruncation, K, p, C, m, r),
				monotone))
	}),
})}
