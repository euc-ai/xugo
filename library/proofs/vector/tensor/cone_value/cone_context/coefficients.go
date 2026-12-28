// coefficients.go — the body of a context and its coefficients: on the legs it is a tensor where
// its legs have finitely many labels, and past the legs it has the empty label alone; a nonzero
// coefficient is one of a truncation, lies in the field and carries the label of zero off the legs;
// a coefficient read past a leg is one at the labels cut back to the legs; and the bodies read
// along a map of an index set share these facts.

package cone_context

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeCoeffAtTruncation — a nonzero coefficient of the body of a context at an assignment is the
// coefficient of a truncation of the body. On each infinite leg the choice of labels carries the
// label of a number, and the infinite legs are among the finitely many legs, so one level m bounds
// those numbers; the truncation at m keeps every label of a number below m, so it keeps the
// coefficient.
var ConeCoeffAtTruncation = coneCoeffAtTruncationThm{family.Add(registry.ProofEntry{
	Name: "ConeCoeffAtTruncation",
	Key:  "prop_133e3f6c309bcdb2",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀x:(num → num). " +
			"∀y:(num → num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"x ∈ cone_assignments(C)",
			"C.body(x).coeff(y) ≠ K.zero",
		},
		Conclusion: "∃m:num. «truncated»(m, x).coeff(y) = C.body(x).coeff(y)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		bounded := ctx.Lemma("∀f:(num → num). ∀L:num. ∃n:num. ∀j:num. j < L ⇒ f(j) < n",
			func(a *Argument, f *Arrow[Nat, Nat], L *Expr[Nat]) {
				a.Induct(L)
				a.Base(
					"no number lies below zero",
					ByArith())
				a.Step(
					"a bound n of the values below L, raised past f(L), bounds the values below L + 1",
					func(b *Argument, previous Fact) {
						_, below := b.UnpackAs[Nat](previous, "n")
						b.Take(b.TermAs[Nat]("n + f(L) + 1"))
						j := b.FixAs[Nat]()
						b.Cases(b.TermAs[Bool]("j < L"))
						b.When(
							"below L, f(j) lies below n",
							func(c *Argument, earlier Fact) {
								c.Show(
									"n bounds f(j)",
									ByArith(below.At(j), earlier))
							})
						b.Otherwise(
							"otherwise j is L itself",
							func(c *Argument, notEarlier Fact) {
								c.Show(
									"f(L) lies below f(L) + 1",
									ByArith(notEarlier))
							})
					})
			})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			context Fact,
			x *Arrow[Nat, Nat],
			assignment Fact,
			y *Arrow2[Nat, Nat, Nat],
			nonzero Fact,
		) {
			_, _, decay := a.Unpack2(ConeDecay.Read(context), "e", "M")
			numbers := a.Have(
				"on each infinite leg i, y carries the label of the number y(i, 0)",
				"∀i:num. ¬finite(C.body(x).labels(i)) ⇒ y(i) = number_label(y(i, 0))",
				By(Read(ConeDecaysBound, decay).At(x, y), assignment, nonzero))
			m, below := a.ObtainAs[Nat](
				"some m bounds the numbers y(i, 0) of the legs",
				"∃m:num. ∀i:num. i < C.legs ⇒ y(i, 0) < m",
				By(At(bounded, a.TermAs[Fun[Nat, Nat]]("λi:num. y(i, 0)"), a.TermAs[Nat]("C.legs"))))
			kept := a.Have(
				"each infinite leg is a leg, where y carries the label of a number below m",
				"∀i:num. ¬finite(C.body(x).labels(i)) ⇒ y(i) ∈ number_labels(m)",
				Derive(func(b *Argument) {
					leg := b.FixAs[Nat]("i")
					infinite := b.Assume()
					index := b.Have(
						"the number y(i, 0) lies below m",
						"y(i, 0) < m",
						ByArith(ConeInfiniteLegs.Read(context).At(x, leg), assignment, infinite, below.At(leg)))
					b.Show(
						"y carries the label of the number y(i, 0) on the leg i",
						By(numbers.At(leg), infinite, index))
				}))
			a.Take(m)
			a.Show(
				"so the truncation at m keeps the coefficient of the body at y",
				Simp(Fwd(tensor_family.SiteTruncateDef), Fwd(site_tensor.SiteCoeffDef), Fwd(kept)),
				Refl())
		})
	}),
})}

// ConeCoeffOffLegs — at an assignment, a choice of labels at which the body of a context has a
// nonzero coefficient carries the label of zero at every number j that is no leg: a truncation of
// the body keeps the coefficient (ConeCoeffAtTruncation), and the truncation is a tensor on the
// legs, whose nonzero coefficients carry its labels, off the legs the one label of zero.
var ConeCoeffOffLegs = coneCoeffOffLegsThm{family.Add(registry.ProofEntry{
	Name: "ConeCoeffOffLegs",
	Key:  "prop_2c0720ad3fbdbc22",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀x:(num → num). " +
			"∀y:(num → num → num). " +
			"∀j:num.",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"x ∈ cone_assignments(C)",
			"C.body(x).coeff(y) ≠ K.zero",
			"¬(j < C.legs)",
		},
		Conclusion: "y(j) = (λk:num. 0)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		context Fact,
		x *Arrow[Nat, Nat],
		assignment Fact,
		y *Arrow2[Nat, Nat, Nat],
		nonzero Fact,
		j *Expr[Nat],
		off Fact,
	) {
		m, same := a.UnpackAs[Nat](
			GroupPremises(context, assignment, nonzero, At(ConeCoeffAtTruncation, K, ν, C, x, y)), "m")
		ring := a.TermAs[RingOps[A]]("field_ring(K)")
		legs := a.TermAs[Set[Nat]]("{i:num | i < C.legs}")
		truncated := a.TermAs[SiteTensor[A, Nat]]("«truncated»(m, x)")
		onLegs := GroupPremises(context, assignment, ConeTruncateOnLegs.At(K, ν, C, m, x))
		onLabel := a.Have(
			"y carries a label of the truncation on the leg j",
			"y(j) ∈ «truncated»(m, x).labels(j)",
			By(site_tensor.NonzeroAtLabels.At(ring, legs, truncated, y, j), onLegs, same, nonzero))
		a.Show(
			"the truncation is a tensor on the legs, whose one label off them is that of zero",
			BySets(onLabel, site_tensor.OnOutside.At(ring, legs, truncated, j), onLegs, off))
	}),
})}

// ConeCoeffInField — every coefficient of a term of a context at an
// assignment lies in K. A zero coefficient does; a nonzero one is the
// coefficient of a truncation of the body (ConeCoeffAtTruncation), which is a
// tensor over K on the legs, whose coefficients lie in K.
var ConeCoeffInField = coneCoeffInFieldThm{family.Add(registry.ProofEntry{
	Name: "ConeCoeffInField",
	Key:  "prop_1a27bbdb12e2ffe1",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀x:(num → num). " +
			"∀y:(num → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"x ∈ cone_assignments(C)",
		},
		Conclusion: "C.body(x).coeff(y) ∈ K.carrier",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		context ConeContextFact[on.K],
		x *Arrow[Nat, Nat],
		assignment Fact,
		y *Arrow2[Nat, Nat, Nat],
	) {
		ring := field.RingOn.Read(isField)
		a.Cases(a.TermAs[Bool]("C.body(x).coeff(y) = K.zero"))
		a.When(
			"the coefficient is zero",
			func(b *Argument, zero Fact) {
				b.Show(
					"zero lies in K",
					By(Normalized, zero, comm_ring.ZeroIn.Read(ring)))
			})
		a.Otherwise(
			"the coefficient is not zero",
			func(b *Argument, nonzero Fact) {
				m, same := b.UnpackAs[Nat](
					GroupPremises(context, assignment, nonzero, At(ConeCoeffAtTruncation, K, ν, C, x, y)), "m")
				onLegs := b.Have(
					"the truncation at m is a tensor over K on the legs",
					"site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncated»(m, x))",
					By(ConeTruncateOnLegs.Read(context).At(m, x), assignment))
				b.Show(
					"its coefficient at y lies in K, and it is the coefficient of the body",
					By(
						same,
						onLegs,
						site_tensor.OnCoeffIn.Read(ring).AsFact().At(
							b.TermAs[Set[Nat]]("{j:num | j < C.legs}"),
							b.TermAs[SiteTensor[A, Nat]]("«truncated»(m, x)"),
							y)))
			})
	}),
})}

// ConeCoeffShifted — reading the labels y from the leg c on, as the second factor of a product
// reads them past the c legs of the first, a coefficient of the body of a context at an assignment
// is its coefficient at the labels y gives the legs, where every label past them is the empty
// label, and zero where one is not: a nonzero coefficient carries the empty label off the legs
// (ConeCoeffOffLegs).
var ConeCoeffShifted = coneCoeffShiftedThm{family.Add(registry.ProofEntry{
	Name: "ConeCoeffShifted",
	Key:  "prop_75b94bf326bdf91d",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀x:(num → num). " +
			"∀y:(num → num → num). " +
			"∀c:num.",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"x ∈ cone_assignments(C)",
		},
		Conclusion: "C.body(x).coeff(λi:num. y(c + i)) = " +
			"COND(∀j:num. c + C.legs ≤ j ⇒ y(j) = (λk:num. 0), " +
			"    C.body(x).coeff(λi:num. COND(i < C.legs, y(c + i), λk:num. 0)), " +
			"    K.zero)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		x *Arrow[Nat, Nat],
		y *Arrow2[Nat, Nat, Nat],
		c *Expr[Nat],
		context ConeContextFact[on.K],
		assignment Fact,
	) {
		a.Cases(a.TermAs[Bool]("∀j:num. c + C.legs ≤ j ⇒ y(j) = (λk:num. 0)"))
		a.When(
			"every label past the legs is the empty label",
			func(b *Argument, empty Fact) {
				cut := b.Have(
					"so the labels read from c on are already cut at the legs",
					"(λi:num. COND(i < C.legs, y(c + i), λk:num. 0)) = (λi:num. y(c + i))",
					Funext(),
					Derive(func(d *Argument) {
						d.FixAs[Nat]("i")
						d.FixAs[Nat]()
						d.Cases(d.TermAs[Bool]("i < C.legs"))
						d.When(
							"on a leg",
							func(e *Argument, onLeg Fact) {
								e.Show(
									"both read y(c + i)",
									By(onLeg))
							})
						d.Otherwise(
							"past the legs",
							func(e *Argument, offLeg Fact) {
								e.Show(
									"y(c + i) is the empty label",
									ByArith(offLeg, empty.At(d.TermAs[Nat]("c + i"))))
							})
					}))
				b.Show(
					"so both sides are the coefficient at the cut labels",
					By(empty, cut))
			})
		a.Otherwise(
			"some label past the legs is not the empty label",
			func(b *Argument, notEmpty Fact) {
				_, far := b.ObtainAs[Nat](
					"a leg j past c + C.legs whose label is not empty",
					"∃j:num. c + C.legs ≤ j ∧ ¬(y(j) = (λk:num. 0))",
					By(notEmpty),
					Named("j"))
				back := b.Have(
					"j is the shifted leg j - c, which lies past the legs",
					"c + (j - c) = j ∧ ¬(j - c < C.legs)",
					ByArith(far))
				b.Show(
					"so the coefficient vanishes, as the guard does",
					By(
						notEmpty,
						far,
						back,
						context,
						assignment,
						ConeCoeffOffLegs.At(
							K, ν, C, x, b.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. y(c + i)"), b.TermAs[Nat]("j - c"))))
			})
	}),
})}

// ConeBodyOnLegs — at an assignment the body of a context whose legs have finitely many labels is a
// tensor on the legs: its truncation at the level 0 is one (ConeTruncateOnLegs), and truncating a
// tensor whose legs all have finitely many labels leaves it as it is (SiteTruncateFinite).
var ConeBodyOnLegs = coneBodyOnLegsThm{family.Add(registry.ProofEntry{
	Name: "ConeBodyOnLegs",
	Key:  "prop_c87a482efa15680",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀q:(num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"cone_finite_legs(C)",
			"q ∈ cone_assignments(C)",
		},
		Conclusion: "site_tensor_on(field_ring(K), {j:num | j < C.legs}, C.body(q))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		q *Arrow[Nat, Nat],
		context, finiteLegs, qIn Fact,
	) {
		zero := a.TermAs[Nat]("0")
		a.Show(
			"the body truncated at 0 is a tensor on the legs, and is the body",
			By(
				context,
				qIn,
				a.Unfolded(finiteLegs, ConeFiniteLegsDef),
				ConeTruncateOnLegs.At(K, ν, C, zero, q),
				tensor_family.SiteTruncateFinite.At(
					a.TermAs[RingOps[A]]("field_ring(K)"),
					zero,
					a.TermAs[SiteTensor[A, Nat]]("C.body(q)"))))
	}),
})}

// ConeBodyOffLegs — past the legs the body of a context has, at every assignment, the one label
// λk. 0. An index with infinitely many labels is a leg, so an index past the legs has finitely many
// and truncating leaves its labels as they are; and the truncation at the level 0 is a tensor on
// the legs (ConeTruncateOnLegs), with the one label λk. 0 past them.
var ConeBodyOffLegs = coneBodyOffLegsThm{family.Add(registry.ProofEntry{
	Name: "ConeBodyOffLegs",
	Key:  "prop_e5763b03543a5e6b",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀x:(num → num). ∀j:num.",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"x ∈ cone_assignments(C)",
			"¬(j < C.legs)",
		},
		Conclusion: "C.body(x).labels(j) = {λk:num. 0}",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		x *Arrow[Nat, Nat],
		j *Expr[Nat],
		context ConeContextFact[on.K],
		xIn, past Fact,
	) {
		finiteAt := a.Have(
			"an index with infinitely many labels is a leg, so j has finitely many",
			"finite(C.body(x).labels(j))",
			By(xIn, past, ConeInfiniteLegs.Read(context).At(x, j)))
		cut := a.Have(
			"the body truncated at the level 0, a tensor on the legs, has the one label λk. 0 at j",
			"«truncated»(0, x).labels(j) = {λk:num. 0}",
			By(
				context,
				xIn,
				past,
				ConeTruncateOnLegs.At(K, ν, C, a.TermAs[Nat]("0"), x),
				site_tensor.OnOutside))
		a.Show(
			"and truncating keeps the labels of an index with finitely many",
			By(finiteAt, cut, tensor_family.SiteTruncateDef, site_tensor.SiteLabelsDef))
	}),
})}

// ConeBodiesAlong — the bodies of a context C over a field, read along a map h of an index set P
// into its assignments, are a family fit for juxtaposition: they have one format, past the legs
// of C only the label of zero, coefficients in K, and a nonzero coefficient only at a choice of
// labels that is zero past the legs. Each is a law of the context at the assignment h(e)
// (ConeOneFormat, ConeBodyOffLegs, ConeCoeffInField, ConeCoeffOffLegs).
var ConeBodiesAlong = coneBodiesAlongThm{family.Add(registry.ProofEntry{
	Name: "ConeBodiesAlong",
	Key:  "prop_7af8cec067418e5a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀P:set(Z). ∀h:(Z → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"∀e:Z. e ∈ P ⇒ h(e) ∈ cone_assignments(C)",
		},
		Conclusion: "(∀d e:Z. d ∈ P ∧ e ∈ P ⇒ C.body(h(d)).labels = C.body(h(e)).labels) ∧ " +
			"(∀e:Z. ∀j:num. e ∈ P ∧ C.legs ≤ j ⇒ C.body(h(e)).labels(j) = {λk:num. 0}) ∧ " +
			"(∀e:Z. ∀y:(num → num → num). e ∈ P ⇒ C.body(h(e)).coeff(y) ∈ K.carrier) ∧ " +
			"(∀e:Z. ∀y:(num → num → num). ∀j:num. " +
			"    e ∈ P ∧ C.legs ≤ j ∧ C.body(h(e)).coeff(y) ≠ K.zero ⇒ y(j) = (λk:num. 0))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		P *Expr[Set[Z]],
		h *Arrow[Z, Fun[Nat, Nat]],
		isField field.FieldFact[on.K],
		context ConeContextFact[on.K],
		into Fact,
	) {
		format := a.Have(
			"the bodies read along h have one format",
			"∀d e:Z. d ∈ P ∧ e ∈ P ⇒ C.body(h(d)).labels = C.body(h(e)).labels",
			Derive(func(b *Argument) {
				d := b.FixAs[Z]("d")
				e := b.FixAs[Z]("e")
				both := b.Assume()
				b.Show(
					"both are bodies at assignments",
					By(
						both,
						into.At(d),
						into.At(e),
						ConeOneFormat.Read(context).At(
							b.TermAs[Fun[Nat, Nat]]("h(d)"), b.TermAs[Fun[Nat, Nat]]("h(e)"))))
			}))
		past := a.Have(
			"past the legs of C they have only the label of zero",
			"∀e:Z. ∀j:num. e ∈ P ∧ C.legs ≤ j ⇒ C.body(h(e)).labels(j) = {λk:num. 0}",
			Derive(func(b *Argument) {
				e := b.FixAs[Z]("e")
				j := b.FixAs[Nat]("j")
				given := b.Assume()
				b.Show(
					"j is no leg of C",
					ByArith(
						into.At(e),
						given,
						context,
						ConeBodyOffLegs.At(K, ν, C, b.TermAs[Fun[Nat, Nat]]("h(e)"), j)))
			}))
		inField := a.Have(
			"their coefficients lie in K",
			"∀e:Z. ∀y:(num → num → num). e ∈ P ⇒ C.body(h(e)).coeff(y) ∈ K.carrier",
			Derive(func(b *Argument) {
				e := b.FixAs[Z]("e")
				y := b.FixAs[Op[Nat]]("y")
				eIn := b.Assume()
				b.Show(
					"coefficients of a context's body",
					By(
						isField,
						context,
						eIn,
						into.At(e),
						ConeCoeffInField.At(K, ν, C, b.TermAs[Fun[Nat, Nat]]("h(e)"), y)))
			}))
		vanishes := a.Have(
			"and a nonzero coefficient stands at a choice of labels that is zero past the legs",
			Statement{
				Binders:    "∀e:Z. ∀y:(num → num → num). ∀j:num.",
				Hypotheses: []string{"e ∈ P", "C.legs ≤ j", "C.body(h(e)).coeff(y) ≠ K.zero"},
				Conclusion: "y(j) = (λk:num. 0)",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[Z]("e")
				y := b.FixAs[Op[Nat]]("y")
				j := b.FixAs[Nat]("j")
				given := b.Assume()
				off := b.Have(
					"j is no leg of C",
					"¬(j < C.legs)",
					ByArith(given))
				b.Show(
					"so y carries the label of zero there",
					By(
						given,
						off,
						into.At(e),
						context,
						ConeCoeffOffLegs.At(K, ν, C, b.TermAs[Fun[Nat, Nat]]("h(e)"), y, j)))
			}))
		a.Show(
			"so they are a family fit for juxtaposition",
			By(format, past, inField, vanishes))
	}),
})}
