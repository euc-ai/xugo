// product_modulus.go — a modulus for the comparison of two products of
// regular points: a polynomial whose value at t is the residue product along
// both lists is not zero and carries the first chart into the residue product
// of the first list times the first chart of the product along the second.

package curve_degree

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/datatypes/list"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductModulus — for regular points with rational residues along two lists,
// a polynomial q whose value at t is the residue product along both lists is
// a nonzero polynomial with q(t)·A₀ inside v·J₀, v the residue product along
// the first list and J₀ the first chart of the product along the second, and
// likewise a polynomial p with value the inverse residue product at inv(t) in
// the second charts: q(t) is v times the residue product along the second
// list, which carries A₀ into J₀, and neither product is zero.
var ProductModulus = productModulusThm{family.Add(registry.ProofEntry{
	Name: "ProductModulus",
	Key:  "prop_f18c022991c5be9a",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). " +
			"∀k A₀ A₁ A₀₁:set(A). " +
			"∀t:A. " +
			"∀N:(B → prod(set(A), set(A))). " +
			"∀c d:(B → A). " +
			"∀i j:list(B). " +
			"∀q p:(num → A).",
		Hypotheses: []string{
			"«wcDatum»",
			"∀b:B. list_member(b, list_append(i, j)) ⇒ «residuePoint»(b)",
			"polynomial_eval(L.add, L.zero, L.mul, L.one, q, t) = «residues»(list_append(i, j))",
			"polynomial_eval(L.add, L.zero, L.mul, L.one, p, L.inv(t)) = «inverseResidues»(list_append(i, j))",
		},
		Conclusion: "q ≠ polynomial_ring(«wcRing»(k)).zero ∧ " +
			"(∀z:A. " +
			"    z ∈ A₀ ⇒ " +
			"    L.mul(polynomial_eval(L.add, L.zero, L.mul, L.one, q, t), z) ∈ " +
			"    image(L.mul(«residues»(i)), fst(«pointProduct»(j)))) ∧ " +
			"p ≠ polynomial_ring(«wcRing»(k)).zero ∧ " +
			"(∀z:A. " +
			"    z ∈ A₁ ⇒ " +
			"    L.mul(polynomial_eval(L.add, L.zero, L.mul, L.one, p, L.inv(t)), z) ∈ " +
			"    image(L.mul(«inverseResidues»(i)), snd(«pointProduct»(j))))",
		Abbrev: Abbrev{
			// N(b) is a regular point at which t has the residue c(b) and inv(t) the residue d(b).
			{Name: "residuePoint", Text: "λb:B. " +
				"    «wdPoint»(N(b)) ∧ " +
				"    c(b) ∈ k ∧ " +
				"    d(b) ∈ k ∧ " +
				"    L.sub(t, c(b)) ∈ fst(N(b)) ∧ " +
				"    L.sub(L.inv(t), d(b)) ∈ snd(N(b))"},
			// The product of the points, and the two products of residue factors, along a list.
			{Name: "pointProduct", Text: "λw:list(B). list_monoid_product(«wdMul», (A₀, A₁), list_map(N, w))"},
			{Name: "residues", Text: "λw:list(B). " +
				"    list_fold(λb:B. λz:A. L.mul(L.mul(L.sub(t, c(b)), L.sub(L.one, L.mul(t, d(b)))), z), " +
				"        w, " +
				"        L.one)"},
			{Name: "inverseResidues", Text: "λw:list(B). " +
				"    list_fold(λb:B. λz:A. " +
				"            L.mul(L.mul(L.sub(L.inv(t), d(b)), L.sub(L.one, L.mul(L.inv(t), c(b)))), z), " +
				"        w, " +
				"        L.one)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		foldScale := ctx.Lemma(Statement{
			Binders:    "∀L:field_on(A). ∀g:(B → A). ∀l:list(B).",
			Hypotheses: []string{"∀b:B. list_member(b, l) ⇒ g(b) ∈ L.carrier"},
			Conclusion: "list_fold(λb:B. λz:A. L.mul(g(b), z), l, L.one) ∈ L.carrier ∧ " +
				"(∀y:A. " +
				"    y ∈ L.carrier ⇒ " +
				"    list_fold(λb:B. λz:A. L.mul(g(b), z), l, y) = " +
				"    L.mul(list_fold(λb:B. λz:A. L.mul(g(b), z), l, L.one), y))",
		}, func(a *Argument, L field.FieldFact[on.L], g *Expr[Fun[B, A]]) {
			a.Induct("l")
			a.Base(
				"the empty product is one, and folding nothing leaves y",
				Simp(Fwd(list.ListFoldDef)),
				Derive(func(b *Argument) {
					b.Assume()
					one := b.Have(
						"one lies in L",
						"L.one ∈ L.carrier",
						By(Read(comm_ring.OneIn, field.RingOn.Read(L))))
					unit := b.Have(
						"one times y is y",
						"∀y:A. y ∈ L.carrier ⇒ y = L.mul(L.one, y)",
						Derive(func(e *Argument) {
							e.FixAs[A]("y")
							inL := e.Assume()
							e.Show(
								"arithmetic in L",
								ByArith(L, inL, one))
						}))
					b.Show(
						"both",
						By(one, unit))
				}))
			a.Step(
				"one more factor multiplies both sides",
				func(b *Argument, ih Fact) {
					b.StepArgs("h", "l")
					members := b.Assume()
					tail := b.Conjuncts(
						b.Have(
							"along the tail",
							"list_fold(λb:B. λz:A. L.mul(g(b), z), l, L.one) ∈ L.carrier ∧ "+
								"(∀y:A. "+
								"    y ∈ L.carrier ⇒ "+
								"    list_fold(λb:B. λz:A. L.mul(g(b), z), l, y) = "+
								"    L.mul(list_fold(λb:B. λz:A. L.mul(g(b), z), l, L.one), y))",
							By(members, ih, list.ListMemberDef)),
						"the tail's product lies in L",
						"folding the tail from y multiplies by it")
					head := b.Have(
						"the head's factor lies in L",
						"g(h) ∈ L.carrier",
						By(members, list.ListMemberDef))
					product := b.TermAs[A]("list_fold(λb:B. λz:A. L.mul(g(b), z), l, L.one)")
					b.Show(
						"multiply in g(h)",
						Simp(Fwd(list.ListFoldDef)),
						Derive(func(e *Argument) {
							inL := e.Have(
								"the new product lies in L",
								"L.mul(g(h), list_fold(λb:B. λz:A. L.mul(g(b), z), l, L.one)) ∈ L.carrier",
								By(
									head,
									tail[0],
									field.FieldRingDef,
									At(Read(comm_ring.MulIn, field.RingOn.Read(L)), b.TermAs[A]("g(h)"), product)))
							scaled := e.Have(
								"folding from y multiplies by the new product",
								Statement{
									Binders:    "∀y:A.",
									Hypotheses: []string{"y ∈ L.carrier"},
									Conclusion: "L.mul(g(h), list_fold(λb:B. λz:A. L.mul(g(b), z), l, y)) = " +
										"L.mul(L.mul(g(h), list_fold(λb:B. λz:A. L.mul(g(b), z), l, L.one)), y)",
								},
								Derive(func(f *Argument) {
									y := f.FixAs[A]("y")
									yIn := f.Assume()
									folded := f.Have(
										"fold the tail from y",
										"list_fold(λb:B. λz:A. L.mul(g(b), z), l, y) = "+
											"L.mul(list_fold(λb:B. λz:A. L.mul(g(b), z), l, L.one), y)",
										By(yIn, tail[1].At(y)))
									f.Show(
										"regroup",
										By(
											yIn,
											head,
											tail[0],
											folded,
											At(
												Read(comm_monoid.AssocOn, comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))),
												b.TermAs[A]("g(h)"),
												product,
												y)))
								}))
							e.Show(
								"both",
								By(inL, scaled))
						}))
				})
		})
		modulus := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). ∀K S J:set(A). ∀y u v:A. ∀q:(num → A).",
			Hypotheses: []string{
				"S ⊆ L.carrier",
				"y ∈ L.carrier",
				"u ∈ L.carrier",
				"v ∈ L.carrier",
				"u ≠ L.zero",
				"v ≠ L.zero",
				"∀z:A. z ∈ S ⇒ L.mul(v, z) ∈ J",
				"polynomial_eval(L.add, L.zero, L.mul, L.one, q, y) = L.mul(u, v)",
			},
			Conclusion: "q ≠ polynomial_ring(«wcRing»(K)).zero ∧ " +
				"(∀z:A. z ∈ S ⇒ L.mul(polynomial_eval(L.add, L.zero, L.mul, L.one, q, y), z) ∈ image(L.mul(u), J))",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			K, S, J *Expr[Set[A]],
			y, u, v *Expr[A],
			q *Expr[Fun[Nat, A]],
			given Fact,
		) {
			h := a.Conjuncts(
				given,
				"S lies in L",
				"y lies in L",
				"u lies in L",
				"v lies in L",
				"u is nonzero",
				"v is nonzero",
				"v carries S into J",
				"q takes the value u·v at y")
			nonzero := a.Have(
				"u·v is nonzero",
				"L.mul(u, v) ≠ L.zero",
				By(h[2], h[3], h[4], h[5], At(Read(field.MulEqZeroOn, L), u, v)))
			zeroValue := a.Have(
				"the zero polynomial is zero at y",
				"polynomial_eval(L.add, L.zero, L.mul, L.one, polynomial_ring(«wcRing»(K)).zero, y) = L.zero",
				By(
					h[1],
					polynomial.PolynomialRingDef,
					module_record.RingZeroDef,
					module_record.RestrictRingDef,
					field.FieldRingDef,
					At(Read(polynomial_evaluation.EvalVecZero, field.RingOn.Read(L)), y)))
			notZero := a.Have(
				"q is not the zero polynomial, its value at y being nonzero",
				"q ≠ polynomial_ring(«wcRing»(K)).zero",
				By(Normalized, h[7], nonzero, zeroValue))
			scaled := a.Have(
				"q(y)·z is u times v·z, which lies in J",
				"∀z:A. z ∈ S ⇒ L.mul(polynomial_eval(L.add, L.zero, L.mul, L.one, q, y), z) ∈ image(L.mul(u), J)",
				Derive(func(e *Argument) {
					z := e.FixAs[A]("z")
					zIn := e.Assume()
					zL := e.Have(
						"z lies in L",
						"z ∈ L.carrier",
						BySets(zIn, h[0]))
					regroup := e.Have(
						"q(y)·z = u·(v·z)",
						"L.mul(polynomial_eval(L.add, L.zero, L.mul, L.one, q, y), z) = L.mul(u, L.mul(v, z))",
						By(
							h[7],
							h[2],
							h[3],
							zL,
							At(Read(comm_monoid.AssocOn, comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))), u, v, z)))
					e.Show(
						"so it lies in u·J",
						BySets(zIn, h[6], regroup))
				}))
			a.Show(
				"both",
				By(notZero, scaled))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			N *Expr[Fun[B, _LatticePair]],
			c, d *Expr[Fun[B, A]],
			i, j *Expr[list.List[B]],
			q, p *Expr[Fun[Nat, A]],
			curve, points, qValue, pValue Fact,
		) {
			datum := a.Simplified(
				GroupPremises(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
			structure := a.Simplified(
				GroupPremises(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
			inField := a.Have(
				"t and its inverse lie in L, k and both charts lie in L",
				"t ∈ L.carrier ∧ L.inv(t) ∈ L.carrier ∧ k ⊆ L.carrier ∧ A₀ ⊆ L.carrier ∧ A₁ ⊆ L.carrier",
				BySets(datum, structure))
			pointsOf := a.Have(
				"the points along i and along j have rational residues",
				"(∀b:B. list_member(b, i) ⇒ «residuePoint»(b)) ∧ (∀b:B. list_member(b, j) ⇒ «residuePoint»(b))",
				By(points, list.MemberAppend))
			regular := a.Have(
				"so they are regular points",
				"(∀b:B. list_member(b, i) ⇒ «wdPoint»(N(b))) ∧ (∀b:B. list_member(b, j) ⇒ «wdPoint»(N(b)))",
				By(pointsOf))
			alongI := a.Conjuncts(
				GroupPremises(curve, pointsOf, At(Read(PointProductResidues, L), k, A0, A1, A01, t, N, c, d, i)),
				"v lies in the first chart of the product along i",
				"so do its multiples by A₀",
				"v is nonzero",
				"v' lies in its second chart",
				"so do its multiples by A₁",
				"v' is nonzero",
				"v' is a power of inv(t)² times v")
			alongJ := a.Conjuncts(
				GroupPremises(curve, pointsOf, At(Read(PointProductResidues, L), k, A0, A1, A01, t, N, c, d, j)),
				"the residue product along j lies in the first chart of the product along j",
				"so do its multiples by A₀",
				"it is nonzero",
				"the inverse residue product along j lies in its second chart",
				"so do its multiples by A₁",
				"it is nonzero",
				"it is a power of inv(t)² times the first")
			chartsI := a.Conjuncts(
				GroupPremises(curve, regular, At(Read(PointProductInvertible, L), k, A0, A1, A01, t, N, i)),
				"the product along i is invertible",
				"its first chart lies in A₀",
				"its second chart lies in A₁",
				"its degree")
			chartsJ := a.Conjuncts(
				GroupPremises(curve, regular, At(Read(PointProductInvertible, L), k, A0, A1, A01, t, N, j)),
				"the product along j is invertible",
				"its first chart lies in A₀",
				"its second chart lies in A₁",
				"its degree")
			inL := a.Have(
				"the residue products lie in L",
				"«residues»(i) ∈ L.carrier ∧ "+
					"«inverseResidues»(i) ∈ L.carrier ∧ "+
					"«residues»(j) ∈ L.carrier ∧ "+
					"«inverseResidues»(j) ∈ L.carrier",
				BySets(
					alongI[0],
					alongI[3],
					chartsI[1],
					chartsI[2],
					alongJ[0],
					alongJ[3],
					chartsJ[1],
					chartsJ[2],
					inField))
			factorsInL := a.Have(
				"the factors along i, j lie in L",
				Statement{
					Binders: "∀b:B.",
					Hypotheses: []string{
						"list_member(b, list_append(i, j))",
					},
					Conclusion: "L.mul(L.sub(t, c(b)), L.sub(L.one, L.mul(t, d(b)))) ∈ L.carrier ∧ " +
						"L.mul(L.sub(L.inv(t), d(b)), L.sub(L.one, L.mul(L.inv(t), c(b)))) ∈ L.carrier",
				},
				Derive(func(b *Argument) {
					label := b.FixAs[B]("b")
					in := b.Assume()
					residuesIn := b.Have(
						"the residues at b lie in L",
						"c(b) ∈ L.carrier ∧ d(b) ∈ L.carrier",
						BySets(in, points, inField))
					LL := b.TermAs[field.FieldOps[A]]("L")
					b.Show(
						"L is closed under its operations",
						By(
							inField,
							residuesIn,
							field.FieldRingDef,
							comm_ring.SubIn.Read(field.RingOn.Read(L)),
							comm_ring.MulIn.Read(field.RingOn.Read(L)),
							comm_ring.OneIn.Read(field.RingOn.Read(L))))
					_, _ = label, LL
				}))
			appended := a.Have(
				"the residue products along i then j are those along i times those along j",
				"«residues»(list_append(i, j)) = L.mul(«residues»(i), «residues»(j)) ∧ "+
					"«inverseResidues»(list_append(i, j)) = L.mul(«inverseResidues»(i), «inverseResidues»(j))",
				Derive(func(b *Argument) {
					first := b.Conjuncts(
						GroupPremises(
							b.Have(
								"the first factors along i lie in L",
								"∀b:B. list_member(b, i) ⇒ L.mul(L.sub(t, c(b)), L.sub(L.one, L.mul(t, d(b)))) ∈ L.carrier",
								By(factorsInL, list.MemberAppend)),
							At(
								Read(foldScale, L),
								b.TermAs[Fun[B, A]]("λb:B. L.mul(L.sub(t, c(b)), L.sub(L.one, L.mul(t, d(b))))"),
								i)),
						"the product lies in L",
						"folding from y multiplies by it")
					second := b.Conjuncts(
						GroupPremises(
							b.Have(
								"the second factors along i lie in L",
								Statement{
									Binders: "∀b:B.",
									Hypotheses: []string{
										"list_member(b, i)",
									},
									Conclusion: "L.mul(L.sub(L.inv(t), d(b)), L.sub(L.one, L.mul(L.inv(t), c(b)))) ∈ L.carrier",
								},
								By(factorsInL, list.MemberAppend)),
							At(
								Read(foldScale, L),
								b.TermAs[Fun[B, A]]("λb:B. L.mul(L.sub(L.inv(t), d(b)), L.sub(L.one, L.mul(L.inv(t), c(b))))"),
								i)),
						"the product lies in L",
						"folding from y multiplies by it")
					b.Show(
						"fold along i from the product along j",
						By(
							inL,
							list.FoldAppend,
							first[1].At(b.TermAs[A]("«residues»(j)")),
							second[1].At(b.TermAs[A]("«inverseResidues»(j)"))))
				}))
			firstChart := a.Have(
				"the modulus in t is admissible for the first charts",
				"q ≠ polynomial_ring(«wcRing»(k)).zero ∧ "+
					"(∀z:A. "+
					"    z ∈ A₀ ⇒ "+
					"    L.mul(polynomial_eval(L.add, L.zero, L.mul, L.one, q, t), z) ∈ "+
					"    image(L.mul(«residues»(i)), fst(«pointProduct»(j))))",
				By(
					inField,
					inL,
					alongI[2],
					alongJ[0],
					alongJ[1],
					alongJ[2],
					appended,
					qValue,
					At(
						Read(modulus, L),
						k,
						A0,
						a.TermAs[Set[A]]("fst(«pointProduct»(j))"),
						t,
						a.TermAs[A]("«residues»(i)"),
						a.TermAs[A]("«residues»(j)"),
						q)))
			secondChart := a.Have(
				"the modulus in inv(t) is admissible for the second charts",
				"p ≠ polynomial_ring(«wcRing»(k)).zero ∧ "+
					"(∀z:A. "+
					"    z ∈ A₁ ⇒ "+
					"    L.mul(polynomial_eval(L.add, L.zero, L.mul, L.one, p, L.inv(t)), z) ∈ "+
					"    image(L.mul(«inverseResidues»(i)), snd(«pointProduct»(j))))",
				By(
					inField,
					inL,
					alongI[5],
					alongJ[3],
					alongJ[4],
					alongJ[5],
					appended,
					pValue,
					At(
						Read(modulus, L),
						k,
						A1,
						a.TermAs[Set[A]]("snd(«pointProduct»(j))"),
						a.TermAs[A]("L.inv(t)"),
						a.TermAs[A]("«inverseResidues»(i)"),
						a.TermAs[A]("«inverseResidues»(j)"),
						p)))
			a.Show(
				"both moduli",
				By(firstChart, secondChart))
		})
	}),
})}
