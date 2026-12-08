// hilbert90.go — Hilbert's Theorem 90: a cocycle of a finite group of
// automorphisms with values in the units is a coboundary; the twisted norms
// of a along an automorphism p, a · p(a) ⋯ pⁿ⁻¹(a), their laws, and their
// agreement for two maps that agree on S; and the cyclic case, an element
// whose norm over the group p generates is one being p(b)/b, with its
// corollary for a norm that is a root of unity.

package field_automorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// Hilbert90Cocycle — every multiplicative cocycle on a finite composition-closed
// set of automorphisms of M, over any base K, is a coboundary. Dedekind
// supplies a c whose weighted sum a of conjugates is nonzero. Applying p to a,
// the cocycle rule and reindexing by left translation give the eigen identity
// f(p) p(a) = a, so the inverse of a is a coboundary witness.
var Hilbert90Cocycle = hilbert90CocycleThm{family.Add(registry.ProofEntry{
	Name: "Hilbert90Cocycle",
	Key:  "prop_f0bb32a86cf41015",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "ring", Text: "field_ring(restrict_field(L, M))"},
			{Name: "weight", Text: "λx:A. λq:permutation(A). f(q) * permutation_map(q, x)"},
			{Name: "sumOver", Text: "λS:set(permutation(A)). λu:(permutation(A) → A). " +
				"    module_sum(L.add, L.zero, S, u)"},
		},
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀H:set(permutation(A)). ∀f:(permutation(A) → A).",
		Hypotheses: []string{
			"subfield(L, M)",
			"finite(H)",
			"H ⊆ field_automorphisms(L, K, M)",
			"∀p q:permutation(A). p ∈ H ∧ q ∈ H ⇒ p * q ∈ H",
			"∀p:permutation(A). p ∈ H ⇒ f(p) ∈ M ∧ f(p) ≠ L.zero",
			"∀p q:permutation(A). p ∈ H ∧ q ∈ H ⇒ f(p * q) = f(p) * permutation_map(p, f(q))",
		},
		Conclusion: "∃b:A. " +
			"    b ∈ M ∧ b ≠ L.zero ∧ (∀p:permutation(A). p ∈ H ⇒ f(p) = permutation_map(p, b) * L.inv(b))",
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		K, M *Expr[Set[A]],
		H *Expr[Set[Permutation[A]]],
		f *Arrow[Permutation[A], A],
		sub, finite, autos, closed, values, cocycle Fact,
	) {
		l := arg.TermAs[FieldOps[A]]("L")
		arg.Cases(arg.TermAs[Bool]("∃t:permutation(A). t ∈ H"))
		arg.When(
			"H contains an automorphism",
			func(b *Argument, inhabited Fact) {
				t, tIn := b.UnpackAs[Permutation[A]](inhabited, "t")
				coefficients := b.Have(
					"the cocycle coefficients belong to L",
					"∀q:permutation(A). q ∈ H ⇒ f(q) ∈ L.carrier",
					BySets(sub, values, field.SubfieldSubset.At(l, M)))
				c, chosen := b.ObtainAs[A](
					"choose c where the weighted sum is nonzero",
					"∃c:A. c ∈ M ∧ «sumOver»(H, «weight»(c)) ≠ L.zero",
					Derive(func(d *Argument) {
						nowhere := d.SupposeNot()
						vanishes := d.Have(
							"the combination would vanish throughout M",
							"∀x:A. x ∈ M ⇒ «sumOver»(H, «weight»(x)) = L.zero",
							By(nowhere))
						d.Show(
							"Dedekind would force the nonzero coefficient at t to vanish",
							By(
								sub,
								finite,
								autos,
								coefficients,
								vanishes,
								tIn,
								values.At(t),
								Dedekind.Read(L).At(K, M, H, f, t)))
					}))
				sum, sumDef := b.LetAs[A]("a", "«sumOver»(H, «weight»(c))")
				restricted := b.Have(
					"M carries the restricted field",
					"field_on(restrict_field(L, M))",
					By(sub, field.SubfieldFieldOn.Read(L).At(M)))
				maps := b.Have(
					"each member of H is a ring map on M",
					"∀q:permutation(A). q ∈ H ⇒ ring_homomorphism(«ring», «ring», permutation_map(q))",
					Derive(func(d *Argument) {
						q := d.FixAs[Permutation[A]]("q")
						qIn := d.Assume()
						automorphism := d.Have(
							"q is an automorphism of M",
							"q ∈ field_automorphisms(L, K, M)",
							BySets(autos, qIn))
						d.Show(
							"an automorphism is a ring map",
							By(sub, automorphism, AutomorphismRingHomomorphism.Read(L).At(K, M, q)))
					}))
				images := b.Have(
					"every conjugate of c belongs to M",
					"∀q:permutation(A). q ∈ H ⇒ permutation_map(q, c) ∈ M",
					Derive(func(d *Argument) {
						q := d.FixAs[Permutation[A]]("q")
						qIn := d.Assume()
						d.Show(
							"q is an automorphism of M, so it takes c into M",
							BySets(qIn, autos, chosen, AutomorphismMapsInto.At(l, K, M, q, c)))
					}))
				weights := b.Have(
					"the weighted conjugates lie in M",
					"∀q:permutation(A). q ∈ H ⇒ «weight»(c, q) ∈ M",
					Derive(func(d *Argument) {
						q := d.FixAs[Permutation[A]]("q")
						qIn := d.Assume()
						d.Show(
							"each weight is a product in the subfield",
							By(
								sub,
								qIn,
								values.At(q),
								images.At(q),
								field.SubfieldMul.At(l, M, d.TermAs[A]("f(q)"), d.TermAs[A]("permutation_map(q, c)"))))
					}))
				summands := b.TermAs[Fun[Permutation[A], A]]("«weight»(c)")
				sumIn := b.Have(
					"their sum belongs to M",
					"a ∈ M",
					By(
						Normalized,
						sumDef,
						finite,
						weights,
						finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(field.RingOn.Read(restricted))).At(
							H, summands)))
				eigen := b.Have(
					"the eigen identity: each f(p) times p(a) gives back a",
					"∀p:permutation(A). p ∈ H ⇒ f(p) * permutation_map(p, a) = a",
					Derive(func(d *Argument) {
						p := d.FixAs[Permutation[A]]("p")
						pIn := d.Assume()
						morphism := d.Have(
							"p is a ring map",
							"ring_homomorphism(«ring», «ring», permutation_map(p))",
							By(pIn, maps.At(p)))
						fp := d.TermAs[A]("f(p)")
						fpIn := d.Have(
							"the cocycle value lies in M",
							"f(p) ∈ M",
							By(pIn, values.At(p)))
						mapped := d.TermAs[Fun[Permutation[A], A]]("λq:permutation(A). permutation_map(p, «weight»(c, q))")
						mappedIn := d.Have(
							"the images of the summands lie in M",
							"∀q:permutation(A). q ∈ H ⇒ permutation_map(p, «weight»(c, q)) ∈ M",
							Derive(func(e *Argument) {
								q := e.FixAs[Permutation[A]]("q")
								qIn := e.Assume()
								e.Show(
									"p preserves the carrier",
									By(
										qIn,
										weights.At(q),
										ring_homomorphism.MapIn.Read(morphism).AsFact().At(e.TermAs[A]("«weight»(c, q)"))))
							}))
						each := d.Have(
							"the cocycle turns the scaled image into the translated summand",
							"∀q:permutation(A). q ∈ H ⇒ f(p) * permutation_map(p, «weight»(c, q)) = «weight»(c, p * q)",
							Derive(func(e *Argument) {
								q := e.FixAs[Permutation[A]]("q")
								qIn := e.Assume()
								fq := e.TermAs[A]("f(q)")
								qc := e.TermAs[A]("permutation_map(q, c)")
								product := e.Have(
									"p preserves the product defining the summand",
									"permutation_map(p, «weight»(c, q)) = "+
										"permutation_map(p, f(q)) * permutation_map(p, permutation_map(q, c))",
									By(qIn, values.At(q), images.At(q), ring_homomorphism.MapMul.Read(morphism).AsFact().At(fq, qc)))
								factors := e.Have(
									"both image factors lie in M",
									"permutation_map(p, f(q)) ∈ M ∧ permutation_map(p, permutation_map(q, c)) ∈ M",
									By(
										qIn,
										values.At(q),
										images.At(q),
										ring_homomorphism.MapIn.Read(morphism).AsFact().At(fq),
										ring_homomorphism.MapIn.Read(morphism).AsFact().At(qc)))
								regroup := e.Have(
									"group the first two factors into the cocycle coefficient",
									"f(p) * (permutation_map(p, f(q)) * permutation_map(p, permutation_map(q, c))) = "+
										"(f(p) * permutation_map(p, f(q))) * permutation_map(p, permutation_map(q, c))",
									ByArith(restricted, fpIn, factors))
								e.Show(
									"use the cocycle rule and the action of the composite",
									By(product, regroup, pIn, qIn, cocycle.At(p, q), symmetric_group.MapCompose.At(p, q, c)))
							}))
						scaled := d.TermAs[Fun[Permutation[A], A]](
							"λq:permutation(A). f(p) * permutation_map(p, «weight»(c, q))")
						translated := d.TermAs[Fun[Permutation[A], A]]("λq:permutation(A). «weight»(c, p * q)")
						d.Show(
							"apply p to the sum a, scale by f(p), and reindex",
							CalcEq(
								Leg(
									d.TermAs[A]("f(p) * «sumOver»(H, λq:permutation(A). permutation_map(p, «weight»(c, q)))"),
									"p is a ring map, so it carries the sum a to the sum of the images",
									By(sumDef, finite, weights, ring_homomorphism.MapSum.Read(morphism).At(H, summands))),
								Leg(
									d.TermAs[A]("«sumOver»(H, λq:permutation(A). f(p) * permutation_map(p, «weight»(c, q)))"),
									"f(p) distributes across the sum",
									By(
										finite,
										fpIn,
										mappedIn,
										ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(field.RingOn.Read(restricted))).AsFact().At(
											H, fp, mapped))),
								Leg(
									d.TermAs[A]("«sumOver»(H, λq:permutation(A). «weight»(c, p * q))"),
									"the two sums agree term by term",
									By(
										each,
										finite_sum.ModuleSumCongruence.At(
											d.TermAs[Op[A]]("L.add"), d.TermAs[A]("L.zero"), H, scaled, translated))),
								FinalLeg(
									"left translation by p permutes H, so the translated summands sum to a",
									By(
										sumDef,
										finite,
										pIn,
										closed,
										weights,
										PermutationSumTranslate.Read(comm_ring.AddMonoidOn.Read(field.RingOn.Read(restricted))).At(
											H, p, summands)))))
					}))
				inverse := b.TermAs[A]("L.inv(a)")
				invIn := b.Have(
					"its inverse belongs to M",
					"L.inv(a) ∈ M",
					By(sub, sumIn, field.SubfieldInv.At(l, M, sum)))
				b.Take(inverse)
				b.Do(SplitConjAll(
					Case(
						"the inverse lies in M",
						By(invIn)),
					Case(
						"the inverse is nonzero",
						ByArith(restricted, sumIn, chosen)),
					Case(
						"the inverse realizes the cocycle",
						Derive(func(d *Argument) {
							p := d.FixAs[Permutation[A]]("p")
							pIn := d.Assume()
							morphism := d.Have(
								"p is a ring map",
								"ring_homomorphism(«ring», «ring», permutation_map(p))",
								By(pIn, maps.At(p)))
							d.Show(
								"p(a⁻¹) times the eigen identity, with p(a) p(a⁻¹) = p(a a⁻¹) = 1, gives the quotient",
								ByArith(
									restricted,
									pIn,
									values.At(p),
									sumIn,
									invIn,
									chosen,
									ring_homomorphism.MapIn.Read(morphism).AsFact().At(sum),
									ring_homomorphism.MapIn.Read(morphism).AsFact().At(inverse),
									Scaled(d.TermAs[A]("permutation_map(p, L.inv(a))"), eigen.At(p)),
									Scaled(d.TermAs[A]("f(p)"), ring_homomorphism.MapMul.Read(morphism).AsFact().At(sum, inverse)),
									ring_homomorphism.MapOne.Read(morphism),
									field.InvInvOn.Read(restricted).AsFact().At(sum)))
						}))))
			})
		arg.Otherwise(
			"H is empty",
			func(b *Argument, empty Fact) {
				b.Take(b.TermAs[A]("L.one"))
				b.Show(
					"one witnesses the vacuous equations",
					By(Normalized, field.OneNotZeroOn.Read(L), empty, sub, field.SubfieldOne))
			})
	}),
	Reading: "H need not hold the identity or inverses: finiteness and closure " +
		"under composition make left translation by a member a permutation of H, which " +
		"is all the proof reads. The crossed-homomorphism rule is for the composition p " +
		"* q that applies q first. No fixed field enters; the vanishing of H¹ of a " +
		"finite Galois group with values in the units is this statement read on cocycles.",
})}

// ---------------------------------------------------------------------------
// The twisted norm
// ---------------------------------------------------------------------------

// TwistedNormDef — `twisted_norm(L, p, a, n)`: the n-th twisted norm of a
// along p, the iterate n times of x ↦ a · p(x) starting at one. It is one at
// 0 and a · p(a) ⋯ pⁿ⁻¹(a) at n, so at the order of p it is the norm of a
// (TwistedNormProduct).
var TwistedNormDef = twistedNormDefThm{family.Define(registry.DefEntry{
	Name:  "TwistedNormDef",
	Key:   "prop_c159c081599dc82",
	Const: "twisted_norm",
	Type:  "field_ops(A) → permutation(A) → A → num → A",
	Equations: []string{"∀L:field_ops(A). ∀p:permutation(A). ∀a:A. ∀n:num. " +
		"    twisted_norm(L, p, a, n) = function_iterate(λx:A. a * permutation_map(p, x), n, L.one)"},
})}

// TwistedNormZero — the zeroth twisted norm is one.
var TwistedNormZero = twistedNormZeroThm{family.Add(registry.ProofEntry{
	Name: "TwistedNormZero",
	Key:  "prop_18dc77290fd17d1",
	Build: family.Theorem("∀L:field_ops(A). ∀p:permutation(A). ∀a:A. twisted_norm(L, p, a, 0) = L.one",
		func(arg *Argument, L *Expr[FieldOps[A]], p *Expr[Permutation[A]], a *Expr[A]) {
			arg.Show(
				"the zeroth iterate leaves one where it is",
				Simp(Fwd(TwistedNormDef), Fwd(nat_arith.FunctionIterateZero)),
				Refl())
		}),
})}

// TwistedNormSuc — each twisted norm is a times the image under p of the one
// before it.
var TwistedNormSuc = twistedNormSucThm{family.Add(registry.ProofEntry{
	Name: "TwistedNormSuc",
	Key:  "prop_30934b2947d66b19",
	Build: family.Theorem("∀L:field_ops(A). ∀p:permutation(A). ∀a:A. ∀n:num. "+
		"    twisted_norm(L, p, a, suc(n)) = a * permutation_map(p, twisted_norm(L, p, a, n))",
		func(arg *Argument, L *Expr[FieldOps[A]], p *Expr[Permutation[A]], a *Expr[A], n *Expr[Nat]) {
			arg.Show(
				"one more iterate applies x ↦ a · p(x) once more",
				Simp(Fwd(TwistedNormDef), Fwd(nat_arith.FunctionIterateSuc)),
				Refl())
		}),
})}

// TwistedNormOne — the first twisted norm of a member a of M along an
// automorphism p of M is a: it is a · p(1), and p fixes one.
var TwistedNormOne = twistedNormOneThm{family.Add(registry.ProofEntry{
	Name: "TwistedNormOne",
	Key:  "prop_b1b44be492cfc13",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀p:permutation(A). ∀a:A.",
		Hypotheses: []string{
			"subfield(L, M)",
			"p ∈ field_automorphisms(L, K, M)",
			"a ∈ M",
		},
		Conclusion: "twisted_norm(L, p, a, 1) = a",
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		K, M *Expr[Set[A]],
		p *Expr[Permutation[A]],
		a *Expr[A],
		sub, aut, aIn Fact,
	) {
		l := arg.TermAs[FieldOps[A]]("L")
		inField := arg.Have(
			"a lies in the field",
			"a ∈ L.carrier",
			BySets(sub, aIn, field.SubfieldSubset.At(l, M)))
		arg.Do(Simp(Fwd(nat_arith.OneIsSucZero), Fwd(TwistedNormSuc), Fwd(TwistedNormZero)))
		arg.Show(
			"a times the image of one, which p fixes, is a",
			ByArith(L, inField, AutomorphismFixesUnits.Read(L).At(K, M, p), sub, aut))
	}),
})}

// TwistedNormIn — the twisted norms of a member of M along an automorphism
// of M lie in M: one does, and p keeps M, which is closed under products.
var TwistedNormIn = twistedNormInThm{family.Add(registry.ProofEntry{
	Name: "TwistedNormIn",
	Key:  "prop_1bd1650a8e07d1e9",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀p:permutation(A). ∀a:A. ∀n:num.",
		Hypotheses: []string{
			"subfield(L, M)",
			"p ∈ field_automorphisms(L, K, M)",
			"a ∈ M",
		},
		Conclusion: "twisted_norm(L, p, a, n) ∈ M",
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		K, M *Expr[Set[A]],
		p *Expr[Permutation[A]],
		a *Expr[A],
		n *Expr[Nat],
		sub, aut, aIn Fact,
	) {
		l := arg.TermAs[FieldOps[A]]("L")
		morphism := arg.Have(
			"p is a ring map of M",
			"ring_homomorphism(field_ring(restrict_field(L, M)), "+
				"    field_ring(restrict_field(L, M)), "+
				"    permutation_map(p))",
			By(sub, aut, AutomorphismRingHomomorphism.Read(L).At(K, M, p)))
		arg.Induct(n)
		arg.Base(
			"the zeroth twisted norm is one, a member of M",
			By(sub, TwistedNormZero, field.SubfieldOne.At(l, M)))
		arg.Step(
			"a times the image under p of a member of M lies in M",
			func(b *Argument, previous Fact) {
				norm := b.TermAs[A]("twisted_norm(L, p, a, n)")
				b.Show(
					"p keeps M, and M is closed under products",
					By(
						sub,
						aIn,
						previous,
						TwistedNormSuc,
						ring_homomorphism.MapIn.Read(morphism).AsFact().At(norm),
						field.SubfieldMul.At(l, M, a, b.TermAs[A]("permutation_map(p, twisted_norm(L, p, a, n))"))))
			})
	}),
})}

// TwistedNormNonzero — the twisted norms of a nonzero member of M along an
// automorphism of M are nonzero: p is one-to-one and fixes zero, so it sends
// a nonzero member of M to a nonzero one, and a product of nonzero members of
// a field is nonzero.
var TwistedNormNonzero = twistedNormNonzeroThm{family.Add(registry.ProofEntry{
	Name: "TwistedNormNonzero",
	Key:  "prop_74fe139a8ae17da7",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀p:permutation(A). ∀a:A. ∀n:num.",
		Hypotheses: []string{
			"subfield(L, M)",
			"p ∈ field_automorphisms(L, K, M)",
			"a ∈ M",
			"a ≠ L.zero",
		},
		Conclusion: "twisted_norm(L, p, a, n) ≠ L.zero",
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		K, M *Expr[Set[A]],
		p *Expr[Permutation[A]],
		a *Expr[A],
		n *Expr[Nat],
		sub, aut, aIn, aNonzero Fact,
	) {
		l := arg.TermAs[FieldOps[A]]("L")
		zero := arg.TermAs[A]("L.zero")
		fixesZero := arg.Have(
			"p fixes zero",
			"permutation_map(p, L.zero) = L.zero",
			By(sub, aut, AutomorphismFixesUnits.Read(L).At(K, M, p)))
		bijective := arg.Conjuncts(
			symmetric_group.MapBijective.At(p),
			"p is one-to-one",
			"and onto")
		oneToOne := arg.Unfolded(bijective[0], functions.InjectiveOnDef)
		arg.Induct(n)
		arg.Base(
			"the zeroth twisted norm is one, and one is not zero",
			By(TwistedNormZero, field.OneNotZeroOn.Read(L)))
		arg.Step(
			"a and the image under p of a nonzero member of M are nonzero, and so is their product",
			func(b *Argument, previous Fact) {
				norm := b.TermAs[A]("twisted_norm(L, p, a, n)")
				inM := b.Have(
					"the twisted norm and its image under p lie in M",
					"twisted_norm(L, p, a, n) ∈ M ∧ permutation_map(p, twisted_norm(L, p, a, n)) ∈ M",
					By(
						sub,
						aut,
						aIn,
						TwistedNormIn.Read(L).At(K, M, p, a, n),
						AutomorphismMapsInto.At(l, K, M, p, norm)))
				inField := b.Have(
					"so a and that image lie in the field",
					"a ∈ L.carrier ∧ permutation_map(p, twisted_norm(L, p, a, n)) ∈ L.carrier",
					BySets(aIn, inM, field.SubfieldSubset.At(l, M), sub))
				image := b.Have(
					"the image is nonzero, p being one-to-one and fixing zero",
					"permutation_map(p, twisted_norm(L, p, a, n)) ≠ L.zero",
					By(previous, fixesZero, oneToOne.At(norm, zero), set_basic.InUniv))
				b.Do(Simp(Fwd(TwistedNormSuc)))
				b.Show(
					"a times a nonzero image is nonzero",
					ByArith(L, inField, aNonzero, image))
			})
	}),
})}

// TwistedNormCocycle — the twisted norms are a cocycle along the powers of p:
// the norm at i + j is the norm at i times the image under pⁱ of the norm at
// j. By induction on i, j kept general: one more step applies p to the
// product, which p keeps in M, and multiplies by a.
var TwistedNormCocycle = twistedNormCocycleThm{family.Add(registry.ProofEntry{
	Name: "TwistedNormCocycle",
	Key:  "prop_86fc3fa2746db431",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀p:permutation(A). ∀a:A. ∀i j:num.",
		Hypotheses: []string{
			"subfield(L, M)",
			"p ∈ field_automorphisms(L, K, M)",
			"a ∈ M",
		},
		Conclusion: "twisted_norm(L, p, a, i + j) = " +
			"twisted_norm(L, p, a, i) * permutation_map(permutation_pow(p, i), twisted_norm(L, p, a, j))",
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		K, M *Expr[Set[A]],
		p *Expr[Permutation[A]],
		a *Expr[A],
		sub, aut, aIn Fact,
	) {
		l := arg.TermAs[FieldOps[A]]("L")
		norms := arg.Have(
			"the twisted norms lie in M",
			"∀n:num. twisted_norm(L, p, a, n) ∈ M",
			By(L, sub, aut, aIn, TwistedNormIn))
		powers := arg.Have(
			"each power of p is an automorphism of M, so it keeps M",
			"∀k:num. ∀x:A. x ∈ M ⇒ permutation_map(permutation_pow(p, k), x) ∈ M",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				power := b.TermAs[Permutation[A]]("permutation_pow(p, k)")
				automorphism := b.Have(
					"pᵏ is an automorphism of M",
					"permutation_pow(p, k) ∈ field_automorphisms(L, K, M)",
					By(aut, AutomorphismPowerIn.Read(L).At(K, M, p, k)))
				x := b.FixAs[A]("x")
				xIn := b.Assume()
				b.Show(
					"an automorphism of M keeps M",
					By(xIn, automorphism, AutomorphismMapsInto.At(l, K, M, power, x)))
			}))
		morphism := arg.Have(
			"p is a ring map of M",
			"ring_homomorphism(field_ring(restrict_field(L, M)), "+
				"    field_ring(restrict_field(L, M)), "+
				"    permutation_map(p))",
			By(sub, aut, AutomorphismRingHomomorphism.Read(L).At(K, M, p)))
		i := arg.FixAs[Nat]("i")
		arg.Induct(i)
		arg.Base(
			"p⁰ is the identity and the zeroth twisted norm is one",
			func(b *Argument) {
				j := b.FixAs[Nat]("j")
				inField := b.Have(
					"the twisted norm at j lies in the field",
					"twisted_norm(L, p, a, j) ∈ L.carrier",
					BySets(sub, norms.At(j), field.SubfieldSubset.At(l, M)))
				b.Do(Simp(
					Fwd(nat_arith.AddLeftZeroClause),
					Fwd(TwistedNormZero),
					Fwd(symmetric_group.PermutationPowDef),
					Fwd(symmetric_group.MapIdentity)))
				b.Show(
					"one times the norm at j is that norm",
					ByArith(L, inField))
			})
		arg.Step(
			"one more step applies p to the product and multiplies by a",
			func(b *Argument, previous Fact) {
				j := b.FixAs[Nat]("j")
				norm := b.TermAs[A]("twisted_norm(L, p, a, i)")
				image := b.TermAs[A]("permutation_map(permutation_pow(p, i), twisted_norm(L, p, a, j))")
				inM := b.Have(
					"the norm at i and the image under pⁱ of the norm at j lie in M",
					"twisted_norm(L, p, a, i) ∈ M ∧ "+
						"permutation_map(permutation_pow(p, i), twisted_norm(L, p, a, j)) ∈ M",
					By(norms.At(i), norms.At(j), powers.At(i, b.TermAs[A]("twisted_norm(L, p, a, j)"))))
				inField := b.Have(
					"so a and their images under p lie in the field",
					"a ∈ L.carrier ∧ "+
						"permutation_map(p, twisted_norm(L, p, a, i)) ∈ L.carrier ∧ "+
						"permutation_map(p, permutation_map(permutation_pow(p, i), twisted_norm(L, p, a, j))) ∈ L.carrier",
					BySets(
						sub,
						aIn,
						inM,
						field.SubfieldSubset.At(l, M),
						ring_homomorphism.MapIn.Read(morphism).AsFact().At(norm),
						ring_homomorphism.MapIn.Read(morphism).AsFact().At(image)))
				b.Show(
					"the norm at suc(i) + j",
					CalcEq(
						Leg(
							b.TermAs[A]("a * permutation_map(p, twisted_norm(L, p, a, i + j))"),
							"it is a times the image under p of the norm at i + j",
							Simp(Fwd(nat_arith.AddLeftSucClause), Fwd(TwistedNormSuc)),
							Refl()),
						Leg(
							b.TermAs[A]("a * "+
								"permutation_map(p, "+
								"    twisted_norm(L, p, a, i) * permutation_map(permutation_pow(p, i), twisted_norm(L, p, a, j)))"),
							"the norm at i + j is the product at i",
							previous.At(j).Rw(),
							Basic()),
						Leg(
							b.TermAs[A]("a * "+
								"(permutation_map(p, twisted_norm(L, p, a, i)) * "+
								"    permutation_map(p, permutation_map(permutation_pow(p, i), twisted_norm(L, p, a, j))))"),
							"p keeps products in M",
							By(inM, ring_homomorphism.MapMul.Read(morphism).AsFact().At(norm, image))),
						Leg(
							b.TermAs[A]("a * "+
								"permutation_map(p, twisted_norm(L, p, a, i)) * "+
								"permutation_map(p, permutation_map(permutation_pow(p, i), twisted_norm(L, p, a, j)))"),
							"regroup the product",
							ByArith(L, inField)),
						FinalLeg(
							"a times the image of the norm at i is the norm at suc(i), and p after pⁱ is pⁱ⁺¹",
							Simp(Fwd(TwistedNormSuc), Fwd(symmetric_group.PermutationPowDef), Fwd(symmetric_group.MapCompose)),
							Refl()),
					))
			})
	}),
})}

// TwistedNormProduct — the n-th twisted norm of a is a · p(a) ⋯ pⁿ⁻¹(a),
// the product of the images of a under the powers of p below n, so at the
// order of p it is the norm of a. By induction on n: the cocycle rule at n
// and 1 multiplies the norm at n by pⁿ(a), the norm at 1 being a, and the
// product below suc(n) takes the factor at n.
var TwistedNormProduct = twistedNormProductThm{family.Add(registry.ProofEntry{
	Name: "TwistedNormProduct",
	Key:  "prop_94c40aa6b9d062ef",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀p:permutation(A). ∀a:A. ∀n:num.",
		Hypotheses: []string{
			"subfield(L, M)",
			"p ∈ field_automorphisms(L, K, M)",
			"a ∈ M",
		},
		Conclusion: "twisted_norm(L, p, a, n) = " +
			"module_sum(L.mul, L.one, {j:num | j < n}, λj:num. permutation_map(permutation_pow(p, j), a))",
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		K, M *Expr[Set[A]],
		p *Expr[Permutation[A]],
		a *Expr[A],
		n *Expr[Nat],
		sub, aut, aIn Fact,
	) {
		l := arg.TermAs[FieldOps[A]]("L")
		one := arg.TermAs[Nat]("1")
		monoid := comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))
		images := arg.TermAs[Fun[Nat, A]]("λj:num. permutation_map(permutation_pow(p, j), a)")
		inField := arg.Have(
			"the images of a under the powers of p and the twisted norms lie in the field",
			"(∀j:num. permutation_map(permutation_pow(p, j), a) ∈ L.carrier) ∧ "+
				"(∀j:num. twisted_norm(L, p, a, j) ∈ L.carrier)",
			Derive(func(b *Argument) {
				conjugates := b.Have(
					"each power of p is an automorphism of M, so it sends a into M",
					"∀j:num. permutation_map(permutation_pow(p, j), a) ∈ M",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						power := c.TermAs[Permutation[A]]("permutation_pow(p, j)")
						automorphism := c.Have(
							"pʲ is an automorphism of M",
							"permutation_pow(p, j) ∈ field_automorphisms(L, K, M)",
							By(aut, AutomorphismPowerIn.Read(L).At(K, M, p, j)))
						c.Show(
							"an automorphism of M keeps M",
							By(aIn, automorphism, AutomorphismMapsInto.At(l, K, M, power, a)))
					}))
				norms := b.Have(
					"the twisted norms lie in M",
					"∀j:num. twisted_norm(L, p, a, j) ∈ M",
					By(L, sub, aut, aIn, TwistedNormIn))
				b.Show(
					"M lies in the field",
					BySets(sub, conjugates, norms, field.SubfieldSubset.At(l, M)))
			}))
		parts := arg.Conjuncts(
			inField,
			"the images of a lie in the field",
			"and the twisted norms")
		first := TwistedNormOne.Read(L).At(K, M, p, a)
		arg.Induct(n)
		arg.Base(
			"the zeroth twisted norm and the empty product are one",
			Simp(Fwd(TwistedNormZero), Fwd(num_segment.BelowStrictClauses)),
			Cite(finite_sum.ModuleSumEmpty))
		arg.Step(
			"the norm at suc(n) is the norm at n times pⁿ(a), and the product below suc(n) takes that factor",
			func(b *Argument, previous Fact) {
				successor := b.Have(
					"suc(n) is n + 1",
					"suc(n) = n + 1",
					ByArith())
				b.Show(
					"the twisted norm at suc(n) is the product below suc(n)",
					CalcEq(
						Leg(
							b.TermAs[A]("twisted_norm(L, p, a, n) * permutation_map(permutation_pow(p, n), a)"),
							"the cocycle rule at n and 1, the norm at 1 being a",
							By(
								Normalized,
								L,
								sub,
								aut,
								aIn,
								successor,
								first,
								TwistedNormCocycle.Read(L).At(K, M, p, a, n, one))),
						Leg(
							b.TermAs[A]("permutation_map(permutation_pow(p, n), a) * twisted_norm(L, p, a, n)"),
							"the two factors commute",
							ByArith(L, parts[0].At(n), parts[1].At(n))),
						Leg(
							b.TermAs[A]("permutation_map(permutation_pow(p, n), a) * "+
								"module_sum(L.mul, L.one, {j:num | j < n}, λj:num. permutation_map(permutation_pow(p, j), a))"),
							"the norm at n is the product below n",
							previous.Rw(),
							Basic()),
						FinalLeg(
							"the range below suc(n) is the range below n with n laid in",
							Simp(Fwd(num_segment.BelowStrictClauses)),
							By(
								parts[0],
								num_segment.FiniteBelowStrict.At(n),
								nat_order.LessThanIrrefl.At(n),
								finite_sum.ModuleSumInsert.Read(monoid).AsFact().At(
									b.TermAs[Set[Nat]]("{j:num | j < n}"), n, images))),
					))
			})
	}),
})}

// TwistedNormAgrees — two permutations that agree on M, one of them an
// automorphism of M, have the same twisted norms of a member of M: by
// induction, each step applies them to the preceding norm, a member of M.
var TwistedNormAgrees = twistedNormAgreesThm{family.Add(registry.ProofEntry{
	Name: "TwistedNormAgrees",
	Key:  "prop_acaa86f4a605a907",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀p q:permutation(A). ∀a:A. ∀n:num.",
		Hypotheses: []string{
			"subfield(L, M)",
			"q ∈ field_automorphisms(L, K, M)",
			"∀x:A. x ∈ M ⇒ permutation_map(p, x) = permutation_map(q, x)",
			"a ∈ M",
		},
		Conclusion: "twisted_norm(L, p, a, n) = twisted_norm(L, q, a, n)",
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		K, M *Expr[Set[A]],
		p, q *Expr[Permutation[A]],
		a *Expr[A],
		n *Expr[Nat],
		sub, aut, agree, aIn Fact,
	) {
		arg.Induct(n)
		arg.Base(
			"both are one at 0",
			By(TwistedNormZero))
		arg.Step(
			"p and q agree on the preceding norm, a member of M",
			func(b *Argument, ih Fact) {
				b.Show(
					"a times the image of the preceding norm",
					By(
						ih,
						TwistedNormSuc,
						agree.At(b.TermAs[A]("twisted_norm(L, q, a, n)")),
						TwistedNormIn.Read(L).At(K, M, q, a, n),
						sub,
						aut,
						aIn))
			})
	}),
})}

// ---------------------------------------------------------------------------
// The cyclic case
// ---------------------------------------------------------------------------

// Hilbert90ForGenerator — Hilbert's Theorem 90 for the cyclic group an
// automorphism p of M over any base K, of order n, generates: a nonzero a in
// M whose twisted norm at n is one — the norm of a over that group
// (TwistedNormProduct) — is p(b)/b for a nonzero b in M. The twisted norms of
// a are weights on the powers of p (symmetric_group.CyclicWeightsOnPowers),
// units of M that satisfy the cocycle rule there (TwistedNormCocycle), so
// Hilbert90Cocycle makes them the coboundary of some b; at p the weight is a.
var Hilbert90ForGenerator = hilbert90ForGeneratorThm{family.Add(registry.ProofEntry{
	Name: "Hilbert90ForGenerator",
	Key:  "prop_b50ef92c6b93a7f8",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "H", Text: "{permutation_pow(p, j) | j:num | j < n}"},
		},
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀p:permutation(A). ∀n:num. ∀a:A.",
		Hypotheses: []string{
			"subfield(L, M)",
			"p ∈ field_automorphisms(L, K, M)",
			"0 < n",
			"permutation_pow(p, n) = permutation_identity",
			"permutation_order(p) = n",
			"a ∈ M",
			"a ≠ L.zero",
			"twisted_norm(L, p, a, n) = L.one",
		},
		Conclusion: "∃b:A. b ∈ M ∧ b ≠ L.zero ∧ permutation_map(p, b) = a * b",
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		K, M *Expr[Set[A]],
		p *Expr[Permutation[A]],
		n *Expr[Nat],
		a *Expr[A],
		sub, aut, positive, period, orderIs, aIn, aNonzero, normOne Fact,
	) {
		l := arg.TermAs[FieldOps[A]]("L")
		H := arg.TermAs[Set[Permutation[A]]]("«H»")
		G := arg.TermAs[group.GroupOps[Permutation[A]]]("permutation_group")
		one := arg.TermAs[Nat]("1")
		cyclic := arg.Have(
			"the powers of p below n form a finite subgroup",
			"subgroup(permutation_group, «H») ∧ finite(«H»)",
			By(
				positive,
				period,
				orderIs,
				symmetric_group.PowersSubgroup.At(p, n),
				cardinality.HasSizeDef.At(H, n)))
		powers := arg.Have(
			"every power of p is an automorphism of M",
			"∀j:num. permutation_pow(p, j) ∈ field_automorphisms(L, K, M)",
			By(aut, AutomorphismPowerIn.Read(L).AsFact().At(K, M, p)))
		inside := arg.Have(
			"so the powers below n are automorphisms of M",
			"«H» ⊆ field_automorphisms(L, K, M)",
			BySets(powers))
		closed := arg.Have(
			"and a product of two of them is one of them",
			"∀r s:permutation(A). r ∈ «H» ∧ s ∈ «H» ⇒ r * s ∈ «H»",
			By(cyclic, At(group.SubgroupMul, G, H), symmetric_group.PermutationGroupDef))
		F, weights := arg.ObtainAs[Fun[Permutation[A], A]](
			"the twisted norms of a are weights on the powers of p, the norm at n being one",
			"∃F:(permutation(A) → A). ∀j:num. F(permutation_pow(p, j)) = twisted_norm(L, p, a, j)",
			By(
				positive,
				period,
				orderIs,
				normOne,
				TwistedNormDef,
				symmetric_group.CyclicWeightsOnPowers.At(
					p,
					n,
					arg.TermAs[Fun[A, A]]("λx:A. a * permutation_map(p, x)"),
					arg.TermAs[A]("L.one"))),
			Named("F"))
		units := arg.Have(
			"the weight of each member of H is a unit of M",
			"∀r:permutation(A). r ∈ «H» ⇒ F(r) ∈ M ∧ F(r) ≠ L.zero",
			Derive(func(b *Argument) {
				b.FixAs[Permutation[A]]("r")
				member := b.Assume()
				j, power := b.ObtainAs[Nat](
					"r is a power of p",
					"∃j:num. j < n ∧ r = permutation_pow(p, j)",
					BySets(member),
					Named("j"))
				b.Show(
					"its weight is a twisted norm of a",
					By(
						Normalized,
						sub,
						aut,
						aIn,
						aNonzero,
						power,
						weights.At(j),
						TwistedNormIn.Read(L).At(K, M, p, a, j),
						TwistedNormNonzero.Read(L).At(K, M, p, a, j)))
			}))
		cocycle := arg.Have(
			"the weights satisfy the cocycle rule on H",
			"∀r s:permutation(A). r ∈ «H» ∧ s ∈ «H» ⇒ F(r * s) = F(r) * permutation_map(r, F(s))",
			Derive(func(b *Argument) {
				b.FixAs[Permutation[A]]("r")
				b.FixAs[Permutation[A]]("s")
				members := b.Assume()
				i, ri := b.ObtainAs[Nat](
					"r is a power of p",
					"∃i:num. i < n ∧ r = permutation_pow(p, i)",
					BySets(members),
					Named("i"))
				j, sj := b.ObtainAs[Nat](
					"so is s",
					"∃j:num. j < n ∧ s = permutation_pow(p, j)",
					BySets(members),
					Named("j"))
				b.Show(
					"the exponents add, and the twisted norms are a cocycle",
					By(
						Normalized,
						sub,
						aut,
						aIn,
						ri,
						sj,
						weights.At(i),
						weights.At(j),
						weights.At(b.TermAs[Nat]("i + j")),
						TwistedNormCocycle.Read(L).At(K, M, p, a, i, j),
						symmetric_group.PermutationPowerAdd.At(p, i, j)))
			}))
		b, coboundary := arg.ObtainAs[A](
			"Hilbert90Cocycle makes the weights the coboundary of some b",
			"∃b:A. b ∈ M ∧ b ≠ L.zero ∧ (∀r:permutation(A). r ∈ «H» ⇒ F(r) = permutation_map(r, b) * L.inv(b))",
			By(sub, cyclic, inside, closed, units, cocycle, Hilbert90Cocycle.Read(L).At(K, M, H, F)),
			Named("b"))
		below := arg.Have(
			"the remainder of 1 by n is below n",
			"rem(1, n) < n",
			ByArith(positive, nat_div_mod.Division.At(one, n)))
		itself := arg.Have(
			"p is its own power at the remainder of 1 by its "+
				"order n: rem(1, n) is 1 unless n = 1, and then p is p⁰",
			"p = permutation_pow(p, rem(1, n))",
			By(
				positive,
				period,
				orderIs,
				symmetric_group.PermutationGroupOn,
				symmetric_group.PermutationGroupPower.At(p),
				cyclic_group.PowRemOrder.At(G, p, one),
				symmetric_group.PermutationPowerOne.At(p)))
		generator := arg.Have(
			"so p is among the powers below n",
			"p ∈ «H»",
			BySets(below, itself))
		ratio := arg.Have(
			"at p the weight is the first twisted norm, a, so a is p(b)/b",
			"a = permutation_map(p, b) * L.inv(b)",
			By(
				L,
				sub,
				aut,
				aIn,
				generator,
				coboundary,
				weights.At(one),
				symmetric_group.PermutationPowerOne.At(p),
				TwistedNormOne.Read(L).At(K, M, p, a)))
		image := arg.Have(
			"p sends b into M",
			"permutation_map(p, b) ∈ M",
			By(aut, coboundary, AutomorphismMapsInto.At(l, K, M, p, b)))
		members := arg.Have(
			"b and p(b) lie in the field",
			"b ∈ L.carrier ∧ permutation_map(p, b) ∈ L.carrier",
			BySets(sub, coboundary, image, field.SubfieldSubset.At(l, M)))
		arg.Take(b)
		arg.Show(
			"b is a nonzero member of M, and p(b) = (p(b)/b) · b = a · b",
			ByArith(L, coboundary, members, ratio))
	}),
})}

// Hilbert90RootOfUnity — an automorphism p of M over any base K, of order
// s·h, a nonzero a in M that pˢ fixes, and a twisted norm of a at s whose
// h-th power is one: then a is p(b)/b for a nonzero b in M. As pˢ fixes a and
// commutes with p, it fixes every twisted norm of a, so the norm at s + j is
// the norm at s times the norm at j; the norm at s·h is then the h-th power
// of the norm at s, which is one, and Hilbert's Theorem 90 for the generator
// p applies.
var Hilbert90RootOfUnity = hilbert90RootOfUnityThm{family.Add(registry.ProofEntry{
	Name: "Hilbert90RootOfUnity",
	Key:  "prop_21605bce058f5490",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀p:permutation(A). ∀s h:num. ∀a:A.",
		Hypotheses: []string{
			"subfield(L, M)",
			"p ∈ field_automorphisms(L, K, M)",
			"0 < s",
			"0 < h",
			"permutation_pow(p, s * h) = permutation_identity",
			"permutation_order(p) = s * h",
			"a ∈ M",
			"a ≠ L.zero",
			"permutation_map(permutation_pow(p, s), a) = a",
			"monoid_pow(L.mul, L.one, twisted_norm(L, p, a, s), h) = L.one",
		},
		Conclusion: "∃b:A. b ∈ M ∧ b ≠ L.zero ∧ permutation_map(p, b) = a * b",
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		K, M *Expr[Set[A]],
		p *Expr[Permutation[A]],
		s, h *Expr[Nat],
		a *Expr[A],
		sub, aut, sPositive, hPositive, period, orderIs, aIn, aNonzero, fixed, rootOfUnity Fact,
	) {
		power := arg.TermAs[Permutation[A]]("permutation_pow(p, s)")
		shifted := arg.Have(
			"pˢ is an automorphism of M, which commutes with p",
			"permutation_pow(p, s) ∈ field_automorphisms(L, K, M) ∧ "+
				"permutation_pow(p, s) * p = p * permutation_pow(p, s)",
			By(
				aut,
				AutomorphismPowerIn.Read(L).At(K, M, p, s),
				symmetric_group.PermutationPowerAdd.At(p, s, arg.TermAs[Nat]("1")),
				symmetric_group.PermutationPowerAdd.At(p, arg.TermAs[Nat]("1"), s),
				symmetric_group.PermutationPowerOne.At(p),
				nat_arith.AddSym.At(s, arg.TermAs[Nat]("1"))))
		ringMaps := arg.Have(
			"p and pˢ are ring maps of M",
			"ring_homomorphism(field_ring(restrict_field(L, M)), "+
				"    field_ring(restrict_field(L, M)), "+
				"    permutation_map(p)) ∧ "+
				"ring_homomorphism(field_ring(restrict_field(L, M)), "+
				"    field_ring(restrict_field(L, M)), "+
				"    permutation_map(permutation_pow(p, s)))",
			By(
				sub,
				aut,
				shifted,
				AutomorphismRingHomomorphism.Read(L).At(K, M, p),
				AutomorphismRingHomomorphism.Read(L).At(K, M, power)))
		maps := arg.Conjuncts(
			ringMaps,
			"p is a ring map of M",
			"pˢ is a ring map of M")
		norms := arg.Have(
			"pˢ fixes every twisted norm of a",
			"∀j:num. "+
				"    permutation_map(permutation_pow(p, s), twisted_norm(L, p, a, j)) = twisted_norm(L, p, a, j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Induct(j)
				b.Base(
					"pˢ fixes one",
					By(Normalized, sub, shifted, TwistedNormZero, AutomorphismFixesUnits.Read(L).At(K, M, power)))
				b.Step(
					"pˢ fixes a, and commutes with p on the preceding norm",
					func(c *Argument, ih Fact) {
						previous := c.TermAs[A]("twisted_norm(L, p, a, j)")
						image := c.TermAs[A]("permutation_map(p, twisted_norm(L, p, a, j))")
						inM := c.Have(
							"p of the preceding norm lies in M",
							"permutation_map(p, twisted_norm(L, p, a, j)) ∈ M",
							By(
								sub,
								aut,
								aIn,
								TwistedNormIn.Read(L).At(K, M, p, a, j),
								ring_homomorphism.MapIn.Read(maps[0]).AsFact().At(previous)))
						c.Show(
							"pˢ(a · p(w)) = pˢ(a) · p(pˢ(w)) = a · p(w)",
							By(
								ih,
								fixed,
								aIn,
								inM,
								shifted,
								TwistedNormSuc,
								ring_homomorphism.MapMul.Read(maps[1]).AsFact().At(a, image),
								symmetric_group.MapCompose.At(power, p, previous),
								symmetric_group.MapCompose.At(p, power, previous)))
					})
			}))
		blocks := arg.Have(
			"so the twisted norm at s + j is the norm at s times the norm at j",
			"∀j:num. twisted_norm(L, p, a, s + j) = twisted_norm(L, p, a, s) * twisted_norm(L, p, a, j)",
			arg.ForEach(func(j *Expr[Nat]) Action {
				return By(sub, aut, aIn, norms.At(j), TwistedNormCocycle.Read(L).At(K, M, p, a, s, j))
			}))
		normOne := arg.Have(
			"the twisted norm at s·h is the h-th power of the norm at s, which is one",
			"twisted_norm(L, p, a, s * h) = L.one",
			By(
				rootOfUnity,
				blocks,
				TwistedNormZero,
				At(
					comm_monoid.MonoidPowOfShift,
					arg.TermAs[Op[A]]("L.mul"),
					arg.TermAs[A]("L.one"),
					arg.TermAs[Fun[Nat, A]]("λj:num. twisted_norm(L, p, a, j)"),
					s,
					h)))
		order := arg.Have(
			"p has the positive order s·h",
			"0 < s * h",
			ByArith(sPositive, hPositive))
		arg.Show(
			"Hilbert's Theorem 90 for the generator p of order s·h",
			By(
				sub,
				aut,
				order,
				period,
				orderIs,
				aIn,
				aNonzero,
				normOne,
				Hilbert90ForGenerator.Read(L).At(K, M, p, arg.TermAs[Nat]("s * h"), a)))
	}),
})}
