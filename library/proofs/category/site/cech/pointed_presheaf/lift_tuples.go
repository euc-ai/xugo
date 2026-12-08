// lift_tuples.go — tuples of lifts. Over a covariant functor P on the
// category, a lift of a point w is a member f of the family with a point x
// over the source of f that f carries to w; a lift tuple of degree n is n + 1
// lifts of one common image, its entries past n junk. Deleting an entry and
// prepending a lift keep a lift tuple over the same image; a lift chosen once
// in each fibre is what the contraction prepends.

package pointed_presheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/registry"
)

// liftTuplesDef describes normalized lists of lifts of
// members with one image under their pushforwards.
var liftTuplesDef = liftTuplesDefThm{family.Define(registry.DefEntry{
	Name: "liftTuplesDef", Key: "prop_2a9793d486c45e3", Const: "lift_tuples",
	Type: "category_ops(A, M) → (A → set(Z)) → (M → Z → Z) → set(M) → num → set(num → prod(M, Z))",
	Equations: []string{
		"∀C:category_ops(A, M). ∀P:(A → set(Z)). ∀a:(M → Z → Z). ∀S:set(M). ∀n:num. " +
			"    lift_tuples(C, P, a, S, n) = " +
			"    {y:num → prod(M, Z) | " +
			"        (∀j:num. " +
			"            j ≤ n ⇒ " +
			"            fst(y(j)) ∈ S ∧ " +
			"            snd(y(j)) ∈ P(C.source(fst(y(j)))) ∧ " +
			"            a(fst(y(j)), snd(y(j))) = a(fst(y(0)), snd(y(0)))) ∧ " +
			"        (∀j:num. n < j ⇒ y(j) = junk)}",
	},
})}

// componentLiftTupleDef pushes a lift on a component to
// the corresponding list of lifts on the family members.
var componentLiftTupleDef = componentLiftTupleDefThm{family.Define(registry.DefEntry{
	Name: "componentLiftTupleDef", Key: "prop_3aa483cce1650ec0", Const: "component_lift_tuple",
	Type: "(M → Z → Z) → prod(num, num → prod(M, M)) → Z → num → prod(M, Z)",
	Equations: []string{
		"∀a:(M → Z → Z). ∀t:prod(num, num → prod(M, M)). ∀z:Z. ∀j:num. " +
			"    component_lift_tuple(a, t, z, j) = " +
			"    COND(j ≤ fst(t), (fst(snd(t, j)), a(snd(snd(t, j)), z)), junk)",
	},
})}

// liftEvaluationDef evaluates on the unique lifted component
// representing the prescribed tuple of lifts.
var liftEvaluationDef = liftEvaluationDefThm{family.Define(registry.DefEntry{
	Name: "liftEvaluationDef", Key: "prop_ce13644c8b823450", Const: "lift_evaluation",
	Type: "category_ops(A, M) → " +
		"(A → set(Z)) → " +
		"(M → Z → Z) → " +
		"set(prod(num, num → prod(M, M))) → " +
		"(prod(num, num → prod(M, M)) → Z → D) → " +
		"(num → prod(M, Z)) → " +
		"D",
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀K:set(prod(num, num → prod(M, M))). " +
			"∀α:(prod(num, num → prod(M, M)) → Z → D). " +
			"∀y:(num → prod(M, Z)). " +
			"    lift_evaluation(C, P, a, K, α, y) = " +
			"    (εv:D. ∃c:prod(num, num → prod(M, M)). ∃z:Z. " +
			"        c ∈ K ∧ z ∈ P(overlap_source(C, c)) ∧ component_lift_tuple(a, c, z) = y ∧ v = α(c, z))",
	},
	Deps: []registry.EntryLike{componentLiftTupleDef},
})}

// liftTupleDeleteIn shows that deleting an entry keeps a valid
// tuple of positive degree compatible over the same image.
var liftTupleDeleteIn = liftTupleDeleteInThm{family.Add(registry.ProofEntry{
	Name: "liftTupleDeleteIn",
	Key:  "prop_25f3ef860b8770cd",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀S:set(M). " +
			"∀n i:num. " +
			"∀y:(num → prod(M, Z)).",
		Hypotheses: []string{"y ∈ lift_tuples(C, P, a, S, n + 1)"},
		Conclusion: "«face» ∈ lift_tuples(C, P, a, S, n) ∧ «common image»(«face») = «common image»(y)",
		Abbrev: Abbrev{
			{Name: "face", Text: "tuple_take(n + 1, tuple_delete(i, y))"},
			{Name: "skip", Text: "λj:num. COND(j < i, j, j + 1)"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		S *Expr[Set[M]],
		n, i *Expr[Nat],
		y *Arrow[Nat, Prod[M, Z]],
		given Fact,
	) {
		valid := b.Have(
			"the original tuple has compatible entries",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n + 1",
				},
				Conclusion: "fst(y(j)) ∈ S ∧ " +
					"snd(y(j)) ∈ P(C.source(fst(y(j)))) ∧ " +
					"a(fst(y(j)), snd(y(j))) = «common image»(y)",
			},
			BySets(b.Simplified(given, Fwd(liftTuplesDef))))
		index := b.Have(
			"skipping a position shifts each retained index by at most one",
			"∀j:num. j ≤ n ⇒ «skip»(j) ≤ n + 1",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"the image of a retained index lies within the old degree",
					ByArith(c.Assume()))
			}))
		lookup := b.Have(
			"each retained coordinate reads the original tuple",
			"∀j:num. j ≤ n ⇒ «face»(j) = y(«skip»(j))",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"the deletion reads the original entry",
					Simp(Fwd(carrier.TupleTakeDef), Fwd(carrier.TupleDeleteDef)),
					ByArith(c.Assume()))
			}))
		zero := b.Ctx().Nat(0)
		base := b.Have(
			"the zeroth entry of the face has the original common image",
			"«common image»(«face») = «common image»(y)",
			ByArith(lookup.At(zero), index.At(zero), valid.At(b.TermAs[Nat]("«skip»(0)"))))
		entries := b.Have(
			"the face has compatible entries",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "fst(«face»(j)) ∈ S ∧ " +
					"snd(«face»(j)) ∈ P(C.source(fst(«face»(j)))) ∧ " +
					"a(fst(«face»(j)), snd(«face»(j))) = «common image»(«face»)",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				skip := c.TermAs[Nat]("«skip»(j)")
				c.Show(
					"all retained entries still have the common image",
					By(c.Assume(), base, index.At(j), lookup.At(j), valid.At(skip)))
			}))
		padding := b.Have(
			"the face is padded after the retained entries",
			"∀j:num. n < j ⇒ «face»(j) = junk",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Show(
					"the deletion reads junk off its degree",
					Simp(Fwd(carrier.TupleTakeDef), Fwd(carrier.TupleDeleteDef)),
					ByArith(c.Assume()))
			}))
		b.Show(
			"the face is compatible and has the original image",
			Simp(Fwd(liftTuplesDef)),
			BySets(base, entries, padding))
	}),
})}

// liftTuplePrependIn shows that adjoining another lift with the
// same image gives a lift tuple in the next degree.
var liftTuplePrependIn = liftTuplePrependInThm{family.Add(registry.ProofEntry{
	Name: "liftTuplePrependIn",
	Key:  "prop_d50e496654b5c5d2",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀y:(num → prod(M, Z)). " +
			"∀x:prod(M, Z).",
		Hypotheses: []string{
			"y ∈ lift_tuples(C, P, a, S, n)",
			"fst(x) ∈ S",
			"snd(x) ∈ P(C.source(fst(x)))",
			"a(fst(x), snd(x)) = «common image»(y)",
		},
		Conclusion: "family_cons(x, y) ∈ lift_tuples(C, P, a, S, n + 1) ∧ " +
			"«common image»(family_cons(x, y)) = «common image»(y)",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		S *Expr[Set[M]],
		n *Expr[Nat],
		y *Arrow[Nat, Prod[M, Z]],
		x *Expr[Prod[M, Z]],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"a lift tuple",
			"the added member is in S",
			"the added lift is over its member",
			"its image matches")
		liftTuple, addedMemberS, addedLiftMember, imageMatches :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3]
		data := b.Have(
			"the original entries are compatible and padded",
			"(∀j:num. "+
				"    j ≤ n ⇒ "+
				"    fst(y(j)) ∈ S ∧ "+
				"    snd(y(j)) ∈ P(C.source(fst(y(j)))) ∧ "+
				"    a(fst(y(j)), snd(y(j))) = «common image»(y)) ∧ "+
				"(∀j:num. n < j ⇒ y(j) = junk)",
			BySets(b.Simplified(liftTuple, Fwd(liftTuplesDef))))
		rows := b.Conjuncts(
			data,
			"the active entries",
			"the padding")
		base := b.Have(
			"the image of the extended sequence is still the common image",
			"«common image»(family_cons(x, y)) = «common image»(y)",
			Simp(Fwd(carrier.PrependEntries)),
			By(imageMatches))
		entries := b.Have(
			"all the extended entries share that image",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n + 1",
				},
				Conclusion: "fst(family_cons(x, y, j)) ∈ S ∧ " +
					"snd(family_cons(x, y, j)) ∈ P(C.source(fst(family_cons(x, y, j)))) ∧ " +
					"a(fst(family_cons(x, y, j)), snd(family_cons(x, y, j))) = «common image»(family_cons(x, y))",
			},
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				in := c.Assume()
				c.Cases(c.Term("j = 0"))
				c.When(
					"the prepended entry",
					func(d *Argument, first Fact) {
						d.Show(
							"this is the added lift and its image",
							Simp(Fwd(carrier.PrependEntries), Fwd(first)),
							By(addedMemberS, addedLiftMember, imageMatches))
					})
				c.Otherwise(
					"a retained entry",
					func(d *Argument, rest Fact) {
						old := d.TermAs[Nat]("j - 1")
						fits := d.Have(
							"the predecessor index is in the original degree",
							"j - 1 ≤ n",
							ByArith(in, rest))
						d.Show(
							"the old active entry already has the common image",
							Simp(Fwd(carrier.PrependEntries), Fwd(rest)),
							By(fits, imageMatches, rows[0].At(old)))
					})
			}))
		pad := b.Have(
			"the extended sequence is padded beyond the degree",
			"∀j:num. n + 1 < j ⇒ family_cons(x, y, j) = junk",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				out := c.Assume()
				after := c.Have(
					"the predecessor lies past the old degree",
					"n < j - 1 ∧ j ≠ 0",
					ByArith(out))
				c.Show(
					"the predecessor term is junk",
					Simp(Fwd(carrier.PrependEntries)),
					By(after, rows[1].At(c.TermAs[Nat]("j - 1"))))
			}))
		b.Show(
			"the prepended sequence is compatible over the given image",
			Simp(Fwd(liftTuplesDef)),
			BySets(base, entries, pad))
	}),
})}

// liftTupleDeletePrepended gives the two deletion identities for a
// sequence extended by one entry.
var liftTupleDeletePrepended = liftTupleDeletePrependedThm{family.Add(registry.ProofEntry{
	Name: "liftTupleDeletePrepended",
	Key:  "prop_ed2994404e5dcdf7",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀x:prod(M, Z). ∀y:(num → prod(M, Z)).",
		Hypotheses: []string{"∀j:num. n < j ⇒ y(j) = junk"},
		Conclusion: "tuple_take(n + 1, tuple_delete(0, family_cons(x, y))) = y ∧ " +
			"(∀i:num. " +
			"    tuple_take(n + 1, tuple_delete(i + 1, family_cons(x, y))) = " +
			"    family_cons(x, tuple_take(n, tuple_delete(i, y))))",
	}, func(b *Argument, n *Expr[Nat], x *Expr[Prod[M, Z]], y *Arrow[Nat, Prod[M, Z]], padding Fact) {
		b.Do(SplitConj(
			Case(
				"deleting zero removes the added entry",
				Funext(),
				Derive(func(c *Argument) {
					j := c.FixAs[Nat]("j")
					c.Cases(c.Term("j ≤ n"))
					c.When(
						"an entry in the old sequence",
						func(d *Argument, in Fact) {
							d.Show(
								"the one-place shift is cancelled",
								Simp(Fwd(carrier.TupleTakeDef), Fwd(carrier.TupleDeleteDef), Fwd(carrier.PrependEntries)),
								ByArith(in))
						})
					c.Otherwise(
						"outside the old sequence",
						func(d *Argument, off Fact) {
							d.Show(
								"both sequences are padded at this index",
								Simp(Fwd(carrier.TupleTakeDef), Fwd(carrier.TupleDeleteDef), Fwd(carrier.PrependEntries)),
								ByArith(off, padding.At(j)))
						})
				})),
			Case(
				"deleting a later entry keeps the added one",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					c.Do(Funext(), Derive(func(d *Argument) {
						d.FixAs[Nat]("j")
						d.Cases(d.Term("j = 0"))
						d.When(
							"the new first entry",
							func(e *Argument, zero Fact) {
								e.Show(
									"both sequences begin at x",
									zero.Rw(),
									Simp(Fwd(carrier.TupleTakeDef), Fwd(carrier.TupleDeleteDef), Fwd(carrier.PrependEntries)),
									ByArith())
							})
						d.Otherwise(
							"past the first entry",
							func(e *Argument, later Fact) {
								e.Cases(e.Term("j ≤ n"))
								e.When(
									"an entry within the face",
									func(k *Argument, in Fact) {
										k.Show(
											"skipping commutes with shifting both indices",
											Simp(Fwd(carrier.TupleTakeDef), Fwd(carrier.TupleDeleteDef), Fwd(carrier.PrependEntries)),
											ByArith(later, in))
									})
								e.Otherwise(
									"past the face",
									func(k *Argument, off Fact) {
										k.Show(
											"both tuple tails are junk",
											Simp(Fwd(carrier.TupleTakeDef), Fwd(carrier.TupleDeleteDef), Fwd(carrier.PrependEntries)),
											ByArith(later, off))
									})
							})
					}))
				})),
		))
	}),
})}

// liftTupleChoosePrepend — prepending the lift chosen for the common
// image of a lift tuple gives a lift tuple of one degree more over the same
// image.
var liftTupleChoosePrepend = liftTupleChoosePrependThm{family.Add(registry.ProofEntry{
	Name: "liftTupleChoosePrepend",
	Key:  "prop_215a8fef6aa7ca34",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀ρ:(Z → prod(M, Z)). " +
			"∀y:(num → prod(M, Z)).",
		Hypotheses: []string{
			"∀w:Z. " +
				"    (∃v:prod(M, Z). fst(v) ∈ S ∧ snd(v) ∈ P(C.source(fst(v))) ∧ a(fst(v), snd(v)) = w) ⇒ " +
				"    fst(ρ(w)) ∈ S ∧ snd(ρ(w)) ∈ P(C.source(fst(ρ(w)))) ∧ a(fst(ρ(w)), snd(ρ(w))) = w",
			"y ∈ lift_tuples(C, P, a, S, n)",
		},
		Conclusion: "«extended» ∈ lift_tuples(C, P, a, S, n + 1) ∧ " +
			"«common image»(«extended») = «common image»(y)",
		Abbrev: Abbrev{
			{Name: "extended", Text: "family_cons(ρ(«common image»(y)), y)"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		S *Expr[Set[M]],
		n *Expr[Nat],
		ρ *Arrow[Z, Prod[M, Z]],
		y *Arrow[Nat, Prod[M, Z]],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the representatives of common images",
			"the lift tuple")
		representativesCommonImages, liftTuple := hypotheses[0], hypotheses[1]
		active := b.Have(
			"the active entries represent the image",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "fst(y(j)) ∈ S ∧ " +
					"snd(y(j)) ∈ P(C.source(fst(y(j)))) ∧ " +
					"a(fst(y(j)), snd(y(j))) = «common image»(y)",
			},
			Derive(func(c *Argument) {
				c.Show(
					"unfold the entries of the lift tuple",
					BySets(c.Simplified(liftTuple, Fwd(liftTuplesDef))))
			}))
		inhabited := b.Have(
			"the zeroth entry is a representative",
			"∃v:prod(M, Z). fst(v) ∈ S ∧ snd(v) ∈ P(C.source(fst(v))) ∧ a(fst(v), snd(v)) = «common image»(y)",
			Derive(func(c *Argument) {
				c.Take(c.TermAs[Prod[M, Z]]("y(0)"))
				c.Show(
					"zero lies in the tuple's active range",
					ByArith(active.At(c.Ctx().Nat(0))))
			}))
		chosen := b.Have(
			"the chosen entry represents this image",
			"fst(ρ(«common image»(y))) ∈ S ∧ "+
				"snd(ρ(«common image»(y))) ∈ P(C.source(fst(ρ(«common image»(y))))) ∧ "+
				"a(fst(ρ(«common image»(y))), snd(ρ(«common image»(y)))) = «common image»(y)",
			By(inhabited, representativesCommonImages.At(b.TermAs[Z]("«common image»(y)"))))
		b.Show(
			"prepend the chosen representative",
			By(
				liftTuple,
				chosen,
				liftTuplePrependIn.At(C, P, a, S, n, y, b.TermAs[Prod[M, Z]]("ρ(«common image»(y))"))))
	}),
})}
