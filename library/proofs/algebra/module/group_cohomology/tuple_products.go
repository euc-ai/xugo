// tuple_products.go — the partial products of a sequence of group
// members: they lie in the group, determine an n-tuple, are recovered from
// successive quotients, and move as the faces and the tail of a tuple do.

package group_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupTupleProductDef — the product of the first j entries of a sequence of
// group members, in order: the partial products of a tuple.
var GroupTupleProductDef = groupTupleProductDefThm{family.Define(registry.DefEntry{
	Name:  "GroupTupleProductDef",
	Key:   "prop_f2c0be574e9137d6",
	Const: "group_tuple_product",
	Type:  "group_ops(C) → (num → C) → num → C",
	Equations: []string{
		"∀G:group_ops(C). ∀u:(num → C). group_tuple_product(G, u, 0) = G.one",
		"∀G:group_ops(C). ∀u:(num → C). ∀j:num. " +
			"    group_tuple_product(G, u, suc(j)) = G.mul(group_tuple_product(G, u, j), u(j))",
	},
	Reading: "The partial products u(0), u(0)·u(1), … of a tuple, the empty product being " +
		"the identity. They are the change of coordinates between the inhomogeneous cochains of " +
		"a group, functions of (u(0), …, u(n − 1)), and functions of the tuples (1, s(1), …, " +
		"s(n)) with s(j) the j-th partial product; u is recovered as u(j) = s(j)⁻¹·s(j + 1).",
})}

// GroupTupleProductsIn — the partial products of an n-tuple of a group, up to
// the n-th, lie in the group.
var GroupTupleProductsIn = groupTupleProductsInThm{family.Add(registry.ProofEntry{
	Name: "GroupTupleProductsIn", Key: "prop_d7c8ebc3c52317d9",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀n:num. ∀u:(num → A). ∀j:num.",
		Hypotheses: []string{"group_on(G)", "u ∈ group_tuples(G, n)", "j ≤ n"},
		Conclusion: "group_tuple_product(G, u, j) ∈ G.carrier",
	}, func(a *Argument, G *Expr[GroupOps[A]], n *Expr[Nat], u *Arrow[Nat, A], gon, tuple Fact) {
		entries := a.Conjuncts(
			a.Unfolded(tuple, GroupTuplesDef),
			"the active entries lie in G",
			"the tail is the identity")
		j := a.FixAs[Nat]("j")
		a.Induct(j)
		a.Base(
			"the empty product is the identity element",
			Simp(Fwd(GroupTupleProductDef)),
			By(group.OneIn.Read(gon)))
		a.Step(
			"one additional group entry keeps the partial product in the group",
			func(b *Argument, ih Fact) {
				bound := b.Assume()
				i := b.TermAs[Nat]("j")
				before := b.Have(
					"the new factor lies in the active part of the tuple",
					"j < n",
					ByArith(bound))
				past := b.Have(
					"the shorter prefix satisfies the induction bound",
					"j ≤ n",
					ByArith(before))
				partial := b.Have(
					"the shorter partial product is in the carrier",
					"group_tuple_product(G, u, j) ∈ G.carrier",
					By(ih, past))
				b.Show(
					"multiply the old product by the next entry",
					Simp(Fwd(GroupTupleProductDef)),
					By(
						before,
						partial,
						entries[0].At(i),
						group.MulIn.Read(gon).AsFact().At(
							b.TermAs[A]("group_tuple_product(G, u, j)"), b.TermAs[A]("u(j)"))))
			})
	}),
})}

// GroupTupleSuccessiveQuotients — a sequence of group members starting at the
// identity is the sequence of partial products of an n-tuple: the tuple of its
// successive left quotients.
var GroupTupleSuccessiveQuotients = groupTupleSuccessiveQuotientsThm{family.Add(registry.ProofEntry{
	Name: "GroupTupleSuccessiveQuotients", Key: "prop_7825d0f2a1ff3217",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀n:num. ∀v:(num → A).",
		Hypotheses: []string{"group_on(G)", "v(0) = G.one", "∀j:num. j ≤ n ⇒ v(j) ∈ G.carrier"},
		Conclusion: "∃u:(num → A). " +
			"    u ∈ group_tuples(G, n) ∧ (∀j:num. j ≤ n ⇒ group_tuple_product(G, u, j) = v(j))",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		n *Expr[Nat],
		v *Arrow[Nat, A],
		gon, first, members Fact,
	) {
		u, quotient := a.LetAs[Fun[Nat, A]]("u",
			"λj:num. COND(j < n, G.mul(G.inv(v(j)), v(suc(j))), G.one)")
		values := a.Have(
			"the active factors are the successive left quotients",
			"∀j:num. j < n ⇒ u(j) = G.mul(G.inv(v(j)), v(suc(j)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				active := b.Assume()
				b.Show(
					"read the active branch of the sequence",
					quotient.Rw(),
					CondRewrite(),
					By(active))
			}))
		inactive := a.Have(
			"past n the factors are identities",
			"∀j:num. n ≤ j ⇒ u(j) = G.one",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				outside := b.Assume()
				notInside := b.Have(
					"j is outside the active range",
					"¬(j < n)",
					ByArith(outside))
				b.Show(
					"read the padded branch",
					quotient.Rw(),
					CondRewrite(),
					By(notInside))
			}))
		scalars := a.Have(
			"the two entries defining each active quotient belong to G",
			"∀j:num. j < n ⇒ v(j) ∈ G.carrier ∧ v(suc(j)) ∈ G.carrier",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				active := b.Assume()
				bounds := b.Have(
					"both indices are within the prefix",
					"j ≤ n ∧ suc(j) ≤ n",
					ByArith(active))
				b.Show(
					"read the corresponding entries of v",
					By(bounds, members.At(j), members.At(b.TermAs[Nat]("suc(j)"))))
			}))
		closed := a.Have(
			"the successive quotients are group elements",
			"∀j:num. j < n ⇒ u(j) ∈ G.carrier",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				active := b.Assume()
				inverse := b.Have(
					"the inverse of v(j) belongs to G",
					"G.inv(v(j)) ∈ G.carrier",
					By(active, scalars.At(j), group.InvIn.Read(gon).AsFact().At(b.TermAs[A]("v(j)"))))
				b.Show(
					"multiply the inverse by the next group element",
					By(
						active,
						inverse,
						scalars.At(j),
						values.At(j),
						group.MulIn.Read(gon).AsFact().At(b.TermAs[A]("G.inv(v(j))"), b.TermAs[A]("v(suc(j))"))))
			}))
		tuple := a.Have(
			"the padded successive quotients form an n-tuple",
			"u ∈ group_tuples(G, n)",
			Simp(Fwd(GroupTuplesDef)),
			BySets(closed, inactive))
		partials := a.Have(
			"the partial products recover v",
			"∀j:num. j ≤ n ⇒ group_tuple_product(G, u, j) = v(j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Induct(j)
				b.Base(
					"both sequences start at the identity",
					Simp(Fwd(GroupTupleProductDef)),
					By(first))
				b.Step(
					"the quotient at the next step cancels the previous partial product",
					func(c *Argument, ih Fact) {
						bound := c.Assume()
						i := c.TermAs[Nat]("j")
						active := c.Have(
							"the current quotient is active",
							"j < n",
							ByArith(bound))
						past := c.Have(
							"the current prefix is within the range",
							"j ≤ n",
							ByArith(active))
						previous := c.Have(
							"the inductive product is the current value of v",
							"group_tuple_product(G, u, j) = v(j)",
							By(past, ih))
						factor := c.Have(
							"read the next quotient",
							"u(j) = G.mul(G.inv(v(j)), v(suc(j)))",
							By(active, values.At(i)))
						c.Show(
							"the old product times its left quotient is the new value",
							Simp(Fwd(GroupTupleProductDef)),
							previous.Rw(),
							factor.Rw(),
							By(
								active,
								scalars.At(i),
								group.MulInvCancelLeftOn.Read(gon).AsFact().At(c.TermAs[A]("v(j)"), c.TermAs[A]("v(suc(j))"))))
					})
			}))
		a.Take(u)
		a.Show(
			"the quotient tuple realizes the prescribed partial products",
			By(tuple, partials))
	}),
})}

// GroupTuplesDeterminedByProducts — two n-tuples of a group with the same
// partial products up to the n-th are equal.
var GroupTuplesDeterminedByProducts = groupTuplesDeterminedByProductsThm{family.Add(registry.ProofEntry{
	Name: "GroupTuplesDeterminedByProducts", Key: "prop_ba4b10143ac243df",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀n:num. ∀u v:(num → A).",
		Hypotheses: []string{"group_on(G)", "u ∈ group_tuples(G, n)", "v ∈ group_tuples(G, n)",
			"∀j:num. j ≤ n ⇒ group_tuple_product(G, u, j) = group_tuple_product(G, v, j)"},
		Conclusion: "u = v",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		n *Expr[Nat],
		u, v *Arrow[Nat, A],
		gon, uTuple, vTuple, products Fact,
	) {
		us := a.Conjuncts(
			a.Unfolded(uTuple, GroupTuplesDef),
			"active u entries",
			"u tail")
		vs := a.Conjuncts(
			a.Unfolded(vTuple, GroupTuplesDef),
			"active v entries",
			"v tail")
		inGroup := a.Have(
			"partial products of u lie in G",
			"∀j:num. j ≤ n ⇒ group_tuple_product(G, u, j) ∈ G.carrier",
			By(gon, uTuple, At(GroupTupleProductsIn, G, n, u)))
		a.Show(
			"each active value is determined by two consecutive products and each tail value is one",
			Funext(),
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Cases(b.Term("j < n"))
				b.When(
					"the active factors agree by left cancellation",
					func(c *Argument, inside Fact) {
						bounds := c.Have(
							"both adjacent products are in the specified range",
							"j ≤ n ∧ suc(j) ≤ n",
							ByArith(inside))
						earlier := c.Have(
							"the previous partial products agree",
							"group_tuple_product(G, u, j) = group_tuple_product(G, v, j)",
							By(bounds, products.At(j)))
						next := c.Have(
							"the next products agree",
							"group_tuple_product(G, u, suc(j)) = group_tuple_product(G, v, suc(j))",
							By(bounds, products.At(c.TermAs[Nat]("suc(j)"))))
						later := c.Have(
							"multiplying the previous products by the current factors gives equal results",
							"G.mul(group_tuple_product(G, u, j), u(j)) = G.mul(group_tuple_product(G, v, j), v(j))",
							next.Simp(Fwd(GroupTupleProductDef)),
							By(next))
						equal := c.Have(
							"the same partial product can be used on both sides",
							"G.mul(group_tuple_product(G, u, j), u(j)) = G.mul(group_tuple_product(G, u, j), v(j))",
							By(earlier, later))
						c.Show(
							"cancel that prefix",
							By(
								inside,
								bounds,
								us[0].At(j),
								vs[0].At(j),
								inGroup.At(j),
								equal,
								group.LeftCancelOn.Read(gon).AsFact().At(
									c.TermAs[A]("group_tuple_product(G, u, j)"), c.TermAs[A]("u(j)"), c.TermAs[A]("v(j)"))))
					})
				b.Otherwise(
					"the padded factors are both one",
					func(c *Argument, outside Fact) {
						bound := c.Have(
							"the index is past the active range",
							"n ≤ j",
							ByArith(outside))
						c.Show(
							"both terms read the same padding value",
							By(Normalized, bound, us[1].At(j), vs[1].At(j)))
					})
			}))
	}),
})}

// GroupTupleProductRestrict — a partial product does not change when the
// carrier of the group is restricted.
var GroupTupleProductRestrict = groupTupleProductRestrictThm{family.Add(registry.ProofEntry{
	Name: "GroupTupleProductRestrict", Key: "prop_95b573eb9136f089",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀S:set(A). ∀u:(num → A). ∀j:num.",
		Conclusion: "group_tuple_product(restrict_group(G, S), u, j) = group_tuple_product(G, u, j)",
	}, func(a *Argument, G *Expr[GroupOps[A]], S *Expr[Set[A]], u *Arrow[Nat, A], j *Expr[Nat]) {
		mul := a.Have(
			"restricting the carrier preserves the multiplication map",
			"restrict_group(G, S).mul = G.mul",
			Simp(Fwd(group.RestrictGroupDef)),
			Basic())
		a.Induct(j)
		a.Base(
			"restricting the carrier preserves the identity",
			Simp(Fwd(GroupTupleProductDef), Fwd(group.RestrictGroupDef)),
			Basic())
		a.Step(
			"restricting the carrier preserves multiplication",
			func(b *Argument, ih Fact) {
				b.Show(
					"the two recursions multiply the same factors",
					Simp(Fwd(GroupTupleProductDef)),
					By(Normalized, mul, ih))
			})
	}),
})}

// groupTupleProductNext — the partial product of j + 1 entries is that of j
// entries times the next one.
var groupTupleProductNext = groupTupleProductNextThm{family.Add(registry.ProofEntry{
	Name: "groupTupleProductNext", Key: "prop_dfc41495c1c482fc",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀u:(num → A). ∀j:num.",
		Conclusion: "group_tuple_product(G, u, j + 1) = G.mul(group_tuple_product(G, u, j), u(j))",
	}, func(a *Argument, G *Expr[GroupOps[A]], u *Arrow[Nat, A], j *Expr[Nat]) {
		succ := a.Have(
			"adding one is the successor",
			"j + 1 = suc(j)",
			ByArith())
		a.Show(
			"take one step in the recursion",
			succ.Rw(),
			Simp(Fwd(GroupTupleProductDef)),
			Basic())
	}),
})}

// GroupTupleTailProducts — the partial products of an (n + 1)-tuple past the
// first are its head times the partial products of its tail.
var GroupTupleTailProducts = groupTupleTailProductsThm{family.Add(registry.ProofEntry{
	Name: "GroupTupleTailProducts", Key: "prop_a11d1185c2f1bd37",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀n:num. ∀u:(num → A). ∀j:num.",
		Hypotheses: []string{"group_on(G)", "u ∈ group_tuples(G, n + 1)", "j ≤ n"},
		Conclusion: "group_tuple_product(G, u, j + 1) = " +
			"G.mul(u(0), group_tuple_product(G, tuple_drop(1, u), j))",
	}, func(a *Argument, G *Expr[GroupOps[A]], n *Expr[Nat], u *Arrow[Nat, A], gon, tuple Fact) {
		tail := a.TermAs[Fun[Nat, A]]("tuple_drop(1, u)")
		headTail := a.Conjuncts(
			a.Have(
				"the head and tail belong to their respective carriers",
				"u(0) ∈ G.carrier ∧ tuple_drop(1, u) ∈ group_tuples(G, n)",
				By(tuple, At(GroupTupleHeadTail, G, n, u))),
			"the head",
			"the tail")
		tailProducts := a.Have(
			"the tail has group-valued partial products",
			"∀k:num. k ≤ n ⇒ group_tuple_product(G, tuple_drop(1, u), k) ∈ G.carrier",
			By(gon, headTail[1], At(GroupTupleProductsIn, G, n, tail)))
		entries := a.Conjuncts(
			a.Unfolded(tuple, GroupTuplesDef),
			"the original active entries",
			"padding")[0]
		j := a.FixAs[Nat]("j")
		a.Induct(j)
		a.Base(
			"both singleton products are the head",
			func(b *Argument) {
				b.Assume()
				next := At(groupTupleProductNext, G, u, b.Ctx().Nat(0))
				left := group.LeftIdentityOn.Read(gon).AsFact().At(b.TermAs[A]("u(0)"))
				right := group.RightIdentityOn.Read(gon).AsFact().At(b.TermAs[A]("u(0)"))
				b.Show(
					"multiplication by the empty product does not change the head",
					By(Normalized, next, GroupTupleProductDef, headTail[0], left, right))
			})
		a.Step(
			"append the same next factor to the two products",
			func(b *Argument, ih Fact) {
				bound := b.Assume()
				k := b.TermAs[Nat]("j")
				sk := b.TermAs[Nat]("j + 1")
				bounds := b.Conjuncts(
					b.Have(
						"the shorter prefix and the next entry are active",
						"j ≤ n ∧ j + 1 < n + 1",
						ByArith(bound)),
					"the prefix bound",
					"the next entry is active")
				prev := b.Have(
					"the shorter product is the head times the shorter tail product",
					"group_tuple_product(G, u, j + 1) = G.mul(u(0), group_tuple_product(G, tuple_drop(1, u), j))",
					By(ih, bounds[0]))
				factors := b.Conjuncts(
					b.Have(
						"the tail product and next factor belong to the group",
						"group_tuple_product(G, tuple_drop(1, u), j) ∈ G.carrier ∧ u(j + 1) ∈ G.carrier",
						By(bounds[0], bounds[1], tailProducts.At(k), entries.At(sk))),
					"the product",
					"the factor")
				assoc := group.AssocOn.Read(gon).AsFact().At(
					b.TermAs[A]("u(0)"),
					b.TermAs[A]("group_tuple_product(G, tuple_drop(1, u), j)"),
					b.TermAs[A]("u(j + 1)"))
				succ := b.Have(
					"the induction index is the next index",
					"suc(j) = j + 1",
					ByArith())
				b.Show(
					"associate the head separately from the factors of the tail",
					succ.Rw(),
					By(
						prev,
						headTail[0],
						factors[0],
						factors[1],
						assoc,
						At(groupTupleProductNext, G, u, sk),
						At(groupTupleProductNext, G, tail, k),
						carrier.TupleDropDef.At(b.TermAs[Nat]("1"), u, k)))
			})
	}),
})}

// GroupTupleFaceProducts — the partial products of the i-th face of an
// (n + 1)-tuple are those of the tuple with the (i + 1)-th left out.
var GroupTupleFaceProducts = groupTupleFaceProductsThm{family.Add(registry.ProofEntry{
	Name: "GroupTupleFaceProducts", Key: "prop_6796b3a4db34129f",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀n i:num. ∀u:(num → A). ∀j:num.",
		Hypotheses: []string{"group_on(G)", "u ∈ group_tuples(G, n + 1)", "i ≤ n", "j ≤ n"},
		Conclusion: "group_tuple_product(G, «face», j) = group_tuple_product(G, u, COND(j ≤ i, j, j + 1))",
		Abbrev:     Abbrev{{Name: "face", Text: "group_tuple_face(G, n, i, u)"}},
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		n, i *Expr[Nat],
		u *Arrow[Nat, A],
		gon, tuple, index Fact,
	) {
		face := a.TermAs[Fun[Nat, A]]("«face»")
		entries := a.Conjuncts(
			a.Unfolded(tuple, GroupTuplesDef),
			"the original active entries",
			"padding")[0]
		products := a.Have(
			"the original partial products are in the group",
			"∀k:num. k ≤ n + 1 ⇒ group_tuple_product(G, u, k) ∈ G.carrier",
			By(gon, tuple, At(GroupTupleProductsIn, G, a.TermAs[Nat]("n + 1"), u)))
		j := a.FixAs[Nat]("j")
		a.Induct(j)
		a.Base(
			"both empty products equal the identity",
			func(b *Argument) {
				b.Assume()
				b.Show(
					"index zero is before the deletion",
					CondRewrite(),
					Simp(Fwd(GroupTupleProductDef)),
					ByArith())
			})
		a.Step(
			"extend the prefix before, at or after the merged pair",
			func(b *Argument, ih Fact) {
				bound := b.Assume()
				k := b.TermAs[Nat]("j")
				sk := b.TermAs[Nat]("j + 1")
				succ := b.Have(
					"the induction index is the next index",
					"suc(j) = j + 1",
					ByArith())
				jBound := b.Have(
					"the shorter product is still active",
					"j ≤ n",
					ByArith(bound))
				prev := b.Have(
					"the induction hypothesis applies to the shorter product",
					"group_tuple_product(G, «face», j) = group_tuple_product(G, u, COND(j ≤ i, j, j + 1))",
					By(ih, jBound))
				b.Do(succ.Rw(), Derive(func(c *Argument) {
					c.Cases(c.Term("j < i"))
					c.When(
						"the next factor is before the merged pair",
						func(d *Argument, before Fact) {
							bounds := d.Have(
								"both product lengths precede the deleted leg",
								"j ≤ i ∧ j + 1 ≤ i",
								ByArith(before))
							read := d.Have(
								"read the same entry as in the original tuple",
								"«face»(j) = u(j)",
								Simp(Fwd(GroupTupleFaceDef)),
								By(before))
							d.Show(
								"both products append the same entry",
								CondRewrite(),
								By(bounds, read, prev, At(groupTupleProductNext, G, face, k), At(groupTupleProductNext, G, u, k)))
						})
					c.Otherwise(
						"the next factor is at or after the merged pair",
						func(d *Argument, notBefore Fact) {
							d.Cases(d.Term("j = i"))
							d.When(
								"the next factor merges two adjacent entries",
								func(e *Argument, at Fact) {
									bounds := e.Have(
										"the shorter product precedes deletion and the longer one follows it",
										"j ≤ i ∧ ¬(j + 1 ≤ i) ∧ i < n ∧ j < n + 1 ∧ j + 1 < n + 1 ∧ j ≤ n + 1",
										ByArith(at, bound))
									read := e.Have(
										"read the product of the two entries",
										"«face»(j) = G.mul(u(j), u(j + 1))",
										Simp(Fwd(GroupTupleFaceDef)),
										By(Normalized, bounds, notBefore, at))
									members := e.Conjuncts(
										e.Have(
											"the prefix and the two entries belong to the group",
											"group_tuple_product(G, u, j) ∈ G.carrier ∧ u(j) ∈ G.carrier ∧ u(j + 1) ∈ G.carrier",
											By(bounds, products.At(k), entries.At(k), entries.At(sk))),
										"the prefix",
										"the first entry",
										"the second entry")
									assoc := group.AssocOn.Read(gon).AsFact().At(
										e.TermAs[A]("group_tuple_product(G, u, j)"), e.TermAs[A]("u(j)"), e.TermAs[A]("u(j + 1)"))
									e.Show(
										"associate the two entries with the original prefix",
										CondRewrite(),
										By(
											bounds,
											read,
											prev,
											members[0],
											members[1],
											members[2],
											assoc,
											At(groupTupleProductNext, G, face, k),
											At(groupTupleProductNext, G, u, k),
											At(groupTupleProductNext, G, u, sk)))
								})
							d.Otherwise(
								"the next factor follows the merged pair",
								func(e *Argument, after Fact) {
									bounds := e.Have(
										"both product lengths follow deletion",
										"¬(j ≤ i) ∧ ¬(j + 1 ≤ i) ∧ i < n",
										ByArith(notBefore, after, bound))
									read := e.Have(
										"read the entry one position later",
										"«face»(j) = u(j + 1)",
										Simp(Fwd(GroupTupleFaceDef)),
										By(notBefore, after, bounds))
									e.Show(
										"both products append the original entry one position later",
										CondRewrite(),
										By(bounds, read, prev, At(groupTupleProductNext, G, face, k), At(groupTupleProductNext, G, u, sk)))
								})
						})
				}))
			})
	}),
})}
