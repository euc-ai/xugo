// pullback_cochain.go — cochains pulled back along a homomorphism of
// groups f : H → G: the padded tuples of H carried to those of G, the
// pullback as a map of cochain complexes from G acting on a module to H
// acting through f, and restriction to a subgroup as the pullback along
// its inclusion, commuting with a homomorphism of the coefficients.

package group_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupTupleImages — a group homomorphism sends an n-tuple of the source,
// padded with the identity, to an n-tuple of the target.
var GroupTupleImages = groupTupleImagesThm{family.Add(registry.ProofEntry{
	Name: "GroupTupleImages",
	Key:  "prop_f81114356eaad4ea",
	Build: family.Theorem(Statement{
		Binders: "∀H:group_ops(D). ∀G:group_ops(C). ∀f:(D → C). ∀n:num. ∀t:(num → D).",
		Hypotheses: []string{
			"group_homomorphism(H, G, f)",
			"t ∈ group_tuples(H, n)",
		},
		Conclusion: "(λi:num. f(t(i))) ∈ group_tuples(G, n)",
	}, func(
		a *Argument,
		H *Expr[GroupOps[D]],
		G *Expr[GroupOps[C]],
		f *Arrow[D, C],
		n *Expr[Nat],
		t *Arrow[Nat, D],
		given Fact,
	) {
		facts := a.Conjuncts(
			given,
			"f is a group homomorphism",
			"t is a padded H-tuple")
		one := group_homomorphism.MapOne.Read(facts[0])
		entries := a.Have(
			"a tuple entry is in the source group before the padding",
			"∀i:num. i < n ⇒ t(i) ∈ H.carrier",
			BySets(facts[1], GroupTuplesDef.At(H, n)))
		padding := a.Have(
			"a tuple entry at or after the length is the source identity",
			"∀i:num. n ≤ i ⇒ t(i) = H.one",
			BySets(facts[1], GroupTuplesDef.At(H, n)))
		a.Do(Simp(Fwd(GroupTuplesDef)))
		a.Show(
			"the image has entries in G and the padding is G.one",
			BySets(entries, padding, one, group_homomorphism.MapIn.Read(facts[0])))
	}),
})}

// groupFaceImages — Reading a shortened face after a group homomorphism
// gives the same result as taking the face of the mapped tuple.
var groupFaceImages = groupFaceImagesThm{family.Add(registry.ProofEntry{
	Name: "groupFaceImages",
	Key:  "prop_d014f35a0ea1402c",
	Build: family.Theorem(Statement{
		Binders: "∀H:group_ops(D). ∀G:group_ops(C). ∀f:(D → C). ∀n i:num. ∀t:(num → D).",
		Hypotheses: []string{
			"group_homomorphism(H, G, f)",
			"t ∈ group_tuples(H, n + 1)",
		},
		Conclusion: "(λj:num. f(group_tuple_face(H, n, i, t, j))) = " +
			"group_tuple_face(G, n, i, λj:num. f(t(j)))",
	}, func(
		a *Argument,
		H *Expr[GroupOps[D]],
		G *Expr[GroupOps[C]],
		f *Arrow[D, C],
		n, i *Expr[Nat],
		t *Arrow[Nat, D],
		given Fact,
	) {
		facts := a.Conjuncts(
			given,
			"f is a group homomorphism",
			"t is a padded H-tuple")
		one := group_homomorphism.MapOne.Read(facts[0])
		a.Do(Funext())
		a.FixAs[Nat]("j")
		a.Cases(a.Term("j < i"))
		a.When(
			"each earlier entry just maps by f",
			func(b *Argument, before Fact) {
				b.Show(
					"the two faces read the same entry",
					Simp(Fwd(GroupTupleFaceDef), Fwd(before)),
					Basic())
			})
		a.Otherwise(
			"the later entries use the shortened face formula",
			func(b *Argument, after Fact) {
				b.Cases(b.Term("i < n"))
				b.When(
					"the interior face multiplies the two neighboring entries",
					func(c *Argument, interior Fact) {
						c.Cases(c.Term("j = i"))
						c.When(
							"at i the map preserves the product",
							func(d *Argument, atI Fact) {
								theBounds := d.Have(
									"both positions lie before the tuple padding",
									"i < n + 1 ∧ i + 1 < n + 1",
									ByArith(interior))
								inH := d.Have(
									"both factors belong to the source group",
									"t(i) ∈ H.carrier ∧ t(i + 1) ∈ H.carrier",
									BySets(facts[1], theBounds, GroupTuplesDef))
								irreflexive := d.Have(
									"i does not precede itself",
									"¬(i < i)",
									ByArith())
								d.Show(
									"map the two neighboring factors and their product",
									Simp(Fwd(GroupTupleFaceDef), Fwd(atI), Fwd(irreflexive), Fwd(interior)),
									By(inH, facts[0], group_homomorphism.MapMul.At(H, G, f, t.Apply(i), d.TermAs[D]("t(i + 1)"))))
							})
						c.Otherwise(
							"past i the next entry is used",
							func(d *Argument, later Fact) {
								swapped := d.Have(
									"i differs from j",
									"i ≠ j",
									By(later))
								d.Show(
									"the two formulas read that same entry",
									Simp(Fwd(GroupTupleFaceDef), Fwd(after), Fwd(interior), Fwd(later), Fwd(swapped)),
									Basic())
							})
					})
				b.Otherwise(
					"the terminal face pads with the identity",
					func(c *Argument, terminal Fact) {
						c.Show(
							"the homomorphism preserves the identity",
							Simp(Fwd(GroupTupleFaceDef), Fwd(after), Fwd(terminal)),
							By(one))
					})
			})
	}),
})}

// GroupTupleImagesOnto — along a group homomorphism onto the target every
// n-tuple of the target is the image of an n-tuple of the source.
var GroupTupleImagesOnto = groupTupleImagesOntoThm{family.Add(registry.ProofEntry{
	Name: "GroupTupleImagesOnto",
	Key:  "prop_14ae500aa4f2f887",
	Build: family.Theorem(Statement{
		Binders: "∀H:group_ops(D). ∀G:group_ops(C). ∀f:(D → C). ∀n:num. ∀u:(num → C).",
		Hypotheses: []string{
			"group_homomorphism(H, G, f)",
			"image(f, H.carrier) = G.carrier",
			"u ∈ group_tuples(G, n)",
		},
		Conclusion: "∃t:(num → D). t ∈ group_tuples(H, n) ∧ (λi:num. f(t(i))) = u",
		Abbrev: Abbrev{
			{Name: "liftedTuple", Text: "λi:num. COND(i < n, inverse_on(H.carrier, f, u(i)), H.one)"},
		},
	}, func(
		a *Argument,
		H *Expr[GroupOps[D]],
		G *Expr[GroupOps[C]],
		f *Arrow[D, C],
		n *Expr[Nat],
		u *Arrow[Nat, C],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"f is a group homomorphism",
			"f is onto",
			"u is a padded tuple")
		carrier := a.TermAs[Set[D]]("H.carrier")
		imageEntries := a.Have(
			"each entry before padding lies in the image",
			"∀i:num. i < n ⇒ u(i) ∈ image(f, H.carrier)",
			BySets(parts[1], parts[2], GroupTuplesDef.At(G, n)))
		padding := a.Have(
			"the remaining entries of u equal the identity",
			"∀i:num. n ≤ i ⇒ u(i) = G.one",
			BySets(parts[2], GroupTuplesDef.At(G, n)))
		inputs := a.Have(
			"the chosen lifts of active entries belong to H",
			"∀i:num. i < n ⇒ inverse_on(H.carrier, f, u(i)) ∈ H.carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				bound := b.Assume()
				b.Show(
					"the chosen preimage belongs to the source group",
					By(bound, imageEntries.At(i), functions.InverseOnIn.At(carrier, f, u.Apply(i))))
			}))
		lifts := a.Have(
			"the chosen lifts map to their target entries",
			"∀i:num. i < n ⇒ f(inverse_on(H.carrier, f, u(i))) = u(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				bound := b.Assume()
				b.Show(
					"the chosen preimage maps to the given entry",
					By(bound, imageEntries.At(i), functions.InverseOnRight.At(carrier, f, u.Apply(i))))
			}))
		liftEntries := a.Have(
			"the lift has entries in H before the padding",
			"∀i:num. i < n ⇒ «liftedTuple»(i) ∈ H.carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				before := b.Assume()
				b.Show(
					"it is the chosen preimage",
					Simp(Fwd(before)),
					By(before, inputs.At(i)))
			}))
		liftPadding := a.Have(
			"the lift has identity entries from n on",
			"∀i:num. n ≤ i ⇒ «liftedTuple»(i) = H.one",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				atLeast := b.Assume()
				after := b.Have(
					"the index is past the active entries",
					"¬(i < n)",
					ByArith(atLeast))
				b.Show(
					"the padding is the identity",
					Simp(Fwd(after)),
					Basic())
			}))
		padded := a.Have(
			"the lift is a padded tuple of H",
			"«liftedTuple» ∈ group_tuples(H, n)",
			Simp(Fwd(GroupTuplesDef)),
			BySets(liftEntries, liftPadding))
		a.Take(a.TermAs[Fun[Nat, D]]("«liftedTuple»"))
		a.Show(
			"the lift maps to u",
			SplitConj(
				Case(
					"the lift is a tuple",
					By(padded)),
				Case(
					"the image is u pointwise",
					Funext(),
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						b.Cases(b.Term("i < n"))
						b.When(
							"before padding we use a selected preimage",
							func(c *Argument, before Fact) {
								c.Show(
									"the mapped entry is the original entry",
									Simp(Fwd(before)),
									By(before, lifts.At(i)))
							})
						b.Otherwise(
							"past the active entries both sides use the identity",
							func(c *Argument, after Fact) {
								bound := c.Have(
									"padding begins at n",
									"n ≤ i",
									ByArith(after))
								c.Show(
									"the homomorphism sends the source identity to the target identity",
									Simp(Fwd(after)),
									By(bound, padding.At(i), group_homomorphism.MapOne.Read(parts[0])))
							})
					})),
			))
	}),
})}

// pullbackCochainDifferential — Pullback along a group homomorphism
// commutes with the coboundary under the pulled-back action.
var pullbackCochainDifferential = pullbackCochainDifferentialThm{family.Add(registry.ProofEntry{
	Name: "pullbackCochainDifferential",
	Key:  "prop_75d80e77eeca129a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:group_ops(D). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀f:(D → C). " +
			"∀n:num. " +
			"∀c:((num → C) → B).",
		Hypotheses: []string{"group_homomorphism(H, G, f)"},
		Conclusion: "«pullback»(n + 1, group_coboundary(R, G, M, act, n, c)) = " +
			"group_coboundary(R, H, M, (λh:D. act(f(h))), n, «pullback»(n, c))",
		Abbrev: Abbrev{
			{Name: "pullback", Text: "λk:num. group_cochain_pullback(H, M, f, k)"},
			{Name: "groupTupleImage", Text: "λt:(num → D). λj:num. f(t(j))"},
			{Name: "sourceSummand", Text: "λt:(num → D). λi:num. " +
				"    M.smul(alternating_sign(R.one, R.neg, i + 1), " +
				"        c(group_tuple_face(G, n, i, «groupTupleImage»(t))))"},
			{Name: "targetSummand", Text: "λt:(num → D). λi:num. " +
				"    M.smul(alternating_sign(R.one, R.neg, i + 1), " +
				"        «pullback»(n, c, group_tuple_face(H, n, i, t)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		H *Expr[GroupOps[D]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		f *Arrow[D, C],
		n *Expr[Nat],
		c *Arrow[Fun[Nat, C], B],
		hom Fact,
	) {
		hOn := a.Have(
			"H is a group",
			"group_on(H)",
			By(group_homomorphism.Source.Read(hom)))
		a.Do(Funext())
		t := a.FixAs[Fun[Nat, D]]("t")
		a.Cases(a.Term("t ∈ group_tuples(H, n + 1)"))
		a.Otherwise(
			"both sides vanish outside the H-tuples",
			func(b *Argument, outside Fact) {
				b.Show(
					"evaluate the two false guards",
					Simp(Fwd(GroupCochainPullbackDef), Fwd(GroupCoboundaryDef), Fwd(outside)),
					Basic())
			})
		a.When(
			"the tuple and its image are read on the same faces",
			func(b *Argument, inH Fact) {
				image := b.Have(
					"the image tuple is a G-tuple",
					"«groupTupleImage»(t) ∈ group_tuples(G, n + 1)",
					By(hom, inH, GroupTupleImages.At(H, G, f, b.TermAs[Nat]("n + 1"), t)))
				tail := b.Have(
					"the tail is an H-tuple",
					"tuple_drop(1, t) ∈ group_tuples(H, n)",
					By(inH, At(GroupTupleHeadTail, H, n, t)))
				mappedTail := b.Have(
					"the image of the tail is the tail of the image",
					"(λj:num. f(tuple_drop(1, t, j))) = tuple_drop(1, «groupTupleImage»(t))",
					Funext(),
					StripQuant(),
					Simp(Fwd(carrier.TupleDropDef)),
					Basic())
				equal := b.Have(
					"the pointwise contributions of each face are the same",
					"∀i:num. i ≤ n ⇒ «sourceSummand»(t, i) = «targetSummand»(t, i)",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						index := d.Assume()
						face := d.Have(
							"the face is an H-tuple",
							"group_tuple_face(H, n, i, t) ∈ group_tuples(H, n)",
							By(hOn, inH, index, At(GroupTupleFaceIn, H, n, i, t)))
						agrees := d.Have(
							"mapping the face gives the face of the mapped tuple",
							"(λj:num. f(group_tuple_face(H, n, i, t, j))) = group_tuple_face(G, n, i, «groupTupleImage»(t))",
							By(hom, inH, At(groupFaceImages, H, G, f, n, i, t)))
						d.Show(
							"pullback reads the matching face",
							Simp(Fwd(GroupCochainPullbackDef), Fwd(face)),
							By(agrees))
					}))
				sum := b.Have(
					"the two face sums agree",
					"module_sum(M.add, M.zero, {i:num | i ≤ n}, «sourceSummand»(t)) = "+
						"module_sum(M.add, M.zero, {i:num | i ≤ n}, «targetSummand»(t))",
					BySets(
						equal,
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Fun2[B, B, B]]("M.add"), b.TermAs[B]("M.zero"), b.TermAs[Set[Nat]]("{i:num | i ≤ n}"),
							b.TermAs[Fun[Nat, B]]("«sourceSummand»(t)"), b.TermAs[Fun[Nat, B]]("«targetSummand»(t)"))))
				expanded := b.Simplified(sum, Fwd(GroupCochainPullbackDef))
				b.Show(
					"the two tail terms are equal and the face sums agree",
					Simp(Fwd(GroupCochainPullbackDef), Fwd(inH), Fwd(GroupCoboundaryDef), Fwd(image)),
					By(tail, mappedTail, expanded))
			})
	}),
})}

// pullbackCochainLinear — Pullback of cochains is linear by its value at each tuple.
var pullbackCochainLinear = pullbackCochainLinearThm{family.Add(registry.ProofEntry{
	Name: "pullbackCochainLinear",
	Key:  "prop_803210fa8322b30b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀H:group_ops(D). " +
			"∀f:(D → C). " +
			"∀n:num.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"group_module(R, H, M, λh:D. act(f(h)))",
		},
		Conclusion: "module_homomorphism(R, " +
			"    complex_module(«ambientCochains», n), " +
			"    complex_module(«sourceCochains», n), " +
			"    «pullback»(n))",
		Abbrev: Abbrev{
			{Name: "ambientCochains", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "sourceCochains", Text: "group_cochain_complex(R, H, M, (λh:D. act(f(h))))"},
			{Name: "pullback", Text: "λk:num. group_cochain_pullback(H, M, f, k)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		H *Expr[GroupOps[D]],
		f *Arrow[D, C],
		n *Expr[Nat],
		ambient, pulled Fact,
	) {
		type Cochain = Fun[Fun[Nat, C], B]
		ambientComplex := a.Have(
			"the ambient cochains form a complex",
			"cochain_complex(R, «ambientCochains»)",
			By(ambient, GroupCochainComplex.At(R, G, M, act)))
		pulledAction := a.TermAs[Fun2[D, B, B]]("λh:D. act(f(h))")
		targetComplex := a.Have(
			"the source cochains form a complex",
			"cochain_complex(R, «sourceCochains»)",
			By(pulled, GroupCochainComplex.At(R, H, M, pulledAction)))
		original := group_module.GroupModuleModule.Read(ambient)
		additive := module.AddGroupOn.Read(original)
		a.Show(
			"pullback is linear",
			module_homomorphism.ModuleHomomorphismDef.Intro(
				Case(
					"the ambient degree is a module",
					By(cochain_complex.CochainModules.Read(ambientComplex).At(n))),
				Case(
					"the source degree is a module",
					By(cochain_complex.CochainModules.Read(targetComplex).At(n))),
				Case(
					"pullback gives supported functions with values in the coefficient module",
					Simp(
						Fwd(chain_complex.ComplexModuleDef),
						Fwd(GroupCochainComplexDef),
						Fwd(function_module.FunModuleDef)),
					Derive(func(b *Argument) {
						b.FixAs[Cochain]("u")
						inAmbient := b.Assume()
						b.Show(
							"the mapped value belongs to the module and all other values are zero",
							Simp(Fwd(GroupCochainPullbackDef)),
							BySets(Normalized, inAmbient, group.OneIn.Read(additive), function_module.FunModuleDef))
					})),
				Case(
					"pullback distributes over addition pointwise",
					Derive(func(b *Argument) {
						b.FixAs[Cochain]("u")
						b.FixAs[Cochain]("v")
						b.Assume()
						b.Do(Funext())
						b.FixAs[Fun[Nat, D]]("t")
						b.Cases(b.Term("t ∈ group_tuples(H, n)"))
						b.When(
							"inside the source support the summands are unchanged",
							func(d *Argument, onSupport Fact) {
								d.Show(
									"the formula is pointwise addition",
									Simp(Fwd(GroupCochainPullbackDef), Fwd(function_module.FunAddDef), Fwd(onSupport)),
									Basic())
							})
						b.Otherwise(
							"outside the support both values are zero",
							func(d *Argument, outside Fact) {
								zero := d.Have(
									"zero plus zero is zero",
									"M.add(M.zero, M.zero) = M.zero",
									By(group.OneIn.Read(additive), group.LeftIdentityOn.Read(additive)))
								d.Show(
									"the masked values add to zero",
									Simp(Fwd(GroupCochainPullbackDef), Fwd(function_module.FunAddDef), Fwd(outside), Fwd(zero)),
									Basic())
							})
					})),
				Case(
					"pullback distributes over scalar multiplication pointwise",
					Derive(func(b *Argument) {
						r := b.FixAs[A]("r")
						b.FixAs[Cochain]("u")
						source := b.Assume()
						b.Do(Funext())
						b.FixAs[Fun[Nat, D]]("t")
						b.Cases(b.Term("t ∈ group_tuples(H, n)"))
						b.When(
							"inside the source support the value is unchanged",
							func(d *Argument, onSupport Fact) {
								d.Show(
									"the formula is pointwise scalar multiplication",
									Simp(Fwd(GroupCochainPullbackDef), Fwd(function_module.FunSmulDef), Fwd(onSupport)),
									Basic())
							})
						b.Otherwise(
							"outside the support scalar multiplication preserves zero",
							func(d *Argument, outside Fact) {
								zero := d.Have(
									"a scalar annihilates the zero vector",
									"M.smul(r, M.zero) = M.zero",
									By(original, source, module.SmulZero.At(R, M, r)))
								d.Show(
									"the masked values are both zero",
									Simp(Fwd(GroupCochainPullbackDef), Fwd(function_module.FunSmulDef), Fwd(outside), Fwd(zero)),
									Basic())
							})
					})),
			))
	}),
})}

// GroupHomCochainPullback — a homomorphism of groups f : H → G carries the
// cochains of G with coefficients in a G-module to those of H acting
// through f, as a map of cochain complexes.
var GroupHomCochainPullback = groupHomCochainPullbackThm{family.Add(registry.ProofEntry{
	Name: "GroupHomCochainPullback",
	Key:  "prop_527504c87738c141",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:group_ops(D). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀f:(D → C).",
		Hypotheses: []string{
			"group_homomorphism(H, G, f)",
			"group_module(R, G, M, act)",
		},
		Conclusion: "cochain_map(R, " +
			"    group_cochain_complex(R, G, M, act), " +
			"    group_cochain_complex(R, H, M, (λh:D. act(f(h)))), " +
			"    λk:num. group_cochain_pullback(H, M, f, k))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		H *Expr[GroupOps[D]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		f *Arrow[D, C],
		hom, acts Fact,
	) {
		pulled := a.Have(
			"H acts on the module through f",
			"group_module(R, H, M, λh:D. act(f(h)))",
			By(hom, acts, group_module.GroupModuleAlongHom.At(R, H, G, M, act, f)))
		a.Show(
			"pullback is linear in each degree and commutes with the coboundary",
			Simp(Fwd(cochain_complex.CochainMapDef)),
			SplitConj(
				Case(
					"degreewise linearity",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						b.Show(
							"pullback is linear in each degree",
							By(acts, pulled, pullbackCochainLinear.At(R, G, M, act, H, f, n)))
					})),
				Case(
					"the differential square commutes",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						c := b.FixAs[Fun[Fun[Nat, C], B]]("c")
						b.Assume()
						b.Show(
							"use the same tuple faces after the group map",
							By(hom, pullbackCochainDifferential.At(R, H, G, M, act, f, n, c)))
					})),
			))
	}),
})}

// subgroupTuplesSubset — The padded tuples of a subgroup are ambient tuples.
var subgroupTuplesSubset = subgroupTuplesSubsetThm{family.Add(registry.ProofEntry{
	Name: "subgroupTuplesSubset",
	Key:  "prop_acfde4336d0f4325",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(C). ∀H:set(C). ∀n:num.",
		Hypotheses: []string{"H ⊆ G.carrier"},
		Conclusion: "group_tuples(restrict_group(G, H), n) ⊆ group_tuples(G, n)",
	}, func(a *Argument, G *Expr[GroupOps[C]], H *Expr[Set[C]], n *Expr[Nat], subset Fact) {
		a.Show(
			"the subgroup retains the identity and its entries belong to G",
			Simp(Fwd(set_basic.SubsetDef), Fwd(GroupTuplesDef), Fwd(group.RestrictGroupDef)),
			By(subset, set_basic.SubsetDef))
	}),
})}

// SubgroupRestrictionCochainMap — restriction of cochains to a subgroup is
// a map of cochain complexes: it is the pullback along the inclusion of
// the subgroup.
var SubgroupRestrictionCochainMap = subgroupRestrictionCochainMapThm{family.Add(registry.ProofEntry{
	Name: "SubgroupRestrictionCochainMap",
	Key:  "prop_afde6d2cffcedaaa",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀H:set(C).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"subgroup(G, H)",
		},
		Conclusion: "cochain_map(R, " +
			"    group_cochain_complex(R, G, M, act), " +
			"    group_cochain_complex(R, restrict_group(G, H), M, act), " +
			"    λk:num. group_cochain_pullback(restrict_group(G, H), M, λx:C. x, k))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		H *Expr[Set[C]],
		acts, subgroup Fact,
	) {
		groupOn := a.Have(
			"G is a group",
			"group_on(G)",
			By(group_action.ActingGroup.Read(group_module.GroupModuleAction.Read(acts))))
		inclusion := a.Have(
			"the inclusion of H is a homomorphism",
			"group_homomorphism(restrict_group(G, H), G, λx:C. x)",
			Simp(Fwd(group_homomorphism.GroupHomomorphism)),
			BySets(groupOn, subgroup, group.SubgroupGroupOn.At(G, H)))
		a.Show(
			"restriction is the pullback along the inclusion",
			By(
				acts,
				inclusion,
				GroupHomCochainPullback.At(
					R, a.TermAs[GroupOps[C]]("restrict_group(G, H)"), G, M, act, a.TermAs[Fun[C, C]]("λx:C. x"))))
	}),
})}

// restrictionCoefficientSquare — restriction to a subgroup commutes with
// applying a coefficient map that sends zero to zero.
var restrictionCoefficientSquare = restrictionCoefficientSquareThm{family.Add(registry.ProofEntry{
	Name: "restrictionCoefficientSquare",
	Key:  "prop_9b8ee4b141c13579",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀N:module_ops(A, D). " +
			"∀f:(B → D). " +
			"∀H:set(C). " +
			"∀n:num. " +
			"∀c:((num → C) → B).",
		Hypotheses: []string{
			"f(M.zero) = N.zero",
		},
		Conclusion: "«restriction»(N, n, λt:(num → C). f(c(t))) = " +
			"(λt:(num → C). f(«restriction»(M, n, c, t)))",
		Abbrev: Abbrev{
			{Name: "restriction", Text: "λN:module_ops(A, B). λk:num. " +
				"    group_cochain_pullback(restrict_group(G, H), N, λx:C. x, k)"},
		},
	}, func(
		a *Argument,
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		N *Expr[ModuleOps[A, D]],
		f *Arrow[B, D],
		H *Expr[Set[C]],
		n *Expr[Nat],
		c *Arrow[Fun[Nat, C], B],
		zero Fact,
	) {
		a.Do(Funext())
		a.FixAs[Fun[Nat, C]]("t")
		a.Cases(a.Term("t ∈ group_tuples(restrict_group(G, H), n)"))
		a.When(
			"on a tuple of H both sides read f(c(t))",
			func(b *Argument, inH Fact) {
				b.Show(
					"the two restrictions keep the value at t",
					Simp(Fwd(GroupCochainPullbackDef), Fwd(inH)),
					Basic())
			})
		a.Otherwise(
			"off the tuples of H both sides are zero",
			func(b *Argument, outside Fact) {
				b.Show(
					"f sends the zero of M to the zero of N",
					Simp(Fwd(GroupCochainPullbackDef), Fwd(outside)),
					By(zero))
			})
	}),
})}
