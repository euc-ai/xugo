// Chains of lifts of points and the paths among them: membership in the
// paths and the trees read off their definitions, the paths of length one,
// prefixes, a lift put in front of a path and the tail behind it, the push of
// a path along chosen arrows, deleting an entry, and the paths through a
// coface. A chain is its length and its entries, and the chapter's chain
// operations act on the entries by carrier's tuple operations (tuple_single,
// family_cons, tuple_drop, tuple_take, tuple_delete), whose laws the proofs
// here cite.

package godement_trees

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

type pointLift = Prod[I, Z]

// GodementPathMembership — a path of length L is a chain of length L whose
// entries lift points of the family to the objects chosen above them and are
// a tuple of its length.
var GodementPathMembership = godementPathMembershipThm{family.Add(registry.ProofEntry{
	Name: "GodementPathMembership",
	Key:  "prop_56bb4f8541d44ced",
	Build: family.Theorem("∀X:set(I). "+
		"∀P:(I → A → set(Z)). "+
		"∀U:A. "+
		"∀o:(prod(num, num → prod(I, Z)) → A). "+
		"∀L:num. "+
		"∀c:prod(num, num → prod(I, Z)). "+
		"    c ∈ godement_paths(X, P, U, o, L) ⇔ "+
		"    fst(c) = L ∧ "+
		"    (∀j:num. "+
		"        j < L ⇒ "+
		"        fst(snd(c, j)) ∈ X ∧ "+
		"        snd(snd(c, j)) ∈ P(fst(snd(c, j)), COND(j = 0, U, o(godement_chain_prefix(c, j))))) ∧ "+
		"    tuple(fst(c), snd(c))",
		func(
			a *Argument,
			X *Expr[Set[I]],
			P *Expr[Fun3[I, A, Z, Bool]],
			U *Expr[A],
			o *Arrow[Prod[Nat, Fun[Nat, Prod[I, Z]]], A],
			L *Expr[Nat],
			c *Expr[Prod[Nat, Fun[Nat, Prod[I, Z]]]],
		) {
			a.Do(
				Unfold(GodementPathsDef),
				BySets(Normalized),
			)
		}),
})}

// GodementTreeMembership — a tree of degree n gives every path of length at
// most n + 1 through its own choices a neighbourhood of the last point and a
// lift to it, and a section at the paths of full length.
var GodementTreeMembership = godementTreeMembershipThm{family.Add(registry.ProofEntry{
	Name: "GodementTreeMembership",
	Key:  "prop_bd26061cf2769090",
	Build: family.Theorem("∀C:category_ops(A, M). "+
		"∀X:set(I). "+
		"∀P:(I → A → set(Z)). "+
		"∀F:(A → module_ops(B, D)). "+
		"∀n:num. "+
		"∀U:A. "+
		"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). "+
		"    τ ∈ godement_trees(C, X, P, F, n, U) ⇔ "+
		"    ∀c:prod(num, num → prod(I, Z)). ∀L:num. "+
		"        0 < L ∧ "+
		"        L ≤ n + 1 ∧ "+
		"        c ∈ godement_paths(X, P, U, λe:prod(num, num → prod(I, Z)). fst(τ(e)), L) ⇒ "+
		"        fst(τ(c)) ∈ C.objects ∧ "+
		"        fst(snd(τ(c))) ∈ P(fst(snd(c, L - 1)), fst(τ(c))) ∧ "+
		"        (L = n + 1 ⇒ snd(snd(τ(c))) ∈ F(fst(τ(c))).carrier)",
		func(
			a *Argument,
			C *Expr[CategoryOps[A, M]],
			X *Expr[Set[I]],
			P *Expr[Fun3[I, A, Z, Bool]],
			F *Arrow[A, ModuleOps[B, D]],
			n *Expr[Nat],
			U *Expr[A],
			τ *Arrow[Prod[Nat, Fun[Nat, Prod[I, Z]]], Prod[A, Prod[Z, D]]],
		) {
			a.Do(
				Unfold(GodementTreesDef),
				BySets(Normalized),
			)
		}),
})}

// GodementSinglePath — the paths of length one are the chains of one entry,
// that entry a lift to U of a point of the family.
var GodementSinglePath = godementSinglePathThm{family.Add(registry.ProofEntry{
	Name: "GodementSinglePath",
	Key:  "prop_a62fe2d4f1d24e1e",
	Build: family.Theorem(Statement{
		Binders: "∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀U:A. " +
			"∀o:(prod(num, num → prod(I, Z)) → A). " +
			"∀c:prod(num, num → prod(I, Z)).",
		Conclusion: "c ∈ godement_paths(X, P, U, o, 1) ⇔ " +
			"∃q:prod(I, Z). q ∈ godement_lifts(X, P, U) ∧ c = «singlePath»(q)",
	}, func(
		a *Argument,
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		U *Expr[A],
		o *Arrow[liftPath, A],
		c *Expr[liftPath],
	) {
		one := a.TermAs[Nat]("1")
		path := GodementPathMembership.At(X, P, U, o, one, c)
		a.Iff()
		a.Forward(
			"a path of length one is the chain of its one entry",
			func(b *Argument, in Fact) {
				read := b.Have(
					"the path has length one and an entry over U, its entries a tuple of that length",
					"fst(c) = 1 ∧ "+
						"(∀j:num. "+
						"    j < 1 ⇒ "+
						"    fst(snd(c, j)) ∈ X ∧ "+
						"    snd(snd(c, j)) ∈ P(fst(snd(c, j)), COND(j = 0, U, o(godement_chain_prefix(c, j))))) ∧ "+
						"tuple(fst(c), snd(c))",
					By(in, path))
				laws := b.Conjuncts(
					read,
					"the length is one",
					"the entry lies over U",
					"the entries are a tuple of the length")
				positive := b.Have(
					"the index zero is below one",
					"0 < 1",
					ByArith())
				entry := b.Have(
					"the entry is a lift to U",
					"snd(c, 0) ∈ godement_lifts(X, P, U)",
					BySets(positive, laws[1].At(b.TermAs[Nat]("0")), GodementLiftsDef.At(X, P, U)))
				entries := b.Have(
					"the entries are the one-tuple of the first entry",
					"snd(c) = tuple_single(snd(c, 0))",
					Funext(),
					Derive(func(d *Argument) {
						d.FixAs[Nat]("m")
						split := d.Have(
							"m is zero or not below one",
							"m = 0 ∨ ¬(m < 1)",
							ByArith())
						d.Show(
							"at zero the entry, after it junk",
							Simp(Fwd(carrier.TupleSingleDef)),
							By(
								Normalized,
								split,
								laws[0],
								laws[2],
								carrier.TupleDef.At(d.TermAs[Nat]("fst(c)"), d.TermAs[Fun[Nat, pointLift]]("snd(c)"))))
					}))
				b.Take(b.TermAs[pointLift]("snd(c, 0)"))
				b.Show(
					"c is the chain of its entry",
					By(Normalized, entry, entries, laws[0], pairs.PairEta.At(c)))
			})
		a.Backward(
			"the chain of a lift to U is a path of length one",
			func(b *Argument, single Fact) {
				_, parts := b.UnpackAs[pointLift](single, "q")
				h := b.Conjuncts(
					parts,
					"q is a lift to U",
					"c is the chain of q")
				entries := b.TermAs[Fun[Nat, pointLift]]("tuple_single(q)")
				lift := b.Have(
					"q lifts a point of the family to U",
					"fst(q) ∈ X ∧ snd(q) ∈ P(fst(q), U)",
					BySets(h[0], GodementLiftsDef.At(X, P, U)))
				length := b.Have(
					"c has length one",
					"fst(c) = 1",
					By(Normalized, h[1], pairs.Fst.At(one, entries)))
				entry := b.Have(
					"the one entry of c lies over U",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < 1",
						},
						Conclusion: "fst(snd(c, j)) ∈ X ∧ " +
							"snd(snd(c, j)) ∈ P(fst(snd(c, j)), COND(j = 0, U, o(godement_chain_prefix(c, j))))",
					},
					Derive(func(d *Argument) {
						d.FixAs[Nat]("j")
						zero := d.Have(
							"j is zero",
							"j = 0",
							ByArith(d.Assume()))
						d.Show(
							"the entry at zero is q",
							By(
								Normalized,
								h[1],
								zero,
								lift,
								pairs.Snd.At(one, entries),
								carrier.TupleSingleDef.Inst[pointLift]()))
					}))
				tail := b.Have(
					"its entries are a tuple of its length",
					"tuple(fst(c), snd(c))",
					Unfold(carrier.TupleDef),
					Derive(func(d *Argument) {
						d.FixAs[Nat]("j")
						later := d.Have(
							"j is not zero",
							"j ≠ 0",
							ByArith(d.Assume(), length))
						d.Show(
							"the entries after zero are junk",
							By(Normalized, h[1], later, pairs.Snd.At(one, entries), carrier.TupleSingleDef.Inst[pointLift]()))
					}))
				b.Show(
					"so c is a path of length one",
					By(length, entry, tail, path))
			})
	}),
})}

// GodementNestedPrefix — for i ≤ j, the prefix of length i of the prefix of
// length j of a chain is its prefix of length i.
var GodementNestedPrefix = godementNestedPrefixThm{family.Add(registry.ProofEntry{
	Name: "GodementNestedPrefix",
	Key:  "prop_9aa4dacab9019771",
	Build: family.Theorem(Statement{
		Binders: "∀c:prod(num, num → E). ∀i j:num.",
		Hypotheses: []string{
			"i ≤ j",
		},
		Conclusion: "godement_chain_prefix(godement_chain_prefix(c, j), i) = godement_chain_prefix(c, i)",
	},
		func(a *Argument, c *Expr[Prod[Nat, Fun[Nat, E]]], i, j *Expr[Nat], below Fact) {
			a.Show(
				"both prefixes have length i, and the first i of the first j entries are the first i",
				Unfold(GodementChainPrefixDef),
				Simp(Fwd(pairs.Snd)),
				By(Normalized, below, carrier.TakeTake.At(i, j, a.TermAs[Fun[Nat, E]]("snd(c)"))))
		}),
})}

// GodementPrefixIsPath gives the path of shorter length with the same initial entries and choices.
var GodementPrefixIsPath = godementPrefixIsPathThm{family.Add(registry.ProofEntry{
	Name: "GodementPrefixIsPath",
	Key:  "prop_91de47bd049321d9",
	Build: family.Theorem(Statement{
		Binders: "∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀U:A. " +
			"∀o:(prod(num,num→prod(I,Z))→A). " +
			"∀L:num. " +
			"∀c:prod(num,num→prod(I,Z)). " +
			"∀m:num.",
		Hypotheses: []string{"c∈godement_paths(X,P,U,o,L)", "m≤L"},
		Conclusion: "godement_chain_prefix(c,m)∈godement_paths(X,P,U,o,m)",
	}, func(
		b *Argument,
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		U *Expr[A],
		o *Arrow[liftPath, A],
		L *Expr[Nat],
		c *Expr[liftPath],
		m *Expr[Nat],
		h Fact,
	) {
		hyp := b.Conjuncts(
			h,
			"the original path",
			"the bound on the prefix")
		orig := b.Have(
			"each original entry lies over the prescribed object",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < L",
				},
				Conclusion: "fst(snd(c, j)) ∈ X ∧ " +
					"snd(snd(c, j)) ∈ P(fst(snd(c, j)), COND(j = 0, U, o(godement_chain_prefix(c, j))))",
			},
			By(hyp[0], GodementPathMembership.At(X, P, U, o, L, c)))
		length := b.Have(
			"the prefix has length m",
			"fst(godement_chain_prefix(c,m))=m",
			Simp(Fwd(GodementChainPrefixDef), Fwd(pairs.Fst)),
			Basic())
		tuple := b.Have(
			"the entries of the prefix are a tuple of its length",
			"tuple(fst(godement_chain_prefix(c,m)), snd(godement_chain_prefix(c,m)))",
			Simp(Fwd(GodementChainPrefixDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			Cite(carrier.TakeClosed))
		valid := b.Have(
			"the retained entries use the same prefix choices",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < m",
				},
				Conclusion: "fst(snd(godement_chain_prefix(c, m), j)) ∈ X ∧ " +
					"snd(snd(godement_chain_prefix(c, m), j)) ∈ " +
					"P(fst(snd(godement_chain_prefix(c, m), j)), " +
					"    COND(j = 0, U, o(godement_chain_prefix(godement_chain_prefix(c, m), j))))",
			},
			Derive(func(d *Argument) {
				j := d.FixAs[Nat]("j")
				before := d.Assume()
				le := d.Have(
					"the index is at most the prefix length and below the original length",
					"j≤m ∧ j<L",
					ByArith(before, hyp[1]))
				entry := d.Have(
					"the prefix retains entry j",
					"snd(godement_chain_prefix(c,m),j)=snd(c,j)",
					Simp(Fwd(GodementChainPrefixDef), Fwd(pairs.Snd), Fwd(carrier.TupleTakeDef)),
					By(before))
				d.Show(
					"use the original lift membership after identifying the prefixes",
					By(Normalized, entry, le, orig.At(j), GodementNestedPrefix.At(c, j, m)))
			}))
		b.Show(
			"the retained entries and length, its entries a tuple of it, give the prefix path",
			By(
				length,
				valid,
				tuple,
				GodementPathMembership.At(X, P, U, o, m, b.TermAs[liftPath]("godement_chain_prefix(c,m)"))))
	}),
})}

// GodementPrefixFirstLift — the prefix of length one of a chain with q put in
// front is the chain of q.
var GodementPrefixFirstLift = godementPrefixFirstLiftThm{family.Add(registry.ProofEntry{
	Name: "GodementPrefixFirstLift",
	Key:  "prop_78ec42fd099c6712",
	Build: family.Theorem(Statement{
		Binders:    "∀q:prod(I, Z). ∀c:prod(num, num → prod(I, Z)).",
		Conclusion: "godement_chain_prefix(«prependLift»(q, c), 1) = «singlePath»(q)",
	},
		func(a *Argument, q *Expr[pointLift], c *Expr[liftPath]) {
			entries := a.TermAs[Fun[Nat, pointLift]]("snd(c)")
			a.Show(
				"the prefix of length one keeps q in front of the empty chain, which is the one-tuple of q",
				Unfold(GodementChainPrefixDef),
				Simp(Fwd(pairs.Snd)),
				ByArith(
					carrier.TakePrepend.At(a.TermAs[Nat]("0"), q, entries),
					carrier.TakeZero.At(entries),
					carrier.SingleIsPrepend.At(q)))
		}),
})}

// godementPrefixPrepend — the prefix of j + 1 entries of a chain with q put
// in front is the prefix of j entries of the chain with q put in front.
var godementPrefixPrepend = godementPrefixPrependThm{family.Add(registry.ProofEntry{
	Name: "godementPrefixPrepend",
	Key:  "prop_3159158b0ca1b411",
	Build: family.Theorem(Statement{
		Binders: "∀q:prod(I, Z). ∀c:prod(num, num → prod(I, Z)). ∀j:num.",
		Conclusion: "godement_chain_prefix(«prependLift»(q, c), j + 1) = " +
			"«prependLift»(q, godement_chain_prefix(c, j))",
	},
		func(a *Argument, q *Expr[pointLift], c *Expr[liftPath], j *Expr[Nat]) {
			a.Show(
				"both chains have length j + 1, and the first j + 1 "+
					"entries of q in front of c are q in front of the first j",
				Unfold(GodementChainPrefixDef),
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
				By(carrier.TakePrepend.At(j, q, a.TermAs[Fun[Nat, pointLift]]("snd(c)"))))
		}),
})}

// GodementPrependPaths — a lift q put in front of a chain c is a path of
// length L + 1 exactly when q lifts to U and c is a path of length L through
// the choices below q.
var GodementPrependPaths = godementPrependPathsThm{family.Add(registry.ProofEntry{
	Name: "GodementPrependPaths",
	Key:  "prop_f586701832b2adde",
	Reading: "After a first lift, the remaining path is read using " +
		"the choices at the corresponding paths with that lift prepended.",
	Build: family.Theorem(Statement{
		Binders: "∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀U:A. " +
			"∀o:(prod(num,num→prod(I,Z))→A). " +
			"∀q:prod(I,Z). " +
			"∀c:prod(num,num→prod(I,Z)). " +
			"∀L:num.",
		Conclusion: "«prependedPath»∈godement_paths(X,P,U,o,L+1) ⇔ " +
			"q∈godement_lifts(X,P,U) ∧ c∈godement_paths(X,P,«firstObject»,«laterObjects»,L)",
		Abbrev: Abbrev{
			{Name: "prependedPath", Text: "«prependLift»(q,c)"},
			{Name: "firstObject", Text: "o(«singlePath»(q))"},
			{Name: "laterObjects", Text: "λe:prod(num,num→prod(I,Z)). o(«prependLift»(q,e))"},
			{Name: "wholeObject", Text: "λj:num. COND(j=0,U,o(godement_chain_prefix(«prependedPath»,j)))"},
			{Name: "tailObject", Text: "λj:num. " +
				"    COND(j=0,«firstObject»,«laterObjects»(godement_chain_prefix(c,j)))"},
		},
	}, func(
		b *Argument,
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		U *Expr[A],
		o *Arrow[liftPath, A],
		q *Expr[pointLift],
		c *Expr[liftPath],
		L *Expr[Nat],
	) {
		whole := b.TermAs[liftPath]("«prependedPath»")
		firstObject := b.TermAs[A]("«firstObject»")
		laterObjects := b.TermAs[Fun[liftPath, A]]("«laterObjects»")
		fullLength := b.TermAs[Nat]("L+1")
		fullPath := GodementPathMembership.At(X, P, U, o, fullLength, whole)
		tailPath := GodementPathMembership.At(X, P, firstObject, laterObjects, L, c)
		successors := b.Have(
			"successor positions are positive",
			"∀j:num. j+1≠0",
			StripQuant(),
			ByArith())
		wholeCoordinates := b.Have(
			"the first entry is the added lift and later entries are those of c",
			"fst(«prependedPath»)=fst(c)+1 ∧ "+
				"snd(«prependedPath»,0)=q ∧ "+
				"(∀j:num. snd(«prependedPath»,j+1)=snd(c,j))",
			Simp(
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
				Fwd(carrier.PrependEntries),
				Fwd(nat_monus.AddSubCancel),
				Fwd(successors)),
			Basic())
		coordinates := b.Conjuncts(
			wholeCoordinates,
			"one more entry",
			"the first lift",
			"the later lifts")
		wholeObjects := b.Have(
			"the objects seen by later entries are the objects on the tail",
			"∀j:num. «wholeObject»(j+1)=«tailObject»(j)",
			Derive(func(d *Argument) {
				j := d.FixAs[Nat]("j")
				cases := d.Have(
					"the successor is positive and the first successor occurs at zero",
					"j+1≠0 ∧ (j=0 ⇒ j+1=1)",
					ByArith())
				d.Show(
					"use the first prefix at zero and prepend the other prefixes",
					By(cases, GodementPrefixFirstLift.At(q, c), godementPrefixPrepend.At(q, c, j)))
			}))
		b.Iff()
		b.Forward(
			"a path separates into its first lift and its remaining path",
			func(d *Argument, rooted Fact) {
				laws := d.Have(
					"read the length and lifts of the path, its entries a tuple of that length",
					"fst(«prependedPath»)=L+1 ∧ "+
						"(∀j:num. "+
						"    j<L+1 ⇒ "+
						"    fst(snd(«prependedPath»,j))∈X ∧ "+
						"    snd(snd(«prependedPath»,j))∈P(fst(snd(«prependedPath»,j)),«wholeObject»(j))) ∧ "+
						"tuple(fst(«prependedPath»), snd(«prependedPath»))",
					By(rooted, fullPath))
				h := d.Conjuncts(
					laws,
					"length of the path",
					"lifts along the path",
					"the entries of the path, a tuple of its length")
				d.Show(
					"the root lifts to U and the tail is a path",
					SplitConjAll(
						Case(
							"the added first entry is a lift to U",
							Derive(func(e *Argument) {
								zero := e.TermAs[Nat]("0")
								bound := e.Have(
									"the first entry lies inside the path",
									"0<L+1",
									ByArith())
								e.Show(
									"read the first entry at the initial object",
									BySets(bound, coordinates[1], h[1].At(zero), GodementLiftsDef.At(X, P, U)))
							})),
						Case(
							"the remaining entries form the shifted path",
							Derive(func(e *Argument) {
								tail := e.Have(
									"the tail satisfies the path conditions",
									"fst(c)=L ∧ "+
										"(∀j:num. j<L ⇒ fst(snd(c,j))∈X ∧ snd(snd(c,j))∈P(fst(snd(c,j)),«tailObject»(j))) ∧ "+
										"tuple(fst(c), snd(c))",
									SplitConjAll(
										Case(
											"the length decreases by one",
											ByArith(h[0], coordinates[0])),
										Case(
											"each tail entry lifts to the prescribed object",
											Derive(func(f *Argument) {
												j := f.FixAs[Nat]("j")
												inside := f.Assume()
												shifted := f.TermAs[Nat]("j+1")
												bound := f.Have(
													"the shifted index lies in the whole path",
													"j+1<L+1",
													ByArith(inside))
												f.Show(
													"the indexed lift and its object agree with the shifted ones",
													By(bound, h[1].At(shifted), coordinates[2].At(j), wholeObjects.At(j)))
											})),
										Case(
											"the entries of the tail are a tuple of its length",
											Unfold(carrier.TupleDef),
											Derive(func(f *Argument) {
												j := f.FixAs[Nat]("j")
												outside := f.Assume()
												bound := f.Have(
													"the shifted index is past the whole path",
													"¬(j+1<fst(«prependedPath»))",
													ByArith(outside, coordinates[0]))
												f.Show(
													"the padding is inherited from the whole path",
													By(
														bound,
														h[2],
														coordinates[2].At(j),
														carrier.TupleDef.At(
															f.TermAs[Nat]("fst(«prependedPath»)"),
															f.TermAs[Fun[Nat, pointLift]]("snd(«prependedPath»)"))))
											})),
									))
								e.Show(
									"the definition admits the shifted tail",
									By(tail, tailPath))
							})),
					))
			})
		b.Backward(
			"a first lift and a shifted path give the full path",
			func(d *Argument, pieces Fact) {
				h := d.Conjuncts(
					pieces,
					"a lift to the original object",
					"a path over the chosen object")
				root := d.Have(
					"the lift has the index and lift membership at U",
					"fst(q)∈X ∧ snd(q)∈P(fst(q),U)",
					BySets(h[0], GodementLiftsDef.At(X, P, U)))
				tail := d.Have(
					"read the path conditions on the remaining entries",
					"fst(c)=L ∧ "+
						"(∀j:num. j<L ⇒ fst(snd(c,j))∈X ∧ snd(snd(c,j))∈P(fst(snd(c,j)),«tailObject»(j))) ∧ "+
						"tuple(fst(c), snd(c))",
					By(h[1], tailPath))
				t := d.Conjuncts(
					tail,
					"length of the tail",
					"lifts of the tail",
					"the entries of the tail, a tuple of its length")
				all := d.Have(
					"the full path conditions hold",
					"fst(«prependedPath»)=L+1 ∧ "+
						"(∀j:num. "+
						"    j<L+1 ⇒ "+
						"    fst(snd(«prependedPath»,j))∈X ∧ "+
						"    snd(snd(«prependedPath»,j))∈P(fst(snd(«prependedPath»,j)),«wholeObject»(j))) ∧ "+
						"tuple(fst(«prependedPath»), snd(«prependedPath»))",
					SplitConjAll(
						Case(
							"the full path has one extra entry",
							By(t[0], coordinates[0])),
						Case(
							"each position is a lift to the object it sees",
							Derive(func(e *Argument) {
								e.FixAs[Nat]("j")
								inside := e.Assume()
								e.Cases(e.Term("j=0"))
								e.When(
									"the first entry lifts to U",
									func(f *Argument, zero Fact) {
										f.Show(
											"use the original lift",
											By(zero, root, coordinates[1]))
									})
								e.Otherwise(
									"a later entry is read in the tail",
									func(f *Argument, positive Fact) {
										k := f.TermAs[Nat]("j-1")
										shift := f.Have(
											"the index is the successor of a valid tail index",
											"j-1+1=j ∧ j-1<L",
											ByArith(positive, inside))
										f.Show(
											"shift the tail entry and its object",
											By(shift, t[1].At(k), coordinates[2].At(k), wholeObjects.At(k)))
									})
							})),
						Case(
							"the entries of the whole path are a tuple of its length",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(
								t[2],
								carrier.PrependClosed.At(
									d.TermAs[Nat]("fst(c)"),
									q,
									d.TermAs[Fun[Nat, pointLift]]("snd(c)")))),
					))
				d.Show(
					"the full path meets the definition",
					By(all, fullPath))
			})
	}),
})}

// GodementRebuildPath — a chain of positive length is its first entry put in
// front of its tail.
var GodementRebuildPath = godementRebuildPathThm{family.Add(registry.ProofEntry{
	Name: "GodementRebuildPath",
	Key:  "prop_99cb46777b9eb542",
	Build: family.Theorem(Statement{
		Binders: "∀c:prod(num, num → prod(I, Z)).",
		Hypotheses: []string{
			"0 < fst(c)",
		},
		Conclusion: "«prependLift»(snd(c, 0), «pathTail»(c)) = c",
	},
		func(a *Argument, c *Expr[liftPath], positive Fact) {
			a.Do(Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)))
			length := a.Have(
				"the length is one more than the length of the tail",
				"fst(c) - 1 + 1 = fst(c)",
				ByArith(positive))
			a.Show(
				"the entries are the first entry in front of the rest, and a pair is its length and its entries",
				By(
					length,
					carrier.PrependHeadTail.At(a.TermAs[Fun[Nat, pointLift]]("snd(c)")),
					pairs.PairEta.At(c)))
		}),
})}

// GodementPushSinglePath — pushing a chain of one entry along chosen arrows
// leaves it as it is: only entries after the first are pushed.
var GodementPushSinglePath = godementPushSinglePathThm{family.Add(registry.ProofEntry{
	Name: "GodementPushSinglePath",
	Key:  "prop_3767c17f8533a69d",
	Build: family.Theorem(Statement{
		Binders:    "∀a:(I → M → Z → Z). ∀g:(prod(num, num → prod(I, Z)) → M). ∀q:prod(I, Z).",
		Conclusion: "godement_chain_push(a, g, «singlePath»(q)) = «singlePath»(q)",
	},
		func(arg *Argument, a *Expr[Fun3[I, M, Z, Z]], g *Arrow[liftPath, M], q *Expr[pointLift]) {
			arg.Show(
				"the pushed chain keeps its one entry q and its junk tail",
				Unfold(GodementChainPushDef),
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
				Congr(),
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("m")
					first := b.Have(
						"an index below one is zero",
						"m < 1 ⇔ m = 0",
						ByArith())
					b.Show(
						"both entries are q at zero and junk elsewhere",
						Simp(Fwd(carrier.TupleSingleDef)),
						By(Normalized, first))
				}))
		}),
})}

// GodementIdentityPush says refinement by identities preserves a path and its junk tail.
var GodementIdentityPush = godementIdentityPushThm{family.Add(registry.ProofEntry{
	Name: "GodementIdentityPush",
	Key:  "prop_ae0a41ad45ccf6d7",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀U:A. " +
			"∀o:(prod(num,num→prod(I,Z))→A). " +
			"∀L:num. " +
			"∀c:prod(num,num→prod(I,Z)).",
		Hypotheses: []string{
			"∀i:I. i∈X ⇒ site_copresheaf(C,P(i),a(i))",
			"c∈godement_paths(X,P,U,o,L)",
			"∀m:num. m<L ∧ m≠0 ⇒ o(godement_chain_prefix(c,m))∈C.objects",
		},
		Conclusion: "godement_chain_push(a,λe:prod(num,num→prod(I,Z)). C.identity(o(e)),c)=c",
		Abbrev: Abbrev{
			{Name: "identityArrows", Text: "λe:prod(num,num→prod(I,Z)). C.identity(o(e))"},
			{Name: "pushed", Text: "godement_chain_push(a,«identityArrows»,c)"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		U *Expr[A],
		o *Arrow[liftPath, A],
		L *Expr[Nat],
		c *Expr[liftPath],
		h Fact,
	) {
		hyp := b.Conjuncts(
			h,
			"the lift actions are copresheaves",
			"c is a valid path",
			"nonempty strict prefixes have object values")
		path := b.Have(
			"read the length and lifts of the path, its entries a tuple of that length",
			"fst(c)=L ∧ "+
				"(∀m:num. "+
				"    m<L ⇒ "+
				"    fst(snd(c,m))∈X ∧ "+
				"    snd(snd(c,m))∈P(fst(snd(c,m)),COND(m=0,U,o(godement_chain_prefix(c,m))))) ∧ "+
				"tuple(fst(c), snd(c))",
			By(hyp[1], GodementPathMembership.At(X, P, U, o, L, c)))
		parts := b.Conjuncts(
			path,
			"the length is L",
			"the entries lift to the designated objects",
			"the entries are a tuple of the length")
		fst := b.Have(
			"pushing keeps the path length",
			"fst(«pushed»)=fst(c)",
			Simp(Fwd(GodementChainPushDef), Fwd(pairs.Fst)),
			Basic())
		snd := b.Have(
			"pushing leaves each path entry unchanged",
			"∀m:num. snd(«pushed»,m)=snd(c,m)",
			Derive(func(d *Argument) {
				m := d.FixAs[Nat]("m")
				d.Cases(d.Term("m<L"))
				d.When(
					"within the path",
					func(e *Argument, inPath Fact) {
						e.Cases(e.Term("m=0"))
						e.When(
							"the first entry stays by definition",
							func(f *Argument, first Fact) {
								f.Show(
									"read the defining first-entry branch",
									Simp(Fwd(GodementChainPushDef), Fwd(pairs.Snd)),
									By(Normalized, inPath, first, parts[0]))
							})
						e.Otherwise(
							"an identity acts trivially on a later lift",
							func(f *Argument, later Fact) {
								k := f.TermAs[I]("fst(snd(c,m))")
								point := f.Have(
									"the point index has a copresheaf of lifts",
									"site_copresheaf(C,P(fst(snd(c,m))),a(fst(snd(c,m))))",
									By(inPath, parts[1].At(m), hyp[0].At(k)))
								fixed := f.Have(
									"the identity of the prefix object fixes its lift",
									"a(fst(snd(c,m)),C.identity(o(godement_chain_prefix(c,m))),snd(snd(c,m)))=snd(snd(c,m))",
									By(
										point,
										inPath,
										later,
										hyp[2].At(m),
										parts[1].At(m),
										site_points.SiteCopresheafDef.At(C, f.TermAs[Fun[A, Set[Z]]]("P(fst(snd(c,m)))"),
											f.TermAs[Fun2[M, Z, Z]]("a(fst(snd(c,m)))"))))
								f.Show(
									"reassemble the unchanged index and lift",
									Simp(Fwd(GodementChainPushDef), Fwd(pairs.Snd)),
									By(inPath, later, parts[0], fixed, pairs.PairEta.At(f.TermAs[pointLift]("snd(c,m)"))))
							})
					})
				d.Otherwise(
					"beyond the path",
					func(e *Argument, tail Fact) {
						e.Show(
							"both tails are the prescribed junk",
							Simp(Fwd(GodementChainPushDef), Fwd(pairs.Snd)),
							By(
								Normalized,
								tail,
								parts[0],
								parts[2],
								carrier.TupleDef.At(e.TermAs[Nat]("fst(c)"), e.TermAs[Fun[Nat, pointLift]]("snd(c)"))))
					})
			}))
		entries := b.Have(
			"the entry functions agree",
			"snd(«pushed»)=snd(c)",
			Funext(),
			By(snd))
		b.Show(
			"the length and entry function determine a path",
			By(fst, entries, pairs.PairEta.At(b.TermAs[liftPath]("«pushed»")), pairs.PairEta.At(c)))
	}),
})}

// godementTailPrepend — the tail of the chain with q in front of c is c:
// carrier's TailOfPrepend on the entries.
var godementTailPrepend = godementTailPrependThm{family.Add(registry.ProofEntry{
	Name: "godementTailPrepend",
	Key:  "prop_dbacfd06de437b09",
	Build: family.Theorem(Statement{
		Binders:    "∀q:prod(I, Z). ∀c:prod(num, num → prod(I, Z)).",
		Conclusion: "«pathTail»(«prependLift»(q, c)) = c",
	},
		func(a *Argument, q *Expr[pointLift], c *Expr[liftPath]) {
			a.Show(
				"dropping the first entry of family_cons(q, snd(c)) gives back the entries of c",
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(nat_monus.AddSubCancel), Fwd(carrier.TailOfPrepend)),
				By(pairs.PairEta.At(c)))
		}),
})}

// GodementGraftChoices — a choice of values on chains made by r at the chain
// of one lift and, past the first entry, by t at the first lift and the tail,
// reads r at the chain of q and t(q, c) at the chain with q in front of a
// nonempty chain c.
var GodementGraftChoices = godementGraftChoicesThm{family.Add(registry.ProofEntry{
	Name: "GodementGraftChoices",
	Key:  "prop_4f1b7aa733844c3d",
	Build: family.Theorem(Statement{
		Binders: "∀r:(prod(I, Z) → E). " +
			"∀t:(prod(I, Z) → prod(num, num → prod(I, Z)) → E). " +
			"∀q:prod(I, Z).",
		Conclusion: "«graftChoices»(r, t, «singlePath»(q)) = r(q) ∧ " +
			"(∀c:prod(num, num → prod(I, Z)). " +
			"    0 < fst(c) ⇒ «graftChoices»(r, t, «prependLift»(q, c)) = t(q, c))",
		Abbrev: Abbrev{
			{Name: "graftChoices", Text: "λr:(prod(I,Z)→E). " +
				"λt:(prod(I,Z)→prod(num,num→prod(I,Z))→E). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    COND(fst(c)=1,r(snd(c,0)),t(snd(c,0),«pathTail»(c)))"},
		},
	},
		func(a *Argument, r *Arrow[pointLift, E], t *Arrow2[pointLift, liftPath, E], q *Expr[pointLift]) {
			length := pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, pointLift]]())
			entries := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, pointLift]]())
			a.Show(
				"the graft reads r at a chain of one entry and t at the tail of a longer one",
				SplitConj(
					Case(
						"the chain of q alone has length one and entry q",
						By(Normalized, length, entries, carrier.TupleSingleDef.Inst[pointLift]())),
					Case(
						"a chain with q in front of a nonempty chain c is longer, with first entry q and tail c",
						Derive(func(b *Argument) {
							b.FixAs[liftPath]("c")
							longer := b.Have(
								"the chain with q in front has more than one entry",
								"fst(c) + 1 ≠ 1",
								ByArith(Normalized, b.Assume()))
							b.Show(
								"so the graft reads t at q and the tail c",
								Simp(Fwd(godementTailPrepend)),
								By(Normalized, longer, length, entries, carrier.PrependEntries.Inst[pointLift]()))
						})),
				))
		}),
})}

// GodementPushPrependedPath — pushing the chain with q in front of c along g
// is putting q in front of the push of c along g read past q, with the first
// entry of that push carried along g at the chain of q.
var GodementPushPrependedPath = godementPushPrependedPathThm{family.Add(registry.ProofEntry{
	Name: "GodementPushPrependedPath",
	Key:  "prop_8ecd0ed0415a33e0",
	Build: family.Theorem(Statement{
		Binders: "∀a:(I → M → Z → Z). " +
			"∀g:(prod(num, num → prod(I, Z)) → M). " +
			"∀q:prod(I, Z). " +
			"∀c:prod(num, num → prod(I, Z)).",
		Conclusion: "«subtreeRefinement»(q, godement_chain_push(a, g), c) = " +
			"«prependLift»(q, " +
			"    «firstPushedPath»(a, " +
			"        g(«singlePath»(q)), " +
			"        godement_chain_push(a, λe:prod(num, num → prod(I, Z)). «subtreeRefinement»(q, g, e), c)))",
		Abbrev: Abbrev{
			{Name: "firstPushedPath", Text: "λa:(I→M→Z→Z). λf:M. λc:prod(num,num→prod(I,Z)). " +
				"    (fst(c),λm:num. COND(m=0 ∧ 0<fst(c),(fst(snd(c,0)),a(fst(snd(c,0)),f,snd(snd(c,0)))),snd(c,m)))"},
			{Name: "subtreeRefinement", Text: "λq:prod(I,Z). " +
				"λg:(prod(num,num→prod(I,Z))→M). " +
				"λe:prod(num,num→prod(I,Z)). " +
				"    g(«prependLift»(q,e))"},
		},
	},
		func(
			arg *Argument,
			a *Expr[Fun3[I, M, Z, Z]],
			g *Arrow[liftPath, M],
			q *Expr[pointLift],
			c *Expr[liftPath],
		) {
			arg.Show(
				"entry by entry, a prefix of the longer chain is q in front of a prefix of c",
				Unfold(GodementChainPushDef),
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
				Congr(),
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("m")
					shift := b.Have(
						"index zero lies in the longer chain, and a later index m is one past m - 1",
						"(m = 0 ⇒ m < fst(c) + 1) ∧ "+
							"(m ≠ 0 ⇒ m - 1 + 1 = m ∧ (m < fst(c) + 1 ⇔ m - 1 < fst(c)) ∧ (m - 1 = 0 ⇒ m = 1))",
						ByArith(Normalized))
					first := b.Have(
						"the entry after q is the first entry of c",
						"(m - 1 = 0 ∧ m - 1 < fst(c) ⇒ 0 < fst(c)) ∧ (m = 1 ⇒ m - 1 = 0)",
						ByArith(Normalized))
					later := b.Simplified(
						godementPrefixPrepend.At(q, c, b.TermAs[Nat]("m - 1")),
						Fwd(carrier.PrependEntries))
					firstPrefix := b.Simplified(GodementPrefixFirstLift.At(q, c), Fwd(carrier.PrependEntries))
					b.Show(
						"the prefix of the longer chain at m is q in front of the prefix of c at m - 1",
						Simp(Fwd(carrier.PrependEntries)),
						By(shift, first, later, firstPrefix))
				}))
		}),
})}

// GodementPushCongruence — the push of a chain along g reads g only at
// nonempty prefixes, so two choices agreeing there push alike.
var GodementPushCongruence = godementPushCongruenceThm{family.Add(registry.ProofEntry{
	Name: "GodementPushCongruence",
	Key:  "prop_eba24be136f7bcf7",
	Build: family.Theorem(Statement{
		Binders: "∀a:(I → M → Z → Z). " +
			"∀g h:(prod(num, num → prod(I, Z)) → M). " +
			"∀c:prod(num, num → prod(I, Z)).",
		Hypotheses: []string{
			"∀e:prod(num, num → prod(I, Z)). 0 < fst(e) ⇒ g(e) = h(e)",
		},
		Conclusion: "godement_chain_push(a, g, c) = godement_chain_push(a, h, c)",
	},
		func(
			arg *Argument,
			a *Expr[Fun3[I, M, Z, Z]],
			g, h *Arrow[liftPath, M],
			c *Expr[liftPath],
			agree Fact,
		) {
			arg.Do(Unfold(GodementChainPushDef))
			entries := arg.Have(
				"each pushed entry reads the arrow at a nonempty prefix, where g and h agree",
				"(λm:num. "+
					"    COND(m < fst(c), "+
					"        COND(m = 0, "+
					"            snd(c, 0), "+
					"            (fst(snd(c, m)), "+
					"                a(fst(snd(c, m)), g(godement_chain_prefix(c, m)), snd(snd(c, m))))), "+
					"        junk)) = "+
					"λm:num. "+
					"    COND(m < fst(c), "+
					"        COND(m = 0, "+
					"            snd(c, 0), "+
					"            (fst(snd(c, m)), "+
					"                a(fst(snd(c, m)), h(godement_chain_prefix(c, m)), snd(snd(c, m))))), "+
					"        junk)",
				Funext(),
				Derive(func(b *Argument) {
					m := b.FixAs[Nat]("m")
					positive := b.Have(
						"a later index is positive",
						"m ≠ 0 ⇒ 0 < m",
						ByArith(Normalized))
					length := b.Have(
						"the prefix at m has length m",
						"fst(godement_chain_prefix(c, m)) = m",
						By(
							GodementChainPrefixDef.Inst[pointLift]().At(c, m),
							pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, pointLift]]())))
					b.Show(
						"at index zero both keep the first entry; later both push along the same arrow",
						By(Normalized, agree.At(b.TermAs[liftPath]("godement_chain_prefix(c, m)")), length, positive))
				}))
			arg.Show(
				"so the two pushes are equal",
				By(entries))
		}),
})}

// GodementDeletePrefix — deleting the entry at i from the prefix of length
// j + 1 of a chain, for i ≤ j, is the prefix of length j of the chain with
// that entry deleted.
var GodementDeletePrefix = godementDeletePrefixThm{family.Add(registry.ProofEntry{
	Name: "GodementDeletePrefix",
	Key:  "prop_9e24cfb98e3f4b5e",
	Build: family.Theorem(Statement{
		Binders: "∀c:prod(num, num → E). ∀i j:num.",
		Hypotheses: []string{
			"i ≤ j",
			"j + 1 ≤ fst(c)",
		},
		Conclusion: "godement_chain_delete(godement_chain_prefix(c, j + 1), i) = " +
			"godement_chain_prefix(godement_chain_delete(c, i), j)",
	},
		func(a *Argument, c *Expr[Prod[Nat, Fun[Nat, E]]], i, j *Expr[Nat], order, inside Fact) {
			deleted := a.TermAs[Fun[Nat, E]]("tuple_delete(i, snd(c))")
			a.Do(
				Unfold(GodementChainPrefixDef),
				Unfold(GodementChainDeleteDef),
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(nat_monus.AddSubCancel)))
			bounds := a.Have(
				"the prefix of length j fits in itself and in the chain with an entry deleted",
				"j ≤ j ∧ j ≤ fst(c) - 1",
				ByArith(inside))
			a.Show(
				"deleting entry i of the first j + 1 entries keeps the first j entries of the deletion",
				By(
					order,
					bounds,
					carrier.TakeDelete.At(i, j, a.TermAs[Fun[Nat, E]]("snd(c)")),
					carrier.TakeTake.At(j, j, deleted),
					carrier.TakeTake.At(j, a.TermAs[Nat]("fst(c) - 1"), deleted)))
		}),
})}

// GodementPrefixBeforeDelete — deleting an entry at or after j leaves the
// prefix of length j unchanged.
var GodementPrefixBeforeDelete = godementPrefixBeforeDeleteThm{family.Add(registry.ProofEntry{
	Name: "GodementPrefixBeforeDelete",
	Key:  "prop_a319d2c23bda3e8e",
	Build: family.Theorem(Statement{
		Binders: "∀c:prod(num, num → E). ∀i j:num.",
		Hypotheses: []string{
			"j ≤ i",
			"i < fst(c)",
		},
		Conclusion: "godement_chain_prefix(godement_chain_delete(c, i), j) = godement_chain_prefix(c, j)",
	},
		func(a *Argument, c *Expr[Prod[Nat, Fun[Nat, E]]], i, j *Expr[Nat], order, inside Fact) {
			entries := a.TermAs[Fun[Nat, E]]("snd(c)")
			bound := a.Have(
				"the prefix of length j fits in the chain with an entry deleted",
				"j ≤ fst(c) - 1",
				ByArith(order, inside))
			a.Show(
				"the first j entries of the deletion at i ≥ j are the first j entries of c",
				Unfold(GodementChainPrefixDef),
				Unfold(GodementChainDeleteDef),
				Simp(Fwd(pairs.Snd)),
				By(
					order,
					bound,
					At(
						carrier.TakeTake, j, a.TermAs[Nat]("fst(c) - 1"), a.TermAs[Fun[Nat, E]]("tuple_delete(i, snd(c))")),
					carrier.TakeBeforeDelete.At(i, j, entries)))
		}),
})}

// GodementDeleteTwoEntries — deleting the entry at j + 1 and then the entry at
// i ≤ j is deleting the entry at i and then the entry at j: the same two
// entries go.
var GodementDeleteTwoEntries = godementDeleteTwoEntriesThm{family.Add(registry.ProofEntry{
	Name: "GodementDeleteTwoEntries",
	Key:  "prop_7b7516d285d58c73",
	Build: family.Theorem(Statement{
		Binders: "∀c:prod(num, num → E). ∀i j:num.",
		Hypotheses: []string{
			"i ≤ j",
			"j + 1 < fst(c)",
		},
		Conclusion: "godement_chain_delete(godement_chain_delete(c, j + 1), i) = " +
			"godement_chain_delete(godement_chain_delete(c, i), j)",
	},
		func(a *Argument, c *Expr[Prod[Nat, Fun[Nat, E]]], i, j *Expr[Nat], order, inside Fact) {
			n, nDef := a.LetAs[Nat]("n", "fst(c) - 1 - 1")
			length := a.Have(
				"the chain has n + 2 entries",
				"fst(c) = n + 1 + 1",
				ByArith(inside, nDef))
			entries := a.TermAs[Fun[Nat, E]]("snd(c)")
			later := a.TermAs[Fun[Nat, E]]("tuple_delete(j + 1, snd(c))")
			earlier := a.TermAs[Fun[Nat, E]]("tuple_delete(i, snd(c))")
			a.Do(
				Unfold(GodementChainDeleteDef),
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(length), Fwd(nat_monus.AddSubCancel)))
			bounds := a.Have(
				"both deletions lie in the chain one shorter",
				"i ≤ n ∧ j ≤ n ∧ n ≤ n",
				ByArith(order, inside, length))
			a.Show(
				"deleting the two entries in either order cuts to the same n entries of the face identity",
				By(
					order,
					bounds,
					carrier.TakeDelete.At(i, n, later),
					carrier.TakeDelete.At(j, n, earlier),
					carrier.TakeTake.At(n, n, a.TermAs[Fun[Nat, E]]("tuple_delete(i, tuple_delete(j + 1, snd(c)))")),
					carrier.TakeTake.At(n, n, a.TermAs[Fun[Nat, E]]("tuple_delete(j, tuple_delete(i, snd(c)))")),
					carrier.DeleteTwice.At(i, j, entries)))
		}),
})}

// GodementDeleteAfterPrepend — deleting the entry at j + 1 of the chain with
// q in front of a nonempty chain c is putting q in front of c with its entry
// at j deleted: carrier's DeleteAfterPrepend and TakePrepend on the entries.
var GodementDeleteAfterPrepend = godementDeleteAfterPrependThm{family.Add(registry.ProofEntry{
	Name: "GodementDeleteAfterPrepend",
	Key:  "prop_f230a49b6255c1c3",
	Build: family.Theorem(Statement{
		Binders:    "∀q:E. ∀c:prod(num,num→E). ∀j:num.",
		Hypotheses: []string{"0<fst(c)"},
		Conclusion: "godement_chain_delete(«prepend»(q,c),j+1)=«prepend»(q,godement_chain_delete(c,j))",
		Abbrev: Abbrev{
			{Name: "prepend", Text: "λq:E. λc:prod(num,num→E). (fst(c)+1,family_cons(q,snd(c)))"},
		},
	}, func(b *Argument, q *Expr[E], c *Expr[Prod[Nat, Fun[Nat, E]]], j *Expr[Nat], positive Fact) {
		lengths := b.Have(
			"the chain with q in front loses one entry back to fst(c), and c one entry before q is put back",
			"fst(c)+1-1=fst(c) ∧ fst(c)-1+1=fst(c)",
			ByArith(positive))
		entries := b.TermAs[Fun[Nat, E]]("tuple_delete(j,snd(c))")
		b.Show(
			"deleting past q commutes with putting q in front, and so does keeping the first fst(c) entries",
			Simp(Fwd(GodementChainDeleteDef)),
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(
				lengths,
				carrier.DeleteAfterPrepend.At(j, q, b.TermAs[Fun[Nat, E]]("snd(c)")),
				carrier.TakePrepend.At(b.TermAs[Nat]("fst(c)-1"), q, entries)))
	}),
})}

// GodementFirstCofaceRoot — the first coface of a tree puts, at the chain of
// one lift q, the object U and the lift of q, with no section.
var GodementFirstCofaceRoot = godementFirstCofaceRootThm{family.Add(registry.ProofEntry{
	Name: "GodementFirstCofaceRoot",
	Key:  "prop_17cbbda989b80de5",
	Build: family.Theorem(Statement{
		Binders:    "∀U:A. ∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). ∀q:prod(I, Z).",
		Conclusion: "godement_coface(U, 0, τ, «singlePath»(q)) = (U, snd(q), junk)",
	},
		func(a *Argument, U *Expr[A], τ *Arrow[liftPath, germRepresentative], q *Expr[pointLift]) {
			a.Do(Unfold(GodementCofaceDef), Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.SingleEntry)))
			one := a.Have(
				"a chain of one entry is past position zero and exactly one long",
				"¬(1 ≤ 0) ∧ 1 = 0 + 1",
				ByArith(Normalized))
			a.Show(
				"so the coface inserts U with the lift of q",
				By(one))
		}),
})}

// GodementFirstCofaceTail — at the chain with q in front of a nonempty chain c
// whose entries are a tuple of its length, the first coface of a tree reads
// the tree at c: deleting the first entry gives back c.
var GodementFirstCofaceTail = godementFirstCofaceTailThm{family.Add(registry.ProofEntry{
	Name: "GodementFirstCofaceTail",
	Key:  "prop_e71dab93e1d8e50e",
	Build: family.Theorem(Statement{
		Binders: "∀U:A. " +
			"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀q:prod(I, Z). " +
			"∀c:prod(num, num → prod(I, Z)).",
		Hypotheses: []string{
			"0 < fst(c)",
			"tuple(fst(c), snd(c))",
		},
		Conclusion: "godement_coface(U, 0, τ, «prependLift»(q, c)) = τ(c)",
	},
		func(
			a *Argument,
			U *Expr[A],
			τ *Arrow[liftPath, germRepresentative],
			q *Expr[pointLift],
			c *Expr[liftPath],
			positive, tuple Fact,
		) {
			entries := a.TermAs[Fun[Nat, pointLift]]("snd(c)")
			length := a.TermAs[Nat]("fst(c)")
			removed := a.Have(
				"deleting the first entry of the chain with q in front gives back c",
				"godement_chain_delete(«prependLift»(q, c), 0) = c",
				Simp(Fwd(GodementChainDeleteDef)),
				Simp(
					Fwd(pairs.Fst),
					Fwd(pairs.Snd),
					Fwd(nat_monus.AddSubCancel),
					Fwd(carrier.DeleteFirstOfPrepend)),
				By(Normalized, tuple, carrier.TakeEta.At(length, entries), pairs.PairEta.At(c)))
			a.Do(Unfold(GodementCofaceDef))
			beyond := a.Have(
				"the chain with q in front is longer than one",
				"¬(fst(c) + 1 ≤ 0) ∧ fst(c) + 1 ≠ 0 + 1",
				ByArith(Normalized, positive))
			a.Show(
				"so the first coface reads the tree at the chain with its first entry deleted",
				By(
					beyond,
					pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, pointLift]]()),
					removed))
		}),
})}

// GodementPaddedPathCongruence — the paths read the object choice only at
// nonempty prefixes, whose entries are a tuple of their length: two choices
// agreeing at every nonempty chain whose entries are a tuple of its length
// give the same paths.
var GodementPaddedPathCongruence = godementPaddedPathCongruenceThm{family.Add(registry.ProofEntry{
	Name: "GodementPaddedPathCongruence", Key: "prop_ef563a4395f0f776",
	Reading: "Paths depend on an object-choice function only at nonempty prefixes, whose " +
		"entries are tuples of their length. The zero prefix reads the initial object directly.",
	Build: family.Theorem(Statement{
		Binders: "∀X:set(I). ∀P:(I→A→set(Z)). ∀U:A. ∀o o':(prod(num,num→prod(I,Z))→A). ∀L:num.",
		Hypotheses: []string{
			"∀e:prod(num,num→prod(I,Z)). «nonemptyChain»(e) ⇒ o(e)=o'(e)",
		},
		Conclusion: "godement_paths(X,P,U,o,L)=godement_paths(X,P,U,o',L)",
	}, func(b *Argument, X *Expr[Set[I]], P *Expr[Fun3[I, A, Z, Bool]], U *Expr[A],
		o, oPrime *Arrow[liftPath, A], L *Expr[Nat], agree Fact,
	) {
		atPrefix := b.Have(
			"the two choices read the same object at every index",
			"∀c:prod(num,num→prod(I,Z)). ∀j:num. "+
				"    COND(j=0,U,o(godement_chain_prefix(c,j)))=COND(j=0,U,o'(godement_chain_prefix(c,j)))",
			Derive(func(c *Argument) {
				c.FixAs[liftPath]("c")
				c.FixAs[Nat]("j")
				prefix := c.TermAs[liftPath]("godement_chain_prefix(c,j)")
				c.Cases(c.Term("j=0"))
				c.When(
					"the first entry reads U directly",
					func(d *Argument, zero Fact) {
						d.Show(
							"both conditions select U",
							By(zero))
					})
				c.Otherwise(
					"the others read a nonempty prefix",
					func(d *Argument, nonzero Fact) {
						length := d.Have(
							"the prefix has length j",
							"fst(godement_chain_prefix(c,j))=j",
							Simp(Fwd(GodementChainPrefixDef), Fwd(pairs.Fst)),
							Basic())
						positive := d.Have(
							"the prefix is nonempty",
							"0<fst(godement_chain_prefix(c,j))",
							ByArith(nonzero, length))
						tuple := d.Have(
							"the entries of the prefix are a tuple of its length",
							"tuple(fst(godement_chain_prefix(c,j)), snd(godement_chain_prefix(c,j)))",
							Simp(Fwd(GodementChainPrefixDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
							Cite(carrier.TakeClosed))
						d.Show(
							"the object choices agree there",
							By(nonzero, positive, tuple, agree.At(prefix)))
					})
			}))
		b.Show(
			"the path conditions compare the same objects at all indices",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(c *Argument) {
				path := c.FixAs[liftPath]("c")
				c.Show(
					"the path membership conditions agree after replacing the objects",
					By(
						Normalized,
						atPrefix.At(path),
						At(GodementPathMembership, X, P, U, o, L, path),
						At(GodementPathMembership, X, P, U, oPrime, L, path)))
			}))
	}),
})}

// GodementBeforeCofacePaths — the coface at j keeps the objects of the tree
// at the chains of length at most j, so the paths of length L ≤ j through the
// two are the same.
var GodementBeforeCofacePaths = godementBeforeCofacePathsThm{family.Add(registry.ProofEntry{
	Name: "GodementBeforeCofacePaths",
	Key:  "prop_84e82fcf2ec6476f",
	Build: family.Theorem(Statement{
		Binders: "∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀U:A. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀j L:num.",
		Hypotheses: []string{"L≤j"},
		Conclusion: "godement_paths(X,P,U,«objects»(godement_coface(U,j,τ)),L)=godement_paths( " +
			"    X,P,U,«objects»(τ),L)",
		Abbrev: Abbrev{
			{Name: "objects", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    fst(t(c))"},
			{Name: "check", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"λm:num. " +
				"    fst(snd(c,m))∈X ∧ " +
				"    snd(snd(c,m))∈P(fst(snd(c,m)),COND(m=0,U,«objects»(t,godement_chain_prefix(c,m))))"},
		},
	}, func(
		b *Argument,
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		U *Expr[A],
		_ *Expr[germTree],
		_ *Expr[Nat],
		L *Expr[Nat],
		le Fact,
	) {
		prefObjects := b.TermAs[Fun[liftPath, A]]("«objects»(godement_coface(U,j,τ))")
		origObjects := b.TermAs[Fun[liftPath, A]]("«objects»(τ)")
		pointwise := b.Have(
			"paths ending before the insertion see the same objects at every index",
			Statement{
				Binders: "∀c:prod(num, num → prod(I, Z)). ∀m:num.",
				Hypotheses: []string{
					"m < L",
				},
				Conclusion: "COND(m = 0, U, «objects»(godement_coface(U, j, τ), godement_chain_prefix(c, m))) = " +
					"COND(m = 0, U, «objects»(τ, godement_chain_prefix(c, m)))",
			},
			Derive(func(c *Argument) {
				c.FixAs[liftPath]("c")
				c.FixAs[Nat]("m")
				before := c.Assume()
				len := c.Have(
					"the object at a preceding prefix has length m",
					"fst(godement_chain_prefix(c,m))=m",
					Simp(Fwd(GodementChainPrefixDef), Fwd(pairs.Fst)),
					Basic())
				test := c.Have(
					"the prefix stops before the insertion",
					"fst(godement_chain_prefix(c,m))≤j",
					ByArith(le, before, len))
				c.Show(
					"the coface reads the unchanged original prefix",
					Simp(Fwd(GodementCofaceDef), Fwd(test)),
					Basic())
			}))
		b.Show(
			"only these preceding objects occur in the two path conditions",
			Derive(func(c *Argument) {
				equal := c.Have(
					"the two path sets have the same membership condition",
					"∀d:prod(num,num→prod(I,Z)). "+
						"    d∈godement_paths(X,P,U,«objects»(godement_coface(U,j,τ)),L) ⇔ "+
						"    d∈godement_paths(X,P,U,«objects»(τ),L)",
					Derive(func(d *Argument) {
						path := d.FixAs[liftPath]("d")
						pref := At(GodementPathMembership, X, P, U, prefObjects, L, path)
						orig := At(GodementPathMembership, X, P, U, origObjects, L, path)
						d.Iff()
						d.Forward(
							"an initial path of the coface is a path of the original tree",
							func(e *Argument, in Fact) {
								laws := e.Have(
									"read the length and lift checks of the source path, its entries a tuple of the length",
									"fst(d)=L ∧ (∀m:num. m<L ⇒ «check»(godement_coface(U,j,τ),d,m)) ∧ tuple(fst(d), snd(d))",
									By(in, pref))
								checks := e.Have(
									"the same lift passes its check at each index in range",
									"∀m:num. m<L ⇒ «check»(τ,d,m)",
									Derive(func(f *Argument) {
										m := f.FixAs[Nat]("m")
										before := f.Assume()
										local := f.Conjuncts(
											laws,
											"the stored length",
											"the source lift checks",
											"the entries, a tuple of the length")[1]
										f.Show(
											"the two checks use the same object in range",
											By(before, pointwise.At(path, m), local.At(m)))
									}))
								e.Show(
									"the target path has the same length, checks and entries",
									By(laws, checks, orig))
							})
						d.Backward(
							"an initial path of the original tree is a path of the coface",
							func(e *Argument, in Fact) {
								laws := e.Have(
									"read the length and lift checks of the source path, its entries a tuple of the length",
									"fst(d)=L ∧ (∀m:num. m<L ⇒ «check»(τ,d,m)) ∧ tuple(fst(d), snd(d))",
									By(in, orig))
								checks := e.Have(
									"the same lift passes its check at each index in range",
									"∀m:num. m<L ⇒ «check»(godement_coface(U,j,τ),d,m)",
									Derive(func(f *Argument) {
										m := f.FixAs[Nat]("m")
										before := f.Assume()
										local := f.Conjuncts(
											laws,
											"the stored length",
											"the source lift checks",
											"the entries, a tuple of the length")[1]
										f.Show(
											"the two checks use the same object in range",
											By(before, pointwise.At(path, m), local.At(m)))
									}))
								e.Show(
									"the target path has the same length, checks and entries",
									By(laws, checks, pref))
							})
					}))
				c.Show(
					"equal membership gives equal sets",
					BySets(equal))
			}))
	}),
})}

// GodementLaterCofaceTail — a coface at j + 1 > 1 of a tree, read at the
// chain with q in front of c, is the coface at j of the subtree after q, over
// the object the tree chooses at q, read at c.
var GodementLaterCofaceTail = godementLaterCofaceTailThm{family.Add(registry.ProofEntry{
	Name: "GodementLaterCofaceTail",
	Key:  "prop_583cc51a37d43255",
	Build: family.Theorem(Statement{
		Binders: "∀U:A. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀q:prod(I,Z). " +
			"∀c:prod(num,num→prod(I,Z)). " +
			"∀j:num.",
		Hypotheses: []string{"0<j"},
		Conclusion: "godement_coface(U,j+1,τ,«prependLift»(q,c)) = " +
			"godement_coface(fst(τ(«singlePath»(q))),j,λd:prod(num,num→prod(I,Z)). τ(«prependLift»(q,d)),c)",
	}, func(
		b *Argument,
		_ *Expr[A],
		_ *Expr[germTree],
		q *Expr[pointLift],
		c *Expr[liftPath],
		j *Expr[Nat],
		positiveJ Fact,
	) {
		notRoot := b.Have(
			"the insertion in the tail is later than its root",
			"j≠0",
			ByArith(positiveJ))
		notZero := b.Have(
			"the shifted insertion follows the first level",
			"j+1≠0",
			ByArith())
		b.Cases(b.Term("fst(c)≤j"))
		b.When(
			"the tail stops before the inserted level",
			func(e *Argument, guard Fact) {
				shifted := e.Have(
					"the prepended path also stops before the inserted level",
					"fst(c)+1≤j+1",
					ByArith(guard))
				e.Show(
					"both cofaces read the unchanged subtree",
					Simp(Fwd(GodementCofaceDef), Fwd(pairs.Fst), Fwd(guard), Fwd(shifted)),
					Basic())
			})
		b.Otherwise(
			"the tail reaches the inserted level",
			func(e *Argument, past Fact) {
				shifted := e.Have(
					"the prepended path reaches the shifted insertion",
					"¬(fst(c)+1≤j+1)",
					ByArith(past))
				e.Cases(e.Term("fst(c)=j+1"))
				e.When(
					"the tail stops at the inserted level",
					func(d *Argument, equal Fact) {
						lift := d.Have(
							"the shifted inserted entry is the current tail lift",
							"snd(«prependLift»(q,c),j+1)=snd(c,j)",
							Simp(Fwd(pairs.Snd), Fwd(carrier.PrependEntries), Fwd(notZero)),
							ByArith())
						prefix := d.Have(
							"the prefix used by the insertion is the old prefix with its first entry prepended",
							"godement_chain_prefix(«prependLift»(q,c),j+1)=«prependLift»(q,godement_chain_prefix(c,j))",
							By(godementPrefixPrepend.At(q, c, j)))
						shiftedNonzero := d.Have(
							"the shifted insertion index is not zero in either orientation",
							"0≠fst(c)",
							ByArith(equal))
						tailNonzero := d.Have(
							"zero also differs from the unshifted insertion index",
							"0≠j",
							ByArith(positiveJ))
						d.Show(
							"both inserted values read the same earlier subtree and lift",
							Simp(
								Fwd(GodementCofaceDef),
								Fwd(lift),
								Fwd(prefix),
								Fwd(pairs.Fst),
								Fwd(shifted),
								Fwd(past),
								Fwd(equal),
								Fwd(notRoot),
								Fwd(notZero),
								Fwd(shiftedNonzero),
								Fwd(tailNonzero)),
							Basic())
					})
				e.Otherwise(
					"the tail continues after the inserted level",
					func(d *Argument, unequal Fact) {
						length := d.Have(
							"the prepended length is different from the shifted insertion length",
							"fst(c)+1≠j+1+1",
							ByArith(unequal))
						positive := d.Have(
							"the original tail is nonempty",
							"0<fst(c)",
							ByArith(past))
						delete := d.Have(
							"deleting the shifted insertion commutes with prepending the first lift",
							"godement_chain_delete(«prependLift»(q,c),j+1)=«prependLift»(q,godement_chain_delete(c,j))",
							By(positive, GodementDeleteAfterPrepend.At(q, c, j)))
						d.Show(
							"both cofaces read the same shortened tail",
							Simp(
								Fwd(GodementCofaceDef),
								Fwd(delete),
								Fwd(pairs.Fst),
								Fwd(past),
								Fwd(shifted),
								Fwd(unequal),
								Fwd(length)),
							Basic())
					})
			})
	}),
})}

// GodementAfterCofacePaths — deleting the entry at j from a path through the
// coface at j of a tree, the path reaching past j, gives a path one shorter
// through the tree: the object the coface inserts at j is the one the tree
// chooses before it, and past j the coface reads the tree at the chain with
// entry j deleted.
var GodementAfterCofacePaths = godementAfterCofacePathsThm{family.Add(registry.ProofEntry{
	Name: "GodementAfterCofacePaths",
	Key:  "prop_dd6ea10965a922df",
	Build: family.Theorem(Statement{
		Binders: "∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀U:A. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀j L:num. " +
			"∀c:prod(num,num→prod(I,Z)).",
		Hypotheses: []string{"j+1<L", "c∈godement_paths(X,P,U,«objects»(godement_coface(U,j,τ)),L)"},
		Conclusion: "godement_chain_delete(c,j)∈godement_paths(X,P,U,«objects»(τ),L-1)",
		Abbrev: Abbrev{
			{Name: "objects", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    fst(t(c))"},
			{Name: "checked", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λp:prod(num,num→prod(I,Z)). " +
				"λm:num. " +
				"    fst(snd(p,m))∈X ∧ " +
				"    snd(snd(p,m))∈P(fst(snd(p,m)),COND(m=0,U,«objects»(t,godement_chain_prefix(p,m))))"},
		},
	}, func(
		b *Argument,
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		U *Expr[A],
		_ *Expr[germTree],
		j, L *Expr[Nat],
		c *Expr[liftPath],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the path reaches past the insertion",
			"the path follows the coface tree")
		o := b.TermAs[Fun[liftPath, A]]("«objects»(godement_coface(U,j,τ))")
		old := b.TermAs[Fun[liftPath, A]]("«objects»(τ)")
		deleted := b.TermAs[liftPath]("godement_chain_delete(c,j)")
		full := b.Have(
			"the full chain has length L and its entries pass the tests along the coface",
			"fst(c)=L ∧ (∀m:num. m<L ⇒ «checked»(godement_coface(U,j,τ),c,m))",
			By(h[1], GodementPathMembership.At(X, P, U, o, L, c)))
		f := b.Conjuncts(
			full,
			"the full length",
			"the full lift checks")
		len := b.Have(
			"the deleted chain has length L minus one",
			"fst(godement_chain_delete(c,j))=L-1",
			Simp(Fwd(GodementChainDeleteDef), Fwd(pairs.Fst), Fwd(f[0])),
			Basic())
		tuple := b.Have(
			"the entries of the deleted chain are a tuple of its length",
			"tuple(fst(godement_chain_delete(c,j)), snd(godement_chain_delete(c,j)))",
			Simp(Fwd(GodementChainDeleteDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			Cite(carrier.TakeClosed))
		checks := b.Have(
			"the surviving lifts follow the original tree's neighbourhoods",
			"∀m:num. m<L-1 ⇒ «checked»(τ,godement_chain_delete(c,j),m)",
			Derive(func(s *Argument) {
				m := s.FixAs[Nat]("m")
				in := s.Assume()
				inside := s.Have(
					"the new index and its successor both stay inside the required bounds",
					"m<fst(c)-1 ∧ m<L ∧ m+1<L ∧ m+1≤fst(c) ∧ m+1≠0",
					ByArith(in, f[0]))
				ix := s.Conjuncts(
					inside,
					"in the deleted path",
					"in the full path",
					"the successor is in the full path",
					"prefix limit",
					"the successor is positive")
				s.Cases(s.Term("m<j"))
				s.When(
					"the surviving entry precedes the deletion",
					func(d *Argument, before Fact) {
						entry := d.Have(
							"the entry keeps its original index",
							"snd(godement_chain_delete(c,j),m)=snd(c,m)",
							Simp(
								Fwd(GodementChainDeleteDef),
								Fwd(pairs.Snd),
								Fwd(carrier.TupleTakeDef),
								Fwd(carrier.TupleDeleteDef),
								Fwd(ix[0]),
								Fwd(before)),
							Basic())
						bound := d.Have(
							"the prefix lies before the deletion and the deletion is in range",
							"m≤j ∧ j<fst(c)",
							ByArith(before, h[0], f[0]))
						prefix := d.Have(
							"the earlier prefix survives deletion",
							"godement_chain_prefix(godement_chain_delete(c,j),m)=godement_chain_prefix(c,m)",
							By(bound, GodementPrefixBeforeDelete.At(c, j, m)))
						adjacent := d.Have(
							"the coface does not change the prefix value",
							"godement_coface(U,j,τ,godement_chain_prefix(c,m))=τ(godement_chain_prefix(c,m))",
							Derive(func(e *Argument) {
								guard := e.Have(
									"this prefix's length is at most j",
									"fst(godement_chain_prefix(c,m))≤j",
									Simp(Fwd(GodementChainPrefixDef), Fwd(pairs.Fst)),
									ByArith(before))
								e.Show(
									"read the unchanged prefix",
									Simp(Fwd(GodementCofaceDef), Fwd(guard)),
									Basic())
							}))
						local := d.Have(
							"the same entry passes its check in the full path",
							"«checked»(godement_coface(U,j,τ),c,m)",
							By(ix[1], f[1].At(m)))
						d.Show(
							"the deleted path reads the same surviving lift and object",
							Simp(Fwd(entry), Fwd(prefix), Rev(adjacent)),
							By(local))
					})
				s.Otherwise(
					"the surviving entry follows the deleted position",
					func(d *Argument, after Fact) {
						step := d.TermAs[Nat]("m+1")
						entry := d.Have(
							"the entry at the new index is the successor entry of the original path",
							"snd(godement_chain_delete(c,j),m)=snd(c,m+1)",
							Simp(
								Fwd(GodementChainDeleteDef),
								Fwd(pairs.Snd),
								Fwd(carrier.TupleTakeDef),
								Fwd(carrier.TupleDeleteDef),
								Fwd(ix[0]),
								Fwd(after)),
							Basic())
						local := d.Have(
							"the successor entry passes its lift check in the full path",
							"«checked»(godement_coface(U,j,τ),c,m+1)",
							By(ix[2], f[1].At(step)))
						object := d.Have(
							"the original tree at the shortened prefix chooses "+
								"the same object as the coface at the full prefix",
							"COND(m=0,U,«objects»(τ,godement_chain_prefix(godement_chain_delete(c,j),m)))=«objects»( "+
								"    godement_coface(U,j,τ),godement_chain_prefix(c,m+1))",
							Derive(func(e *Argument) {
								prefixLen := e.Have(
									"the full prefix has length m plus one",
									"fst(godement_chain_prefix(c,m+1))=m+1",
									Simp(Fwd(GodementChainPrefixDef), Fwd(pairs.Fst)),
									Basic())
								past := e.Have(
									"this prefix reaches the coface level",
									"¬(m+1≤j)",
									ByArith(after))
								e.Cases(e.Term("m=j"))
								e.When(
									"the preceding object is the one inserted at j",
									func(k *Argument, equal Fact) {
										bound := k.Have(
											"the prefix lies before the deletion and the deletion is in range",
											"m≤j ∧ j<fst(c)",
											ByArith(equal, h[0], f[0]))
										short := k.Have(
											"the shortened prefix is the preceding original prefix",
											"godement_chain_prefix(godement_chain_delete(c,j),m)=godement_chain_prefix(c,m)",
											By(bound, GodementPrefixBeforeDelete.At(c, j, m)))
										long := k.Have(
											"prefixing one entry farther preserves the preceding prefix",
											"godement_chain_prefix(godement_chain_prefix(c,m+1),j)=godement_chain_prefix(c,m)",
											Derive(func(l *Argument) {
												fits := l.Have(
													"the earlier prefix fits in the longer one",
													"j≤m+1",
													ByArith(equal))
												l.Show(
													"remove the redundant outer truncation",
													By(equal, fits, GodementNestedPrefix.At(c, j, step)))
											}))
										k.Show(
											"the inserted object is exactly the predecessor of the deleted lift",
											Simp(
												Fwd(GodementCofaceDef),
												Fwd(prefixLen),
												Fwd(past),
												Fwd(short),
												Fwd(long),
												Fwd(pairs.Fst),
												Fwd(equal)),
											Basic())
									})
								e.Otherwise(
									"the full prefix goes beyond the inserted object",
									func(k *Argument, different Fact) {
										bound := k.Have(
											"the deletion lies inside the full prefix",
											"j≤m ∧ m+1≤fst(c)",
											ByArith(after, ix[3]))
										fixed := k.Have(
											"deleting the inserted entry commutes with truncating this prefix",
											"godement_chain_delete(godement_chain_prefix(c,m+1),j)=godement_chain_prefix( "+
												"    godement_chain_delete(c,j),m)",
											By(bound, GodementDeletePrefix.At(c, j, m)))
										guards := k.Have(
											"the prefix is past the inserted length and m is positive",
											"m+1≠j+1 ∧ m≠0",
											ByArith(after, different))
										g := k.Conjuncts(
											guards,
											"the insertion test is false",
											"the shortened index is positive")
										k.Show(
											"both prefixes then read the same original object",
											Simp(Fwd(GodementCofaceDef), Fwd(prefixLen), Fwd(past), Fwd(g[0]), Fwd(g[1]), Fwd(fixed)),
											Basic())
									})
							}))
						d.Show(
							"the surviving lift belongs to its original tree neighbourhood",
							Simp(Fwd(entry), Fwd(object)),
							By(local, ix[4]))
					})
			}))
		b.Show(
			"the deleted chain satisfies the original path criterion",
			By(len, tuple, checks, GodementPathMembership.At(X, P, U, old, b.TermAs[Nat]("L-1"), deleted)))
	}),
})}
