// The cosimplicial identities of the Godement cofaces and their restriction.
// On trees δ^{j+1} δ^i = δ^i δ^j for i ≤ j, path by path (godementCofaceIdentity),
// hence on classes (godementClassCofaceIdentity); and a coface commutes with
// the restriction along an arrow, the first coface by pulling its root back
// (godementFirstCofacePull) and the later ones by pulling the prefix and the
// deleted chain back (godementPullPositiveCoface, from godement_trees'
// GodementPullPositivePrefix and GodementPullPositiveDelete).

package godement_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// godementCofaceIdentity — the cosimplicial identity of the cofaces on trees: for i ≤ j, the coface
// j + 1 after the coface i is the coface i after the coface j, read at every chain.
var godementCofaceIdentity = godementCofaceIdentityThm{family.Add(registry.ProofEntry{
	Name: "godementCofaceIdentity",
	Key:  "prop_579e54113c93a6fc",
	Reading: "Inserting the two unit levels in either order yields the same " +
		"tree. On paths through both levels this deletes the same two entries. At " +
		"the inserted levels the object and section are read from the same prefix.",
	Build: family.Theorem(Statement{
		Binders: "∀U:A. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀c:prod(num,num→prod(I,Z)). " +
			"∀i j:num.",
		Hypotheses: []string{"i≤j"},
		Conclusion: "godement_coface(U,j+1,godement_coface(U,i,τ),c)=godement_coface( " +
			"    U,i,godement_coface(U,j,τ),c)",
	}, func(
		b *Argument,
		_ *Expr[A],
		_ *Expr[germTree],
		c *Expr[liftPath],
		i, j *Expr[Nat],
		ordered Fact,
	) {
		lengths := b.Have(
			"prefix lengths are prescribed and deletion decreases length by one",
			"(∀c:prod(num,num→prod(I,Z)). ∀k:num. fst(godement_chain_prefix(c,k))=k) ∧ "+
				"(∀c:prod(num,num→prod(I,Z)). ∀k:num. fst(godement_chain_delete(c,k))=fst(c)-1)",
			Simp(
				Fwd(godement_trees.GodementChainPrefixDef),
				Fwd(godement_trees.GodementChainDeleteDef),
				Fwd(pairs.Fst)),
			Basic())
		prefixes := b.Conjuncts(
			lengths,
			"length of the prefix",
			"length after deletion")
		jPlus := b.TermAs[Nat]("j+1")
		show := func(d *Argument, guards ...Fact) {
			rules := []proof.SimpRule{
				Fwd(godement_trees.GodementCofaceDef),
				Fwd(prefixes[0]),
				Fwd(prefixes[1]),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
			}
			for _, guard := range guards {
				rules = append(rules, Fwd(guard))
			}
			d.Show(
				"the two cofaces read the same value",
				Simp(rules...),
				Basic())
		}
		b.Cases(b.Term("fst(c)≤i"))
		b.When(
			"the path stops before both insertions",
			func(d *Argument, before Fact) {
				belowJ := d.Have(
					"so the path stops by level j",
					"fst(c)≤j",
					ByArith(ordered, before))
				belowNext := d.Have(
					"and by level j + 1",
					"fst(c)≤j+1",
					ByArith(ordered, before))
				show(d, before, belowJ, belowNext)
			})
		b.Otherwise(
			"the path reaches the first inserted level",
			func(d *Argument, past Fact) {
				d.Cases(d.Term("fst(c)=i+1"))
				d.When(
					"the path stops at the first insertion",
					func(e *Argument, first Fact) {
						belowNext := e.Have(
							"so the path stops by level j + 1",
							"fst(c)≤j+1",
							ByArith(ordered, past, first))
						show(e, first, past, ordered, belowNext)
					})
				d.Otherwise(
					"the path continues after the first insertion",
					func(e *Argument, afterFirst Fact) {
						e.Cases(e.Term("fst(c)≤j+1"))
						e.When(
							"the path stops before the second insertion",
							func(f *Argument, beforeSecond Fact) {
								shortBelowJ := f.Have(
									"so the shortened path stops by level j",
									"fst(c)-1≤j",
									ByArith(ordered, past, afterFirst, beforeSecond))
								show(f, past, afterFirst, beforeSecond, shortBelowJ)
							})
						e.Otherwise(
							"the path reaches both insertions",
							func(f *Argument, pastSecond Fact) {
								f.Cases(f.Term("fst(c)=j+1+1"))
								f.When(
									"the path stops at the second insertion",
									func(g *Argument, second Fact) {
										noZero := g.Have(
											"the second insertion is beyond the initial position",
											"j+1≠0",
											ByArith())
										entry := g.Have(
											"deleting the first insertion shifts the second lift one position",
											"snd(godement_chain_delete(c,i),j)=snd(c,j+1)",
											Derive(func(k *Argument) {
												ranges := k.Have(
													"after deletion the relevant index lies in range and moves one left",
													"j<fst(c)-1 ∧ ¬(j<i)",
													ByArith(ordered, second))
												parts := k.Conjuncts(
													ranges,
													"the entry is in range",
													"the entry moves")
												k.Show(
													"read the defining deletion at the shifted entry",
													Simp(
														Fwd(godement_trees.GodementChainDeleteDef),
														Fwd(pairs.Snd),
														Fwd(carrier.TupleTakeDef),
														Fwd(carrier.TupleDeleteDef),
														Fwd(parts[0]),
														Fwd(parts[1])),
													Basic())
											}))
										g.Cases(g.Term("i=j"))
										g.When(
											"the two inserted levels are adjacent",
											func(k *Argument, equal Fact) {
												adjacentRange := k.Have(
													"the adjacent deletion is inside the chain",
													"j≤j ∧ j<fst(c)",
													ByArith(second))
												prefixBefore := k.Have(
													"the prefix below the first insertion survives deletion",
													"godement_chain_prefix(godement_chain_delete(c,j),j)=godement_chain_prefix(c,j)",
													By(adjacentRange, At(godement_trees.GodementPrefixBeforeDelete, c, j, j)))
												size := k.Have(
													"the smaller prefix is shorter than the larger one",
													"j≤j+1",
													ByArith())
												nested := k.Have(
													"reading a shorter prefix of the earlier prefix gives the same prefix of c",
													"godement_chain_prefix(godement_chain_prefix(c,j+1),j)=godement_chain_prefix(c,j)",
													By(size, At(godement_trees.GodementNestedPrefix, c, j, jPlus)))
												entryAtJ := k.Have(
													"the deleted entry is now indexed by j",
													"snd(godement_chain_delete(c,j),j)=snd(c,j+1)",
													By(Normalized, equal, entry))
												deletedLen := k.Have(
													"deleting at j leaves length j plus one",
													"fst(godement_chain_delete(c,j))=j+1",
													ByArith(second, prefixes[1].At(c, j)))
												prefixLen := k.Have(
													"the prefix from the later insertion also has length j plus one",
													"fst(godement_chain_prefix(c,j+1))=j+1",
													By(prefixes[0].At(c, jPlus)))
												before := k.Have(
													"the full path reaches past j and has length different from j plus one",
													"¬(fst(c)≤j) ∧ fst(c)≠j+1",
													ByArith(second))
												fullGuards := k.Conjuncts(
													before,
													"the path reaches j",
													"it continues past the inserted level")
												deletedGuard := k.Have(
													"the shortened path reaches the inserted level",
													"¬(fst(godement_chain_delete(c,j))≤j)",
													ByArith(deletedLen))
												prefixGuard := k.Have(
													"the prefix reaches the same inserted level",
													"¬(fst(godement_chain_prefix(c,j+1))≤j)",
													ByArith(prefixLen))
												adjacent := k.Have(
													"two consecutive insertions agree with the repeated insertion",
													"godement_coface(U,j+1,godement_coface(U,j,τ),c)=godement_coface(U,j,godement_coface(U,j,τ),c)",
													Simp(
														Fwd(godement_trees.GodementCofaceDef),
														Fwd(fullGuards[0]),
														Fwd(fullGuards[1]),
														Fwd(pastSecond),
														Fwd(second),
														Fwd(deletedGuard),
														Fwd(prefixGuard),
														Fwd(deletedLen),
														Fwd(prefixLen),
														Fwd(noZero),
														Fwd(pairs.Fst),
														Fwd(pairs.Snd),
														Fwd(nested),
														Fwd(prefixBefore),
														Fwd(entryAtJ)),
													By(noZero))
												k.Show(
													"the two indices coincide in the adjacent case",
													By(Normalized, equal, adjacent))
											})
										g.Otherwise(
											"the first inserted level lies strictly before the second",
											func(k *Argument, different Fact) {
												inRange := k.Have(
													"the prefix at the second insertion lies in range",
													"j+1≤fst(c)",
													ByArith(second))
												deletedPrefix := k.Have(
													"the prefix at the second insertion is unchanged by commuting truncation and deletion",
													"godement_chain_delete(godement_chain_prefix(c,j+1),i)=godement_chain_prefix( "+
														"    godement_chain_delete(c,i),j)",
													By(ordered, inRange, At(godement_trees.GodementDeletePrefix, c, i, j)))
												shortLen := k.Have(
													"the first deletion leaves length j plus one",
													"fst(godement_chain_delete(c,i))=j+1",
													ByArith(second, prefixes[1].At(c, i)))
												pastJ := k.Have(
													"after deleting i the path reaches j",
													"¬(fst(godement_chain_delete(c,i))≤j)",
													ByArith(shortLen))
												prefixLen := k.Have(
													"the prefix used for the second insertion has length j plus one",
													"fst(godement_chain_prefix(c,j+1))=j+1",
													By(prefixes[0].At(c, jPlus)))
												prefixPast := k.Have(
													"the prefix reaches past i",
													"¬(fst(godement_chain_prefix(c,j+1))≤i)",
													ByArith(ordered, prefixLen))
												prefixOther := k.Have(
													"the prefix is longer than i plus one",
													"fst(godement_chain_prefix(c,j+1))≠i+1",
													ByArith(ordered, different, prefixLen))
												positiveJ := k.Have(
													"the separated insertion at j is positive",
													"j≠0",
													ByArith(ordered, different))
												pastI := k.Have(
													"the shortened prefix goes past i",
													"¬(j+1≤i)",
													ByArith(ordered))
												otherIndex := k.Have(
													"the shifted and first inserted lengths differ",
													"j+1≠i+1",
													ByArith(different))
												k.Show(
													"the separated insertions read the same value",
													Simp(
														Fwd(godement_trees.GodementCofaceDef),
														Fwd(past),
														Fwd(afterFirst),
														Fwd(pastSecond),
														Fwd(second),
														Fwd(pastJ),
														Fwd(shortLen),
														Fwd(prefixLen),
														Fwd(prefixPast),
														Fwd(prefixOther),
														Fwd(pastI),
														Fwd(otherIndex),
														Fwd(positiveJ),
														Fwd(noZero),
														Fwd(pairs.Fst),
														Fwd(pairs.Snd),
														Fwd(entry),
														Fwd(deletedPrefix)),
													By(noZero, positiveJ, otherIndex))
											})
									})
								f.Otherwise(
									"the path continues after both inserted levels",
									func(g *Argument, long Fact) {
										deleted := g.Have(
											"deleting both inserted levels gives the same shortened path",
											"godement_chain_delete(godement_chain_delete(c,j+1),i)=godement_chain_delete( "+
												"    godement_chain_delete(c,i),j)",
											Derive(func(k *Argument) {
												rangeSecond := k.Have(
													"the second insertion lies in the path",
													"j+1<fst(c)",
													ByArith(pastSecond))
												k.Show(
													"the deletions commute after shifting the position",
													By(ordered, rangeSecond, At(godement_trees.GodementDeleteTwoEntries, c, i, j)))
											}))
										leftPast := g.Have(
											"deleting the second entry still leaves a path beyond the first insertion",
											"¬(fst(godement_chain_delete(c,j+1))≤i) ∧ fst(godement_chain_delete(c,j+1))≠i+1",
											ByArith(ordered, pastSecond, long, prefixes[1].At(c, jPlus)))
										rightPast := g.Have(
											"deleting the first entry still leaves a path beyond the second insertion",
											"¬(fst(godement_chain_delete(c,i))≤j) ∧ fst(godement_chain_delete(c,i))≠j+1",
											ByArith(pastSecond, long, prefixes[1].At(c, i)))
										left := g.Conjuncts(
											leftPast,
											"the left path continues after i",
											"the left path is longer than i plus one")
										right := g.Conjuncts(
											rightPast,
											"the right path continues after j",
											"the right path is longer than j plus one")
										g.Show(
											"both orders read the path with both insertions deleted",
											Simp(
												Fwd(godement_trees.GodementCofaceDef),
												Fwd(past),
												Fwd(afterFirst),
												Fwd(pastSecond),
												Fwd(long),
												Fwd(left[0]),
												Fwd(left[1]),
												Fwd(right[0]),
												Fwd(right[1]),
												Fwd(deleted)),
											Basic())
									})
							})
					})
			})
	}),
})}

// godementClassCofaceIdentity — the cosimplicial identity of the cofaces on classes: for
// i ≤ j ≤ n + 1, δ^{j+1} ∘ δ^i = δ^i ∘ δ^j on classes of degree n over U.
var godementClassCofaceIdentity = godementClassCofaceIdentityThm{family.Add(registry.ProofEntry{
	Name: "godementClassCofaceIdentity",
	Key:  "prop_ba5d30e0d08ea597",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n i j:num. " +
			"∀U:A. " +
			"∀γ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"∀k:I. k ∈ X ⇒ site_point(C, J, P(k), a(k))",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"i≤j",
			"j≤n+1",
			"γ∈«godementTerm»(n,U).carrier",
		},
		Conclusion: "«classCoface»(n+1,j+1,U,«classCoface»(n,i,U,γ))=«classCoface»( " +
			"    n+1,i,U,«classCoface»(n,j,U,γ))",
		Abbrev: Abbrev{},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n, i, j *Expr[Nat],
		U *Expr[A],
		γ *Expr[treeClass],
		coverage, points, presheaf, object, ordered, upperBound, class Fact,
	) {
		represented := At(godement_terms.GodementLevelClassRepresented, R, C, J, X, P, a, F, res, n, U)
		nonempty := b.Have(
			"the input class contains some representative",
			"∃τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). τ∈γ",
			By(coverage, points, presheaf, object, class, represented))
		tau, member := b.UnpackAs[germTree](nonempty, "τ")
		rep := b.Have(
			"the input class is represented by its chosen valid tree",
			"τ∈«godementTrees»(n,U) ∧ γ=«godementClass»(n,U,τ)",
			By(coverage, points, presheaf, object, class, member, represented))
		admissible := b.Have(
			"both inner and outer insertions are in the required ranges",
			"i≤n+1 ∧ i≤n+1+1 ∧ j+1≤n+1+1",
			ByArith(ordered, upperBound))
		cofaces := At(GodementCofaces, R, C, J, X, P, a, F, res)
		valid := At(godement_trees.GodementCofaceTrees, C, X, P, F, U, n)
		next, j1 := b.TermAs[Nat]("n+1"), b.TermAs[Nat]("j+1")
		firstI := b.Have(
			"the coface law in degree n at i",
			"«cofaceOnTrees»(n,i)",
			By(coverage, points, presheaf, cofaces.At(n, i), admissible))
		firstJ := b.Have(
			"the coface law in degree n at j",
			"«cofaceOnTrees»(n,j)",
			By(coverage, points, presheaf, cofaces.At(n, j), upperBound))
		secondI := b.Have(
			"the coface law in degree n + 1 at i",
			"«cofaceOnTrees»(n+1,i)",
			By(coverage, points, presheaf, cofaces.At(next, i), admissible))
		secondJ := b.Have(
			"the coface law in degree n + 1 at j + 1",
			"«cofaceOnTrees»(n+1,j+1)",
			By(coverage, points, presheaf, cofaces.At(next, j1), admissible))
		coI, coJ :=
			b.TermAs[germTree]("godement_coface(U,i,τ)"), b.TermAs[germTree]("godement_coface(U,j,τ)")
		validI := b.Have(
			"the first selected insertion gives a valid tree",
			"godement_coface(U,i,τ)∈«godementTrees»(n+1,U)",
			By(object, rep, admissible, valid.At(i, tau)))
		validJ := b.Have(
			"the second selected insertion gives a valid tree",
			"godement_coface(U,j,τ)∈«godementTrees»(n+1,U)",
			By(object, rep, upperBound, valid.At(j, tau)))
		repParts := b.Conjuncts(
			rep,
			"the tree is valid",
			"the input equals the class of the tree")
		innerI := b.Have(
			"the first inner insertion gives the represented coface class",
			"«classCoface»(n,i,U,γ)=«godementClass»(n+1,U,godement_coface(U,i,τ))",
			Simp(Fwd(repParts[1])),
			By(object, repParts[0], firstI.At(U, tau)))
		innerJ := b.Have(
			"the second inner insertion gives the represented coface class",
			"«classCoface»(n,j,U,γ)=«godementClass»(n+1,U,godement_coface(U,j,τ))",
			Simp(Fwd(repParts[1])),
			By(object, repParts[0], firstJ.At(U, tau)))
		left := b.Have(
			"the left composite is represented by its two successive insertions",
			"«classCoface»(n+1,j+1,U,«classCoface»(n,i,U,γ))=«godementClass»(n+1+1,U,godement_coface( "+
				"        U,j+1,godement_coface(U,i,τ)))",
			Simp(Fwd(innerI)),
			By(object, validI, secondJ.At(U, coI)))
		right := b.Have(
			"the right composite is represented by the reverse sequence of insertions",
			"«classCoface»(n+1,i,U,«classCoface»(n,j,U,γ))=«godementClass»(n+1+1,U,godement_coface( "+
				"        U,i,godement_coface(U,j,τ)))",
			Simp(Fwd(innerJ)),
			By(object, validJ, secondI.At(U, coJ)))
		raw := b.Have(
			"the two insertions give identical trees",
			"godement_coface(U,j+1,godement_coface(U,i,τ))=godement_coface(U,i,godement_coface(U,j,τ))",
			Funext(),
			Derive(func(c *Argument) {
				path := c.FixAs[liftPath]("c")
				c.Show(
					"the coface identity holds on every path",
					By(ordered, At(godementCofaceIdentity, U, tau, path, i, j)))
			}))
		b.Show(
			"the two composites have the class of the same tree",
			Simp(Fwd(left), Fwd(right), Fwd(raw)),
			Basic())
	}),
})}

// godementFlattenedRootGerm — at a lift q over U the subtree germ of a tree is the germ of its
// flattened root at the chain of q.
var godementFlattenedRootGerm = godementFlattenedRootGermThm{family.Add(registry.ProofEntry{
	Name: "godementFlattenedRootGerm", Key: "prop_53a34c5b9e3e8ed3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀q:prod(I,Z). " +
			"∀W:A. " +
			"∀z:Z. " +
			"∀s:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{"q∈godement_lifts(X,P, U)", "«flatten»(t,«singlePath»(q))=(W,z,s)"},
		Conclusion: "«subtreeGerms»(U,t,q)=«readRoot»((W,z,s))",
		Abbrev: Abbrev{
			{Name: "lowerStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "classLeafGerm", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n, W).carrier,«godementRestriction»(n),fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))"},
			{Name: "classLeafFamily", Text: "λV:A. " +
				"λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P, V),«classLeafGerm»(r,q),«lowerStalk»(q).zero)"},
			{Name: "subtreeGerms", Text: "λV:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    «classLeafFamily»(V,«flatten»(t))"},
			{Name: "readRoot", Text: "λr:prod(A,prod(Z,set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n, W).carrier,«godementRestriction»(n),fst(r),fst(snd(r)),snd(snd(r)))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		t *Expr[germTree],
		q *Expr[pointLift],
		W *Expr[A],
		z *Expr[Z],
		s *Expr[treeClass],
		active, root Fact,
	) {
		read := b.Have(
			"the germ depends only on the flattened at-lift representative",
			"«readRoot»(«flatten»(t,«singlePath»(q)))=«readRoot»((W,z,s))",
			root.CongrArg(b.Term("«readRoot»")),
			Basic())
		reduced := b.Simplified(read, Fwd(pairs.Fst), Fwd(pairs.Snd))
		b.Show(
			"at an active lift the family evaluates the germ of that representative",
			Simp(Fwd(active), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(reduced))
	}),
})}

// godementFirstCofacePull — the first coface commutes with pulling a tree back along an arrow f,
// up to the class of degree n + 1 over the source of f.
var godementFirstCofacePull = godementFirstCofacePullThm{family.Add(registry.ProofEntry{
	Name: "godementFirstCofacePull", Key: "prop_501f44e56dbb175f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀f:M. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,«godementTerm»(n),«godementRestriction»(n))",
			"∀f:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    f∈C.morphisms ∧ t∈godement_trees(C,X,P,F,n,C.target(f)) ⇒ " +
				"    «godementRestriction»(n, f,«godementClass»(n, C.target(f),t))=«godementClass»(n, " +
				"        C.source(f),godement_tree_pull(a,f,t))",
			"∀V:A. ∀u' v':B. ∀s' t' r':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    V∈C.objects ∧ " +
				"    u'∈R.carrier ∧ " +
				"    v'∈R.carrier ∧ " +
				"    s'∈godement_trees(C,X,P,F,n,V) ∧ " +
				"    t'∈godement_trees(C,X,P,F,n,V) ∧ " +
				"    r'∈godement_trees(C,X,P,F,n,V) ⇒ " +
				"    (godement_combination(C,X,P,a,F,res,n,V,u',s',v',t',r') ⇔ " +
				"        «godementClass»(n, V,r')=«godementTerm»(n, V).add( " +
				"            «godementTerm»(n, V).smul(u',«godementClass»(n, V,s')),«godementTerm»(n, V).smul( " +
				"                v',«godementClass»(n, V,t'))))",
			"f∈C.morphisms",
			"τ∈godement_trees(C,X,P,F,n,C.target(f))",
		},
		Conclusion: "«godementClass»(n + 1, C.source(f),«left»)=«godementClass»(n + 1, " +
			"    C.source(f),«right»)",
		Abbrev: Abbrev{
			{Name: "lowerStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«godementTerm»(n),«godementRestriction»(n))"},
			{Name: "classLeafGerm", Text: "λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set( " +
				"                    (prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n, W).carrier,«godementRestriction»(n),fst(r(«singlePath»(q))),fst(snd(r(«singlePath»(q)))),snd(snd(r(«singlePath»(q)))))"},
			{Name: "classLeafFamily", Text: "λV:A. " +
				"λr:(prod(num,num→prod(I,Z))→prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P, V),«classLeafGerm»(r,q),«lowerStalk»(q).zero)"},
			{Name: "subtreeGerms", Text: "λV:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    «classLeafFamily»(V,«flatten»(t))"},
			{Name: "readRoot", Text: "λr:prod(A,prod(Z,set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n, W).carrier,«godementRestriction»(n),fst(r),fst(snd(r)),snd(snd(r)))"},
			{Name: "push", Text: "λq:prod(I,Z). (fst(q),a(fst(q),f,snd(q)))"},
			{Name: "start", Text: "godement_coface(C.target(f),0,τ)"},
			{Name: "left", Text: "godement_tree_pull(a,f,«start»)"},
			{Name: "right", Text: "godement_coface(C.source(f),0,godement_tree_pull(a,f,τ))"},
			{Name: "familyFiber", Text: "λs:(prod(I,Z)→set( " +
				"            prod(A,prod(Z,set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). " +
				"    {t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"        t∈«godementTrees»(n + 1, C.source(f)) ∧ «subtreeGerms»(C.source(f),t)=s}"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		f *Expr[M],
		τ *Expr[germTree],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the lower module presheaf",
			"the lower restriction reads pulled representatives",
			"the lower combination law",
			"f is a morphism",
			"tau is a valid tree")
		pull := At(godement_trees.GodementPullTrees, C, J, X, P, a, F)
		source, target := b.TermAs[A]("C.source(f)"), b.TermAs[A]("C.target(f)")
		next := b.TermAs[Nat]("n+1")
		start, left := b.TermAs[germTree]("«start»"), b.TermAs[germTree]("«left»")
		pulled, right := b.TermAs[germTree]("godement_tree_pull(a,f,τ)"), b.TermAs[germTree]("«right»")
		lowerRes := b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)")
		carriers := b.TermAs[Fun[A, Set[treeClass]]]("λW:A. «godementTerm»(n, W).carrier")
		lowerClass := b.TermAs[treeClass]("«godementClass»(n, C.target(f),τ)")
		cat := b.Have(
			"coverage supplies a category",
			"category(C)",
			By(h[0], site.CoverageCategory.At(C, J)))
		ends := b.Have(
			"the ends of the given morphism are objects",
			"C.source(f)∈C.objects ∧ C.target(f)∈C.objects",
			By(h[5], category.MorphismEnds.Read(cat).AsFact().At(f)))
		startValid := b.Have(
			"the first target coface is valid and represents the target section at each lift",
			"«start»∈«godementTrees»(n + 1, C.target(f)) ∧ "+
				"(∀q:prod(I,Z). "+
				"    «flatten»(«start»,«singlePath»(q))=(C.target(f),snd(q),«godementClass»(n, C.target(f),τ)))",
			By(ends, h[6], At(godementFirstCofaceRepresentative, R, C, X, P, a, F, res, n, target, τ)))
		rootData := b.Conjuncts(
			startValid,
			"the target coface is valid",
			"the target first-coface root")
		afterPull := b.Have(
			"the pulled original tree is valid over the source",
			"godement_tree_pull(a,f,τ)∈godement_trees(C,X,P,F,n,C.source(f))",
			By(cat, h[1], h[5], h[6], pull.At(n, f, τ)))
		rightValid := b.Have(
			"the first coface of the pulled tree represents the new section at each lift",
			"«right»∈«godementTrees»(n + 1, C.source(f)) ∧ "+
				"(∀q:prod(I,Z). "+
				"    «flatten»(«right»,«singlePath»(q))=(C.source(f),snd(q),«godementClass»(n, "+
				"            C.source(f),godement_tree_pull(a,f,τ))))",
			By(
				ends,
				afterPull,
				At(godementFirstCofaceRepresentative, R, C, X, P, a, F, res, n, source, pulled)))
		rightData := b.Conjuncts(
			rightValid,
			"the source coface is valid",
			"the source first-coface root")
		leftValid := b.Have(
			"pulling the first coface gives a valid successor tree",
			"«left»∈«godementTrees»(n + 1, C.source(f))",
			By(cat, h[1], h[5], startValid, pull.At(next, f, start)))
		targetClass := b.Have(
			"the original class lies in the lower module over the target",
			"«godementClass»(n, C.target(f),τ)∈«godementTerm»(n, C.target(f)).carrier",
			Derive(func(c *Argument) {
				witness := c.Have(
					"the original tree is a representative of this class",
					"∃t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
						"    t∈godement_trees(C,X,P,F,n,C.target(f)) ∧ "+
						"    «godementClass»(n, C.target(f),t)=«godementClass»(n, C.target(f),τ)",
					Derive(func(d *Argument) {
						d.Take(τ)
						d.Show(
							"use the given valid tree",
							By(h[6]))
					}))
				c.Show(
					"the lower term carrier consists of valid classes",
					By(witness, At(godement_trees.GodementClassCarrier, R, C, X, P, a, F, res, n, target, lowerClass)))
			}))
		section := b.Have(
			"the lower section of the pulled tree is the restriction of the original",
			"«godementClass»(n, C.source(f),godement_tree_pull(a,f,τ))=«godementRestriction»(n, "+
				"    f,«godementClass»(n, C.target(f),τ))",
			By(h[5], h[6], h[3].At(f, τ)))
		families := b.Have(
			"the pulled first coface and the first coface of the pull give the same family of germs",
			"«subtreeGerms»(C.source(f),«left»)=«subtreeGerms»(C.source(f),«right»)",
			Funext(),
			Derive(func(c *Argument) {
				q := c.FixAs[pointLift]("q")
				c.Cases(c.Term("q∈godement_lifts(X,P, C.source(f))"))
				c.When(
					"both families use a germ at an active lift",
					func(d *Argument, active Fact) {
						x := d.TermAs[Z]("snd(q)")
						Pi := d.TermAs[Fun2[A, Z, Bool]]("P(fst(q))")
						ai := d.TermAs[Fun2[M, Z, Z]]("a(fst(q))")
						pushed := d.TermAs[pointLift]("«push»(q)")
						lift := d.Have(
							"the lift belongs to this point over the source",
							"fst(q)∈X ∧ snd(q)∈P(fst(q),C.source(f))",
							BySets(d.Unfolded(active, godement_trees.GodementLiftsDef)))
						point := d.Have(
							"the active index is a point of the site",
							"site_point(C,J,P(fst(q)),a(fst(q)))",
							By(lift, h[1]))
						sameGerm := d.Have(
							"the germ of the restricted lower section is the original germ at the pushed lift",
							"site_germ( "+
								"    C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n, W).carrier,«godementRestriction»(n),C.source(f),snd(q),«godementRestriction»(n, f,«godementClass»(n, C.target(f),τ))) = "+
								"site_germ( "+
								"    C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(n, W).carrier,«godementRestriction»(n),C.target(f),a(fst(q),f,snd(q)),«godementClass»(n, C.target(f),τ))",
							By(
								h[5],
								lift,
								site_points.SitePointFiltering.Read(point),
								site.ModulePresheafSets.Read(h[2]),
								targetClass,
								site_points.SiteGermRestrict.At(C, Pi, ai, carriers, lowerRes, f, x, lowerClass)))
						pulledRoot := d.Have(
							"flattening the pulled coface reads the flattened coface at the pushed lift",
							"«flatten»(«left»,«singlePath»(q))=«flatten»(«start»,«singlePath»(«push»(q)))",
							By(At(godement_terms.GodementPullFlattenedLeaf, R, C, X, P, a, F, res, n, f, start, q)))
						leftRaw := d.Have(
							"the left flattened tree reads the original section at the pushed lift",
							"«flatten»(«left»,«singlePath»(q))=(C.target(f),snd(«push»(q)),«godementClass»(n, C.target(f),τ))",
							pulledRoot.Rw(),
							By(rootData[1].At(pushed)))

						rightRoot := d.Have(
							"the right flattened tree uses the restricted section at the original lift",
							"«flatten»(«right»,«singlePath»(q))=(C.source(f),snd(q),«godementRestriction»(n, "+
								"        f,«godementClass»(n, C.target(f),τ)))",
							section.RwRev(),
							By(rightData[1].At(q)))
						pushedSecond := d.TermAs[Z]("snd(«push»(q))")
						leftRead := d.Have(
							"the pulled coface reads the germ of its flattened root",
							"«subtreeGerms»(C.source(f),«left»,q)=«readRoot»( "+
								"    (C.target(f),snd(«push»(q)),«godementClass»(n, C.target(f),τ)))",
							By(
								active,
								leftRaw,
								At(
									godementFlattenedRootGerm,
									R,
									C,
									X,
									P,
									a,
									F,
									res,
									n,
									source,
									left,
									q,
									target,
									pushedSecond,
									lowerClass)))
						newClass := d.TermAs[treeClass]("«godementRestriction»(n, f,«godementClass»(n, C.target(f),τ))")
						rightValue := d.Have(
							"the coface of the pull reads the restricted section at the source lift",
							"«subtreeGerms»(C.source(f),«right»,q)=«readRoot»( "+
								"    (C.source(f),snd(q),«godementRestriction»(n, f,«godementClass»(n, C.target(f),τ))))",
							By(
								active,
								rightRoot,
								At(godementFlattenedRootGerm, R, C, X, P, a, F, res, n, source, right, q, source, x, newClass)))
						leftAtLift := d.Simplified(leftRead, Fwd(active), Fwd(pairs.Fst), Fwd(pairs.Snd))
						rightAtLift := d.Simplified(rightValue, Fwd(active), Fwd(pairs.Fst), Fwd(pairs.Snd))
						d.Show(
							"both representatives determine the same germ",
							Simp(Fwd(active), Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(leftAtLift, rightAtLift, sameGerm))
					})
				c.Otherwise(
					"both families use the same zero outside the lifts",
					func(d *Argument, off Fact) {
						d.Show(
							"the padded coordinates agree",
							By(off))
					})
			}))
		fiberRule := b.Have(
			"the class of a successor tree is the fiber of its subtree germ family",
			Statement{
				Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"t ∈ «godementTrees»(n + 1, C.source(f))",
				},
				Conclusion: "«godementClass»(n + 1, C.source(f), t) = " +
					"«familyFiber»(«subtreeGerms»(C.source(f), t))",
			},
			By(
				h[0],
				h[1],
				h[2],
				h[3],
				h[4],
				ends,
				At(godement_terms.GodementSuccessorIdentification, R, C, J, X, P, a, F, res, n, source)))
		leftFiber := b.Have(
			"the pulled coface class is its germ-family fiber",
			"«godementClass»(n + 1, C.source(f),«left»)=«familyFiber»(«subtreeGerms»(C.source(f),«left»))",
			By(leftValid, fiberRule.At(left)))
		rightFiber := b.Have(
			"the coface of the pull has the other germ-family fiber",
			"«godementClass»(n + 1, C.source(f),«right»)=«familyFiber»(«subtreeGerms»(C.source(f),«right»))",
			By(rightValid, fiberRule.At(right)))
		b.Show(
			"the two valid trees represent their common subtree germ family",
			Simp(Fwd(leftFiber), Fwd(rightFiber), Fwd(families)),
			Basic())
	}),
})}

// godementPullPositiveCoface — a positive coface commutes with pulling a tree back along f.
var godementPullPositiveCoface = godementPullPositiveCofaceThm{family.Add(registry.ProofEntry{
	Name: "godementPullPositiveCoface", Key: "prop_a0c76c3f369b2db7",
	Build: family.Theorem(Statement{
		Binders: "∀a:(I → M → Z → Z). " +
			"∀f:M. " +
			"∀U V:A. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀j:num. " +
			"∀c:prod(num,num→prod(I,Z)).",
		Hypotheses: []string{"0 < j"},
		Conclusion: "godement_tree_pull(a, f, godement_coface(V, j, τ), c) = " +
			"godement_coface(U, j, godement_tree_pull(a, f, τ), c)",
		Abbrev: Abbrev{
			{Name: "push", Text: "λq:prod(I,Z). (fst(q),a(fst(q),f,snd(q)))"},
			{Name: "pushPath", Text: "λc:prod(num,num→prod(I,Z)). " +
				"    (fst(c), λm:num. COND(m = 0 ∧ 0 < fst(c), «push»(snd(c,0)), snd(c,m)))"},
			{Name: "pushPathNormalized", Text: "λc:prod(num,num→prod(I,Z)). " +
				"    (fst(c), λm:num. COND(0 < fst(c) ∧ m = 0, «push»(snd(c,0)), snd(c,m)))"},
			{Name: "pref", Text: "godement_chain_prefix"},
			{Name: "del", Text: "godement_chain_delete"},
		},
	}, func(
		b *Argument,
		a *Expr[Fun3[I, M, Z, Z]],
		f *Expr[M],
		U, V *Expr[A],
		τ *Arrow[liftPath, Prod[A, Prod[Z, D]]],
		j *Expr[Nat],
		c *Expr[liftPath],
		positive Fact,
	) {
		sameGuard := []Action{Congr(), Funext(), Derive(func(d *Argument) {
			d.FixAs[Nat]("m")
			d.Show(
				"conjunction is commutative for the two guard tests",
				SplitIff(
					Forward(
						"read the conditions in the opposite order",
						Given(func(e *Argument, holds Fact) {
							e.Show(
								"both conditions hold",
								By(holds))
						})),
					Backward(
						"recover the original order of the conditions",
						Given(func(e *Argument, holds Fact) {
							e.Show(
								"both conditions still hold",
								By(holds))
						})),
				))
		})}

		b.Cases(b.Term("fst(c) ≤ j"))
		b.When(
			"the path ends before the coface inserts a level",
			func(d *Argument, before Fact) {
				d.Show(
					"both sides take the original tree at the pushed path",
					Simp(
						Fwd(godement_trees.GodementTreePullDef),
						Fwd(godement_trees.GodementCofaceDef),
						Fwd(pairs.Fst)),
					By(before))
			})
		b.Otherwise(
			"the path reaches the coface's inserted level",
			func(d *Argument, beyond Fact) {
				d.Cases(d.Term("fst(c) = j + 1"))
				d.When(
					"the inserted level is at the end of the path",
					func(e *Argument, at Fact) {
						jle := e.Have(
							"the prefix length is within the path",
							"j ≤ fst(c)",
							ByArith(at))
						raw := e.Have(
							"taking the prefix commutes with pushing the first entry",
							"«pref»(«pushPath»(c),j)=«pushPath»(«pref»(c,j))",
							By(positive, jle, At(godement_trees.GodementPullPositivePrefix, a, f, c, j)))
						left := e.Have(
							"the whole path uses the same push guard",
							"«pushPath»(c)=«pushPathNormalized»(c)",
							sameGuard...)
						right := e.Have(
							"the prefix path uses the same push guard",
							"«pushPath»(«pref»(c,j))=«pushPathNormalized»(«pref»(c,j))",
							sameGuard...)
						prefix := e.Have(
							"read the pushed path in the two orders",
							"«pushPathNormalized»(«pref»(c,j))=«pref»(«pushPathNormalized»(c),j)",
							CalcEq(
								Leg(
									e.Term("«pushPath»(«pref»(c,j))"),
									"the resulting path has the same push guard",
									By(right)),
								Leg(
									e.Term("«pref»(«pushPath»(c),j)"),
									"commute the two path operations",
									By(raw)),
								FinalLeg(
									"apply the path operation to the equal pushed paths",
									left.CongrArg(e.Term("λw:prod(num,num→prod(I,Z)). «pref»(w,j)")),
									Basic()),
							))
						notZero := e.Have(
							"the coface does not insert at the root",
							"j ≠ 0",
							ByArith(positive))
						e.Show(
							"both trees choose the same neighbourhood and section at the inserted level",
							Simp(
								Fwd(godement_trees.GodementTreePullDef),
								Fwd(godement_trees.GodementCofaceDef),
								Fwd(pairs.Fst)),
							prefix.RwRev(),
							Simp(Fwd(pairs.Snd)),
							By(beyond, at, notZero))
					})
				d.Otherwise(
					"the path continues below the inserted level",
					func(e *Argument, after Fact) {
						jlt := e.Have(
							"the deleted index is within the path",
							"j < fst(c)",
							ByArith(beyond))
						raw := e.Have(
							"deleting commutes with pushing the first entry",
							"«del»(«pushPath»(c),j)=«pushPath»(«del»(c,j))",
							By(positive, jlt, At(godement_trees.GodementPullPositiveDelete, a, f, c, j)))
						left := e.Have(
							"the whole path uses the same push guard",
							"«pushPath»(c)=«pushPathNormalized»(c)",
							sameGuard...)
						right := e.Have(
							"the shortened path uses the same push guard",
							"«pushPath»(«del»(c,j))=«pushPathNormalized»(«del»(c,j))",
							sameGuard...)
						deletion := e.Have(
							"read the pushed path in the two orders",
							"«pushPathNormalized»(«del»(c,j))=«del»(«pushPathNormalized»(c),j)",
							CalcEq(
								Leg(
									e.Term("«pushPath»(«del»(c,j))"),
									"the resulting path has the same push guard",
									By(right)),
								Leg(
									e.Term("«del»(«pushPath»(c),j)"),
									"commute the two path operations",
									By(raw)),
								FinalLeg(
									"apply the path operation to the equal pushed paths",
									left.CongrArg(e.Term("λw:prod(num,num→prod(I,Z)). «del»(w,j)")),
									Basic()),
							))
						e.Show(
							"both trees read the same pushed path with one entry deleted",
							Simp(
								Fwd(godement_trees.GodementTreePullDef),
								Fwd(godement_trees.GodementCofaceDef),
								Fwd(pairs.Fst)),
							deletion.RwRev(),
							By(beyond, after))
					})
			})
	}),
})}

// godementRestrictionOfCofaceClass — the restriction along f of the class of the coface j of a
// tree is the class of the coface j of the pulled-back tree.
var godementRestrictionOfCofaceClass = godementRestrictionOfCofaceClassThm{family.Add(registry.ProofEntry{
	Name: "godementRestrictionOfCofaceClass", Key: "prop_c85343decb65ee72",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀f:M. " +
			"∀j:num. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,«godementTerm»(n),«godementRestriction»(n))",
			"∀g:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    g∈C.morphisms ∧ t∈godement_trees(C,X,P,F,n,C.target(g)) ⇒ " +
				"    «godementRestriction»(n, g,«godementClass»(n, C.target(g),t))=«godementClass»(n, " +
				"        C.source(g),godement_tree_pull(a,g,t))",
			"∀V:A. ∀u' v':B. ∀s' t' r':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    V∈C.objects ∧ " +
				"    u'∈R.carrier ∧ " +
				"    v'∈R.carrier ∧ " +
				"    s'∈godement_trees(C,X,P,F,n,V) ∧ " +
				"    t'∈godement_trees(C,X,P,F,n,V) ∧ " +
				"    r'∈godement_trees(C,X,P,F,n,V) ⇒ " +
				"    (godement_combination(C,X,P,a,F,res,n,V,u',s',v',t',r') ⇔ " +
				"        «godementClass»(n, V,r')=«godementTerm»(n, V).add( " +
				"            «godementTerm»(n, V).smul(u',«godementClass»(n, V,s')),«godementTerm»(n, V).smul( " +
				"                v',«godementClass»(n, V,t'))))",
			"f∈C.morphisms",
			"τ∈godement_trees(C,X,P,F,n,C.target(f))",
			"«sourceCoface»∈«godementTrees»(n + 1, C.target(f))",
			"∀g:M. ∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    g∈C.morphisms ∧ t∈«godementTrees»(n + 1, C.target(g)) ⇒ " +
				"    «godementRestriction»(n + 1, g,«godementClass»(n + 1, C.target(g),t))=«godementClass»( " +
				"        n + 1, C.source(g),godement_tree_pull(a,g,t))",
		},
		Conclusion: "«godementRestriction»(n + 1, f,«coface»(C.target(f),j,τ))=«coface»( " +
			"    C.source(f),j,godement_tree_pull(a,f,τ))",
		Abbrev: Abbrev{
			{Name: "start", Text: "godement_coface(C.target(f),0,τ)"},
			{Name: "left", Text: "godement_tree_pull(a,f,«start»)"},
			{Name: "right", Text: "godement_coface(C.source(f),0,godement_tree_pull(a,f,τ))"},
			{Name: "coface", Text: "λW:A. λj:num. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    godement_class(R,C,X,P,a,F,res,n+1,W,godement_coface(W,j,t))"},
			{Name: "sourceCoface", Text: "godement_coface(C.target(f),j,τ)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		f *Expr[M],
		j *Expr[Nat],
		τ *Expr[germTree],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the lower presheaf",
			"the lower restriction law",
			"the lower linear combination law",
			"f is a morphism",
			"the tree over its target",
			"the coface over its target",
			"the next restriction law")
		coface := b.TermAs[germTree]("«sourceCoface»")
		read := b.Have(
			"the coface class restricts to the class of its pulled tree",
			"«godementRestriction»(n + 1, f,«coface»(C.target(f),j,τ))=«godementClass»(n + 1, "+
				"    C.source(f),godement_tree_pull(a,f,«sourceCoface»))",
			By(h[5], h[7], h[8].At(f, coface)))
		b.Cases(b.Term("j=0"))
		b.When(
			"the first coface commutes with restriction through germ equality",
			func(c *Argument, zero Fact) {
				first := c.Have(
					"the two first coface representatives give the same successor class",
					"«godementClass»(n + 1, C.source(f),«left»)=«godementClass»(n + 1, C.source(f),«right»)",
					By(
						h[0],
						h[1],
						h[2],
						h[3],
						h[4],
						h[5],
						h[6],
						At(godementFirstCofacePull, R, C, J, X, P, a, F, res, n, f, τ)))
				c.Show(
					"substitute the first coface formula",
					By(Normalized, zero, first, read))
			})
		b.Otherwise(
			"a positive coface already commutes on representative trees",
			func(c *Argument, nonzero Fact) {
				U := c.TermAs[A]("C.source(f)")
				V := c.TermAs[A]("C.target(f)")
				positive := c.Have(
					"the coface index is positive",
					"0<j",
					ByArith(nonzero))
				both := c.Have(
					"the two trees obtained by pull and insertion agree at every path",
					"godement_tree_pull(a,f,«sourceCoface»)=godement_coface(C.source(f),j,godement_tree_pull(a,f,τ))",
					Funext(),
					Derive(func(d *Argument) {
						path := d.FixAs[liftPath]("c")
						d.Show(
							"commute the positive insertion with pushing the first lift",
							By(positive, At(godementPullPositiveCoface, a, f, U, V, τ, j, path)))
					}))
				c.Show(
					"the same tree gives the same class",
					By(both, read))
			})
	}),
})}
