// transport_paths.go — the transport of paths along an isomorphism of sites
// with points.
//
// A path over U through objects o is a chain of lifts, the entry at j a lift
// of a point of X to the object o chooses at the prefix before it (U for the
// first). Its image «pathImage» carries each entry by β and by the component
// of μ at that object. The image commutes with taking prefixes, deleting an
// entry, appending a lift, composing two transports and pushing entries
// forward along chosen morphisms; it is one-to-one on the paths through
// objects of the site, and every path over the image of U through the images
// of the objects is the image of a path over U. The file also holds the
// chain operations those arguments read: a chain with a lift appended, its
// prefixes, and a chain pushed forward along chosen morphisms.

package godement_tree_transport

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// godementPathTransportMembership — the image of a path through objects o
// over U is a path through objects o' over the image of U, when o' chooses
// the image of the object o chooses at each prefix.
var godementPathTransportMembership = godementPathTransportMembershipThm{family.Add(registry.ProofEntry{
	Name: "godementPathTransportMembership",
	Key:  "prop_86b627603fd628d2",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀o o':(prod(num, num → prod(I, Z)) → A). " +
			"∀L:num. " +
			"∀p:prod(num, num → prod(I, Z)).",
		Hypotheses: []string{
			"«pointTransport»",
			"p ∈ godement_paths(X, P, U, o, L)",
			"∀j:num. j < L ⇒ «object»(j) ∈ C.objects",
			"∀j:num. j < L ⇒ «new object»(j) = Θ.obj(«object»(j))",
		},
		Conclusion: "«pathImage»(β, μ, U, o, p) ∈ godement_paths(X', P', Θ.obj(U), o', L)",
		Abbrev: Abbrev{
			{Name: "object", Text: "λj:num. COND(j = 0, U, o(godement_chain_prefix(p, j)))"},
			{Name: "new object", Text: "λj:num. " +
				"    COND(j = 0, Θ.obj(U), o'(godement_chain_prefix(«pathImage»(β, μ, U, o, p), j)))"},
		},
	}, func(
		b *Argument,
		_ *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		_ *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		_ *Expr[FunctorOps[A, M, A, M]],
		β *Arrow[I, I],
		_ *Expr[Fun3[I, A, Z, Z]],
		_ *Expr[A],
		_, o2 *Arrow[liftPath, A],
		L *Expr[Nat],
		_ *Expr[liftPath],
		transport, path, objects, images Fact,
	) {
		onto := Read(site_isomorphism.SitePointsTransportIndicesOnto, transport)
		lifts := Read(site_isomorphism.SitePointsTransportLifts, transport)
		data := b.Conjuncts(
			b.Unfolded(path, godement_trees.GodementPathsDef),
			"the length",
			"the active lifts",
			"its entries, a tuple of its length")
		length := b.Have(
			"the image path keeps the length",
			"fst(«pathImage»(β, μ, U, o, p)) = L",
			Simp(Fwd(pairs.Fst)),
			By(data[0]))
		active := b.Have(
			"the active entries go to lifts to the corresponding target objects",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < L"},
				Conclusion: "fst(snd(«pathImage»(β, μ, U, o, p), j)) ∈ X' ∧ " +
					"snd(snd(«pathImage»(β, μ, U, o, p), j)) ∈ " +
					"P'(fst(snd(«pathImage»(β, μ, U, o, p), j)), «new object»(j))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				in := c.Assume()
				i := c.TermAs[I]("fst(snd(p, j))")
				z := c.TermAs[Z]("snd(snd(p, j))")
				W := c.TermAs[A]("«object»(j)")
				at := c.Have(
					"the entry is active in p",
					"j < fst(p)",
					ByArith(in, data[0]))
				mapped := c.Have(
					"the image index and lift are in the target fibres",
					"β(fst(snd(p, j))) ∈ X' ∧ "+
						"μ(fst(snd(p, j)), «object»(j), snd(snd(p, j))) ∈ P'(β(fst(snd(p, j))), «new object»(j))",
					By(
						in,
						data[1].At(j),
						objects.At(j),
						images.At(j),
						onto,
						lifts.At(i, W),
						set_image.FunInImage.At(β, X, i),
						set_image.FunInImage.At(
							c.TermAs[Fun[Z, Z]]("μ(fst(snd(p, j)), «object»(j))"),
							c.TermAs[Set[Z]]("P(fst(snd(p, j)), «object»(j))"),
							z)))
				c.Show(
					"read the active entry of the image path",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(at)),
					By(mapped))
			}))
		pad := b.Have(
			"the entries of the image path are a tuple of its length",
			"tuple(fst(«pathImage»(β, μ, U, o, p)), snd(«pathImage»(β, μ, U, o, p)))",
			Unfold(carrier.TupleDef),
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				off := c.Have(
					"the entry is past the length",
					"¬(j < fst(p))",
					ByArith(c.Assume(), length, data[0]))
				c.Show(
					"the padding branch",
					Simp(Fwd(pairs.Snd), Fwd(off)),
					Basic())
			}))
		b.Show(
			"length and entries, a tuple of that length, make it a target path",
			BySets(
				length,
				active,
				pad,
				godement_trees.GodementPathsDef.At(X2, P2, b.TermAs[A]("Θ.obj(U)"), o2, L)))
	}),
})}

// godementPathTransportDelete — deleting the entry at j of the image of a
// path is taking the image of the path with that entry deleted, when the
// objects o' the shorter path runs through are the objects o of the entries
// it keeps.
var godementPathTransportDelete = godementPathTransportDeleteThm{family.Add(registry.ProofEntry{
	Name: "godementPathTransportDelete",
	Key:  "prop_c0ee5dec9c4a98b0",
	Build: family.Theorem(Statement{
		Binders: "∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀o o':(prod(num, num → prod(I, Z)) → A). " +
			"∀p:prod(num, num → prod(I, Z)). " +
			"∀j:num.",
		Hypotheses: []string{
			"∀k:num. " +
				"    k < fst(p) - 1 ⇒ " +
				"    COND(k = 0, U, o'(godement_chain_prefix(godement_chain_delete(p, j), k))) = " +
				"    COND(COND(k < j, k, k + 1) = 0, U, o(godement_chain_prefix(p, COND(k < j, k, k + 1))))",
		},
		Conclusion: "godement_chain_delete(«pathImage»(β, μ, U, o, p), j) = " +
			"«pathImage»(β, μ, U, o', godement_chain_delete(p, j))",
	}, func(
		b *Argument,
		_ *Arrow[I, I],
		_ *Expr[Fun3[I, A, Z, Z]],
		_ *Expr[A],
		_, _ *Arrow[liftPath, A],
		_ *Expr[liftPath],
		_ *Expr[Nat],
		objects Fact,
	) {
		left := b.TermAs[liftPath]("godement_chain_delete(«pathImage»(β, μ, U, o, p), j)")
		right := b.TermAs[liftPath]("«pathImage»(β, μ, U, o', godement_chain_delete(p, j))")
		length := b.Have(
			"both paths lose one entry",
			"fst(godement_chain_delete(«pathImage»(β, μ, U, o, p), j)) = "+
				"fst(«pathImage»(β, μ, U, o', godement_chain_delete(p, j)))",
			Simp(Fwd(godement_trees.GodementChainDeleteDef), Fwd(pairs.Fst)),
			Basic())
		entries := b.Have(
			"the two have the same entries",
			"snd(godement_chain_delete(«pathImage»(β, μ, U, o, p), j)) = "+
				"snd(«pathImage»(β, μ, U, o', godement_chain_delete(p, j)))",
			Funext(),
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				c.Cases(c.Term("k < fst(p) - 1"))
				c.When(
					"an entry the deletion keeps reads one entry of p on both sides",
					func(d *Argument, in Fact) {
						bound := d.Have(
							"both positions it can come from are entries of p",
							"k < fst(p) ∧ k + 1 < fst(p)",
							ByArith(in))
						data := d.Conjuncts(
							bound,
							"the position k",
							"the position k + 1")
						object := objects.At(k)
						d.Cases(d.Term("k < j"))
						d.When(
							"before j the entry stays in place",
							func(e *Argument, before Fact) {
								e.Show(
									"read the entry at k",
									Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
									Simp(Fwd(e.Simplified(GroupPremises(in, object), Fwd(before)))),
									Simp(
										Fwd(godement_trees.GodementChainDeleteDef),
										Fwd(carrier.TupleTakeDef),
										Fwd(carrier.TupleDeleteDef),
										Fwd(pairs.Fst),
										Fwd(pairs.Snd),
										Fwd(in),
										Fwd(before),
										Fwd(data[0])),
									Basic())
							})
						d.Otherwise(
							"from j on the entry moves down by one",
							func(e *Argument, after Fact) {
								e.Show(
									"read the entry at k + 1",
									Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
									Simp(Fwd(e.Simplified(GroupPremises(in, object), Fwd(after)))),
									Simp(
										Fwd(godement_trees.GodementChainDeleteDef),
										Fwd(carrier.TupleTakeDef),
										Fwd(carrier.TupleDeleteDef),
										Fwd(pairs.Fst),
										Fwd(pairs.Snd),
										Fwd(in),
										Fwd(after),
										Fwd(data[1])),
									Basic())
							})
					})
				c.Otherwise(
					"past the shorter length both are junk",
					func(d *Argument, off Fact) {
						d.Show(
							"both padding branches",
							Simp(
								Fwd(godement_trees.GodementChainDeleteDef),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd),
								Fwd(carrier.TupleTakeDef),
								Fwd(off)),
							Basic())
					})
			}))
		b.Show(
			"equal lengths and entries make equal paths",
			By(length, entries, pairs.PairEta.At(left), pairs.PairEta.At(right)))
	}),
})}

// godementPathTransportAppend — the image of a path with a lift appended is
// the image of the path with the image of the lift appended, the lift
// carried by the component at the object it lifts to.
var godementPathTransportAppend = godementPathTransportAppendThm{family.Add(registry.ProofEntry{
	Name: "godementPathTransportAppend",
	Key:  "prop_9f55e7b101ee885e",
	Build: family.Theorem(Statement{
		Binders: "∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀o:(prod(num, num → prod(I, Z)) → A). " +
			"∀p:prod(num, num → prod(I, Z)). " +
			"∀q:prod(I, Z).",
		Hypotheses: []string{
			"tuple(fst(p), snd(p))",
		},
		Conclusion: "«pathImage»(β, μ, U, o, «appendLift»(p, q)) = " +
			"«appendLift»(«pathImage»(β, μ, U, o, p), " +
			"    (β(fst(q)), μ(fst(q), COND(fst(p) = 0, U, o(p)), snd(q))))",
	}, func(
		b *Argument,
		_ *Arrow[I, I],
		_ *Expr[Fun3[I, A, Z, Z]],
		_ *Expr[A],
		_ *Arrow[liftPath, A],
		p *Expr[liftPath],
		q *Expr[pointLift],
		tuple Fact,
	) {
		left := b.TermAs[liftPath]("«pathImage»(β, μ, U, o, «appendLift»(p, q))")
		right := b.TermAs[liftPath]("«appendLift»(«pathImage»(β, μ, U, o, p), " +
			"    (β(fst(q)), μ(fst(q), COND(fst(p) = 0, U, o(p)), snd(q))))")
		whole := b.Have(
			"the prefix of the longer chain at the length of p is p",
			"godement_chain_prefix(«appendLift»(p, q), fst(p)) = p",
			By(
				tuple,
				b.Have(
					"the length of p is at most itself",
					"fst(p) ≤ fst(p)",
					ByArith()),
				At(godementPrefixAppended, p, q, b.TermAs[Nat]("fst(p)")),
				At(godementFullPrefix, p)))
		length := b.Have(
			"both have one more entry",
			"fst(«pathImage»(β, μ, U, o, «appendLift»(p, q))) = "+
				"fst(«appendLift»(«pathImage»(β, μ, U, o, p), "+
				"        (β(fst(q)), μ(fst(q), COND(fst(p) = 0, U, o(p)), snd(q)))))",
			Simp(Fwd(pairs.Fst)),
			Basic())
		entries := b.Have(
			"the image entries agree in either order",
			"snd(«pathImage»(β, μ, U, o, «appendLift»(p, q))) = "+
				"snd(«appendLift»(«pathImage»(β, μ, U, o, p), "+
				"        (β(fst(q)), μ(fst(q), COND(fst(p) = 0, U, o(p)), snd(q)))))",
			Funext(),
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				c.Cases(c.Term("k < fst(p)"))
				c.When(
					"an entry of p",
					func(d *Argument, in Fact) {
						active := d.Have(
							"the entry is also one of the longer chain, before the appended one",
							"k < fst(p) + 1 ∧ k ≤ fst(p) ∧ k ≠ fst(p)",
							ByArith(in))
						prefix := d.Have(
							"below the length of p the longer chain has the prefixes of p",
							"godement_chain_prefix(«appendLift»(p, q), k) = godement_chain_prefix(p, k)",
							By(active, At(godementPrefixAppended, p, q, k)))
						d.Show(
							"both sides carry the entry of p by the component at its object",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.TupleSnocDef), Fwd(in), Fwd(active), Fwd(prefix)),
							Basic())
					})
				c.Otherwise(
					"at or past the appended entry",
					func(d *Argument, off Fact) {
						d.Cases(d.Term("k = fst(p)"))
						d.When(
							"the appended entry",
							func(e *Argument, last Fact) {
								active := e.Have(
									"the appended entry is an entry of the longer chain",
									"k < fst(p) + 1",
									ByArith(last))
								e.Show(
									"both sides carry q by the component at the object the chain ends at",
									Simp(
										Fwd(pairs.Fst),
										Fwd(pairs.Snd),
										Fwd(carrier.TupleSnocDef),
										Fwd(off),
										Fwd(last),
										Fwd(active),
										Fwd(whole)),
									Basic())
							})
						d.Otherwise(
							"the junk tail",
							func(e *Argument, later Fact) {
								inactive := e.Have(
									"past the longer chain",
									"¬(k < fst(p) + 1)",
									ByArith(off, later))
								e.Show(
									"both are junk",
									Simp(
										Fwd(pairs.Fst),
										Fwd(pairs.Snd),
										Fwd(carrier.TupleSnocDef),
										Fwd(off),
										Fwd(later),
										Fwd(inactive)),
									Basic())
							})
					})
			}))
		b.Show(
			"equal lengths and entries make equal paths",
			By(length, entries, pairs.PairEta.At(left), pairs.PairEta.At(right)))
	}),
})}

// godementPathTransportPrefix — the prefix of the image of a path is the
// image of its prefix: below the prefix the entries lift to the same
// objects.
var godementPathTransportPrefix = godementPathTransportPrefixThm{family.Add(registry.ProofEntry{
	Name: "godementPathTransportPrefix",
	Key:  "prop_dbf4c640f879d7d4",
	Build: family.Theorem(Statement{
		Binders: "∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀o:(prod(num, num → prod(I, Z)) → A). " +
			"∀p:prod(num, num → prod(I, Z)). " +
			"∀k:num.",
		Hypotheses: []string{"k ≤ fst(p)"},
		Conclusion: "godement_chain_prefix(«pathImage»(β, μ, U, o, p), k) = " +
			"«pathImage»(β, μ, U, o, godement_chain_prefix(p, k))",
	}, func(
		b *Argument,
		_ *Arrow[I, I],
		_ *Expr[Fun3[I, A, Z, Z]],
		_ *Expr[A],
		_ *Arrow[liftPath, A],
		p *Expr[liftPath],
		k *Expr[Nat],
		bound Fact,
	) {
		left := b.TermAs[liftPath]("godement_chain_prefix(«pathImage»(β, μ, U, o, p), k)")
		right := b.TermAs[liftPath]("«pathImage»(β, μ, U, o, godement_chain_prefix(p, k))")
		length := b.Have(
			"both prefixes have length k",
			"fst(godement_chain_prefix(«pathImage»(β, μ, U, o, p), k)) = "+
				"fst(«pathImage»(β, μ, U, o, godement_chain_prefix(p, k)))",
			Simp(Fwd(godement_trees.GodementChainPrefixDef), Fwd(pairs.Fst)),
			Basic())
		entries := b.Have(
			"the prefixes have the same entries",
			"snd(godement_chain_prefix(«pathImage»(β, μ, U, o, p), k)) = "+
				"snd(«pathImage»(β, μ, U, o, godement_chain_prefix(p, k)))",
			Funext(),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Cases(c.Term("j < k"))
				c.When(
					"an entry of the prefix",
					func(d *Argument, in Fact) {
						within := d.Have(
							"the entry is one of the whole path",
							"j < fst(p) ∧ j ≤ k",
							ByArith(in, bound))
						nested := d.Have(
							"the entry lifts to the same object in the prefix",
							"godement_chain_prefix(godement_chain_prefix(p, k), j) = godement_chain_prefix(p, j)",
							By(within, At(godement_trees.GodementNestedPrefix, p, j, k)))
						d.Show(
							"both carry the entry of p by the component at its object",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							Simp(Fwd(nested)),
							Simp(
								Fwd(godement_trees.GodementChainPrefixDef),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd),
								Fwd(carrier.TupleTakeDef),
								Fwd(in),
								Fwd(within)),
							Basic())
					})
				c.Otherwise(
					"past the prefix",
					func(d *Argument, off Fact) {
						d.Show(
							"both prefixes are junk there",
							Simp(
								Fwd(godement_trees.GodementChainPrefixDef),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd),
								Fwd(carrier.TupleTakeDef),
								Fwd(off)),
							Basic())
					})
			}))
		b.Show(
			"equal lengths and entries make equal paths",
			By(length, entries, pairs.PairEta.At(left), pairs.PairEta.At(right)))
	}),
})}

// godementPathTransportCompose — taking the image of a path by one transport
// and then by a second, along objects o' that are the images of the objects
// o, is taking its image by the composite transport.
var godementPathTransportCompose = godementPathTransportComposeThm{family.Add(registry.ProofEntry{
	Name: "godementPathTransportCompose",
	Key:  "prop_87476033d51417fb",
	Build: family.Theorem(Statement{
		Binders: "∀Θ:functor_ops(A, M, A, M). " +
			"∀β β':(I → I). " +
			"∀μ μ':(I → A → Z → Z). " +
			"∀U:A. " +
			"∀o o':(prod(num, num → prod(I, Z)) → A). " +
			"∀p:prod(num, num → prod(I, Z)).",
		Hypotheses: []string{
			"∀j:num. " +
				"    0 < j ∧ j < fst(p) ⇒ " +
				"    o'(godement_chain_prefix(«pathImage»(β, μ, U, o, p), j)) = " +
				"    Θ.obj(o(godement_chain_prefix(p, j)))",
		},
		Conclusion: "«pathImage»(β', μ', Θ.obj(U), o', «pathImage»(β, μ, U, o, p)) = " +
			"«pathImage»(λi:I. β'(β(i)), λi:I. λW:A. λx:Z. μ'(β(i), Θ.obj(W), μ(i, W, x)), U, o, p)",
	}, func(
		b *Argument,
		_ *Expr[FunctorOps[A, M, A, M]],
		_, _ *Arrow[I, I],
		_, _ *Expr[Fun3[I, A, Z, Z]],
		_ *Expr[A],
		_, _ *Arrow[liftPath, A],
		_ *Expr[liftPath],
		objects Fact,
	) {
		left := b.TermAs[liftPath]("«pathImage»(β', μ', Θ.obj(U), o', «pathImage»(β, μ, U, o, p))")
		right := b.TermAs[liftPath]("«pathImage»(λi:I. β'(β(i)), " +
			"    λi:I. λW:A. λx:Z. μ'(β(i), Θ.obj(W), μ(i, W, x)), " +
			"    U, " +
			"    o, " +
			"    p)")
		length := b.Have(
			"both keep the length",
			"fst(«pathImage»(β', μ', Θ.obj(U), o', «pathImage»(β, μ, U, o, p))) = "+
				"fst(«pathImage»(λi:I. β'(β(i)), λi:I. λW:A. λx:Z. μ'(β(i), Θ.obj(W), μ(i, W, x)), U, o, p))",
			Simp(Fwd(pairs.Fst)),
			Basic())
		entries := b.Have(
			"entry by entry the second image of the first is the composite image",
			"snd(«pathImage»(β', μ', Θ.obj(U), o', «pathImage»(β, μ, U, o, p))) = "+
				"snd(«pathImage»(λi:I. β'(β(i)), λi:I. λW:A. λx:Z. μ'(β(i), Θ.obj(W), μ(i, W, x)), U, o, p))",
			Funext(),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Cases(c.Term("j < fst(p)"))
				c.When(
					"an entry of the path",
					func(d *Argument, active Fact) {
						d.Cases(d.Term("j = 0"))
						d.When(
							"the first entry lifts to U, its image to the image of U",
							func(e *Argument, zero Fact) {
								first := e.Have(
									"p has a first entry",
									"0 < fst(p)",
									ByArith(active, zero))
								e.Show(
									"compose the two components at U",
									Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(zero), Fwd(first)),
									Basic())
							})
						d.Otherwise(
							"a later entry lifts to the object at its prefix, its image to the image of that object",
							func(e *Argument, later Fact) {
								positive := e.Have(
									"the entry is a later one",
									"0 < j",
									ByArith(later))
								e.Show(
									"compose the two components at the object",
									Simp(
										Fwd(pairs.Fst),
										Fwd(pairs.Snd),
										Fwd(active),
										Fwd(later),
										Fwd(e.Simplified(GroupPremises(positive, active, objects.At(j))))),
									Basic())
							})
					})
				c.Otherwise(
					"past the path",
					func(d *Argument, off Fact) {
						d.Show(
							"both are junk",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(off)),
							Basic())
					})
			}))
		b.Show(
			"equal lengths and entries make equal paths",
			By(length, entries, pairs.PairEta.At(left), pairs.PairEta.At(right)))
	}),
})}

// godementPathImageCongruence — the image of a path depends on the objects o
// only at its prefixes of positive length below its length, the objects its
// later entries lift to.
var godementPathImageCongruence = godementPathImageCongruenceThm{family.Add(registry.ProofEntry{
	Name: "godementPathImageCongruence",
	Key:  "prop_f3294f0ea8162369",
	Build: family.Theorem(Statement{
		Binders: "∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀o o':(prod(num, num → prod(I, Z)) → A). " +
			"∀p:prod(num, num → prod(I, Z)).",
		Hypotheses: []string{
			"∀k:num. 0 < k ∧ k < fst(p) ⇒ o(godement_chain_prefix(p, k)) = o'(godement_chain_prefix(p, k))",
		},
		Conclusion: "«pathImage»(β, μ, U, o, p) = «pathImage»(β, μ, U, o', p)",
	}, func(
		b *Argument,
		_ *Arrow[I, I],
		_ *Expr[Fun3[I, A, Z, Z]],
		_ *Expr[A],
		_, _ *Arrow[liftPath, A],
		_ *Expr[liftPath],
		objects Fact,
	) {
		entries := b.Have(
			"the two images have the same entries",
			"(λj:num. "+
				"    COND(j < fst(p), "+
				"        (β(fst(snd(p, j))), "+
				"            μ(fst(snd(p, j)), COND(j = 0, U, o(godement_chain_prefix(p, j))), snd(snd(p, j)))), "+
				"        junk)) = "+
				"(λj:num. "+
				"    COND(j < fst(p), "+
				"        (β(fst(snd(p, j))), "+
				"            μ(fst(snd(p, j)), "+
				"                COND(j = 0, U, o'(godement_chain_prefix(p, j))), "+
				"                snd(snd(p, j)))), "+
				"        junk))",
			Funext(),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Cases(c.Term("0 < j ∧ j < fst(p)"))
				c.When(
					"a later entry lifts to the same object in both",
					func(d *Argument, later Fact) {
						parts := d.Conjuncts(
							later,
							"the entry is a later one",
							"it is an entry of p")
						nonzero := d.Have(
							"the entry is not the first",
							"¬(j = 0)",
							ByArith(parts[0]))
						d.Show(
							"the objects agree",
							Simp(Fwd(parts[1]), Fwd(nonzero), Fwd(d.Simplified(GroupPremises(later, objects.At(j))))),
							Basic())
					})
				c.Otherwise(
					"the first entry lifts to U in both, and past p both are junk",
					func(d *Argument, other Fact) {
						d.Cases(d.Term("j = 0"))
						d.When(
							"the first entry",
							func(e *Argument, zero Fact) {
								e.Show(
									"both read U",
									Simp(Fwd(zero)),
									Basic())
							})
						d.Otherwise(
							"past p",
							func(e *Argument, nonzero Fact) {
								off := e.Have(
									"j is past the length",
									"¬(j < fst(p))",
									ByArith(other, nonzero))
								e.Show(
									"both are junk",
									Simp(Fwd(off)),
									Basic())
							})
					})
			}))
		b.Show(
			"the two images have one length and the same entries",
			Simp(Fwd(entries)),
			Basic())
	}),
})}

// godementPrefixAppended — the prefix of length k ≤ fst(p) of a chain with a
// lift appended is the prefix of the chain: carrier's TakeSnoc on the entries.
var godementPrefixAppended = godementPrefixAppendedThm{family.Add(registry.ProofEntry{
	Name: "godementPrefixAppended",
	Key:  "prop_645a900d1a1c3517",
	Build: family.Theorem(Statement{
		Binders:    "∀p:prod(num,num→prod(I,Z)). ∀q:prod(I,Z). ∀k:num.",
		Hypotheses: []string{"k≤fst(p)"},
		Conclusion: "godement_chain_prefix(«appendLift»(p,q),k)=godement_chain_prefix(p,k)",
	}, func(b *Argument, p *Expr[liftPath], q *Expr[pointLift], k *Expr[Nat], bound Fact) {
		b.Show(
			"appending at the end leaves the first k entries as they were",
			Simp(Fwd(godement_trees.GodementChainPrefixDef), Fwd(pairs.Snd)),
			By(
				bound,
				carrier.TakeSnoc.At(k, b.TermAs[Nat]("fst(p)"), b.TermAs[Fun[Nat, pointLift]]("snd(p)"), q)))
	}),
})}

// godementFullPrefix — a chain whose entries are a tuple of its length is its
// own prefix of full length: carrier's TakeEta leaves the tuple as it is.
var godementFullPrefix = godementFullPrefixThm{family.Add(registry.ProofEntry{
	Name: "godementFullPrefix",
	Key:  "prop_cb2a6d4340c4992c",
	Build: family.Theorem(Statement{
		Binders:    "∀p:prod(num,num→prod(I,Z)).",
		Hypotheses: []string{"tuple(fst(p), snd(p))"},
		Conclusion: "godement_chain_prefix(p,fst(p))=p",
	}, func(b *Argument, p *Expr[liftPath], tuple Fact) {
		b.Show(
			"cutting a tuple to its own length leaves it as it is",
			Unfold(godement_trees.GodementChainPrefixDef),
			By(
				Normalized,
				tuple,
				carrier.TakeEta.At(b.TermAs[Nat]("fst(p)"), b.TermAs[Fun[Nat, pointLift]]("snd(p)")),
				pairs.PairEta.At(p)))
	}),
})}

// godementAppendValidPath — a path of length L followed by a lift to the
// neighbourhood its tree chooses is a path of length L + 1.
var godementAppendValidPath = godementAppendValidPathThm{family.Add(registry.ProofEntry{
	Name: "godementAppendValidPath",
	Key:  "prop_2590c7828e219534",
	Build: family.Theorem(Statement{
		Binders: "∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀U:A. " +
			"∀o:(prod(num,num→prod(I,Z))→A). " +
			"∀L:num. " +
			"∀p:prod(num,num→prod(I,Z)). " +
			"∀q:prod(I,Z).",
		Hypotheses: []string{"p∈godement_paths(X,P,U,o,L)", "q∈godement_lifts(X,P,COND(L=0,U,o(p)))"},
		Conclusion: "«appendLift»(p,q)∈godement_paths(X,P,U,o,L+1)",
	}, func(
		b *Argument,
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		U *Expr[A],
		o *Arrow[liftPath, A],
		L *Expr[Nat],
		p *Expr[liftPath],
		q *Expr[pointLift],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the valid shorter path",
			"the lift to the next object")
		data := b.Conjuncts(
			b.Unfolded(h[0], godement_trees.GodementPathsDef),
			"the length",
			"active entries",
			"its entries, a tuple of its length")
		old := b.Have(
			"the whole prefix is the shorter path",
			"godement_chain_prefix(p,L)=p",
			Simp(Rev(data[0])),
			By(data[2], godementFullPrefix.At(p)))
		length := b.Have(
			"appending a lift increases the length by one",
			"fst(«appendLift»(p,q))=L+1",
			Simp(Fwd(pairs.Fst)),
			By(Normalized, data[0]))
		active := b.Have(
			"the appended path has valid entries before its length",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < L + 1",
				},
				Conclusion: "fst(snd(«appendLift»(p, q), j)) ∈ X ∧ " +
					"snd(snd(«appendLift»(p, q), j)) ∈ " +
					"P(fst(snd(«appendLift»(p, q), j)), " +
					"    COND(j = 0, U, o(godement_chain_prefix(«appendLift»(p, q), j))))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				before := c.Assume()
				prefixBound := c.Have(
					"this index is at most the shorter length",
					"j≤fst(p)",
					ByArith(before, data[0]))
				prefix := c.Have(
					"the predecessor prefix agrees with the shorter path's prefix",
					"godement_chain_prefix(«appendLift»(p,q),j)=godement_chain_prefix(p,j)",
					By(prefixBound, At(godementPrefixAppended, p, q, j)))
				c.Cases(c.Term("j<L"))
				c.When(
					"the entry is inherited from the shorter path",
					func(d *Argument, in Fact) {
						index := d.Have(
							"the index is not the old length",
							"j≠fst(p)",
							ByArith(in, data[0]))
						d.Show(
							"the original path already has the required lift",
							Simp(Fwd(prefix), Fwd(pairs.Snd), Fwd(carrier.TupleSnocDef), Fwd(index)),
							By(in, data[1].At(j)))
					})
				c.Otherwise(
					"the entry is the appended lift",
					func(d *Argument, off Fact) {
						last := d.Have(
							"the new entry has index L",
							"j=L",
							ByArith(off, before))
						index := d.Have(
							"the new entry is at the old length",
							"j=fst(p)",
							ByArith(last, data[0]))
						member := d.Have(
							"the new lift belongs to the next object",
							"fst(q)∈X ∧ snd(q)∈P(fst(q),COND(L=0,U,o(p)))",
							BySets(h[1], godement_trees.GodementLiftsDef.At(X, P, d.TermAs[A]("COND(L=0,U,o(p))"))))
						value := d.Have(
							"the appended coordinate reads the new lift",
							"snd(«appendLift»(p,q),j)=q",
							Simp(Fwd(pairs.Snd), Fwd(carrier.TupleSnocDef), Fwd(index)),
							Basic())
						full := d.Have(
							"the predecessor of the new lift is the original full path",
							"godement_chain_prefix(«appendLift»(p,q),j)=p",
							Simp(Fwd(prefix), Fwd(last), Fwd(old)),
							Basic())
						d.Show(
							"the final entry is the given lift over the predecessor",
							Simp(Fwd(value), Fwd(full), Fwd(last)),
							By(member))
					})
			}))
		tuple := b.Have(
			"the entries of the extended path are a tuple of its length",
			"tuple(fst(«appendLift»(p,q)), snd(«appendLift»(p,q)))",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(
				data[2],
				carrier.SnocClosed.At(b.TermAs[Nat]("fst(p)"), b.TermAs[Fun[Nat, pointLift]]("snd(p)"), q)))
		b.Show(
			"the length and lift data, its entries a tuple of it, give a valid path",
			By(
				length,
				active,
				tuple,
				At(
					godement_trees.GodementPathMembership,
					X,
					P,
					U,
					o,
					b.TermAs[Nat]("L+1"),
					b.TermAs[liftPath]("«appendLift»(p,q)"))))
	}),
})}

// godementPathDecompose — a chain of length L + 1 is its prefix of length L
// with its last entry appended: carrier's SnocDecomposition on the entries.
var godementPathDecompose = godementPathDecomposeThm{family.Add(registry.ProofEntry{
	Name: "godementPathDecompose",
	Key:  "prop_cc19c17dd9e65ee4",
	Build: family.Theorem(Statement{
		Binders:    "∀p:prod(num,num→prod(I,Z)). ∀L:num.",
		Hypotheses: []string{"fst(p)=L+1", "tuple(fst(p), snd(p))"},
		Conclusion: "«appendLift»(godement_chain_prefix(p,L),snd(p,L))=p",
	}, func(b *Argument, p *Expr[liftPath], L *Expr[Nat], given Fact) {
		h := b.Conjuncts(
			given,
			"the successor length",
			"the entries are a tuple of that length")
		b.Show(
			"the first L entries with the last appended are the entries of p",
			Simp(Fwd(godement_trees.GodementChainPrefixDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(
				h[0],
				h[1],
				carrier.SnocDecomposition.At(L, b.TermAs[Fun[Nat, pointLift]]("snd(p)")),
				pairs.PairEta.At(p)))
	}),
})}

// godementPrefixPush — pushing a path forward along chosen arrows commutes
// with taking a prefix.
var godementPrefixPush = godementPrefixPushThm{family.Add(registry.ProofEntry{
	Name: "godementPrefixPush",
	Key:  "prop_d4ece98e7ac09255",
	Build: family.Theorem(Statement{
		Binders:    "∀a:(I→M→Z→Z). ∀g:(prod(num,num→prod(I,Z))→M). ∀p:prod(num,num→prod(I,Z)). ∀k:num.",
		Hypotheses: []string{"k≤fst(p)"},
		Conclusion: "godement_chain_prefix(godement_chain_push(a,g,p),k)=godement_chain_push( " +
			"    a,g,godement_chain_prefix(p,k))",
	}, func(
		b *Argument,
		_ *Expr[Fun3[I, M, Z, Z]],
		_ *Arrow[liftPath, M],
		p *Expr[liftPath],
		k *Expr[Nat],
		bound Fact,
	) {
		l := b.TermAs[liftPath]("godement_chain_prefix(godement_chain_push(a,g,p),k)")
		r := b.TermAs[liftPath]("godement_chain_push(a,g,godement_chain_prefix(p,k))")
		length := b.Have(
			"the two paths have length k",
			"fst(godement_chain_prefix(godement_chain_push(a,g,p),k))=fst( "+
				"    godement_chain_push(a,g,godement_chain_prefix(p,k)))",
			Simp(
				Fwd(godement_trees.GodementChainPrefixDef),
				Fwd(godement_trees.GodementChainPushDef),
				Fwd(pairs.Fst)),
			Basic())
		entries := b.Have(
			"the pushed prefixes have the same entries",
			"snd(godement_chain_prefix(godement_chain_push(a,g,p),k))=snd( "+
				"    godement_chain_push(a,g,godement_chain_prefix(p,k)))",
			Funext(),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Cases(c.Term("j<k"))
				c.When(
					"the retained index also belongs to the original path",
					func(d *Argument, in Fact) {
						before := d.Have(
							"the retained step is inside both lengths",
							"j<fst(p) ∧ j≤k",
							ByArith(in, bound))
						facts := d.Conjuncts(
							before,
							"the original path contains the entry",
							"the shorter prefix includes the index")
						prefix := d.Have(
							"taking a shorter prefix of a prefix keeps the same coordinates",
							"godement_chain_prefix(godement_chain_prefix(p,k),j)=godement_chain_prefix(p,j)",
							By(facts[1], At(godement_trees.GodementNestedPrefix, p, j, k)))
						d.Cases(d.Term("j=0"))
						d.When(
							"neither transport pushes the first lift",
							func(e *Argument, zero Fact) {
								positive := e.Have(
									"the prefix contains its first coordinate",
									"0<k",
									ByArith(in, zero))
								original := e.Have(
									"the original path contains its first coordinate",
									"0<fst(p)",
									ByArith(facts[0], zero))
								e.Show(
									"both sides retain the first entry",
									Simp(
										Fwd(godement_trees.GodementChainPrefixDef),
										Fwd(carrier.TupleTakeDef),
										Fwd(godement_trees.GodementChainPushDef),
										Fwd(pairs.Fst),
										Fwd(pairs.Snd),
										Fwd(in),
										Fwd(facts[0]),
										Fwd(zero),
										Fwd(positive),
										Fwd(original)),
									Basic())
							})
						d.Otherwise(
							"later lifts are pushed along the same preceding arrow",
							func(e *Argument, nonzero Fact) {
								concrete := e.Simplified(
									prefix,
									Fwd(godement_trees.GodementChainPrefixDef),
									Fwd(pairs.Snd),
									Fwd(carrier.TupleTakeDef))
								e.Show(
									"read the same source coordinate and the same preceding prefix",
									Simp(
										Fwd(godement_trees.GodementChainPrefixDef),
										Fwd(carrier.TupleTakeDef),
										Fwd(godement_trees.GodementChainPushDef),
										Fwd(pairs.Fst),
										Fwd(pairs.Snd),
										Fwd(in),
										Fwd(facts[0]),
										Fwd(nonzero)),
									Simp(Fwd(concrete)),
									Basic())
							})
					})
				c.Otherwise(
					"both shorter tails are padded",
					func(d *Argument, off Fact) {
						d.Show(
							"read the padding branches",
							Simp(
								Fwd(godement_trees.GodementChainPrefixDef),
								Fwd(carrier.TupleTakeDef),
								Fwd(godement_trees.GodementChainPushDef),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd),
								Fwd(off)),
							Basic())
					})
			}))
		b.Show(
			"the equal lengths and coordinate maps give the same paths",
			By(length, entries, pairs.PairEta.At(l), pairs.PairEta.At(r)))
	}),
})}

// godementPushedPathValid — a path pushed forward along arrows from the
// chosen neighbourhoods to the neighbourhoods of a refinement is a path of
// the refinement.
var godementPushedPathValid = godementPushedPathValidThm{family.Add(registry.ProofEntry{
	Name: "godementPushedPathValid",
	Key:  "prop_90b405a3b6be9e03",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀U:A. " +
			"∀o t:(prod(num,num→prod(I,Z))→A). " +
			"∀g:(prod(num,num→prod(I,Z))→M). " +
			"∀L:num. " +
			"∀p:prod(num,num→prod(I,Z)).",
		Hypotheses: []string{"p∈godement_paths(X,P,U,o,L)", "∀i:I. i∈X ⇒ site_copresheaf(C,P(i),a(i))",
			"∀q:prod(num,num→prod(I,Z)). ∀k:num. " +
				"    0<k ∧ k<L ∧ q∈godement_paths(X,P,U,o,k) ⇒ " +
				"    g(q)∈C.morphisms ∧ C.source(g(q))=o(q) ∧ C.target(g(q))=t(godement_chain_push(a,g,q))"},
		Conclusion: "godement_chain_push(a,g,p)∈godement_paths(X,P,U,t,L)",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		U *Expr[A],
		o, t *Arrow[liftPath, A],
		g *Arrow[liftPath, M],
		L *Expr[Nat],
		p *Expr[liftPath],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the original path",
			"the lift copresheaves",
			"the refinement arrows at the predecessors")
		data := b.Conjuncts(
			b.Unfolded(h[0], godement_trees.GodementPathsDef),
			"its length",
			"its active lifts",
			"its entries, a tuple of its length")
		length := b.Have(
			"the pushed path has the original length",
			"fst(godement_chain_push(a,g,p))=L",
			Simp(Fwd(godement_trees.GodementChainPushDef), Fwd(pairs.Fst)),
			By(data[0]))
		tail := b.Have(
			"the entries of the pushed path are a tuple of its length",
			"tuple(fst(godement_chain_push(a,g,p)), snd(godement_chain_push(a,g,p)))",
			Unfold(carrier.TupleDef),
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				inactive := c.Have(
					"the guard of the active branch fails",
					"¬(j<fst(p))",
					ByArith(c.Assume(), length, data[0]))
				c.Show(
					"the tail reads junk",
					Simp(Fwd(godement_trees.GodementChainPushDef), Fwd(pairs.Snd), Fwd(inactive)),
					Basic())
			}))
		active := b.Have(
			"the pushed active lifts belong to the target predecessor objects",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < L",
				},
				Conclusion: "fst(snd(godement_chain_push(a, g, p), j)) ∈ X ∧ " +
					"snd(snd(godement_chain_push(a, g, p), j)) ∈ " +
					"P(fst(snd(godement_chain_push(a, g, p), j)), " +
					"    COND(j = 0, U, t(godement_chain_prefix(godement_chain_push(a, g, p), j))))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				in := c.Assume()
				before := c.Have(
					"the coordinate is active in the stored path",
					"j<fst(p)",
					ByArith(in, data[0]))
				c.Cases(c.Term("j=0"))
				c.When(
					"the first coordinate stays in the root fibre",
					func(d *Argument, zero Fact) {
						root := d.Have(
							"the original path has a first coordinate",
							"0<fst(p) ∧ 0<L",
							ByArith(before, in, zero))
						rootData := d.Conjuncts(
							root,
							"the root index is stored",
							"the root index is active")
						old := d.Have(
							"the old first lift is over the unchanged root",
							"fst(snd(p,0))∈X ∧ snd(snd(p,0))∈P(fst(snd(p,0)),U)",
							By(rootData[1], data[1].At(d.TermAs[Nat]("0"))))
						d.Show(
							"the original path gives the required first lift",
							Simp(Fwd(zero), Fwd(godement_trees.GodementChainPushDef), Fwd(pairs.Snd), Fwd(rootData[0])),
							By(old))
					})
				c.Otherwise(
					"a later coordinate comes from the lift pushforward",
					func(d *Argument, nonzero Fact) {
						i := d.TermAs[I]("fst(snd(p,j))")
						z := d.TermAs[Z]("snd(snd(p,j))")
						arrow := d.TermAs[M]("g(godement_chain_prefix(p,j))")
						present := d.Have(
							"the shorter path and bound make the refinement arrow available",
							"0<j ∧ j<L ∧ godement_chain_prefix(p,j)∈godement_paths(X,P,U,o,j)",
							Derive(func(e *Argument) {
								positive := e.Have(
									"a nonzero natural coordinate is positive",
									"0<j",
									ByArith(nonzero))
								bound := e.Have(
									"the prefix is no longer than the original path",
									"j≤L",
									ByArith(in))
								e.Show(
									"the prefix is a path to this refinement",
									By(positive, in, h[0], bound, At(godement_trees.GodementPrefixIsPath, X, P, U, o, L, p, j)))
							}))
						pre := d.Conjuncts(
							d.Simplified(GroupPremises(present, h[2].At(d.TermAs[liftPath]("godement_chain_prefix(p,j)"), j))),
							"the refinement is a morphism",
							"its source is the original predecessor",
							"its target is the pushed predecessor")
						source := d.Have(
							"the source index and the lift are valid",
							"fst(snd(p,j))∈X ∧ snd(snd(p,j))∈P(fst(snd(p,j)),C.source(g(godement_chain_prefix(p,j))))",
							Simp(Fwd(pre[1])),
							By(in, nonzero, data[1].At(j)))
						entries := d.Conjuncts(
							source,
							"the point index",
							"the lift at the morphism source")
						point := d.Simplified(GroupPremises(entries[0], h[1].At(i)))
						law := d.Conjuncts(
							d.Unfolded(point, site_points.SiteCopresheafDef),
							"the category",
							"lift membership",
							"identity compatibility",
							"composition compatibility")[1]
						pushed := d.Have(
							"the pushed lift belongs to the refinement target",
							"a(fst(snd(p,j)),g(godement_chain_prefix(p,j)),snd(snd(p,j)))∈P(fst(snd(p,j)),t( "+
								"        godement_chain_push(a,g,godement_chain_prefix(p,j))))",
							Simp(Rev(pre[2])),
							By(pre[0], entries[1], law.At(arrow, z)))
						le := d.Have(
							"the prefix is shorter than the stored path",
							"j≤fst(p)",
							ByArith(before))
						prefix := d.Have(
							"the pushed predecessor is obtained by pushing the prefix",
							"godement_chain_prefix(godement_chain_push(a,g,p),j)=godement_chain_push( "+
								"    a,g,godement_chain_prefix(p,j))",
							By(le, At(godementPrefixPush, a, g, p, j)))
						coordinate := d.Have(
							"the pushed coordinate retains the index and applies the arrow to the lift",
							"snd(godement_chain_push(a,g,p),j)=(fst(snd(p,j)),a( "+
								"        fst(snd(p,j)),g(godement_chain_prefix(p,j)),snd(snd(p,j))))",
							Simp(Fwd(godement_trees.GodementChainPushDef), Fwd(pairs.Snd), Fwd(before), Fwd(nonzero)),
							Basic())
						d.Show(
							"read the index and lift at this pushed coordinate",
							Simp(Fwd(prefix), Fwd(coordinate), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(nonzero)),
							By(entries[0], pushed))
					})
			}))
		b.Show(
			"the length and lift memberships, its entries a tuple of it, form a valid pushed path",
			BySets(length, active, tail, godement_trees.GodementPathsDef.At(X, P, U, t, L)))
	}),
})}

// godementPullSourcePath — a path of a tree read over the source of a
// morphism pushes forward to a path of the tree over its target.
var godementPullSourcePath = godementPullSourcePathThm{family.Add(registry.ProofEntry{
	Name: "godementPullSourcePath",
	Key:  "prop_8d88ebd482b703a8",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀f:M. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀L:num. " +
			"∀c:prod(num,num→prod(I,Z)).",
		Hypotheses: []string{"«sitePoints»", "f∈C.morphisms",
			"c∈godement_paths(X,P,C.source(f),λw:prod(num,num→prod(I,Z)). fst(godement_tree_pull(a,f,τ,w)),L)"},
		Conclusion: "«pushPath»(c)∈godement_paths(X,P,C.target(f),λw:prod(num,num→prod(I,Z)). fst(τ(w)),L)",
		Abbrev: Abbrev{
			{Name: "push", Text: "λq:prod(I,Z). (fst(q),a(fst(q),f,snd(q)))"},
			{Name: "pushPath", Text: "λc:prod(num,num→prod(I,Z)). " +
				"    (fst(c), λm:num. COND(m = 0 ∧ 0 < fst(c), «push»(snd(c,0)), snd(c,m)))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		f *Expr[M],
		_ *Expr[germTree],
		L *Expr[Nat],
		c *Expr[liftPath],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"each index is a point",
			"the restriction arrow",
			"the source path")
		fields := b.Conjuncts(
			b.Unfolded(h[2], godement_trees.GodementPathsDef),
			"stored length",
			"active coordinates",
			"its entries, a tuple of its length")
		length := b.Have(
			"the pushed path keeps its length",
			"fst(«pushPath»(c))=L",
			Simp(Fwd(pairs.Fst)),
			By(fields[0]))
		lifts := b.Have(
			"the pushed path uses valid lifts over its predecessor objects",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < L",
				},
				Conclusion: "fst(snd(«pushPath»(c), j)) ∈ X ∧ " +
					"snd(snd(«pushPath»(c), j)) ∈ " +
					"P(fst(snd(«pushPath»(c), j)), " +
					"    COND(j = 0, C.target(f), fst(τ(godement_chain_prefix(«pushPath»(c), j)))))",
			},
			Derive(func(e *Argument) {
				j := e.FixAs[Nat]("j")
				in := e.Assume()
				e.Cases(e.Term("j=0"))
				e.When(
					"the first lift is pushed along the restriction arrow",
					func(d *Argument, zero Fact) {
						positive := d.Have(
							"there is a first entry",
							"0<L ∧ 0<fst(c)",
							ByArith(in, zero, fields[0]))
						i := d.TermAs[I]("fst(snd(c,0))")
						z := d.TermAs[Z]("snd(snd(c,0))")
						start := d.Have(
							"the first source lift lies over the source of the restriction arrow",
							"fst(snd(c,0))∈X ∧ snd(snd(c,0))∈P(fst(snd(c,0)),C.source(f))",
							By(positive, fields[1].At(d.TermAs[Nat]("0"))))
						point := d.Have(
							"the first index defines a site point",
							"site_point(C,J,P(fst(snd(c,0))),a(fst(snd(c,0))))",
							By(start, h[0].At(i)))
						cop := site_points.FilteringFunctor.Read(site_points.SitePointFiltering.Read(point)).AsFact()
						push := d.Conjuncts(
							d.Unfolded(cop, site_points.SiteCopresheafDef),
							"the category",
							"pushforward membership",
							"identity pushforward",
							"composition pushforward")[1]
						pushed := d.Have(
							"the pushed lift lies over the target of the arrow",
							"a(fst(snd(c,0)),f,snd(snd(c,0)))∈P(fst(snd(c,0)),C.target(f))",
							By(start, h[1], push.At(f, z)))
						pos := d.Conjuncts(
							positive,
							"the first index is in range",
							"the stored path is nonempty")[1]
						d.Show(
							"the new first lift is a valid lift over the original tree's base",
							Simp(Fwd(zero), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(pos)),
							By(start, pushed))
					})
				e.Otherwise(
					"all later entries are unchanged",
					func(d *Argument, nonzero Fact) {
						bound := d.Have(
							"the predecessor prefix is positive and within the stored length",
							"0<j ∧ j≤fst(c)",
							ByArith(nonzero, in, fields[0]))
						prefix := d.Have(
							"the pushed predecessor is the push of the predecessor",
							"godement_chain_prefix(«pushPath»(c),j)=«pushPath»(godement_chain_prefix(c,j))",
							By(bound, At(godement_trees.GodementPullPositivePrefix, a, f, c, j)))
						old := d.Have(
							"the lifted coordinate is valid over the original node read by the pushed prefix",
							"fst(snd(c,j))∈X ∧ snd(snd(c,j))∈P(fst(snd(c,j)),fst(τ(«pushPath»(godement_chain_prefix(c,j)))))",
							By(in, nonzero, fields[1].At(j), godement_trees.GodementTreePullDef))
						d.Show(
							"use the unchanged lift and the reindexed point above it",
							Simp(Fwd(nonzero), Fwd(prefix), Fwd(pairs.Snd)),
							By(old))
					})
			}))
		tail := b.Have(
			"the entries of the pushed path are a tuple of its length",
			"tuple(fst(«pushPath»(c)), snd(«pushPath»(c)))",
			Unfold(carrier.TupleDef),
			Derive(func(e *Argument) {
				e.FixAs[Nat]("j")
				in := e.Assume()
				off := e.Have(
					"padding never uses the pushed first coordinate",
					"¬(j=0 ∧ 0<fst(c))",
					ByArith(in, length, fields[0]))
				past := e.Have(
					"the index is past the length of c",
					"¬(j < fst(c))",
					ByArith(in, length, fields[0]))
				e.Show(
					"retain the original padding",
					Simp(Fwd(pairs.Snd), Fwd(off)),
					By(
						past,
						fields[2],
						carrier.TupleDef.At(e.TermAs[Nat]("fst(c)"), e.TermAs[Fun[Nat, pointLift]]("snd(c)"))))
			}))
		b.Show(
			"the pushed lifts form a path in the original tree",
			By(
				length,
				lifts,
				tail,
				At(
					godement_trees.GodementPathMembership,
					X,
					P,
					b.TermAs[A]("C.target(f)"),
					b.TermAs[Fun[liftPath, A]]("λw:prod(num,num→prod(I,Z)). fst(τ(w))"),
					L,
					b.TermAs[liftPath]("«pushPath»(c)"))))
	}),
})}

// godementTransportPush — the image of a path pushed forward along chosen
// morphisms g is the image path pushed forward along their images g': a
// pushed entry lifts to the target of its morphism, and the components
// commute with the push-forward along it.
var godementTransportPush = godementTransportPushThm{family.Add(registry.ProofEntry{
	Name: "godementTransportPush",
	Key:  "prop_7cbaf40c82ec300c",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀o o'':(prod(num, num → prod(I, Z)) → A). " +
			"∀g g':(prod(num, num → prod(I, Z)) → M). " +
			"∀p:prod(num, num → prod(I, Z)).",
		Hypotheses: []string{
			"«pointTransport»",
			"∀j:num. " +
				"    0 < j ∧ j < fst(p) ⇒ " +
				"    fst(snd(p, j)) ∈ X ∧ " +
				"    g(godement_chain_prefix(p, j)) ∈ C.morphisms ∧ " +
				"    C.source(g(godement_chain_prefix(p, j))) = o(godement_chain_prefix(p, j)) ∧ " +
				"    o''(godement_chain_prefix(godement_chain_push(a, g, p), j)) = " +
				"    C.target(g(godement_chain_prefix(p, j))) ∧ " +
				"    snd(snd(p, j)) ∈ P(fst(snd(p, j)), o(godement_chain_prefix(p, j))) ∧ " +
				"    g'(godement_chain_prefix(«pathImage»(β, μ, U, o, p), j)) = " +
				"    Θ.map(g(godement_chain_prefix(p, j)))",
		},
		Conclusion: "«pathImage»(β, μ, U, o'', godement_chain_push(a, g, p)) = " +
			"godement_chain_push(a', g', «pathImage»(β, μ, U, o, p))",
		Abbrev: Abbrev{
			{Name: "pushed image", Text: "«pathImage»(β, μ, U, o'', godement_chain_push(a, g, p))"},
			{Name: "image pushed", Text: "godement_chain_push(a', g', «pathImage»(β, μ, U, o, p))"},
		},
	}, func(
		b *Argument,
		_ *Expr[CategoryOps[A, M]],
		_ *Expr[Set[I]],
		_ *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		_ *Expr[Set[I]],
		_ *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		_ *Expr[FunctorOps[A, M, A, M]],
		_ *Arrow[I, I],
		_ *Expr[Fun3[I, A, Z, Z]],
		_ *Expr[A],
		_, _ *Arrow[liftPath, A],
		_, _ *Arrow[liftPath, M],
		p *Expr[liftPath],
		transport, arrows Fact,
	) {
		natural := Read(site_isomorphism.SitePointsTransportNatural, transport)
		length := b.Have(
			"both have the length of p",
			"fst(«pushed image») = fst(«image pushed»)",
			Simp(Fwd(godement_trees.GodementChainPushDef), Fwd(pairs.Fst)),
			Basic())
		entries := b.Have(
			"the two have the same entries",
			"snd(«pushed image») = snd(«image pushed»)",
			Funext(),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Cases(c.Term("j < fst(p)"))
				c.When(
					"an entry of p",
					func(d *Argument, active Fact) {
						d.Cases(d.Term("j = 0"))
						d.When(
							"the first entry is not pushed",
							func(e *Argument, zero Fact) {
								root := e.Have(
									"p has a first entry",
									"0 < fst(p)",
									ByArith(active, zero))
								e.Show(
									"both carry the first entry of p by the component at U",
									Simp(
										Fwd(godement_trees.GodementChainPushDef),
										Fwd(pairs.Fst),
										Fwd(pairs.Snd),
										Fwd(active),
										Fwd(zero),
										Fwd(root)),
									Basic())
							})
						d.Otherwise(
							"a later entry is pushed along its morphism, and its image along the image morphism",
							func(e *Argument, later Fact) {
								bounds := e.Have(
									"the entry is a later one",
									"0 < j ∧ j < fst(p)",
									ByArith(active, later))
								facts := e.Conjuncts(
									e.Simplified(GroupPremises(bounds, arrows.At(j))),
									"the index is in X",
									"the morphism is one of C",
									"it starts at the object of the entry",
									"the pushed entry lifts to its target",
									"the entry is a lift to its source",
									"g' is its image")
								f := e.TermAs[M]("g(godement_chain_prefix(p, j))")
								transported := e.Have(
									"the components commute with pushing the entry forward",
									"μ(fst(snd(p, j)), "+
										"    C.target(g(godement_chain_prefix(p, j))), "+
										"    a(fst(snd(p, j)), g(godement_chain_prefix(p, j)), snd(snd(p, j)))) = "+
										"a'(β(fst(snd(p, j))), "+
										"    Θ.map(g(godement_chain_prefix(p, j))), "+
										"    μ(fst(snd(p, j)), o(godement_chain_prefix(p, j)), snd(snd(p, j))))",
									By(
										facts[0],
										facts[1],
										facts[2],
										facts[4],
										natural.At(e.TermAs[I]("fst(snd(p, j))"), f, e.TermAs[Z]("snd(snd(p, j))"))))
								e.Show(
									"read the pushed entries",
									Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(later), Fwd(facts[3]), Fwd(facts[5])),
									Simp(
										Fwd(godement_trees.GodementChainPushDef),
										Fwd(pairs.Fst),
										Fwd(pairs.Snd),
										Fwd(active),
										Fwd(later),
										Fwd(transported)),
									Basic())
							})
					})
				c.Otherwise(
					"past p",
					func(d *Argument, inactive Fact) {
						d.Show(
							"both are junk",
							Simp(Fwd(godement_trees.GodementChainPushDef), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(inactive)),
							Basic())
					})
			}))
		b.Show(
			"equal lengths and entries make equal paths",
			By(
				length,
				entries,
				pairs.PairEta.At(b.TermAs[liftPath]("«pushed image»")),
				pairs.PairEta.At(b.TermAs[liftPath]("«image pushed»"))))
	}),
})}

// GodementPredecessorObject — along a path through objects o over an object
// U, each entry lifts to an object of the site, when o chooses an object at
// every path of positive length up to N.
var GodementPredecessorObject = godementPredecessorObjectThm{family.Add(registry.ProofEntry{
	Name: "GodementPredecessorObject",
	Key:  "prop_eac90d873c65be43",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀U:A. " +
			"∀o:(prod(num, num → prod(I, Z)) → A). " +
			"∀N L:num. " +
			"∀c:prod(num, num → prod(I, Z)). " +
			"∀j:num.",
		Hypotheses: []string{
			"U ∈ C.objects",
			"∀q:prod(num, num → prod(I, Z)). ∀K:num. " +
				"    0 < K ∧ K ≤ N ∧ q ∈ godement_paths(X, P, U, o, K) ⇒ o(q) ∈ C.objects",
			"L ≤ N",
			"c ∈ godement_paths(X, P, U, o, L)",
			"j ≤ L",
		},
		Conclusion: "COND(j = 0, U, o(godement_chain_prefix(c, j))) ∈ C.objects",
	}, func(
		b *Argument,
		_ *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		U *Expr[A],
		o *Arrow[liftPath, A],
		_, L *Expr[Nat],
		c *Expr[liftPath],
		j *Expr[Nat],
		root, choices, height, path, bound Fact,
	) {
		b.Cases(b.Term("j = 0"))
		b.When(
			"the first entry lifts to U",
			func(d *Argument, zero Fact) {
				d.Show(
					"U is an object",
					Simp(Fwd(zero)),
					By(root))
			})
		b.Otherwise(
			"a later entry lifts to the object o chooses at the prefix before it",
			func(d *Argument, later Fact) {
				bounds := d.Have(
					"the prefix has positive length at most N",
					"0 < j ∧ j ≤ N",
					ByArith(bound, later, height))
				prefix := d.Have(
					"the prefix is a path",
					"godement_chain_prefix(c, j) ∈ godement_paths(X, P, U, o, j)",
					By(path, bound, At(godement_trees.GodementPrefixIsPath, X, P, U, o, L, c, j)))
				d.Show(
					"o chooses an object there",
					Simp(Fwd(later)),
					By(bounds, prefix, choices.At(d.TermAs[liftPath]("godement_chain_prefix(c, j)"), j)))
			})
	}),
})}

// godementPathTransportInjective — the image map of paths is one-to-one on
// the paths of positive length up to N through objects o of the site: at the
// first entry where two paths differ their prefixes agree, so the entries
// lift to one object, and β and the component there are one-to-one.
var godementPathTransportInjective = godementPathTransportInjectiveThm{family.Add(registry.ProofEntry{
	Name: "godementPathTransportInjective",
	Key:  "prop_3b0e901ef02bc8e",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀o:(prod(num, num → prod(I, Z)) → A). " +
			"∀N:num.",
		Hypotheses: []string{
			"«pointTransport»",
			"U ∈ C.objects",
			"∀q:prod(num, num → prod(I, Z)). ∀K:num. " +
				"    0 < K ∧ K ≤ N ∧ q ∈ godement_paths(X, P, U, o, K) ⇒ o(q) ∈ C.objects",
		},
		Conclusion: "injective_on(«domain paths», " +
			"    λp:prod(num, num → prod(I, Z)). «pathImage»(β, μ, U, o, p))",
		Abbrev: Abbrev{
			{Name: "domain paths", Text: "{p:prod(num, num → prod(I, Z)) | " +
				"    0 < fst(p) ∧ fst(p) ≤ N ∧ p ∈ godement_paths(X, P, U, o, fst(p))}"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		_ *Expr[Set[I]],
		_ *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		_ *Expr[FunctorOps[A, M, A, M]],
		β *Arrow[I, I],
		_ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		o *Arrow[liftPath, A],
		N *Expr[Nat],
		transport, root, choices Fact,
	) {
		indices := Read(site_isomorphism.SitePointsTransportIndices, transport)
		lifts := Read(site_isomorphism.SitePointsTransportLifts, transport)
		b.Do(Simp(Fwd(functions.InjectiveOnDef)))
		p, q := b.FixAs[liftPath]("p"), b.FixAs[liftPath]("q")
		data := b.Conjuncts(
			b.Assume(),
			"p is a path of the domain",
			"q is a path of the domain",
			"the images are equal")
		lengths := b.Have(
			"equal images have equal lengths",
			"fst(«pathImage»(β, μ, U, o, p)) = fst(«pathImage»(β, μ, U, o, q))",
			data[2].CongrArg(b.Term("λw:prod(num, num → prod(I, Z)). fst(w)")),
			Basic())
		same := b.Have(
			"p and q have one length",
			"fst(q) = fst(p)",
			By(b.Simplified(lengths, Fwd(pairs.Fst))))
		member := b.Have(
			"p and q are paths of that length, at most N",
			"fst(p) ≤ N ∧ p ∈ godement_paths(X, P, U, o, fst(p)) ∧ q ∈ godement_paths(X, P, U, o, fst(p))",
			BySets(data[0], data[1], same))
		L := b.TermAs[Nat]("fst(p)")
		pPath := b.Have(
			"p is a path of its length",
			"p ∈ godement_paths(X, P, U, o, fst(p))",
			By(member))
		qPath := b.Have(
			"q is a path of that length",
			"q ∈ godement_paths(X, P, U, o, fst(p))",
			By(member))
		pEntries := b.Have(
			"the entries of p lift points of X to the objects before them",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < fst(p)",
				},
				Conclusion: "fst(snd(p, j)) ∈ X ∧ " +
					"snd(snd(p, j)) ∈ P(fst(snd(p, j)), COND(j = 0, U, o(godement_chain_prefix(p, j))))",
			},
			By(pPath, At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
		qEntries := b.Have(
			"the entries of q lift points of X to the objects before them",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < fst(p)",
				},
				Conclusion: "fst(snd(q, j)) ∈ X ∧ " +
					"snd(snd(q, j)) ∈ P(fst(snd(q, j)), COND(j = 0, U, o(godement_chain_prefix(q, j))))",
			},
			By(qPath, At(godement_trees.GodementPathMembership, X, P, U, o, L, q)))
		pTail := b.Have(
			"p is junk past its length",
			"∀j:num. fst(p) ≤ j ⇒ snd(p, j) = junk",
			By(
				pPath,
				At(godement_trees.GodementPathMembership, X, P, U, o, L, p),
				carrier.TupleDef.At(b.TermAs[Nat]("fst(p)"), b.TermAs[Fun[Nat, pointLift]]("snd(p)")),
				nat_order.NotLessThan))
		qTail := b.Have(
			"q is junk past that length",
			"∀j:num. fst(p) ≤ j ⇒ snd(q, j) = junk",
			By(
				qPath,
				At(godement_trees.GodementPathMembership, X, P, U, o, L, q),
				carrier.TupleDef.At(b.TermAs[Nat]("fst(q)"), b.TermAs[Fun[Nat, pointLift]]("snd(q)")),
				nat_order.NotLessThan))
		b.Cases(b.Term("∃j:num. snd(p, j) ≠ snd(q, j)"))
		b.When(
			"a first entry where p and q differ",
			func(c *Argument, exists Fact) {
				k, difference := c.ObtainAs[Nat](
					"choose the first entry where they differ",
					"∃k:num. snd(p, k) ≠ snd(q, k) ∧ (∀j:num. j < k ⇒ snd(p, j) = snd(q, j))",
					By(exists, nat_order.WellOrdering.At(c.TermAs[Fun[Nat, Bool]]("λj:num. snd(p, j) ≠ snd(q, j)"))))
				diff := c.Conjuncts(
					difference,
					"the entries at k differ",
					"they agree before k")
				bound := c.Have(
					"k is an entry of both",
					"k < fst(p)",
					Derive(func(d *Argument) {
						d.Cases(d.Term("fst(p) ≤ k"))
						d.When(
							"past the length both entries would be junk",
							func(e *Argument, off Fact) {
								e.Show(
									"which contradicts the difference",
									By(Normalized, off, diff[0], pTail.At(k), qTail.At(k)))
							})
						d.Otherwise(
							"k is below the length",
							func(e *Argument, active Fact) {
								e.Show(
									"read the order",
									ByArith(active))
							})
					}))
				prefix := c.Have(
					"the prefixes before k are equal",
					"godement_chain_prefix(p, k) = godement_chain_prefix(q, k)",
					Simp(Fwd(godement_trees.GodementChainPrefixDef)),
					Derive(func(d *Argument) {
						before := d.Have(
							"the entries below k agree",
							"tuple_take(k, snd(p)) = tuple_take(k, snd(q))",
							Funext(),
							Derive(func(e *Argument) {
								j := e.FixAs[Nat]("j")
								e.Cases(e.Term("j < k"))
								e.When(
									"below k by minimality",
									func(f *Argument, in Fact) {
										f.Show(
											"they agree before the first difference",
											Simp(Fwd(carrier.TupleTakeDef), Fwd(in)),
											By(in, diff[1].At(j)))
									})
								e.Otherwise(
									"from k on both are junk",
									func(f *Argument, off Fact) {
										f.Show(
											"both select junk",
											Simp(Fwd(carrier.TupleTakeDef), Fwd(off)),
											Basic())
									})
							}))
						d.Show(
							"with one length the prefixes are equal",
							before.Rw(),
							Basic())
					}))
				within := c.Have(
					"k is at most the length",
					"k ≤ fst(p)",
					ByArith(bound))
				object := c.Have(
					"the entries at k lift to one object, an object of the site",
					"COND(k = 0, U, o(godement_chain_prefix(q, k))) = "+
						"COND(k = 0, U, o(godement_chain_prefix(p, k))) ∧ "+
						"COND(k = 0, U, o(godement_chain_prefix(p, k))) ∈ C.objects",
					By(prefix, root, choices, member, within, At(GodementPredecessorObject, C, X, P, U, o, N, L, p, k)))
				W := c.TermAs[A]("COND(k = 0, U, o(godement_chain_prefix(p, k)))")
				atImages := c.Have(
					"the images have the same entry at k",
					"snd(«pathImage»(β, μ, U, o, p), k) = snd(«pathImage»(β, μ, U, o, q), k)",
					data[2].CongrArg(c.Term("λw:prod(num, num → prod(I, Z)). snd(w, k)")),
					Basic())
				active := c.Have(
					"k is an entry of both images",
					"k < fst(p) ∧ k < fst(q)",
					ByArith(bound, same))
				// The image entries at k are equal: (β(fst(snd(p, k))), μ(…, snd(snd(p, k)))) on
				// both sides, read off atImages.
				image := c.Simplified(atImages, Fwd(pairs.Snd), Fwd(active))
				ip, iq := c.TermAs[I]("fst(snd(p, k))"), c.TermAs[I]("fst(snd(q, k))")
				coordinates := c.Have(
					"the indices and the lifts are carried to equal values",
					"β(fst(snd(p, k))) = β(fst(snd(q, k))) ∧ "+
						"μ(fst(snd(p, k)), COND(k = 0, U, o(godement_chain_prefix(p, k))), snd(snd(p, k))) = "+
						"μ(fst(snd(q, k)), COND(k = 0, U, o(godement_chain_prefix(p, k))), snd(snd(q, k)))",
					By(
						object,
						image,
						pairs.PairEq.At(
							β.Apply(ip),
							c.TermAs[Z]("μ(fst(snd(p, k)), COND(k = 0, U, o(godement_chain_prefix(p, k))), snd(snd(p, k)))"),
							β.Apply(iq),
							c.TermAs[Z]("μ(fst(snd(q, k)), COND(k = 0, U, o(godement_chain_prefix(q, k))), snd(snd(q, k)))"))))
				index := c.Have(
					"the indices at k are equal",
					"fst(snd(p, k)) = fst(snd(q, k))",
					By(active, pEntries.At(k), qEntries.At(k), coordinates, indices, functions.InjectiveOnDef.At(X, β)))
				fibre := c.TermAs[Set[Z]]("P(fst(snd(p, k)), COND(k = 0, U, o(godement_chain_prefix(p, k))))")
				component := c.TermAs[Fun[Z, Z]](
					"μ(fst(snd(p, k)), COND(k = 0, U, o(godement_chain_prefix(p, k))))")
				inside := c.Have(
					"both lifts are lifts of that index to that object",
					"snd(snd(p, k)) ∈ P(fst(snd(p, k)), COND(k = 0, U, o(godement_chain_prefix(p, k)))) ∧ "+
						"snd(snd(q, k)) ∈ P(fst(snd(p, k)), COND(k = 0, U, o(godement_chain_prefix(p, k))))",
					By(active, index, object, pEntries.At(k), qEntries.At(k)))
				lift := c.Have(
					"the lifts at k are equal",
					"snd(snd(p, k)) = snd(snd(q, k))",
					By(
						inside,
						coordinates,
						index,
						active,
						pEntries.At(k),
						object,
						lifts.At(ip, W),
						functions.InjectiveOnDef.At(fibre, component)))
				c.Show(
					"so the entries at k agree after all",
					By(
						diff[0],
						index,
						lift,
						pairs.PairEta.At(c.TermAs[pointLift]("snd(p, k)")),
						pairs.PairEta.At(c.TermAs[pointLift]("snd(q, k)"))))
			})
		b.Otherwise(
			"no entry differs",
			func(c *Argument, none Fact) {
				entries := c.Have(
					"p and q have the same entries",
					"snd(p) = snd(q)",
					Funext(),
					Derive(func(d *Argument) {
						d.FixAs[Nat]("j")
						d.Show(
							"no entry differs",
							By(Normalized, none))
					}))
				c.Show(
					"with one length they are equal",
					By(same, entries, pairs.PairEta.At(p), pairs.PairEta.At(q)))
			})
	}),
})}

// sitePointTransportLiftBijection — at an object U, β and the components
// μ(i, U) are a bijection of the lifts of the points of the family to U onto
// the lifts of the transported points to the image of U.
var sitePointTransportLiftBijection = sitePointTransportLiftBijectionThm{family.Add(registry.ProofEntry{
	Name: "sitePointTransportLiftBijection",
	Key:  "prop_ad37b35d32356525",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A.",
		Hypotheses: []string{"«pointTransport»", "U ∈ C.objects"},
		Conclusion: "(∀q:prod(I,Z). " +
			"    q∈godement_lifts(X,P,U) ⇒ «image lift»(q)∈«target» ∧ «back lift»(«image lift»(q))=q) ∧ " +
			"(∀q:prod(I,Z). " +
			"    q∈«target» ⇒ «back lift»(q)∈godement_lifts(X,P,U) ∧ «image lift»(«back lift»(q))=q)",
		Abbrev: Abbrev{
			{Name: "target", Text: "godement_lifts(X',P',Θ.obj(U))"},
			{Name: "image lift", Text: "λq:prod(I, Z). (β(fst(q)), μ(fst(q), U, snd(q)))"},
			{Name: "old index", Text: "λq:prod(I,Z). inverse_on(X,β,fst(q))"},
			{Name: "old value", Text: "λq:prod(I, Z). " +
				"    inverse_on(P(«old index»(q), U), μ(«old index»(q), U), snd(q))"},
			{Name: "back lift", Text: "λq:prod(I,Z). («old index»(q),«old value»(q))"},
		},
	}, func(
		b *Argument,
		_ *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		_ *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		Y *Expr[Set[I]],
		Q *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		_ *Expr[FunctorOps[A, M, A, M]],
		β *Arrow[I, I],
		_ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		transport, object Fact,
	) {
		rulesIndices := Read(site_isomorphism.SitePointsTransportIndices, transport)
		rulesIndicesOnto := Read(site_isomorphism.SitePointsTransportIndicesOnto, transport)
		rulesLifts := Read(site_isomorphism.SitePointsTransportLifts, transport)
		thetaU := b.TermAs[A]("Θ.obj(U)")
		sourceLaws := b.TermAs[Fun3[I, A, Z, Bool]]("P")
		b.Show(
			"the index and fibre inverses give a bijection on the total families of lifts",
			SplitConj(
				Case(
					"image then inverse recovers each source lift",
					Derive(func(c *Argument) {
						q := c.FixAs[pointLift]("q")
						guard := c.Assume()
						i := c.TermAs[I]("fst(q)")
						z := c.TermAs[Z]("snd(q)")
						in := c.Have(
							"both original coordinates are in the source families",
							"fst(q)∈X ∧ snd(q)∈P(fst(q),U)",
							BySets(guard, godement_trees.GodementLiftsDef.At(X, sourceLaws, U)))
						coordinates := c.Have(
							"the image index and image value are in the target families",
							"β(fst(q)) ∈ X' ∧ μ(fst(q), U, snd(q)) ∈ P'(β(fst(q)), Θ.obj(U))",
							By(
								in,
								object,
								rulesIndicesOnto,
								rulesLifts.At(i, U),
								set_image.FunInImage.At(β, X, i),
								set_image.FunInImage.At(c.TermAs[Fun[Z, Z]]("μ(fst(q), U)"), c.TermAs[Set[Z]]("P(fst(q), U)"), z)))
						imageIn := c.Have(
							"the transported pair is an active target lift",
							"«image lift»(q)∈«target»",
							BySets(coordinates, pairs.Fst, pairs.Snd, godement_trees.GodementLiftsDef.At(Y, Q, thetaU)))
						backIndex := c.Have(
							"the inverse index is the original index",
							"inverse_on(X,β,β(fst(q)))=fst(q)",
							By(in, rulesIndices, functions.InverseOnLeft.At(X, β, i)))
						backValue := c.Have(
							"the inverse on the recovered fibre returns the original lift",
							"inverse_on(P(fst(q), U), μ(fst(q), U), μ(fst(q), U, snd(q))) = snd(q)",
							By(
								in,
								object,
								rulesLifts.At(i, U),
								functions.InverseOnLeft.At(
									c.TermAs[Set[Z]]("P(fst(q), U)"), c.TermAs[Fun[Z, Z]]("μ(fst(q), U)"), z)))
						back := c.Have(
							"the inverse pair consists of the original components",
							"«back lift»(«image lift»(q))=q",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(backIndex), Fwd(backValue)),
							By(pairs.PairEta.At(q)))
						c.Show(
							"the image is valid and its inverse is the given lift",
							By(imageIn, back))
					})),
				Case(
					"inverse then image recovers each target lift",
					Derive(func(c *Argument) {
						q := c.FixAs[pointLift]("q")
						guard := c.Assume()
						i := c.TermAs[I]("«old index»(q)")
						z := c.TermAs[Z]("snd(q)")
						j := c.TermAs[I]("fst(q)")
						in := c.Have(
							"both coordinates lie in the target families",
							"fst(q)∈X' ∧ snd(q)∈P'(fst(q),Θ.obj(U))",
							BySets(guard, godement_trees.GodementLiftsDef.At(Y, Q, thetaU)))
						idx := c.Have(
							"the inverse index belongs to the source and maps to the target index",
							"«old index»(q)∈X ∧ β(«old index»(q))=fst(q)",
							By(
								Normalized,
								in,
								rulesIndicesOnto,
								functions.InverseOnIn.At(X, β, j),
								functions.InverseOnRight.At(X, β, j)))
						carrier := c.TermAs[Set[Z]]("P(«old index»(q),U)")
						mapLift := c.TermAs[Fun[Z, Z]]("μ(«old index»(q), U)")
						found := c.Have(
							"the target value is in the image of the source fibre",
							"snd(q) ∈ image(μ(«old index»(q), U), P(«old index»(q), U))",
							By(in, idx, object, rulesLifts.At(i, U)))
						lift := c.Have(
							"the inverse value belongs to the chosen source fibre and maps to the target value",
							"«old value»(q) ∈ P(«old index»(q), U) ∧ μ(«old index»(q), U, «old value»(q)) = snd(q)",
							By(
								found,
								functions.InverseOnIn.At(carrier, mapLift, z),
								functions.InverseOnRight.At(carrier, mapLift, z)))
						back := c.Have(
							"the inverse pair is a lift in the source family",
							"«back lift»(q)∈godement_lifts(X,P,U)",
							BySets(idx, lift, pairs.Fst, pairs.Snd, godement_trees.GodementLiftsDef.At(X, sourceLaws, U)))
						c.Show(
							"the chosen preimage lies in the source and maps to the target",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(back, idx, lift, pairs.PairEta.At(q)))
					}))))
	}),
})}

// godementPathTransportOnto — every path of length L ≤ N over the image of U
// through objects o' is the image of a path over U through objects o, when
// o' chooses the image of the object o chooses at the image of each path:
// by induction on L, extending the preimage of a prefix by the preimage of
// the last lift under the component at the object it lifts to.
var godementPathTransportOnto = godementPathTransportOntoThm{family.Add(registry.ProofEntry{
	Name: "godementPathTransportOnto",
	Key:  "prop_c8c586d921e96ed9",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀o o':(prod(num, num → prod(I, Z)) → A). " +
			"∀N L:num. " +
			"∀q:prod(num, num → prod(I, Z)).",
		Hypotheses: []string{
			"«pointTransport»",
			"U ∈ C.objects",
			"∀r:prod(num, num → prod(I, Z)). ∀K:num. " +
				"    0 < K ∧ K ≤ N ∧ r ∈ godement_paths(X, P, U, o, K) ⇒ " +
				"    o(r) ∈ C.objects ∧ o'(«pathImage»(β, μ, U, o, r)) = Θ.obj(o(r))",
			"L ≤ N",
			"q ∈ godement_paths(X', P', Θ.obj(U), o', L)",
		},
		Conclusion: "∃p:prod(num, num → prod(I, Z)). " +
			"    p ∈ godement_paths(X, P, U, o, L) ∧ «pathImage»(β, μ, U, o, p) = q",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		Θ *Expr[FunctorOps[A, M, A, M]],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		o, o2 *Arrow[liftPath, A],
		_ *Expr[Nat],
		transport, root, choices Fact,
	) {
		target := b.TermAs[A]("Θ.obj(U)")
		zero := b.Ctx().Nat(0)
		b.Induct("L")
		b.Base(
			"the empty path is the image of the empty path",
			func(c *Argument) {
				q := c.FixAs[liftPath]("q")
				given := c.Conjuncts(
					c.Assume(),
					"the length zero is at most N",
					"q is a path of length zero")
				data := c.Conjuncts(
					c.Unfolded(given[1], godement_trees.GodementPathsDef),
					"q has length zero",
					"no entry is active",
					"the entries of q, a tuple of its length")
				empty := c.TermAs[liftPath]("godement_chain_prefix(q, 0)")
				whole := c.Have(
					"q is its empty prefix",
					"godement_chain_prefix(q, 0) = q",
					Simp(Rev(data[0])),
					By(data[2], godementFullPrefix.At(q)))
				length := c.Have(
					"the empty prefix has length zero",
					"fst(godement_chain_prefix(q, 0)) = 0",
					Simp(Fwd(godement_trees.GodementChainPrefixDef), Fwd(pairs.Fst)),
					Basic())
				inactive := c.Have(
					"no entry is below zero",
					"∀j:num. ¬(j < 0)",
					ByArith())
				prefixTuple := c.Have(
					"the entries of the empty prefix are a tuple of its length",
					"tuple(fst(godement_chain_prefix(q, 0)), snd(godement_chain_prefix(q, 0)))",
					Simp(Fwd(godement_trees.GodementChainPrefixDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
					Cite(carrier.TakeClosed))
				source := c.Have(
					"the empty prefix is a path over U",
					"godement_chain_prefix(q, 0) ∈ godement_paths(X, P, U, o, 0)",
					By(
						length,
						inactive,
						prefixTuple,
						At(godement_trees.GodementPathMembership, X, P, U, o, zero, empty)))
				image := c.Have(
					"the image of an empty path is itself",
					"«pathImage»(β, μ, U, o, godement_chain_prefix(q, 0)) = godement_chain_prefix(q, 0)",
					Simp(
						Fwd(godement_trees.GodementChainPrefixDef),
						Fwd(pairs.Fst),
						Fwd(pairs.Snd),
						Fwd(carrier.TupleTakeDef)),
					By(inactive))
				c.Take(empty)
				c.Show(
					"the empty path over U",
					By(source, image, whole))
			})
		b.Step(
			"extend the preimage of the prefix by the preimage of the last lift",
			func(c *Argument, ih Fact) {
				c.Do(Simp(Fwd(nat_arith.Add1)))
				q := c.FixAs[liftPath]("q")
				given := c.Conjuncts(
					c.Assume(),
					"L + 1 is at most N",
					"q is a path of length L + 1")
				bound, valid := given[0], given[1]
				L := c.TermAs[Nat]("L")
				next := c.TermAs[Nat]("L + 1")
				prefix := c.TermAs[liftPath]("godement_chain_prefix(q, L)")
				le := c.Have(
					"the shorter length is in range",
					"L ≤ N ∧ L ≤ L + 1",
					ByArith(bound))
				path := c.Have(
					"the prefix of q is a path of length L",
					"godement_chain_prefix(q, L) ∈ godement_paths(X', P', Θ.obj(U), o', L)",
					By(valid, le, At(godement_trees.GodementPrefixIsPath, X2, P2, target, o2, next, q, L)))
				p, match := c.ObtainAs[liftPath](
					"a path over U whose image is the prefix of q",
					"∃p:prod(num, num → prod(I, Z)). "+
						"    p ∈ godement_paths(X, P, U, o, L) ∧ «pathImage»(β, μ, U, o, p) = godement_chain_prefix(q, L)",
					By(path, le, ih.At(prefix)))
				paired := c.Conjuncts(
					match,
					"the shorter path over U",
					"its image is the prefix")
				pData := c.Conjuncts(
					c.Unfolded(paired[0], godement_trees.GodementPathsDef),
					"p has length L",
					"the entries of p",
					"the entries of p, a tuple of its length")
				W := c.TermAs[A]("COND(L = 0, U, o(p))")
				object := c.Have(
					"the last entry of p lifts to an object of the site, and the last entry of q to its image",
					"COND(L = 0, U, o(p)) ∈ C.objects ∧ "+
						"COND(L = 0, Θ.obj(U), o'(godement_chain_prefix(q, L))) = Θ.obj(COND(L = 0, U, o(p)))",
					Derive(func(d *Argument) {
						d.Cases(d.Term("L = 0"))
						d.When(
							"at length zero the objects are U and its image",
							func(e *Argument, empty Fact) {
								e.Show(
									"U is an object",
									Simp(Fwd(empty)),
									By(root))
							})
						d.Otherwise(
							"at positive length the objects are those o and o' choose at p and at its image",
							func(e *Argument, positive Fact) {
								length := e.Have(
									"the length of p is positive",
									"0 < L",
									ByArith(positive))
								e.Show(
									"o' chooses the image of the object o chooses",
									Simp(Fwd(positive), Rev(paired[1])),
									By(length, le, paired[0], choices.At(p, L)))
							})
					}))
				qData := c.Conjuncts(
					c.Unfolded(valid, godement_trees.GodementPathsDef),
					"q has length L + 1",
					"the entries of q",
					"the entries of q, a tuple of its length")
				last := c.Have(
					"L is an entry of q",
					"L < L + 1",
					ByArith())
				lastLift := c.Have(
					"the last entry of q is a lift of the transported family to the image of that object",
					"snd(q, L) ∈ godement_lifts(X', P', Θ.obj(COND(L = 0, U, o(p))))",
					BySets(
						object,
						last,
						qData[1].At(L),
						godement_trees.GodementLiftsDef.At(X2, P2, c.TermAs[A]("Θ.obj(COND(L = 0, U, o(p)))"))))
				bijection := c.Conjuncts(
					c.Simplified(GroupPremises(
						transport,
						object,
						At(sitePointTransportLiftBijection, C, X, P, a, X2, P2, a2, Θ, β, μ, W))),
					"the image lifts are carried back",
					"every target lift has a preimage")
				z, pre := c.ObtainAs[pointLift](
					"a lift to that object carried to the last entry of q",
					"∃z:prod(I, Z). "+
						"    z ∈ godement_lifts(X, P, COND(L = 0, U, o(p))) ∧ "+
						"    (β(fst(z)), μ(fst(z), COND(L = 0, U, o(p)), snd(z))) = snd(q, L)",
					By(lastLift, bijection[1].At(c.TermAs[pointLift]("snd(q, L)"))))
				extended := c.Have(
					"p with z appended is a path of length L + 1",
					"«appendLift»(p, z) ∈ godement_paths(X, P, U, o, L + 1)",
					By(paired[0], pre, At(godementAppendValidPath, X, P, U, o, L, p, z)))
				original := c.Have(
					"q is its prefix with its last entry appended",
					"«appendLift»(godement_chain_prefix(q, L), snd(q, L)) = q",
					By(qData[0], qData[2], godementPathDecompose.At(q, L)))
				image := c.Have(
					"the image of p with z appended is q",
					"«pathImage»(β, μ, U, o, «appendLift»(p, z)) = q",
					Simp(Fwd(pData[0])),
					By(pData[0], pData[2], paired[1], pre, original, At(godementPathTransportAppend, β, μ, U, o, p, z)))
				c.Take(c.TermAs[liftPath]("«appendLift»(p, z)"))
				c.Show(
					"p with z appended is the preimage",
					By(extended, image))
			})
	}),
})}
