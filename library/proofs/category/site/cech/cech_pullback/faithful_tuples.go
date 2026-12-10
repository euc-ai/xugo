// faithful_tuples.go — the tuples and decompositions a faithful functor
// that lifts tuples carries: one-to-one on a family, its image tuples lift
// with chosen members, and a decomposition of the tuples of a family goes
// to one of the image family's.

package cech_pullback

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// OverlapImageInjective — under a faithful functor Θ one-to-one on S, two
// tuples of S of one degree over one object with one image are one: their
// members, of one image, are one, Θ being one-to-one on S, and their legs,
// parallel morphisms from that object to the sources of the members with
// one image, are one, Θ being faithful.
var OverlapImageInjective = overlapImageInjectiveThm{family.Add(registry.ProofEntry{
	Name: "OverlapImageInjective",
	Key:  "prop_41625b104d198a16",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀c c':prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"faithful_functor(C, D, Θ)",
			"injective_on(S, Θ.map)",
			"c ∈ overlap_tuples(C, S, n)",
			"c' ∈ overlap_tuples(C, S, n)",
			"overlap_source(C, c) = overlap_source(C, c')",
			"overlap_image(Θ, c) = overlap_image(Θ, c')",
		},
		Conclusion: "c = c'",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		D *Expr[CategoryOps[B, N]],
		Θ *Expr[FunctorOps[A, M, B, N]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		c, cPrime *Expr[overlapTuple],
		given Fact,
	) {
		assumptions := a.Conjuncts(
			given,
			"Θ is faithful",
			"Θ is one-to-one on S",
			"c is a tuple",
			"c' is a tuple",
			"over one object",
			"with one image")
		parts := a.Conjuncts(
			a.Unfolded(assumptions[2], cech_complex.OverlapTuplesDef),
			"the degree of c is n",
			"the entries of c up to n",
			"the entries of c past n are junk")
		partsPrime := a.Conjuncts(
			a.Unfolded(assumptions[3], cech_complex.OverlapTuplesDef),
			"the degree of c' is n",
			"the entries of c' up to n",
			"the entries of c' past n are junk")
		parallel := a.Unfolded(assumptions[0], category.FaithfulFunctorDef)
		injective := a.Unfolded(assumptions[1], functions.InjectiveOnDef)
		zeroInside := a.Have(
			"zero is a valid index",
			"0 ≤ n",
			ByArith())
		images := a.Have(
			"up to n the entries of c and c' have one image",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "Θ.map(fst(snd(c, j))) = Θ.map(fst(snd(c', j))) ∧ " +
					"Θ.map(snd(snd(c, j))) = Θ.map(snd(snd(c', j)))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Show(
					"read the one image at the entry j",
					By(
						b.Assume(),
						parts[0],
						partsPrime[0],
						assumptions[5],
						cech_complex.OverlapImageEntry.At(Θ, c, n, j),
						cech_complex.OverlapImageEntry.At(Θ, cPrime, n, j),
						pairs.PairEq))
			}))
		entries := a.Have(
			"up to n the entries of c and c' are one",
			"∀j:num. j ≤ n ⇒ snd(c, j) = snd(c', j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				zero := b.Ctx().Nat(0)
				f, fPrime := b.TermAs[M]("fst(snd(c, j))"), b.TermAs[M]("fst(snd(c', j))")
				g, gPrime := b.TermAs[M]("snd(snd(c, j))"), b.TermAs[M]("snd(snd(c', j))")
				member := b.Have(
					"the members are one, Θ being one-to-one on S",
					"fst(snd(c, j)) = fst(snd(c', j))",
					By(bound, parts[1].At(j), partsPrime[1].At(j), images.At(j), injective.At(f, fPrime)))
				b.Show(
					"the legs are parallel with one image, so one, Θ being faithful",
					By(
						bound,
						zeroInside,
						member,
						parts[1].At(j),
						partsPrime[1].At(j),
						parts[1].At(zero),
						partsPrime[1].At(zero),
						assumptions[4],
						cech_complex.OverlapSourceDef.At(C, c),
						cech_complex.OverlapSourceDef.At(C, cPrime),
						images.At(j),
						parallel.At(g, gPrime),
						pairs.PairEta.At(b.TermAs[Prod[M, M]]("snd(c, j)")),
						pairs.PairEta.At(b.TermAs[Prod[M, M]]("snd(c', j)"))))
			}))
		sequences := a.Have(
			"the two sequences of entries are one",
			"snd(c) = snd(c')",
			Funext(),
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Cases(b.Term("j ≤ n"))
				b.When(
					"an entry up to the degree",
					func(d *Argument, bound Fact) {
						d.Show(
							"the entries agree",
							By(bound, entries.At(j)))
					})
				b.Otherwise(
					"an entry past the degree",
					func(d *Argument, past Fact) {
						d.Show(
							"both entries are junk",
							ByArith(past, parts[2].At(j), partsPrime[2].At(j)))
					})
			}))
		a.Show(
			"a pair is its two coordinates",
			By(parts[0], partsPrime[0], sequences, pairs.PairEta.At(c), pairs.PairEta.At(cPrime)))
	}),
})}

// imageTuplesLift — a functor Θ that lifts tuples over U lifts every tuple y
// of the image of a family S of morphisms into U to a tuple of S: each member
// of y is Θ of a member of S, and the lift may take those members.
var imageTuplesLift = imageTuplesLiftThm{family.Add(registry.ProofEntry{
	Name: "imageTuplesLift",
	Key:  "prop_25f166d6b61926ca",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀p:num. " +
			"∀y:prod(num, num → prod(N, N)).",
		Hypotheses: []string{
			"«lifting»",
			"∀f:M. f ∈ S ⇒ f ∈ C.morphisms ∧ C.target(f) = U",
			"y ∈ overlap_tuples(D, image(Θ.map, S), p)",
		},
		Conclusion: "∃c:prod(num, num → prod(M, M)). c ∈ overlap_tuples(C, S, p) ∧ overlap_image(Θ, c) = y",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		D *Expr[CategoryOps[B, N]],
		Θ *Expr[FunctorOps[A, M, B, N]],
		U *Expr[A],
		S *Expr[Set[M]],
		p *Expr[Nat],
		y *Expr[imageTuple],
		lifting, members, tuple Fact,
	) {
		θmap := a.TermAs[Fun[M, N]]("Θ.map")
		preimages := a.Have(
			"each member of y is Θ of a member of S",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "inverse_on(S, Θ.map, fst(snd(y, j))) ∈ S ∧ " +
					"Θ.map(inverse_on(S, Θ.map, fst(snd(y, j)))) = fst(snd(y, j))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				member := b.TermAs[N]("fst(snd(y, j))")
				b.Show(
					"a member of y lies in the image of S",
					By(
						b.Assume(),
						tuple,
						cech_complex.InOverlapTuples.At(D, a.TermAs[Set[N]]("image(Θ.map, S)"), p, y),
						functions.InverseOnIn.At(S, θmap, member),
						functions.InverseOnRight.At(S, θmap, member)))
			}))
		a.Show(
			"Θ lifts y with those members",
			By(
				tuple,
				preimages,
				members,
				lifting.At(S, p, y, a.TermAs[Fun[Nat, M]]("λj:num. inverse_on(S, Θ.map, fst(snd(y, j)))"))))
	}),
})}

// liftedLegs — a functor Θ that lifts tuples over U lifts two legs h and h'
// from one object of D, into the images of the sources of two morphisms a
// and a' into U, along which the images of a and a' agree: (Θ(a), h) and
// (Θ(a'), h') form a tuple of degree one of the image of the morphisms into
// U, and its lift with members a and a' has legs k and k' from one object
// with images h and h'.
var liftedLegs = liftedLegsThm{family.Add(registry.ProofEntry{
	Name: "liftedLegs",
	Key:  "prop_e618bf73c4cf67fe",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀U:A. " +
			"∀a a':M. " +
			"∀h h':N.",
		Hypotheses: []string{
			"functor(C, D, Θ)",
			"«lifting»",
			"a ∈ C.morphisms",
			"C.target(a) = U",
			"a' ∈ C.morphisms",
			"C.target(a') = U",
			"h ∈ D.morphisms",
			"h' ∈ D.morphisms",
			"D.source(h) = D.source(h')",
			"D.target(h) = Θ.obj(C.source(a))",
			"D.target(h') = Θ.obj(C.source(a'))",
			"D.compose(Θ.map(a), h) = D.compose(Θ.map(a'), h')",
		},
		Conclusion: "∃k k':M. " +
			"    k ∈ C.morphisms ∧ " +
			"    k' ∈ C.morphisms ∧ " +
			"    C.source(k) = C.source(k') ∧ " +
			"    C.target(k) = C.source(a) ∧ " +
			"    C.target(k') = C.source(a') ∧ " +
			"    Θ.map(k) = h ∧ " +
			"    Θ.map(k') = h'",
		Abbrev: Abbrev{
			{Name: "into U", Text: "{f:M | f ∈ C.morphisms ∧ C.target(f) = U}"},
			{Name: "legs", Text: "«edge»((Θ.map(a), h), (Θ.map(a'), h'))"},
		},
	}, func(
		arg *Argument,
		C *Expr[CategoryOps[A, M]],
		D *Expr[CategoryOps[B, N]],
		Θ *Expr[FunctorOps[A, M, B, N]],
		U *Expr[A],
		functorial, lifting Fact,
		a, aPrime *Expr[M],
		members Fact,
		h, hPrime *Expr[N],
		legs Fact,
	) {
		ends := category.FunctorMapEnds.Read(functorial).AsFact()
		into := arg.TermAs[Set[M]]("«into U»")
		θmap := arg.TermAs[Fun[M, N]]("Θ.map")
		zero, one := arg.TermAs[Nat]("0"), arg.TermAs[Nat]("1")
		tuple := arg.Have(
			"(Θ(a), h) and (Θ(a'), h') form a tuple of degree one of the image of the morphisms into U",
			"«legs» ∈ overlap_tuples(D, image(Θ.map, «into U»), 1)",
			By(
				members,
				legs,
				set_image.FunInImage.At(θmap, into, a),
				set_image.FunInImage.At(θmap, into, aPrime),
				ends.At(a),
				ends.At(aPrime),
				cech_complex.OneOverlapTuple.At(
					D,
					arg.TermAs[Set[N]]("image(Θ.map, «into U»)"),
					arg.TermAs[N]("Θ.map(a)"),
					arg.TermAs[N]("Θ.map(a')"),
					h,
					hPrime)))
		choice := arg.Have(
			"a and a' are morphisms into U over the members of the tuple",
			"∀j:num. j ≤ 1 ⇒ COND(j = 0, a, a') ∈ «into U» ∧ Θ.map(COND(j = 0, a, a')) = fst(snd(«legs», j))",
			Simp(Fwd(pairs.Snd), Fwd(carrier.PrependEntries), Fwd(carrier.TupleSingleDef)),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				bound := b.Assume()
				b.Cases(b.Term("j = 0"))
				b.When(
					"the first entry",
					func(c *Argument, first Fact) {
						c.Show(
							"its member is Θ(a)",
							By(first, members, pairs.Fst, pairs.Snd))
					})
				b.Otherwise(
					"the second entry",
					func(c *Argument, second Fact) {
						c.Show(
							"its member is Θ(a')",
							By(
								second,
								c.Have(
									"a nonzero index at most one reads the first place of the tail",
									"j - 1 = 0",
									ByArith(bound, second)),
								members,
								pairs.Fst,
								pairs.Snd))
					})
			}))
		d, lifted := arg.ObtainAs[overlapTuple](
			"the tuple lifts to a tuple d of the morphisms into U with members a and a'",
			"∃d:prod(num, num → prod(M, M)). "+
				"    d ∈ overlap_tuples(C, «into U», 1) ∧ "+
				"    overlap_image(Θ, d) = «legs» ∧ "+
				"    (∀j:num. j ≤ 1 ⇒ fst(snd(d, j)) = COND(j = 0, a, a'))",
			By(
				choice,
				tuple,
				lifting.At(
					into,
					one,
					arg.TermAs[imageTuple]("«legs»"),
					arg.TermAs[Fun[Nat, M]]("λj:num. COND(j = 0, a, a')"))))
		parts := arg.Conjuncts(
			lifted,
			"d is a tuple of degree one",
			"with the image of the tuple",
			"with members a and a'")
		entries := arg.Conjuncts(
			arg.Simplified(parts[0], Fwd(cech_complex.InOverlapTuples)),
			"d has degree one",
			"its members are morphisms into U",
			"its legs are morphisms",
			"each leg ends at the source of its member",
			"the legs start at one object",
			"with one composite",
			"its entries past one are junk")
		bounds := arg.Have(
			"both entries are within the degree",
			"0 ≤ 1 ∧ 1 ≤ 1",
			ByArith())
		oneNotZero := arg.Have(
			"one is not zero",
			"1 ≠ 0",
			ByArith())
		imageEntries := arg.Have(
			"the image of d has the entries of the tuple",
			"snd(overlap_image(Θ, d), 0) = (Θ.map(a), h) ∧ snd(overlap_image(Θ, d), 1) = (Θ.map(a'), h')",
			Simp(Fwd(parts[1]), Fwd(pairs.Snd), Fwd(carrier.PrependEntries), Fwd(carrier.TupleSingleDef)),
			ByArith())
		images := arg.Have(
			"Θ sends the legs of d to h and h'",
			"Θ.map(snd(snd(d, 0))) = h ∧ Θ.map(snd(snd(d, 1))) = h'",
			By(
				entries[0],
				bounds,
				imageEntries,
				cech_complex.OverlapImageEntry.At(Θ, d, one, zero),
				cech_complex.OverlapImageEntry.At(Θ, d, one, one),
				pairs.PairEq.At(
					arg.TermAs[N]("Θ.map(fst(snd(d, 0)))"),
					arg.TermAs[N]("Θ.map(snd(snd(d, 0)))"),
					arg.TermAs[N]("Θ.map(a)"),
					h),
				pairs.PairEq.At(
					arg.TermAs[N]("Θ.map(fst(snd(d, 1)))"),
					arg.TermAs[N]("Θ.map(snd(snd(d, 1)))"),
					arg.TermAs[N]("Θ.map(a')"),
					hPrime)))
		arg.Take(arg.TermAs[M]("snd(snd(d, 0))"))
		arg.Take(arg.TermAs[M]("snd(snd(d, 1))"))
		arg.Show(
			"the legs of d, from its object to the sources of a and a'",
			By(
				Normalized,
				parts[2],
				oneNotZero,
				images,
				bounds,
				entries[2].At(zero),
				entries[2].At(one),
				entries[3].At(zero),
				entries[3].At(one),
				entries[4].At(one)))
	}),
})}

// OverlapDecompositionImage — a faithful functor Θ from C to D that lifts
// tuples over U and is one-to-one on a family S of morphisms into U carries
// a decomposition K of the tuples of S of degree p to a decomposition of the
// tuples of the image family by the images of the tuples of K. A tuple y of
// the image family lifts to a tuple of S (imageTuplesLift), which factors
// through K, and Θ carries the factorization to one of y. Two factorizations
// of y, through the images of c and c' of K, by Θ(k) and k', are one: the
// composites of c and c' are morphisms into U along which Θ(k) and k' agree,
// so the two legs lift together to m and m' from one object (liftedLegs);
// c pulled back along m and c' along m' are tuples of S over that object with
// one image, so one (OverlapImageInjective), and K decomposes it once.
var OverlapDecompositionImage = overlapDecompositionImageThm{family.Add(registry.ProofEntry{
	Name: "OverlapDecompositionImage",
	Key:  "prop_f8a3d31b90397fa",
	Build: family.Sections(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀p:num. " +
			"∀K:set(prod(num, num → prod(M, M))).",
		Hypotheses: []string{
			"functor(C, D, Θ)",
			"faithful_functor(C, D, Θ)",
			"«lifting»",
			"∀f:M. f ∈ S ⇒ f ∈ C.morphisms ∧ C.target(f) = U",
			"injective_on(S, Θ.map)",
			"overlap_decomposition(C, S, p, K)",
		},
		Conclusion: "overlap_decomposition(D, image(Θ.map, S), p, image(overlap_image(Θ), K))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		factorizationUnique := ctx.Lemma(Statement{
			Binders: "∀C:category_ops(A, M). " +
				"∀D:category_ops(B, N). " +
				"∀Θ:functor_ops(A, M, B, N). " +
				"∀U:A. " +
				"∀S:set(M). " +
				"∀p:num. " +
				"∀K:set(prod(num, num → prod(M, M))). " +
				"∀c c':prod(num, num → prod(M, M)). " +
				"∀k:M. " +
				"∀k':N.",
			Hypotheses: []string{
				"functor(C, D, Θ)",
				"faithful_functor(C, D, Θ)",
				"«lifting»",
				"∀f:M. f ∈ S ⇒ f ∈ C.morphisms ∧ C.target(f) = U",
				"injective_on(S, Θ.map)",
				"overlap_decomposition(C, S, p, K)",
				"c ∈ K",
				"c' ∈ K",
				"k ∈ C.morphisms",
				"C.target(k) = overlap_source(C, c)",
				"k' ∈ D.morphisms",
				"D.source(k') = D.source(Θ.map(k))",
				"D.target(k') = overlap_source(D, overlap_image(Θ, c'))",
				"overlap_pull(D, overlap_image(Θ, c'), k') = overlap_pull(D, overlap_image(Θ, c), Θ.map(k))",
			},
			Conclusion: "c' = c ∧ k' = Θ.map(k)",
			Abbrev: Abbrev{
				{Name: "composite", Text: "λd:prod(num, num → prod(M, M)). " +
					"    C.compose(fst(snd(d, 0)), snd(snd(d, 0)))"},
			},
		}, func(
			arg *Argument,
			C *Expr[CategoryOps[A, M]],
			D *Expr[CategoryOps[B, N]],
			Θ *Expr[FunctorOps[A, M, B, N]],
			U *Expr[A],
			S *Expr[Set[M]],
			p *Expr[Nat],
			K *Expr[Set[overlapTuple]],
			given Fact,
			c, cPrime *Expr[overlapTuple],
			k *Expr[M],
			kPrime *Expr[N],
			inK, inKPrime, kMorphism, kTarget, kPrimeMorphism, kPrimeSource, kPrimeTarget, samePull Fact,
		) {
			assumptions := arg.Conjuncts(
				given,
				"Θ is a functor",
				"Θ is faithful",
				"Θ lifts tuples over U",
				"S is a family of morphisms into U",
				"Θ is one-to-one on S",
				"K decomposes the tuples of S of degree p")
			functorial, members := assumptions[0], assumptions[3]
			sourceCategory := category.FunctorSourceCategory.Read(functorial)
			targetCategory := category.FunctorTargetCategory.Read(functorial)
			ends := category.FunctorMapEnds.Read(functorial).AsFact()
			composite := category.FunctorPreservesComposite.Read(functorial).AsFact()
			images := arg.TermAs[Set[N]]("image(Θ.map, S)")
			imageC, imageCPrime :=
				arg.TermAs[imageTuple]("overlap_image(Θ, c)"), arg.TermAs[imageTuple]("overlap_image(Θ, c')")
			zero := arg.Have(
				"0 is at most p",
				"0 ≤ p",
				ByArith())
			morphisms := arg.Have(
				"S consists of morphisms",
				"S ⊆ C.morphisms",
				By(members, set_basic.SubsetDef))
			imageMorphisms := arg.Have(
				"the image family consists of morphisms of D",
				"image(Θ.map, S) ⊆ D.morphisms",
				Simp(Fwd(set_image.ImageSubsetIff)),
				By(morphisms, set_basic.SubsetDef, ends))
			inTuples := arg.Have(
				"K consists of tuples of S",
				"K ⊆ overlap_tuples(C, S, p)",
				By(assumptions[5], cech_complex.OverlapDecompositionDef.At(C, S, p, K)))
			tuples := arg.Conjuncts(
				arg.Have(
					"c and c' are tuples of S",
					"c ∈ overlap_tuples(C, S, p) ∧ c' ∈ overlap_tuples(C, S, p)",
					BySets(inK, inKPrime, inTuples)),
				"c is a tuple of S",
				"c' is a tuple of S")
			imagesOf := arg.Have(
				"the image of a tuple of S is a tuple of the image family over the image of its object",
				Statement{
					Binders: "∀t:prod(num, num → prod(M, M)).",
					Hypotheses: []string{
						"t ∈ overlap_tuples(C, S, p)",
					},
					Conclusion: "overlap_image(Θ, t) ∈ overlap_tuples(D, image(Θ.map, S), p) ∧ " +
						"overlap_source(D, overlap_image(Θ, t)) = Θ.obj(overlap_source(C, t))",
				},
				By(functorial, morphisms, At(cech_complex.FunctorOverlapTuples, C, D, Θ, S, p)))
			imageOfC := GroupPremises(tuples[0], imagesOf.At(c))
			imageOfCPrime := GroupPremises(tuples[1], imagesOf.At(cPrime))
			composites := arg.Have(
				"the composite of the first entry of a tuple of S is a morphism into U from the tuple's object",
				Statement{
					Binders: "∀d:prod(num, num → prod(M, M)).",
					Hypotheses: []string{
						"d ∈ overlap_tuples(C, S, p)",
					},
					Conclusion: "«composite»(d) ∈ C.morphisms ∧ " +
						"C.target(«composite»(d)) = U ∧ " +
						"C.source(«composite»(d)) = overlap_source(C, d)",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[overlapTuple]("d")
					tuple := b.Assume()
					member := b.TermAs[M]("fst(snd(d, 0))")
					first := b.Have(
						"its first entry is a member of S and a leg into its source",
						"fst(snd(d, 0)) ∈ S ∧ "+
							"snd(snd(d, 0)) ∈ C.morphisms ∧ "+
							"C.target(snd(snd(d, 0))) = C.source(fst(snd(d, 0)))",
						By(tuple, zero, cech_complex.InOverlapTuples.At(C, S, p, d)))
					b.Show(
						"composable morphisms compose to a morphism, from "+
							"the source of the leg to the target of the member",
						By(
							first,
							members.At(member),
							category.CompositeMorphism.Read(sourceCategory).AsFact().At(b.TermAs[M]("snd(snd(d, 0))"), member),
							cech_complex.OverlapSourceDef.At(C, d)))
				}))
			pulledComposite := arg.Have(
				"Θ of the composite of a tuple of S, followed by h, is "+
					"its image's first member after its first leg after h",
				Statement{
					Binders: "∀d:prod(num, num → prod(M, M)). ∀h:N.",
					Hypotheses: []string{
						"d ∈ overlap_tuples(C, S, p)",
						"h ∈ D.morphisms",
						"D.target(h) = overlap_source(D, overlap_image(Θ, d))",
					},
					Conclusion: "D.compose(Θ.map(«composite»(d)), h) = " +
						"D.compose(fst(snd(overlap_image(Θ, d), 0)), D.compose(snd(snd(overlap_image(Θ, d), 0)), h))",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[overlapTuple]("d")
					h := b.FixAs[N]("h")
					hyps := b.Conjuncts(
						b.Assume(),
						"d is a tuple of S",
						"h is a morphism",
						"into the object of its image")
					tuple, hMorphism, hTarget := hyps[0], hyps[1], hyps[2]
					member, leg := b.TermAs[M]("fst(snd(d, 0))"), b.TermAs[M]("snd(snd(d, 0))")
					imageD := b.TermAs[imageTuple]("overlap_image(Θ, d)")
					imageMember := b.TermAs[N]("fst(snd(overlap_image(Θ, d), 0))")
					imageLeg := b.TermAs[N]("snd(snd(overlap_image(Θ, d), 0))")
					imageOfD := GroupPremises(tuple, imagesOf.At(d))
					first := b.Have(
						"the first entry of d is a member of S and a leg into its source",
						"fst(snd(d, 0)) ∈ S ∧ "+
							"snd(snd(d, 0)) ∈ C.morphisms ∧ "+
							"C.target(snd(snd(d, 0))) = C.source(fst(snd(d, 0)))",
						By(tuple, zero, cech_complex.InOverlapTuples.At(C, S, p, d)))
					entries := b.Have(
						"the first entry of the image is the image of the first entry",
						"Θ.map(fst(snd(d, 0))) = fst(snd(overlap_image(Θ, d), 0)) ∧ "+
							"Θ.map(snd(snd(d, 0))) = snd(snd(overlap_image(Θ, d), 0))",
						By(
							zero,
							tuple,
							cech_complex.InOverlapTuples.At(C, S, p, d),
							cech_complex.OverlapImageEntry.At(Θ, d, p, b.TermAs[Nat]("0")),
							pairs.Fst,
							pairs.Snd))
					imageFirst := b.Have(
						"the first leg of the image ends where its first member starts",
						"snd(snd(overlap_image(Θ, d), 0)) ∈ D.morphisms ∧ "+
							"D.target(snd(snd(overlap_image(Θ, d), 0))) = D.source(fst(snd(overlap_image(Θ, d), 0)))",
						By(imageOfD, zero, cech_complex.InOverlapTuples.At(D, images, p, imageD)))
					preserved := b.Have(
						"Θ keeps the first member and the composite",
						"Θ.map(fst(snd(d, 0))) ∈ D.morphisms ∧ "+
							"Θ.map(«composite»(d)) = D.compose(Θ.map(fst(snd(d, 0))), Θ.map(snd(snd(d, 0))))",
						By(first, members.At(member), ends.At(member), composite.At(leg, member)))
					b.Show(
						"the functor keeps the composite, and composition in D is associative",
						By(
							preserved,
							entries,
							imageFirst,
							hMorphism,
							hTarget,
							cech_complex.OverlapSourceDef.At(D, imageD),
							category.Assoc.Read(targetCategory).AsFact().At(h, imageLeg, imageMember)))
				}))
			imageOfK := arg.Have(
				"the image of k is a morphism into the object of the image of c",
				"Θ.map(k) ∈ D.morphisms ∧ D.target(Θ.map(k)) = overlap_source(D, overlap_image(Θ, c))",
				By(kMorphism, kTarget, imageOfC, ends.At(k)))
			pulled := arg.Have(
				"the pullback of the image of c' along k' is a tuple, as the images of c and c' are",
				"overlap_pull(D, overlap_image(Θ, c'), k') ∈ overlap_tuples(D, image(Θ.map, S), p) ∧ "+
					"overlap_image(Θ, c) ∈ overlap_tuples(D, image(Θ.map, S), p) ∧ "+
					"overlap_image(Θ, c') ∈ overlap_tuples(D, image(Θ.map, S), p)",
				By(
					targetCategory,
					imageMorphisms,
					kPrimeMorphism,
					kPrimeTarget,
					imageOfC,
					imageOfCPrime,
					cech_complex.OverlapPullTuple.At(D, images, p, imageCPrime, kPrime)))
			pullback := arg.TermAs[imageTuple]("overlap_pull(D, overlap_image(Θ, c'), k')")
			firstEntries := arg.Have(
				"the two pullbacks have one first entry: one first member, and one first leg",
				"fst(snd(overlap_image(Θ, c'), 0)) = fst(snd(overlap_image(Θ, c), 0)) ∧ "+
					"D.compose(snd(snd(overlap_image(Θ, c'), 0)), k') = "+
					"D.compose(snd(snd(overlap_image(Θ, c), 0)), Θ.map(k))",
				By(
					zero,
					pulled,
					samePull,
					cech_complex.OverlapPullIff.At(D, images, p, pullback, imageC, arg.TermAs[N]("Θ.map(k)")),
					cech_complex.OverlapPullIff.At(D, images, p, pullback, imageCPrime, kPrime)))
			e, ePrime := arg.TermAs[M]("«composite»(c)"), arg.TermAs[M]("«composite»(c')")
			sameComposite := arg.Have(
				"Θ of the composite of c after Θ(k) is Θ of the composite of c' after k'",
				"D.compose(Θ.map(«composite»(c)), Θ.map(k)) = D.compose(Θ.map(«composite»(c')), k')",
				By(
					firstEntries,
					GroupPremises(tuples[0], imageOfK, pulledComposite.At(c, arg.TermAs[N]("Θ.map(k)"))),
					GroupPremises(tuples[1], kPrimeMorphism, kPrimeTarget, pulledComposite.At(cPrime, kPrime))))
			composed := GroupPremises(tuples[0], composites.At(c))
			composedPrime := GroupPremises(tuples[1], composites.At(cPrime))
			legsMeet := arg.Have(
				"Θ(k) and k' are legs from one object along which Θ of the composites of c and c' agree",
				"D.source(Θ.map(k)) = D.source(k') ∧ "+
					"D.target(Θ.map(k)) = Θ.obj(C.source(«composite»(c))) ∧ "+
					"D.target(k') = Θ.obj(C.source(«composite»(c'))) ∧ "+
					"D.compose(Θ.map(«composite»(c)), Θ.map(k)) = D.compose(Θ.map(«composite»(c')), k')",
				By(
					kPrimeSource,
					imageOfK,
					imageOfC,
					imageOfCPrime,
					kPrimeTarget,
					composed,
					composedPrime,
					sameComposite))
			m, mPrime, lifted := arg.Obtain2As[M, M](
				"Θ(k) and k' lift together to legs m and m' from one object into the objects of c and c'",
				"∃m m':M. "+
					"    m ∈ C.morphisms ∧ "+
					"    m' ∈ C.morphisms ∧ "+
					"    C.source(m) = C.source(m') ∧ "+
					"    C.target(m) = overlap_source(C, c) ∧ "+
					"    C.target(m') = overlap_source(C, c') ∧ "+
					"    Θ.map(m) = Θ.map(k) ∧ "+
					"    Θ.map(m') = k'",
				By(
					Normalized,
					functorial,
					assumptions[2],
					composed,
					composedPrime,
					imageOfK,
					kPrimeMorphism,
					legsMeet,
					liftedLegs.At(C, D, Θ, U, e, ePrime, arg.TermAs[N]("Θ.map(k)"), kPrime)))
			pullbacks := arg.Have(
				"c pulled back along m and c' along m' are tuples of S over that object",
				"overlap_pull(C, c, m) ∈ overlap_tuples(C, S, p) ∧ "+
					"overlap_source(C, overlap_pull(C, c, m)) = C.source(m) ∧ "+
					"overlap_pull(C, c', m') ∈ overlap_tuples(C, S, p) ∧ "+
					"overlap_source(C, overlap_pull(C, c', m')) = C.source(m')",
				By(
					sourceCategory,
					morphisms,
					tuples[0],
					tuples[1],
					lifted,
					cech_complex.OverlapPullTuple.At(C, S, p, c, m),
					cech_complex.OverlapPullTuple.At(C, S, p, cPrime, mPrime)))
			oneImage := arg.Have(
				"with one image, the given tuple of D",
				"overlap_image(Θ, overlap_pull(C, c, m)) = overlap_image(Θ, overlap_pull(C, c', m'))",
				By(
					functorial,
					tuples[0],
					tuples[1],
					lifted,
					samePull,
					cech_complex.OverlapImagePull.At(C, D, Θ, S, p, c, m),
					cech_complex.OverlapImagePull.At(C, D, Θ, S, p, cPrime, mPrime)))
			samePullbacks := arg.Have(
				"so the two pullbacks are one, Θ being faithful and one-to-one on S",
				"overlap_pull(C, c, m) = overlap_pull(C, c', m')",
				By(
					assumptions[1],
					assumptions[4],
					pullbacks,
					lifted,
					oneImage,
					OverlapImageInjective.At(
						C,
						D,
						Θ,
						S,
						p,
						arg.TermAs[overlapTuple]("overlap_pull(C, c, m)"),
						arg.TermAs[overlapTuple]("overlap_pull(C, c', m')"))))
			sameFactors := arg.Have(
				"and K decomposes it once: c' is c and m' is m",
				"c' = c ∧ m' = m",
				By(
					assumptions[5],
					samePullbacks,
					pullbacks,
					lifted,
					inK,
					inKPrime,
					cech_complex.OverlapDecompositionDef.At(C, S, p, K)))
			arg.Show(
				"hence k', the image of m', is the image of m, which is the image of k",
				By(sameFactors, lifted))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			C *Expr[CategoryOps[A, M]],
			D *Expr[CategoryOps[B, N]],
			Θ *Expr[FunctorOps[A, M, B, N]],
			U *Expr[A],
			S *Expr[Set[M]],
			p *Expr[Nat],
			K *Expr[Set[overlapTuple]],
			given Fact,
		) {
			assumptions := arg.Conjuncts(
				given,
				"Θ is a functor",
				"Θ is faithful",
				"Θ lifts tuples over U",
				"S is a family of morphisms into U",
				"Θ is one-to-one on S",
				"K decomposes the tuples of S of degree p")
			functorial, members, decomposition := assumptions[0], assumptions[3], assumptions[5]
			ends := category.FunctorMapEnds.Read(functorial).AsFact()
			images := arg.TermAs[Set[N]]("image(Θ.map, S)")
			imagesOfK := arg.TermAs[Set[imageTuple]]("image(overlap_image(Θ), K)")
			morphisms := arg.Have(
				"S consists of morphisms",
				"S ⊆ C.morphisms",
				By(members, set_basic.SubsetDef))
			inTuples := arg.Have(
				"K consists of tuples of S",
				"K ⊆ overlap_tuples(C, S, p)",
				By(decomposition, cech_complex.OverlapDecompositionDef.At(C, S, p, K)))
			imagesOf := arg.Have(
				"the image of a tuple of S is a tuple of the image family over the image of its object",
				Statement{
					Binders: "∀t:prod(num, num → prod(M, M)).",
					Hypotheses: []string{
						"t ∈ overlap_tuples(C, S, p)",
					},
					Conclusion: "overlap_image(Θ, t) ∈ overlap_tuples(D, image(Θ.map, S), p) ∧ " +
						"overlap_source(D, overlap_image(Θ, t)) = Θ.obj(overlap_source(C, t))",
				},
				By(functorial, morphisms, At(cech_complex.FunctorOverlapTuples, C, D, Θ, S, p)))
			withinTuples := arg.Have(
				"so the images of the tuples of K are tuples of the image family",
				"image(overlap_image(Θ), K) ⊆ overlap_tuples(D, image(Θ.map, S), p)",
				Simp(Fwd(set_image.ImageSubsetIff)),
				By(inTuples, set_basic.SubsetDef, imagesOf))
			factors := arg.Have(
				"every tuple of the image family factors through the image of K, once",
				Statement{
					Binders: "∀y:prod(num, num → prod(N, N)).",
					Hypotheses: []string{
						"y ∈ overlap_tuples(D, image(Θ.map, S), p)",
					},
					Conclusion: "∃c:prod(num, num → prod(N, N)). ∃k:N. " +
						"    c ∈ image(overlap_image(Θ), K) ∧ " +
						"    k ∈ D.morphisms ∧ " +
						"    D.source(k) = overlap_source(D, y) ∧ " +
						"    D.target(k) = overlap_source(D, c) ∧ " +
						"    y = overlap_pull(D, c, k) ∧ " +
						"    (∀c':prod(num, num → prod(N, N)). ∀k':N. " +
						"        c' ∈ image(overlap_image(Θ), K) ∧ " +
						"        k' ∈ D.morphisms ∧ " +
						"        D.source(k') = overlap_source(D, y) ∧ " +
						"        D.target(k') = overlap_source(D, c') ∧ " +
						"        y = overlap_pull(D, c', k') ⇒ " +
						"        c' = c ∧ k' = k)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[imageTuple]("y")
					tuple := b.Assume()
					w, lifted := b.ObtainAs[overlapTuple](
						"y lifts to a tuple w of S",
						"∃w:prod(num, num → prod(M, M)). w ∈ overlap_tuples(C, S, p) ∧ overlap_image(Θ, w) = y",
						By(assumptions[2], members, tuple, imageTuplesLift.At(C, D, Θ, U, S, p, y)))
					liftedParts := b.Conjuncts(
						lifted,
						"w is a tuple of S",
						"whose image is y")
					c, k, factorization := b.Obtain2As[overlapTuple, M](
						"w factors through a tuple c of K by a morphism k",
						"∃c:prod(num, num → prod(M, M)). ∃k:M. "+
							"    c ∈ K ∧ "+
							"    k ∈ C.morphisms ∧ "+
							"    C.source(k) = overlap_source(C, w) ∧ "+
							"    C.target(k) = overlap_source(C, c) ∧ "+
							"    w = overlap_pull(C, c, k)",
						By(decomposition, liftedParts[0], cech_complex.OverlapDecompositionDef.At(C, S, p, K)))
					factor := b.Conjuncts(
						factorization,
						"c is a tuple of K",
						"k is a morphism",
						"from the object of w",
						"to the object of c",
						"and w is c pulled back along k")
					tupleC := b.Have(
						"c is a tuple of S",
						"c ∈ overlap_tuples(C, S, p)",
						BySets(factor[0], inTuples))
					imageOfK := b.Have(
						"so the image of k is a morphism from the object of y to that of the image of c",
						"Θ.map(k) ∈ D.morphisms ∧ "+
							"D.source(Θ.map(k)) = overlap_source(D, y) ∧ "+
							"D.target(Θ.map(k)) = overlap_source(D, overlap_image(Θ, c))",
						By(
							factor[1],
							factor[2],
							factor[3],
							liftedParts[1],
							ends.At(k),
							GroupPremises(liftedParts[0], imagesOf.At(w)),
							GroupPremises(tupleC, imagesOf.At(c))))
					pulled := b.Have(
						"along which y is the image of c pulled back",
						"y = overlap_pull(D, overlap_image(Θ, c), Θ.map(k))",
						By(
							functorial,
							tupleC,
							factor[1],
							factor[3],
							factor[4],
							liftedParts[1],
							cech_complex.OverlapImagePull.At(C, D, Θ, S, p, c, k)))
					inImage := b.Have(
						"the image of c is in the image of K",
						"overlap_image(Θ, c) ∈ image(overlap_image(Θ), K)",
						BySets(factor[0]))
					unique := b.Have(
						"and any other factorization of y through the image of K is this one",
						Statement{
							Binders: "∀c':prod(num, num → prod(N, N)). ∀k':N.",
							Hypotheses: []string{
								"c' ∈ image(overlap_image(Θ), K)",
								"k' ∈ D.morphisms",
								"D.source(k') = overlap_source(D, y)",
								"D.target(k') = overlap_source(D, c')",
								"y = overlap_pull(D, c', k')",
							},
							Conclusion: "c' = overlap_image(Θ, c) ∧ k' = Θ.map(k)",
						},
						Derive(func(d *Argument) {
							cOther := d.FixAs[imageTuple]("c'")
							kOther := d.FixAs[N]("k'")
							other := d.Conjuncts(
								d.Assume(),
								"c' is in the image of K",
								"k' is a morphism",
								"from the object of y",
								"to the object of c'",
								"along which y is c' pulled back")
							dOther, preimage := d.ObtainAs[overlapTuple](
								"c' is the image of a tuple d of K",
								"∃d:prod(num, num → prod(M, M)). c' = overlap_image(Θ, d) ∧ d ∈ K",
								By(
									other[0],
									set_basic.InImage.At(d.TermAs[Fun[overlapTuple, imageTuple]]("overlap_image(Θ)"), K, cOther)))
							parts := d.Conjuncts(
								preimage,
								"c' is the image of d",
								"d is a tuple of K")
							d.Do(parts[0].Rw())
							guards := d.Have(
								"k' starts where the image of k does, and pulls the "+
									"image of d back to the pullback of the image of c",
								"D.source(k') = D.source(Θ.map(k)) ∧ "+
									"overlap_pull(D, overlap_image(Θ, d), k') = overlap_pull(D, overlap_image(Θ, c), Θ.map(k))",
								By(Normalized, other[2], imageOfK, other[4], pulled))
							d.Show(
								"two factorizations through the image of K, the first a lifted one, are one",
								By(
									given,
									factor[0],
									parts[1],
									factor[1],
									factor[3],
									other[1],
									other[3],
									guards,
									At(factorizationUnique, C, D, Θ, U, S, p, K, c, dOther, k, kOther)))
						}))
					b.Take(b.TermAs[imageTuple]("overlap_image(Θ, c)"))
					b.Take(b.TermAs[N]("Θ.map(k)"))
					b.Show(
						"the image of c and the image of k",
						By(inImage, imageOfK, pulled, unique))
				}))
			arg.Show(
				"the image of K decomposes the tuples of the image family",
				By(withinTuples, factors, cech_complex.OverlapDecompositionDef.At(D, images, p, imagesOfK)))
		})
	}),
})}
