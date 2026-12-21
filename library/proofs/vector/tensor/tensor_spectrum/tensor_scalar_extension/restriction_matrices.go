package tensor_scalar_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// RestrictionMatrices — a restriction between two tensors over a commutative ring is witnessed by
// simultaneous matrices: one matrix at each site, with entries in the ring, whose weights carry the
// coefficients of the source to those of the target. By induction along the restriction: the delta
// matrices carry the source to itself, and each local map composes its matrix into the matrices at
// its site.
var RestrictionMatrices = restrictionMatricesThm{family.Add(registry.ProofEntry{
	Name: "RestrictionMatrices",
	Key:  "prop_d0ee3c4f5f8fdfcc",
	Build: family.Sections(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{"site_restriction(R, J, T, U)"},
		Conclusion: "«MatrixWitness»(R, J, T, U)",
		Abbrev: Abbrev{
			{Name: "MatrixWitness", Text: "λR:ring_ops(A). " +
				"λJ:set(B). " +
				"λX Y:site_tensor(A, B). " +
				"∃M:(B → (num → num) → (num → num) → A). " +
				"    (∀t:B. ∀v u:(num → num). M(t, v, u) ∈ R.carrier) ∧ " +
				"    (∀y:(B → num → num). y ∈ «Words»(J, X.labels) ⇒ X.coeff(y) = «MatrixCoeff»(R, J, Y, M, y))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		identity := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B).",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
			},
			Conclusion: "«MatrixWitness»(R, J, T, T)",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T *Expr[SiteTensor[A, B]],
			onT Fact,
		) {
			ringOps := a.TermAs[RingOps[A]]("R")
			D, DDef := a.LetAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]](
				"D", "λs:B. λv:(num → num). λu:(num → num). COND(v = u, R.one, R.zero)")
			a.Show(
				"the delta matrices carry T to itself",
				Witness(D),
				SplitConj(
					Case(
						"the delta entries are one or zero, which lie in R",
						By(R, DDef, comm_ring.OneIn.At(ringOps), comm_ring.ZeroIn.At(ringOps))),
					Case(
						"the delta weight picks out the word itself",
						Derive(func(b *Argument) {
							y := b.FixAs[Fun2[B, Nat, Nat]]("y")
							yWord := b.Assume()
							coefficients := b.Have(
								"the coefficients of T lie in R",
								"∀z:(B → num → num). T.coeff(z) ∈ R.carrier",
								By(
									R,
									onT,
									At(site_tensor.OnCoeffIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ringOps, J, T)))
							padded := b.Have(
								"every word of T is the padding word off J",
								"∀z:(B → num → num). z ∈ «Words»(J, T.labels) ⇒ ∀s:B. s ∉ J ⇒ z(s) = λk:num. 0",
								By(onT, site_tensor.WordsOfFormat.At(ringOps, J, T)))
							delta := b.Have(
								"the delta weight of two words of T is the delta of the words",
								Statement{
									Binders: "∀z:(B → num → num).",
									Hypotheses: []string{
										"z ∈ «Words»(J, T.labels)",
									},
									Conclusion: "«Weight»(R, J, D, y, z) = COND(y = z, R.one, R.zero)",
								},
								Derive(func(c *Argument) {
									z := c.FixAs[Fun2[B, Nat, Nat]]("z")
									zWord := c.Assume()
									agreeOff := c.Have(
										"y and z agree off J",
										"∀s:B. s ∉ J ⇒ y(s) = z(s)",
										By(padded.At(y), padded.At(z), yWord, zWord))
									c.Show(
										"a product of sitewise deltas is the delta of the words",
										DDef.Rw(),
										By(
											R,
											onT,
											site_tensor.OnFinite.At(ringOps, J, T),
											agreeOff,
											comm_ring.SitewiseDeltaProduct.At(ringOps, J, y, z)))
								}))
							F, FDef := b.LetAs[Fun[Fun2[B, Nat, Nat], A]](
								"F", "λz:(B → num → num). R.mul(«Weight»(R, J, D, y, z), T.coeff(z))")
							picks := b.Have(
								"each term is the coefficient at y, or zero",
								"∀z:(B → num → num). z ∈ «Words»(J, T.labels) ⇒ F(z) = COND(y = z, T.coeff(z), R.zero)",
								Derive(func(c *Argument) {
									z := c.FixAs[Fun2[B, Nat, Nat]]("z")
									zWord := c.Assume()
									c.Show(
										"one times a coefficient is the coefficient, and zero times it is zero",
										By(
											FDef,
											zWord,
											delta.At(z),
											coefficients.At(z),
											At(comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(R)), c.TermAs[A]("T.coeff(z)")),
											At(comm_ring.MulLeftZeroOn.Inst[A](), ringOps)))
								}))
							inR := b.Have(
								"every term lies in R",
								"∀z:(B → num → num). z ∈ «Words»(J, T.labels) ⇒ F(z) ∈ R.carrier",
								By(picks, coefficients, R, comm_ring.ZeroIn.At(ringOps)))
							vanish := b.Have(
								"every term away from y vanishes",
								"∀z:(B → num → num). z ∈ «Words»(J, T.labels) ∧ z ≠ y ⇒ F(z) = R.zero",
								By(picks))
							b.Show(
								"so the sum over the words is the coefficient at y",
								By(
									yWord,
									onT,
									site_tensor.WordsOfFormat.At(ringOps, J, T),
									picks.At(y),
									inR,
									vanish,
									At(
										finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(R)),
										b.TermAs[Set[Fun2[B, Nat, Nat]]]("«Words»(J, T.labels)"),
										y,
										F)))
						}))))
		})
		// Compose a local matrix into the witness: when matrices P carry U to T, P with the matrix M of a
		// local map at s composed in at s carries U to the map of T.
		composeLocalMatrix := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J:set(B). " +
				"∀s:B. " +
				"∀L:set(num → num). " +
				"∀M:((num → num) → (num → num) → A). " +
				"∀T U:site_tensor(A, B). " +
				"∀P:(B → (num → num) → (num → num) → A).",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"site_tensor_on(R, J, U)",
				"s ∈ J",
				"∀v u:(num → num). M(v, u) ∈ R.carrier",
				"∀t:B. ∀v u:(num → num). P(t, v, u) ∈ R.carrier",
				"∀y:(B → num → num). y ∈ «Words»(J, T.labels) ⇒ T.coeff(y) = «MatrixCoeff»(R, J, U, P, y)",
			},
			Conclusion: "«MatrixWitness»(R, J, site_map(R, s, L, M, T), U)",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			s *Expr[B],
			L *Expr[Set[Fun[Nat, Nat]]],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			T, U *Expr[SiteTensor[A, B]],
			P *Expr[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]],
			onT, onU, active, inRM, inRP, carries Fact,
		) {
			ringOps := a.TermAs[RingOps[A]]("R")
			add := a.TermAs[Op[A]]("R.add")
			zero := a.TermAs[A]("R.zero")
			labelsAtS := a.TermAs[Set[Fun[Nat, Nat]]]("T.labels(s)")
			wordsOfU := a.TermAs[Set[Fun2[B, Nat, Nat]]]("«Words»(J, U.labels)")
			finiteJ := a.Have(
				"J is finite",
				"finite(J)",
				By(onT, site_tensor.OnFinite.At(ringOps, J, T)))
			finiteLabels := a.Have(
				"T has finitely many labels at s",
				"finite(T.labels(s))",
				By(onT, site_tensor.OnLabelsFinite.At(ringOps, J, T, s)))
			isRing := a.Have(
				"R is a ring",
				"ring_on(R)",
				By(R, comm_ring.RingOn.At(ringOps)))
			uCoefficients := a.Have(
				"the coefficients of U lie in R",
				"∀z:(B → num → num). U.coeff(z) ∈ R.carrier",
				By(
					R,
					onU,
					At(site_tensor.OnCoeffIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ringOps, J, U)))
			composedIn := a.Have(
				"each composed entry at s is a finite sum in R",
				"∀v w:(num → num). "+
					"    module_sum(R.add, R.zero, T.labels(s), λr:(num → num). M(v, r) * P(s, r, w)) ∈ R.carrier",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("v")
					b.FixAs[Fun[Nat, Nat]]("w")
					terms := b.Have(
						"each term lies in R",
						"∀r:(num → num). R.mul(M(v, r), P(s, r, w)) ∈ R.carrier",
						By(R, inRM, inRP, At(comm_ring.MulIn.Inst[A](), ringOps)))
					b.Show(
						"a finite sum of elements of R lies in R",
						By(
							finiteLabels,
							terms,
							At(
								finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(R)),
								labelsAtS,
								b.TermAs[Fun[Fun[Nat, Nat], A]]("λr:(num → num). R.mul(M(v, r), P(s, r, w))"))))
				}))
			N, NDef := a.LetAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]](
				"N",
				"λt:B. λv:(num → num). λu:(num → num). "+
					"    COND(t = s, "+
					"        module_sum(R.add, R.zero, T.labels(s), λr:(num → num). R.mul(M(v, r), P(s, r, u))), "+
					"        P(t, v, u))")
			NIn := a.Have(
				"the entries of N lie in R",
				"∀t:B. ∀v u:(num → num). N(t, v, u) ∈ R.carrier",
				By(NDef, composedIn, inRP))
			carried := a.Have(
				"N carries the coefficients of U to those of the mapped tensor",
				Statement{
					Binders:    "∀y:(B → num → num).",
					Hypotheses: []string{"y ∈ «Words»(J, site_map(R, s, L, M, T).labels)"},
					Conclusion: "site_map(R, s, L, M, T).coeff(y) = «MatrixCoeff»(R, J, U, N, y)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[B, Nat, Nat]]("y")
					yWord := b.Assume()
					mapParts := b.Conjuncts(
						GroupPremises(
							onT, active, yWord, tensor_restriction.SiteMapCoefficient.At(ringOps, J, T, s, L, M, y)),
						"the coefficient formula of the map",
						"the replaced words are words of T")
					_, scaleDef := b.LetAs[Fun[Fun[Nat, Nat], A]]("scale", "λu:(num → num). M(y(s), u)")
					_, entryDef := b.LetAs[Fun2[Fun[Nat, Nat], Fun2[B, Nat, Nat], A]](
						"entry", "λu:(num → num). λz:(B → num → num). P(s, u, z(s))")
					_, tailDef := b.LetAs[Fun[Fun2[B, Nat, Nat], A]](
						"tail",
						"λz:(B → num → num). "+
							"    R.mul(module_sum(R.mul, R.one, delete(J, s), λt:B. P(t, y(t), z(t))), U.coeff(z))")
					scaleIn := b.Have(
						"the scales lie in R",
						"∀u:(num → num). scale(u) ∈ R.carrier",
						By(scaleDef, inRM))
					entryIn := b.Have(
						"the entries lie in R",
						"∀u:(num → num). ∀z:(B → num → num). entry(u, z) ∈ R.carrier",
						By(entryDef, inRP))
					restWeight := b.Have(
						"the weight of P over the other sites lies in R",
						"∀z:(B → num → num). «Weight»(R, delete(J, s), P, y, z) ∈ R.carrier",
						Derive(func(c *Argument) {
							c.FixAs[Fun2[B, Nat, Nat]]("z")
							c.Show(
								"a finite product of elements of R lies in R",
								By(
									finiteJ,
									finite_set.FiniteDelete.At(J, s),
									inRP,
									At(
										finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(R)),
										c.TermAs[Set[B]]("delete(J, s)"),
										c.TermAs[Fun[B, A]]("λt:B. P(t, y(t), z(t))"))))
						}))
					tailIn := b.Have(
						"the tails lie in R",
						"∀z:(B → num → num). tail(z) ∈ R.carrier",
						By(tailDef, restWeight, uCoefficients, R, At(comm_ring.MulIn.Inst[A](), ringOps)))
					replacedWeight := b.Have(
						"replacing the label at s splits the weight into the entry at s and the weight elsewhere",
						"∀u:(num → num). ∀z:(B → num → num). "+
							"    «Weight»(R, J, P, «updated»(y, s, u), z) = entry(u, z) * «Weight»(R, delete(J, s), P, y, z)",
						Derive(func(c *Argument) {
							c.FixAs[Fun[Nat, Nat]]("u")
							c.FixAs[Fun2[B, Nat, Nat]]("z")
							split := c.Have(
								"the weight over J is the factor at s times the weight over the other sites",
								"«Weight»(R, J, P, «updated»(y, s, u), z) = "+
									"P(s, u, z(s)) * «Weight»(R, delete(J, s), P, «updated»(y, s, u), z)",
								By(
									R,
									finiteJ,
									active,
									inRP,
									At(
										finite_sum.ModuleSumDelete.Read(comm_ring.MulMonoidOn.Read(R)),
										J,
										s,
										c.TermAs[Fun[B, A]]("λt:B. P(t, «updated»(y, s, u, t), z(t))"))))
							c.Show(
								"off s the replaced word is y, so the weight is the entry times the weight of y elsewhere",
								By(
									entryDef,
									split,
									set_basic.InDelete,
									finite_sum.ModuleSumCongruence.At(
										c.TermAs[Op[A]]("R.mul"),
										c.TermAs[A]("R.one"),
										c.TermAs[Set[B]]("delete(J, s)"),
										c.TermAs[Fun[B, A]]("λt:B. P(t, «updated»(y, s, u, t), z(t))"),
										c.TermAs[Fun[B, A]]("λt:B. P(t, y(t), z(t))"))))
						}))
					products := b.Have(
						"each term of the matrix coefficient at a replaced word is entry times tail",
						"∀u:(num → num). ∀z:(B → num → num). "+
							"    «Weight»(R, J, P, «updated»(y, s, u), z) * U.coeff(z) = entry(u, z) * tail(z)",
						Derive(func(c *Argument) {
							u := c.FixAs[Fun[Nat, Nat]]("u")
							z := c.FixAs[Fun2[B, Nat, Nat]]("z")
							c.Show(
								"regroup the product",
								By(
									Normalized,
									tailDef,
									isRing,
									replacedWeight.At(u, z),
									entryIn.At(u, z),
									uCoefficients.At(z),
									restWeight.At(z),
									ring.MulAssocOn.At(
										ringOps,
										c.TermAs[A]("entry(u, z)"),
										c.TermAs[A]("«Weight»(R, delete(J, s), P, y, z)"),
										c.TermAs[A]("U.coeff(z)"))))
						}))
					replaced := b.Have(
						"at a label of T at s, the coefficient at the replaced word is a sum of entry times tail",
						Statement{
							Binders: "∀u:(num → num).",
							Hypotheses: []string{
								"u ∈ T.labels(s)",
							},
							Conclusion: "T.coeff(«updated»(y, s, u)) = " +
								"module_sum(R.add, R.zero, «Words»(J, U.labels), λz:(B → num → num). entry(u, z) * tail(z))",
						},
						Derive(func(c *Argument) {
							u := c.FixAs[Fun[Nat, Nat]]("u")
							label := c.Assume()
							replacedWord := c.TermAs[Fun2[B, Nat, Nat]]("«updated»(y, s, u)")
							viaP := c.Have(
								"so P carries U to its coefficient",
								"T.coeff(«updated»(y, s, u)) = «MatrixCoeff»(R, J, U, P, «updated»(y, s, u))",
								By(mapParts[1], label, carries.At(replacedWord)))
							c.Show(
								"which is the sum of entry times tail",
								By(
									viaP,
									products.At(u),
									finite_sum.ModuleSumCongruence.At(
										add,
										zero,
										wordsOfU,
										c.TermAs[Fun[Fun2[B, Nat, Nat], A]](
											"λz:(B → num → num). R.mul(«Weight»(R, J, P, «updated»(y, s, u), z), U.coeff(z))"),
										c.TermAs[Fun[Fun2[B, Nat, Nat], A]]("λz:(B → num → num). R.mul(entry(u, z), tail(z))"))))
						}))
					inner := b.Have(
						"expanding each coefficient of T in the formula of the map",
						"module_sum(R.add, "+
							"    R.zero, "+
							"    T.labels(s), "+
							"    λu:(num → num). M(y(s), u) * T.coeff(«updated»(y, s, u))) = "+
							"module_sum(R.add, "+
							"    R.zero, "+
							"    T.labels(s), "+
							"    λu:(num → num). "+
							"        scale(u) * "+
							"        module_sum(R.add, "+
							"            R.zero, "+
							"            «Words»(J, U.labels), "+
							"            λz:(B → num → num). entry(u, z) * tail(z)))",
						By(
							scaleDef,
							replaced,
							finite_sum.ModuleSumCongruence.At(
								add,
								zero,
								labelsAtS,
								b.TermAs[Fun[Fun[Nat, Nat], A]](
									"λu:(num → num). R.mul(M(y(s), u), T.coeff(«updated»(y, s, u)))"),
								b.TermAs[Fun[Fun[Nat, Nat], A]](
									"λu:(num → num). "+
										"    R.mul(scale(u), "+
										"        module_sum(R.add, "+
										"            R.zero, "+
										"            «Words»(J, U.labels), "+
										"            λz:(B → num → num). R.mul(entry(u, z), tail(z))))"))))
					expanded := b.Have(
						"so the coefficient of the map at y is that double sum",
						"site_map(R, s, L, M, T).coeff(y) = "+
							"module_sum(R.add, "+
							"    R.zero, "+
							"    T.labels(s), "+
							"    λu:(num → num). "+
							"        scale(u) * "+
							"        module_sum(R.add, "+
							"            R.zero, "+
							"            «Words»(J, U.labels), "+
							"            λz:(B → num → num). entry(u, z) * tail(z)))",
						By(mapParts[0], inner, scaleDef))
					swapped := b.Have(
						"interchange the two finite sums",
						"module_sum(R.add, "+
							"    R.zero, "+
							"    T.labels(s), "+
							"    λu:(num → num). "+
							"        scale(u) * "+
							"        module_sum(R.add, "+
							"            R.zero, "+
							"            «Words»(J, U.labels), "+
							"            λz:(B → num → num). entry(u, z) * tail(z))) = "+
							"module_sum(R.add, "+
							"    R.zero, "+
							"    «Words»(J, U.labels), "+
							"    λz:(B → num → num). "+
							"        module_sum(R.add, R.zero, T.labels(s), λu:(num → num). scale(u) * entry(u, z)) * tail(z))",
						By(
							R,
							finiteLabels,
							onU,
							site_tensor.WordsOfFormat.At(ringOps, J, U),
							scaleIn,
							entryIn,
							tailIn,
							comm_ring.ConvolutionInterchange.At(
								ringOps,
								labelsAtS,
								wordsOfU,
								b.TermAs[Fun[Fun[Nat, Nat], A]]("scale"),
								b.TermAs[Fun2[Fun[Nat, Nat], Fun2[B, Nat, Nat], A]]("entry"),
								b.TermAs[Fun[Fun2[B, Nat, Nat], A]]("tail"))))
					composed := b.Have(
						"the inner sum is the composed entry of N at s",
						"∀z:(B → num → num). "+
							"    N(s, y(s), z(s)) = "+
							"    module_sum(R.add, R.zero, T.labels(s), λu:(num → num). scale(u) * entry(u, z))",
						Derive(func(c *Argument) {
							c.FixAs[Fun2[B, Nat, Nat]]("z")
							c.Show(
								"at s, N is the composed sum, which is the sum of scale times entry",
								By(
									NDef,
									scaleDef,
									entryDef,
									finite_sum.ModuleSumCongruence.At(
										add,
										zero,
										labelsAtS,
										c.TermAs[Fun[Fun[Nat, Nat], A]]("λu:(num → num). R.mul(M(y(s), u), P(s, u, z(s)))"),
										c.TermAs[Fun[Fun[Nat, Nat], A]]("λu:(num → num). R.mul(scale(u), entry(u, z))"))))
						}))
					weightN := b.Have(
						"the weight of N splits off its composed entry at s",
						"∀z:(B → num → num). "+
							"    «Weight»(R, J, N, y, z) = N(s, y(s), z(s)) * «Weight»(R, delete(J, s), P, y, z)",
						Derive(func(c *Argument) {
							c.FixAs[Fun2[B, Nat, Nat]]("z")
							others := c.Have(
								"off s, N is P",
								"«Weight»(R, delete(J, s), N, y, z) = «Weight»(R, delete(J, s), P, y, z)",
								By(
									NDef,
									set_basic.InDelete,
									finite_sum.ModuleSumCongruence.At(
										c.TermAs[Op[A]]("R.mul"),
										c.TermAs[A]("R.one"),
										c.TermAs[Set[B]]("delete(J, s)"),
										c.TermAs[Fun[B, A]]("λt:B. N(t, y(t), z(t))"),
										c.TermAs[Fun[B, A]]("λt:B. P(t, y(t), z(t))"))))
							c.Show(
								"split off the factor at s",
								By(
									R,
									finiteJ,
									active,
									NIn,
									others,
									At(
										finite_sum.ModuleSumDelete.Read(comm_ring.MulMonoidOn.Read(R)),
										J,
										s,
										c.TermAs[Fun[B, A]]("λt:B. N(t, y(t), z(t))"))))
						}))
					termsN := b.Have(
						"so each term of the matrix coefficient of N is the inner sum times the tail",
						"∀z:(B → num → num). "+
							"    «Weight»(R, J, N, y, z) * U.coeff(z) = "+
							"    module_sum(R.add, R.zero, T.labels(s), λu:(num → num). scale(u) * entry(u, z)) * tail(z)",
						Derive(func(c *Argument) {
							z := c.FixAs[Fun2[B, Nat, Nat]]("z")
							c.Show(
								"regroup the product",
								By(
									Normalized,
									isRing,
									tailDef,
									weightN.At(z),
									composed.At(z),
									NIn.At(s, c.TermAs[Fun[Nat, Nat]]("y(s)"), c.TermAs[Fun[Nat, Nat]]("z(s)")),
									restWeight.At(z),
									uCoefficients.At(z),
									ring.MulAssocOn.At(
										ringOps,
										c.TermAs[A]("N(s, y(s), z(s))"),
										c.TermAs[A]("«Weight»(R, delete(J, s), P, y, z)"),
										c.TermAs[A]("U.coeff(z)"))))
						}))
					b.Show(
						"chain the expansion and the interchange, whose double sum is the matrix coefficient of N",
						By(
							expanded,
							swapped,
							termsN,
							finite_sum.ModuleSumCongruence.At(
								add,
								zero,
								wordsOfU,
								b.TermAs[Fun[Fun2[B, Nat, Nat], A]](
									"λz:(B → num → num). R.mul(«Weight»(R, J, N, y, z), U.coeff(z))"),
								b.TermAs[Fun[Fun2[B, Nat, Nat], A]](
									"λz:(B → num → num). "+
										"    R.mul(module_sum(R.add, R.zero, T.labels(s), λu:(num → num). R.mul(scale(u), entry(u, z))), "+
										"        tail(z))"))))
				}))
			a.Show(
				"N carries U to the mapped tensor",
				Witness(N),
				By(NIn, carried))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, U *Expr[SiteTensor[A, B]],
			restriction Fact,
		) {
			ringOps := a.TermAs[RingOps[A]]("R")
			onU := a.Have(
				"the source tensor is on the given sites",
				"site_tensor_on(R, J, U)",
				By(restriction, site_tensor.SiteRestrictionDef.At(ringOps, J, T, U)))
			a.Show(
				"by induction along the restriction of T to U",
				ByInduction(
					site_tensor.RestrictionInduction.At(
						ringOps,
						J,
						a.TermAs[Set[SiteTensor[A, B]]]("λX:site_tensor(A, B). «MatrixWitness»(R, J, X, U)"),
						T,
						U),
					R,
					restriction,
					Case(
						"a local map composes its matrix into the matrices that carry U to the tensor it maps",
						Derive(func(b *Argument) {
							X := b.FixAs[SiteTensor[A, B]]("X")
							s := b.FixAs[B]("s")
							L := b.FixAs[Set[Fun[Nat, Nat]]]("L")
							M := b.FixAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("M")
							premises := b.Conjuncts(
								b.Assume(),
								"X lies on the sites",
								"s is a site of J",
								"L is finite",
								"M has its entries in R",
								"matrices carry U to X")
							P, carries := b.UnpackAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]](premises[4], "P")
							b.Show(
								"compose M into P at s",
								By(
									R,
									premises[0],
									premises[1],
									premises[3],
									onU,
									carries,
									At(composeLocalMatrix, ringOps, J, s, L, M, X, U, P)))
						})),
					Case(
						"at U the delta matrices carry U to itself",
						By(R, onU, At(identity, ringOps, J, U)))))
		})
	}),
})}
