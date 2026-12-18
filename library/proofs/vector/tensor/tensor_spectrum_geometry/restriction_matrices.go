package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// RestrictionMatrices — a restriction between two tensors over a commutative ringOps
// is witnessed by simultaneous matrices: one matrix at each site, with entries in
// the ringOps, whose weights carry the coefficients of the source to those of the
// target. The identity is witnessed by delta matrices, and each one-site map of a
// restriction chain composes its matrix into the entries at its site.
var RestrictionMatrices = restrictionMatricesThm{family.Add(registry.ProofEntry{
	Name: "RestrictionMatrices",
	Key:  "prop_d0ee3c4f5f8fdfcc",
	Build: family.Sections(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{"site_restriction(R, J, T, U)"},
		Conclusion: "«MatrixWitness»(R, J, T, U)",
		Abbrev: Abbrev{
			{Name: "ReplaceLabel", Text: "λs:B. λu:(num → num). λy:(B → num → num). λt:B. " +
				"    COND(t = s, u, y(t))"},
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
						By(R, DDef, At(comm_ring.OneIn.Inst[A](), ringOps), At(comm_ring.ZeroIn.Inst[A](), ringOps))),
					Case(
						"the delta weight picks out the word itself",
						Derive(func(b *Argument) {
							y := b.FixAs[Fun2[B, Nat, Nat]]("y")
							yWord := b.Assume()
							finiteJ := b.Have(
								"J is finite",
								"finite(J)",
								By(onT, site_tensor.OnFinite.At(ringOps, J, T)))
							finiteWords := b.Have(
								"T has finitely many words",
								"finite(«Words»(J, T.labels))",
								By(onT, site_tensor.WordsOfFormat.At(ringOps, J, T)))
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
										By(R, finiteJ, agreeOff, comm_ring.SitewiseDeltaProduct.At(ringOps, J, y, z)))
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
							atY := b.Have(
								"at y the term is the coefficient of T",
								"F(y) = T.coeff(y)",
								By(yWord, picks.At(y)))
							inR := b.Have(
								"every term lies in R",
								"∀z:(B → num → num). z ∈ «Words»(J, T.labels) ⇒ F(z) ∈ R.carrier",
								By(picks, coefficients, R, At(comm_ring.ZeroIn.Inst[A](), ringOps)))
							vanish := b.Have(
								"every term away from y vanishes",
								"∀z:(B → num → num). z ∈ «Words»(J, T.labels) ∧ z ≠ y ⇒ F(z) = R.zero",
								By(picks))
							b.Show(
								"so the sum over the words is the coefficient at y",
								By(
									yWord,
									finiteWords,
									atY,
									inR,
									vanish,
									At(
										finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(R)),
										b.TermAs[Set[Fun2[B, Nat, Nat]]]("«Words»(J, T.labels)"),
										y,
										F)))
						}))))
		})
		mapCoefficient := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J:set(B). " +
				"∀s:B. " +
				"∀L:set(num → num). " +
				"∀M:((num → num) → (num → num) → A). " +
				"∀T:site_tensor(A, B). " +
				"∀y:(B → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"s ∈ J",
				"finite(L)",
				"∀v u:(num → num). M(v, u) ∈ R.carrier",
				"y ∈ «Words»(J, site_map(R, s, L, M, T).labels)",
			},
			Conclusion: "site_map(R, s, L, M, T).coeff(y) = " +
				"module_sum(R.add, " +
				"    R.zero, " +
				"    T.labels(s), " +
				"    λu:(num → num). M(y(s), u) * T.coeff(λt:B. «ReplaceLabel»(s, u, y, t))) ∧ " +
				"(∀u:(num → num). u ∈ T.labels(s) ⇒ (λt:B. «ReplaceLabel»(s, u, y, t)) ∈ «Words»(J, T.labels))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			s *Expr[B],
			L *Expr[Set[Fun[Nat, Nat]]],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			T *Expr[SiteTensor[A, B]],
			y *Arrow2[B, Nat, Nat],
			onT, active, finiteL, inR, yWord Fact,
		) {
			ringOps := a.TermAs[RingOps[A]]("R")
			mapped := a.TermAs[SiteTensor[A, B]]("site_map(R, s, L, M, T)")
			mappedOn := a.Have(
				"the mapped tensor is a tensor on J",
				"site_tensor_on(R, J, site_map(R, s, L, M, T))",
				By(R, onT, active, finiteL, inR, site_tensor.MapOn.At(ringOps, J, s, L, M, T)))
			labels := a.Have(
				"the mapped tensor has the labels L at s and those of T elsewhere",
				"∀t:B. site_map(R, s, L, M, T).labels(t) = COND(t = s, L, T.labels(t))",
				By(site_tensor.SiteMapDef.At(ringOps, s, L, M, T), site_tensor.SiteLabelsDef))
			picks := a.Have(
				"y picks a label of the mapped tensor at every site",
				"∀t:B. y(t) ∈ site_map(R, s, L, M, T).labels(t)",
				By(mappedOn, yWord, site_tensor.WordsOfFormat.At(ringOps, J, mapped)))
			labelsOfY := a.Have(
				"so y picks a label in L at s and a label of T elsewhere",
				"y(s) ∈ L ∧ (∀t:B. t ≠ s ⇒ y(t) ∈ T.labels(t))",
				By(labels, picks))
			padded := a.Have(
				"y is the padding word off J",
				"∀t:B. t ∉ J ⇒ y(t) = λk:num. 0",
				By(mappedOn, yWord, site_tensor.WordsOfFormat.At(ringOps, J, mapped)))
			a.Show(
				"read the coefficient of the map, and the replaced words",
				SplitConj(
					Case(
						"the coefficient of the map at y is the sum over the labels of T at s",
						Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteCoeffDef)),
						By(labelsOfY)),
					Case(
						"replacing the label of y at s by a label of T gives a word of T",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Nat]]("u")
							label := b.Assume()
							b.Show(
								"it picks labels of T at every site and is padded off J",
								Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
								BySets(Normalized, active, label, labelsOfY, padded))
						}))))
		})
		mapUpdate := ctx.Lemma(Statement{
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
				"finite(L)",
				"∀v u:(num → num). M(v, u) ∈ R.carrier",
				"∀t:B. ∀v u:(num → num). P(t, v, u) ∈ R.carrier",
				"∀y:(B → num → num). y ∈ «Words»(J, T.labels) ⇒ T.coeff(y) = «MatrixCoeff»(R, J, U, P, y)",
			},
			Conclusion: "site_tensor_on(R, J, site_map(R, s, L, M, T)) ∧ " +
				"«MatrixWitness»(R, J, site_map(R, s, L, M, T), U)",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			s *Expr[B],
			L *Expr[Set[Fun[Nat, Nat]]],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			T, U *Expr[SiteTensor[A, B]],
			P *Expr[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]],
			onT, onU, active, finiteL, inRM, inRP, carries Fact,
		) {
			ringOps := a.TermAs[RingOps[A]]("R")
			add := a.TermAs[Op[A]]("R.add")
			zero := a.TermAs[A]("R.zero")
			labelsAtS := a.TermAs[Set[Fun[Nat, Nat]]]("T.labels(s)")
			wordsOfU := a.TermAs[Set[Fun2[B, Nat, Nat]]]("«Words»(J, U.labels)")
			a.Show(
				"the mapped tensor is on J, and composing M into P at s gives its matrices",
				SplitConj(
					Case(
						"a one-site map keeps a tensor on J",
						By(R, onT, active, finiteL, inRM, site_tensor.MapOn.At(ringOps, J, s, L, M, T))),
					Case(
						"the matrices of the mapped tensor are P with M composed in at s",
						Derive(func(b *Argument) {
							finiteJ := b.Have(
								"J is finite",
								"finite(J)",
								By(onT, site_tensor.OnFinite.At(ringOps, J, T)))
							finiteRest := b.Have(
								"so is J without s",
								"finite(delete(J, s))",
								By(finiteJ, finite_set.FiniteDelete.At(J, s)))
							finiteLabels := b.Have(
								"T has finitely many labels at s",
								"finite(T.labels(s))",
								By(onT, site_tensor.OnLabelsFinite.At(ringOps, J, T, s)))
							finiteWords := b.Have(
								"U has finitely many words",
								"finite(«Words»(J, U.labels))",
								By(onU, site_tensor.WordsOfFormat.At(ringOps, J, U)))
							isRing := b.Have(
								"R is a ring",
								"ring_on(R)",
								By(R, At(comm_ring.RingOn.Inst[A](), ringOps)))
							uCoefficients := b.Have(
								"the coefficients of U lie in R",
								"∀z:(B → num → num). U.coeff(z) ∈ R.carrier",
								By(
									R,
									onU,
									At(site_tensor.OnCoeffIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ringOps, J, U)))
							composedIn := b.Have(
								"each composed entry at s is a finite sum in R",
								"∀v w:(num → num). "+
									"    module_sum(R.add, R.zero, T.labels(s), λr:(num → num). M(v, r) * P(s, r, w)) ∈ R.carrier",
								Derive(func(c *Argument) {
									c.FixAs[Fun[Nat, Nat]]("v")
									c.FixAs[Fun[Nat, Nat]]("w")
									terms := c.Have(
										"each term lies in R",
										"∀r:(num → num). R.mul(M(v, r), P(s, r, w)) ∈ R.carrier",
										By(R, inRM, inRP, At(comm_ring.MulIn.Inst[A](), ringOps)))
									c.Show(
										"a finite sum of elements of R lies in R",
										By(
											finiteLabels,
											terms,
											At(
												finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(R)),
												labelsAtS,
												c.TermAs[Fun[Fun[Nat, Nat], A]]("λr:(num → num). R.mul(M(v, r), P(s, r, w))"))))
								}))
							N, NDef := b.LetAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]](
								"N",
								"λt:B. λv:(num → num). λu:(num → num). "+
									"    COND(t = s, "+
									"        module_sum(R.add, R.zero, T.labels(s), λr:(num → num). R.mul(M(v, r), P(s, r, u))), "+
									"        P(t, v, u))")
							NIn := b.Have(
								"the entries of N lie in R",
								"∀t:B. ∀v u:(num → num). N(t, v, u) ∈ R.carrier",
								By(NDef, composedIn, inRP))
							b.Show(
								"N carries U to the mapped tensor",
								Witness(N),
								SplitConj(
									Case(
										"the entries of N lie in R",
										By(NIn)),
									Case(
										"N carries the coefficients of U to those of the mapped tensor",
										Derive(func(c *Argument) {
											y := c.FixAs[Fun2[B, Nat, Nat]]("y")
											yWord := c.Assume()
											mapFormula := c.Have(
												"the coefficient of the map at y is a sum over the labels of T at s, at words of T",
												"site_map(R, s, L, M, T).coeff(y) = "+
													"module_sum(R.add, "+
													"    R.zero, "+
													"    T.labels(s), "+
													"    λu:(num → num). R.mul(M(y(s), u), T.coeff(λt:B. «ReplaceLabel»(s, u, y, t)))) ∧ "+
													"(∀u:(num → num). u ∈ T.labels(s) ⇒ (λt:B. «ReplaceLabel»(s, u, y, t)) ∈ «Words»(J, T.labels))",
												By(
													R,
													onT,
													active,
													finiteL,
													inRM,
													yWord,
													At(
														ctx.AtTypeVars(mapCoefficient, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
														ringOps,
														J,
														s,
														L,
														M,
														T,
														y)))
											mapParts := c.Conjuncts(
												mapFormula,
												"the coefficient formula of the map",
												"the replaced words are words of T")
											_, scaleDef := c.LetAs[Fun[Fun[Nat, Nat], A]]("scale", "λu:(num → num). M(y(s), u)")
											_, entryDef := c.LetAs[Fun2[Fun[Nat, Nat], Fun2[B, Nat, Nat], A]](
												"entry", "λu:(num → num). λz:(B → num → num). P(s, u, z(s))")
											_, tailDef := c.LetAs[Fun[Fun2[B, Nat, Nat], A]](
												"tail",
												"λz:(B → num → num). "+
													"    R.mul(module_sum(R.mul, R.one, delete(J, s), λt:B. P(t, y(t), z(t))), U.coeff(z))")
											scaleIn := c.Have(
												"the scales lie in R",
												"∀u:(num → num). scale(u) ∈ R.carrier",
												By(scaleDef, inRM))
											entryIn := c.Have(
												"the entries lie in R",
												"∀u:(num → num). ∀z:(B → num → num). entry(u, z) ∈ R.carrier",
												By(entryDef, inRP))
											restWeight := c.Have(
												"the weight of P over the other sites lies in R",
												"∀z:(B → num → num). «Weight»(R, delete(J, s), P, y, z) ∈ R.carrier",
												Derive(func(d *Argument) {
													d.FixAs[Fun2[B, Nat, Nat]]("z")
													d.Show(
														"a finite product of elements of R lies in R",
														By(
															finiteRest,
															inRP,
															At(
																finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(R)),
																d.TermAs[Set[B]]("delete(J, s)"),
																d.TermAs[Fun[B, A]]("λt:B. P(t, y(t), z(t))"))))
												}))
											tailIn := c.Have(
												"the tails lie in R",
												"∀z:(B → num → num). tail(z) ∈ R.carrier",
												By(tailDef, restWeight, uCoefficients, R, At(comm_ring.MulIn.Inst[A](), ringOps)))
											replacedWeight := c.Have(
												"replacing the label at s splits the weight into the entry at s and the weight elsewhere",
												"∀u:(num → num). ∀z:(B → num → num). "+
													"    «Weight»(R, J, P, λt:B. «ReplaceLabel»(s, u, y, t), z) = "+
													"    entry(u, z) * «Weight»(R, delete(J, s), P, y, z)",
												Derive(func(d *Argument) {
													d.FixAs[Fun[Nat, Nat]]("u")
													d.FixAs[Fun2[B, Nat, Nat]]("z")
													others := d.Have(
														"off s the replaced word is y",
														"«Weight»(R, delete(J, s), P, λt:B. «ReplaceLabel»(s, u, y, t), z) = "+
															"«Weight»(R, delete(J, s), P, y, z)",
														By(
															set_basic.InDelete,
															finite_sum.ModuleSumCongruence.At(
																d.TermAs[Op[A]]("R.mul"),
																d.TermAs[A]("R.one"),
																d.TermAs[Set[B]]("delete(J, s)"),
																d.TermAs[Fun[B, A]]("λt:B. P(t, «ReplaceLabel»(s, u, y, t), z(t))"),
																d.TermAs[Fun[B, A]]("λt:B. P(t, y(t), z(t))"))))
													split := d.Have(
														"the weight over J is the factor at s times the weight over the other sites",
														"«Weight»(R, J, P, λt:B. «ReplaceLabel»(s, u, y, t), z) = "+
															"P(s, u, z(s)) * «Weight»(R, delete(J, s), P, λt:B. «ReplaceLabel»(s, u, y, t), z)",
														By(
															R,
															finiteJ,
															active,
															inRP,
															At(
																finite_sum.ModuleSumDelete.Read(comm_ring.MulMonoidOn.Read(R)),
																J,
																s,
																d.TermAs[Fun[B, A]]("λt:B. P(t, «ReplaceLabel»(s, u, y, t), z(t))"))))
													d.Show(
														"so the weight is the entry times the weight of y elsewhere",
														By(entryDef, others, split))
												}))
											products := c.Have(
												"each term of the matrix coefficient at a replaced word is entry times tail",
												"∀u:(num → num). ∀z:(B → num → num). "+
													"    «Weight»(R, J, P, λt:B. «ReplaceLabel»(s, u, y, t), z) * U.coeff(z) = entry(u, z) * tail(z)",
												Derive(func(d *Argument) {
													u := d.FixAs[Fun[Nat, Nat]]("u")
													z := d.FixAs[Fun2[B, Nat, Nat]]("z")
													d.Show(
														"regroup the product",
														By(
															Normalized,
															tailDef,
															isRing,
															replacedWeight.At(u, z),
															entryIn.At(u, z),
															uCoefficients.At(z),
															restWeight.At(z),
															At(
																ring.MulAssocOn.Inst[A](),
																ringOps,
																d.TermAs[A]("entry(u, z)"),
																d.TermAs[A]("«Weight»(R, delete(J, s), P, y, z)"),
																d.TermAs[A]("U.coeff(z)"))))
												}))
											replaced := c.Have(
												"at a label of T at s, the coefficient at the replaced word is a sum of entry times tail",
												Statement{
													Binders: "∀u:(num → num).",
													Hypotheses: []string{
														"u ∈ T.labels(s)",
													},
													Conclusion: "T.coeff(λt:B. «ReplaceLabel»(s, u, y, t)) = " +
														"module_sum(R.add, R.zero, «Words»(J, U.labels), λz:(B → num → num). entry(u, z) * tail(z))",
												},
												Derive(func(d *Argument) {
													u := d.FixAs[Fun[Nat, Nat]]("u")
													label := d.Assume()
													replacedWord := d.TermAs[Fun2[B, Nat, Nat]]("λt:B. «ReplaceLabel»(s, u, y, t)")
													isWord := d.Have(
														"the replaced word is a word of T",
														"(λt:B. «ReplaceLabel»(s, u, y, t)) ∈ «Words»(J, T.labels)",
														By(mapParts[1], label))
													viaP := d.Have(
														"so P carries U to its coefficient",
														"T.coeff(λt:B. «ReplaceLabel»(s, u, y, t)) = "+
															"«MatrixCoeff»(R, J, U, P, λt:B. «ReplaceLabel»(s, u, y, t))",
														By(isWord, carries.At(replacedWord)))
													d.Show(
														"which is the sum of entry times tail",
														By(
															viaP,
															products.At(u),
															finite_sum.ModuleSumCongruence.At(
																add,
																zero,
																wordsOfU,
																d.TermAs[Fun[Fun2[B, Nat, Nat], A]](
																	"λz:(B → num → num). R.mul(«Weight»(R, J, P, λt:B. «ReplaceLabel»(s, u, y, t), z), U.coeff(z))"),
																d.TermAs[Fun[Fun2[B, Nat, Nat], A]]("λz:(B → num → num). R.mul(entry(u, z), tail(z))"))))
												}))
											inner := c.Have(
												"expanding each coefficient of T in the formula of the map",
												"module_sum(R.add, "+
													"    R.zero, "+
													"    T.labels(s), "+
													"    λu:(num → num). M(y(s), u) * T.coeff(λt:B. «ReplaceLabel»(s, u, y, t))) = "+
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
														c.TermAs[Fun[Fun[Nat, Nat], A]](
															"λu:(num → num). R.mul(M(y(s), u), T.coeff(λt:B. «ReplaceLabel»(s, u, y, t)))"),
														c.TermAs[Fun[Fun[Nat, Nat], A]](
															"λu:(num → num). "+
																"    R.mul(scale(u), "+
																"        module_sum(R.add, "+
																"            R.zero, "+
																"            «Words»(J, U.labels), "+
																"            λz:(B → num → num). R.mul(entry(u, z), tail(z))))"))))
											expanded := c.Have(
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
											swapped := c.Have(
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
													finiteWords,
													scaleIn,
													entryIn,
													tailIn,
													At(
														Inst(
															comm_ring.ConvolutionInterchange,
															TypeBinder.BindA[A](),
															TypeBinder.BindD[Fun[Nat, Nat]](),
															TypeBinder.BindE[Fun2[B, Nat, Nat]]()),
														ringOps,
														labelsAtS,
														wordsOfU,
														c.TermAs[Fun[Fun[Nat, Nat], A]]("scale"),
														c.TermAs[Fun2[Fun[Nat, Nat], Fun2[B, Nat, Nat], A]]("entry"),
														c.TermAs[Fun[Fun2[B, Nat, Nat], A]]("tail"))))
											composed := c.Have(
												"the inner sum is the composed entry of N at s",
												"∀z:(B → num → num). "+
													"    N(s, y(s), z(s)) = "+
													"    module_sum(R.add, R.zero, T.labels(s), λu:(num → num). scale(u) * entry(u, z))",
												Derive(func(d *Argument) {
													d.FixAs[Fun2[B, Nat, Nat]]("z")
													atS := d.Have(
														"at s, N is the composed sum",
														"N(s, y(s), z(s)) = "+
															"module_sum(R.add, R.zero, T.labels(s), λr:(num → num). R.mul(M(y(s), r), P(s, r, z(s))))",
														By(NDef))
													d.Show(
														"which is the sum of scale times entry",
														By(
															atS,
															scaleDef,
															entryDef,
															finite_sum.ModuleSumCongruence.At(
																add,
																zero,
																labelsAtS,
																d.TermAs[Fun[Fun[Nat, Nat], A]]("λu:(num → num). R.mul(M(y(s), u), P(s, u, z(s)))"),
																d.TermAs[Fun[Fun[Nat, Nat], A]]("λu:(num → num). R.mul(scale(u), entry(u, z))"))))
												}))
											weightN := c.Have(
												"the weight of N splits off its composed entry at s",
												"∀z:(B → num → num). "+
													"    «Weight»(R, J, N, y, z) = N(s, y(s), z(s)) * «Weight»(R, delete(J, s), P, y, z)",
												Derive(func(d *Argument) {
													d.FixAs[Fun2[B, Nat, Nat]]("z")
													others := d.Have(
														"off s, N is P",
														"«Weight»(R, delete(J, s), N, y, z) = «Weight»(R, delete(J, s), P, y, z)",
														By(
															NDef,
															set_basic.InDelete,
															finite_sum.ModuleSumCongruence.At(
																d.TermAs[Op[A]]("R.mul"),
																d.TermAs[A]("R.one"),
																d.TermAs[Set[B]]("delete(J, s)"),
																d.TermAs[Fun[B, A]]("λt:B. N(t, y(t), z(t))"),
																d.TermAs[Fun[B, A]]("λt:B. P(t, y(t), z(t))"))))
													d.Show(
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
																d.TermAs[Fun[B, A]]("λt:B. N(t, y(t), z(t))"))))
												}))
											termsN := c.Have(
												"so each term of the matrix coefficient of N is the inner sum times the tail",
												"∀z:(B → num → num). "+
													"    «Weight»(R, J, N, y, z) * U.coeff(z) = "+
													"    module_sum(R.add, R.zero, T.labels(s), λu:(num → num). scale(u) * entry(u, z)) * tail(z)",
												Derive(func(d *Argument) {
													z := d.FixAs[Fun2[B, Nat, Nat]]("z")
													d.Show(
														"regroup the product",
														By(
															Normalized,
															isRing,
															tailDef,
															weightN.At(z),
															composed.At(z),
															NIn.At(s, d.TermAs[Fun[Nat, Nat]]("y(s)"), d.TermAs[Fun[Nat, Nat]]("z(s)")),
															restWeight.At(z),
															uCoefficients.At(z),
															At(
																ring.MulAssocOn.Inst[A](),
																ringOps,
																d.TermAs[A]("N(s, y(s), z(s))"),
																d.TermAs[A]("«Weight»(R, delete(J, s), P, y, z)"),
																d.TermAs[A]("U.coeff(z)"))))
												}))
											matrixN := c.Have(
												"so the double sum is the matrix coefficient of N",
												"module_sum(R.add, "+
													"    R.zero, "+
													"    «Words»(J, U.labels), "+
													"    λz:(B → num → num). "+
													"        module_sum(R.add, R.zero, T.labels(s), λu:(num → num). scale(u) * entry(u, z)) * "+
													"        tail(z)) = "+
													"«MatrixCoeff»(R, J, U, N, y)",
												By(
													termsN,
													finite_sum.ModuleSumCongruence.At(
														add,
														zero,
														wordsOfU,
														c.TermAs[Fun[Fun2[B, Nat, Nat], A]](
															"λz:(B → num → num). R.mul(«Weight»(R, J, N, y, z), U.coeff(z))"),
														c.TermAs[Fun[Fun2[B, Nat, Nat], A]](
															"λz:(B → num → num). "+
																"    R.mul(module_sum(R.add, R.zero, T.labels(s), λu:(num → num). R.mul(scale(u), entry(u, z))), "+
																"        tail(z))"))))
											c.Show(
												"chain the three equations",
												By(expanded, swapped, matrixN))
										}))))
						}))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, U *Expr[SiteTensor[A, B]],
			restriction Fact,
		) {
			ringOps := a.TermAs[RingOps[A]]("R")
			localStep, localStepDef := a.LetAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("localStep",
				"λX Y:site_tensor(A, B). ∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). "+
					"    s ∈ J ∧ finite(L) ∧ (∀v u:(num → num). M(v, u) ∈ R.carrier) ∧ X = site_map(R, s, L, M, Y)")
			sourceOn := a.Have(
				"the source tensor is on the given sites",
				"site_tensor_on(R, J, U)",
				By(restriction, site_tensor.SiteRestrictionDef.At(ringOps, J, T, U)))
			path := a.Have(
				"the restriction is a chain of local maps",
				"reflexive_transitive_closure(localStep, T, U)",
				localStepDef.Rw(),
				By(restriction, site_tensor.SiteRestrictionDef.At(ringOps, J, T, U)))
			a.Cases(a.TermAs[Bool]("T = U"))
			a.When(
				"the identity uses delta matrices",
				func(b *Argument, same Fact) {
					b.Show(
						"use the simultaneous identity matrices on the source",
						same.Rw(),
						By(
							R,
							sourceOn,
							At(ctx.AtTypeVars(identity, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ringOps, J, U)))
				})
			a.Otherwise(
				"a nonempty chain composes its local matrices",
				func(b *Argument, distinct Fact) {
					nonemptyPath := b.Have(
						"read the nonempty chain",
						"transitive_closure(localStep, T, U)",
						By(path, distinct, closure.ReflexiveTransitiveClosureDef.At(localStep, T, U)))
					extend := b.Have(
						"compose a local map with a simultaneous matrix witness",
						Statement{
							Binders: "∀X Y V:site_tensor(A, B).",
							Hypotheses: []string{
								"localStep(X, Y)",
								"site_tensor_on(R, J, Y)",
								"site_tensor_on(R, J, V)",
								"«MatrixWitness»(R, J, Y, V)",
							},
							Conclusion: "site_tensor_on(R, J, X) ∧ «MatrixWitness»(R, J, X, V)",
						},
						Derive(func(c *Argument) {
							c.FixAs[SiteTensor[A, B]]("X")
							Y := c.FixAs[SiteTensor[A, B]]("Y")
							V := c.FixAs[SiteTensor[A, B]]("V")
							data := c.Conjuncts(
								c.Assume(),
								"the last map goes from Y to X",
								"Y is on the sites",
								"V is on the sites",
								"matrices carry V to Y")
							localSite, labels, entries, finalMap := c.Obtain3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
								"read the site and entries of the last map",
								"∃localSite:B. ∃labels:set(num → num). ∃entries:((num → num) → (num → num) → A). "+
									"    localSite ∈ J ∧ "+
									"    finite(labels) ∧ "+
									"    (∀v u:(num → num). entries(v, u) ∈ R.carrier) ∧ "+
									"    X = site_map(R, localSite, labels, entries, Y)",
								localStepDef.Rw(),
								By(data[0]))
							previousMatrices, matrixFormula := c.UnpackAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]](
								data[3], "previousMatrices")
							localData := c.Conjuncts(
								finalMap,
								"the map site is active",
								"the output labels are finite",
								"the entries are in the ring",
								"the map yields X")
							c.Show(
								"compose the last map by convolution",
								localData[3].Rw(),
								By(
									R,
									localData[0],
									localData[1],
									localData[2],
									data[1],
									data[2],
									matrixFormula,
									At(
										ctx.AtTypeVars(mapUpdate, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
										ringOps,
										J,
										localSite,
										labels,
										entries,
										Y,
										V,
										previousMatrices)))
						}))
					invariant := b.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]](
						"λX Y:site_tensor(A, B). " +
							"    site_tensor_on(R, J, Y) ⇒ site_tensor_on(R, J, X) ∧ «MatrixWitness»(R, J, X, Y)")
					b.Show(
						"every nonempty restriction chain has simultaneous matrices",
						ByInduction(closure.InductRight.At(localStep, invariant, T, U),
							nonemptyPath, sourceOn,
							Case(
								"a chain of length one composes with the identity",
								Derive(func(c *Argument) {
									x := c.FixAs[SiteTensor[A, B]]("x")
									y := c.FixAs[SiteTensor[A, B]]("y")
									oneMap := c.Assume()
									onY := c.Assume()
									identityAtY := c.Have(
										"y has the identity matrix witness",
										"«MatrixWitness»(R, J, y, y)",
										By(
											R,
											onY,
											At(ctx.AtTypeVars(identity, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ringOps, J, y)))
									c.Show(
										"compose the one map with the identity",
										By(oneMap, onY, identityAtY, extend.At(x, y, y)))
								})),
							Case(
								"prepend one map to an already represented chain",
								Derive(func(c *Argument) {
									x := c.FixAs[SiteTensor[A, B]]("x")
									z := c.FixAs[SiteTensor[A, B]]("z")
									predecessor := c.Assume()
									onZ := c.Assume()
									y, chain := c.UnpackAs[SiteTensor[A, B]](predecessor, "y")
									c.Show(
										"compose the last local action with the matrices from the chain",
										By(chain, onZ, extend.At(x, y, z)))
								}))),
					)
				})
		})
	}),
})}
