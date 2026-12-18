package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/polynomial_system_descent"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteRestrictionDescent — a restriction over an algebraically closed field
// between tensors defined over a subfield K already holds over a finite extension
// of K: its matrices solve finitely many polynomial equations with coefficients in
// K, so a solution descends to the algebraic closure of K in the field, and the
// finitely many entries of the descended matrices generate a finite extension of K.
var FiniteRestrictionDescent = finiteRestrictionDescentThm{family.Add(registry.ProofEntry{
	Name: "FiniteRestrictionDescent",
	Key:  "prop_d216e98063c3e8e7",
	Build: family.Sections(Statement{
		Binders: "∀L:field_ops(A). ∀K:set(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"algebraically_closed_field_on(L)",
			"subfield(L, K)",
			"site_tensor_on(restrict_ring(field_ring(L), K), J, T)",
			"site_tensor_on(restrict_ring(field_ring(L), K), J, U)",
			"site_restriction(field_ring(L), J, T, U)",
		},
		Conclusion: "∃E:set(A). " +
			"    subfield(L, E) ∧ " +
			"    K ⊆ E ∧ " +
			"    finite_extension(L, K, E) ∧ " +
			"    site_restriction(restrict_ring(field_ring(L), E), J, T, U)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		labels := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B).",
			Hypotheses: []string{"site_tensor_on(R, J, T)"},
			Conclusion: "finite(⋃image(T.labels, J))",
		}, func(a *Argument, R *Expr[RingOps[A]], J *Expr[Set[B]], T *Expr[SiteTensor[A, B]], onT Fact) {
			labelSets := a.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("T.labels")
			finiteSets := a.Have(
				"each label set of T is finite",
				"∀l:set(num → num). l ∈ image(T.labels, J) ⇒ finite(l)",
				BySets(
					onT,
					At(site_tensor.OnLabelsFinite.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, J, T)))
			a.Show(
				"there are finitely many of them, one at each site, so their union is finite",
				By(
					onT,
					finiteSets,
					site_tensor.OnFinite.At(R, J, T),
					finite_set.FiniteImage.At(labelSets, J),
					finite_set.FiniteUnions.At(a.TermAs[Set[Set[Fun[Nat, Nat]]]]("image(T.labels, J)"))))
		})
		number := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"site_tensor_on(R, J, U)",
			},
			Conclusion: "∃n:num. " +
				"∃k:(B → (num → num) → (num → num) → num). " +
				"∃d:(num → prod(B, prod(num → num, num → num))). " +
				"∀s:B. " +
				"∀v u:(num → num). " +
				"    s ∈ J ∧ v ∈ T.labels(s) ∧ u ∈ U.labels(s) ⇒ k(s, v, u) < n ∧ d(k(s, v, u)) = (s, v, u)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			T, U *Expr[SiteTensor[A, B]],
			onT, onU Fact,
		) {
			D, DDef := a.LetAs[Set[Prod[B, Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]]](
				"D", "set_cross(J, set_cross(⋃image(T.labels, J), ⋃image(U.labels, J)))")
			labelsT := a.TermAs[Set[Fun[Nat, Nat]]]("⋃image(T.labels, J)")
			labelsU := a.TermAs[Set[Fun[Nat, Nat]]]("⋃image(U.labels, J)")
			labelPairs := a.TermAs[Set[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]](
				"set_cross(⋃image(T.labels, J), ⋃image(U.labels, J))")
			finiteD := a.Have(
				"the sites and the labels of T and of U are finitely many, so the triples of D are",
				"finite(D)",
				By(
					DDef,
					onT,
					onU,
					site_tensor.OnFinite.At(R, J, T),
					At(labels, R, J, T),
					At(labels, R, J, U),
					finite_set.FiniteProduct.At(labelsT, labelsU),
					finite_set.FiniteProduct.At(J, labelPairs)))
			e, enumeration := a.UnpackAs[Fun[Nat, Prod[B, Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]]](
				GroupPremises(finiteD, num_segment.FiniteEnumeration.At(D)), "e")
			enumerated := a.Conjuncts(
				enumeration,
				"e sends the numbers below card(D) into D",
				"every triple of D is e of a number below card(D)",
				"e is one-to-one below card(D)")
			below := a.TermAs[Set[Nat]]("{i:num | i < card(D)}")
			a.Take(a.TermAs[Nat]("card(D)"))
			a.Take(a.TermAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], Nat]](
				"λs:B. λv u:(num → num). inverse_on({i:num | i < card(D)}, e, (s, v, u))"))
			a.Take(e)
			s := a.FixAs[B]("s")
			v := a.FixAs[Fun[Nat, Nat]]("v")
			u := a.FixAs[Fun[Nat, Nat]]("u")
			admissible := a.Assume()
			triple := a.TermAs[Prod[B, Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]]("(s, v, u)")
			labelOfT := a.Have(
				"v is a label of T at the site s of J",
				"v ∈ ⋃image(T.labels, J)",
				By(
					admissible,
					set_image.FunInImage.At(a.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("T.labels"), J, s),
					set_basic.InUnions.At(a.TermAs[Set[Set[Fun[Nat, Nat]]]]("image(T.labels, J)"), v)))
			labelOfU := a.Have(
				"u is a label of U at the site s of J",
				"u ∈ ⋃image(U.labels, J)",
				By(
					admissible,
					set_image.FunInImage.At(a.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("U.labels"), J, s),
					set_basic.InUnions.At(a.TermAs[Set[Set[Fun[Nat, Nat]]]]("image(U.labels, J)"), u)))
			inD := a.Have(
				"so the triple lies in D",
				"(s, v, u) ∈ D",
				By(
					admissible,
					labelOfT,
					labelOfU,
					DDef,
					set_product.InCross.At(J, labelPairs, s, a.TermAs[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]("(v, u)")),
					set_product.InCross.At(labelsT, labelsU, v, u)))
			numbered := a.Have(
				"so e enumerates it below card(D)",
				"(s, v, u) ∈ image(e, {i:num | i < card(D)})",
				BySets(inD, enumerated[1]))
			a.Show(
				"its number under e is below card(D), and e sends the number back to the triple",
				By(
					numbered,
					functions.InverseOnIn.At(below, e, triple),
					functions.InverseOnRight.At(below, e, triple)))
		})
		coefficientIn := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J:set(B). " +
				"∀U:site_tensor(A, B). " +
				"∀M:(B → (num → num) → (num → num) → A). " +
				"∀y:(B → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, J, U)",
				"∀s:B. ∀v u:(num → num). M(s, v, u) ∈ R.carrier",
			},
			Conclusion: "«MatrixCoeff»(R, J, U, M, y) ∈ R.carrier",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			U *Expr[SiteTensor[A, B]],
			M *Expr[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]],
			y *Arrow2[B, Nat, Nat],
			onU, entries Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			finiteJ := a.Have(
				"there are finitely many sites",
				"finite(J)",
				By(onU, site_tensor.OnFinite.At(ring, J, U)))
			terms := a.Have(
				"each term is a weight, a finite product of entries of M, times a coefficient of U",
				"∀z:(B → num → num). R.mul(«Weight»(R, J, M, y, z), U.coeff(z)) ∈ R.carrier",
				Derive(func(b *Argument) {
					z := b.FixAs[Fun2[B, Nat, Nat]]("z")
					weight := b.Have(
						"the weight at z is a finite product of entries of M",
						"«Weight»(R, J, M, y, z) ∈ R.carrier",
						By(
							finiteJ,
							entries,
							At(
								finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(R)),
								J,
								b.TermAs[Fun[B, A]]("λs:B. M(s, y(s), z(s))"))))
					b.Show(
						"a product of two elements of R lies in R",
						By(R, weight, onU, site_tensor.OnCoeffIn.At(ring, J, U, z), comm_ring.MulIn.Read(R)))
				}))
			a.Show(
				"so does the finite sum of the terms over the words of U",
				By(
					onU,
					terms,
					site_tensor.WordsOfFormat.At(ring, J, U),
					At(
						finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(R)),
						a.TermAs[Set[Fun2[B, Nat, Nat]]]("«Words»(J, U.labels)"),
						a.TermAs[Fun[Fun2[B, Nat, Nat], A]](
							"λz:(B → num → num). R.mul(«Weight»(R, J, M, y, z), U.coeff(z))"))))
		})
		agree := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀J:set(B). " +
				"∀T U:site_tensor(A, B). " +
				"∀M N:(B → (num → num) → (num → num) → A). " +
				"∀y:(B → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"site_tensor_on(R, J, U)",
				"∀s:B. ∀v u:(num → num). s ∈ J ∧ v ∈ T.labels(s) ∧ u ∈ U.labels(s) ⇒ M(s, v, u) = N(s, v, u)",
				"y ∈ «Words»(J, T.labels)",
			},
			Conclusion: "«MatrixCoeff»(R, J, U, M, y) = «MatrixCoeff»(R, J, U, N, y)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			T, U *Expr[SiteTensor[A, B]],
			M, N *Expr[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]],
			y *Arrow2[B, Nat, Nat],
			onT, onU, sameEntries, word Fact,
		) {
			labelsOfY := a.Have(
				"the word y picks a label of T at every site",
				"∀s:B. y(s) ∈ T.labels(s)",
				By(onT, word, site_tensor.WordsOfFormat.At(R, J, T)))
			terms := a.Have(
				"so M and N weigh y alike against every word of U, and the terms of the two sums agree",
				Statement{
					Binders:    "∀z:(B → num → num).",
					Hypotheses: []string{"z ∈ «Words»(J, U.labels)"},
					Conclusion: "R.mul(«Weight»(R, J, M, y, z), U.coeff(z)) = " +
						"R.mul(«Weight»(R, J, N, y, z), U.coeff(z))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun2[B, Nat, Nat]]("z")
					wordZ := b.Assume()
					labelsOfZ := b.Have(
						"z picks a label of U at every site",
						"∀s:B. z(s) ∈ U.labels(s)",
						By(onU, wordZ, site_tensor.WordsOfFormat.At(R, J, U)))
					b.Show(
						"at every site of J the two entries the weight multiplies agree",
						By(
							sameEntries,
							labelsOfY,
							labelsOfZ,
							finite_sum.ModuleSumCongruence.At(
								b.TermAs[Op[A]]("R.mul"),
								b.TermAs[A]("R.one"),
								J,
								b.TermAs[Fun[B, A]]("λs:B. M(s, y(s), z(s))"),
								b.TermAs[Fun[B, A]]("λs:B. N(s, y(s), z(s))"))))
				}))
			a.Show(
				"the matrix coefficients sum the same terms over the words of U",
				By(
					terms,
					finite_sum.ModuleSumCongruence.At(
						a.TermAs[Op[A]]("R.add"),
						a.TermAs[A]("R.zero"),
						a.TermAs[Set[Fun2[B, Nat, Nat]]]("«Words»(J, U.labels)"),
						a.TermAs[Fun[Fun2[B, Nat, Nat], A]](
							"λz:(B → num → num). R.mul(«Weight»(R, J, M, y, z), U.coeff(z))"),
						a.TermAs[Fun[Fun2[B, Nat, Nat], A]](
							"λz:(B → num → num). R.mul(«Weight»(R, J, N, y, z), U.coeff(z))"))))
		})
		include := ctx.Lemma(Statement{
			Binders: "∀R S:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B).",
			Hypotheses: []string{
				"ring_homomorphism(R, S, λa:A. a)",
				"site_tensor_on(R, J, T)",
			},
			Conclusion: "site_tensor_on(S, J, T)",
		}, func(
			a *Argument,
			R, S *Expr[RingOps[A]],
			J *Expr[Set[B]],
			T *Expr[SiteTensor[A, B]],
			inclusion, onR Fact,
		) {
			a.Show(
				"T is its own lift along the inclusion, and lifting keeps a tensor on J",
				By(
					inclusion,
					onR,
					site_tensor.SiteTensorData.Ext,
					site_tensor.SiteLabelsDef,
					site_tensor.SiteCoeffDef,
					site_tensor.ScalarLiftOn.At(R, S, J, a.TermAs[Fun[A, A]]("λa:A. a"), T)))
		})
		descend := ctx.Lemma(Statement{
			Binders: "∀F G:field_ops(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
			Hypotheses: []string{
				"algebraically_closed_field_on(F)",
				"algebraically_closed_field_on(G)",
				"ring_homomorphism(field_ring(F), field_ring(G), λa:A. a)",
				"site_tensor_on(field_ring(F), J, T)",
				"site_tensor_on(field_ring(F), J, U)",
				"site_restriction(field_ring(G), J, T, U)",
			},
			Conclusion: "∃D:set(A). ∃M:(B → (num → num) → (num → num) → A). " +
				"    finite(D) ∧ " +
				"    D ⊆ field_ring(F).carrier ∧ " +
				"    (∀s:B. ∀v u:(num → num). M(s, v, u) ∈ D) ∧ " +
				"    (∀y:(B → num → num). " +
				"        y ∈ «Words»(J, T.labels) ⇒ T.coeff(y) = «MatrixCoeff»(field_ring(F), J, U, M, y))",
		}, func(
			a *Argument,
			F, G *Expr[FieldOps[A]],
			J *Expr[Set[B]],
			T, U *Expr[SiteTensor[A, B]],
			closedF, closedG, inclusion, onT, onU, restriction Fact,
		) {
			small := a.TermAs[RingOps[A]]("field_ring(F)")
			large := a.TermAs[RingOps[A]]("field_ring(G)")
			commF := a.Have(
				"F is a commutative ring",
				"comm_ring_on(field_ring(F))",
				By(closedF, algebraic_closure.AlgebraicallyClosedFieldOnIff.At(F), field.RingOn.At(F)))
			commG := a.Have(
				"so is G",
				"comm_ring_on(field_ring(G))",
				By(closedG, algebraic_closure.AlgebraicallyClosedFieldOnIff.At(G), field.RingOn.At(G)))
			overGT := a.Have(
				"T is a tensor over G",
				"site_tensor_on(field_ring(G), J, T)",
				By(inclusion, onT, At(include, small, large, J, T)))
			overGU := a.Have(
				"so is U",
				"site_tensor_on(field_ring(G), J, U)",
				By(inclusion, onU, At(include, small, large, J, U)))
			M, matrices := a.UnpackAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]](
				GroupPremises(commG, restriction, RestrictionMatrices.At(large, J, T, U)), "M")
			overG := a.Conjuncts(
				matrices,
				"the entries of M lie in G",
				"over G, M carries U to T")
			n, _, _, numbering := a.Unpack3As[Nat, Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], Nat], Fun[Nat, Prod[B, Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]]](
				GroupPremises(onT, onU, At(number, small, J, T, U)), "n", "k", "d")
			p, pDef := a.LetAs[Fun[Nat, A]](
				"p", "λj:num. COND(j < n, M(fst(d(j)), fst(snd(d(j))), snd(snd(d(j)))), field_ring(G).zero)")
			coordinatesG := a.Have(
				"below n the coordinates of p are entries of M, which lie in G",
				"∀j:num. j < n ⇒ p(j) ∈ field_ring(G).carrier",
				By(pDef, overG[0]))
			paddedG := a.Have(
				"from n on they are zero",
				"∀j:num. n ≤ j ⇒ p(j) = field_ring(G).zero",
				ByArith(Normalized, pDef))
			tupleG := a.Have(
				"so p is a point of Gⁿ",
				"ring_tuple(field_ring(G), n, p)",
				By(
					coordinatesG,
					paddedG,
					At(polynomial_encoding.RingTupleDef.Inst[A](), large, n, p),
					At(vec_space.VecDef.Inst[A](), a.TermAs[A]("field_ring(G).zero"), n, p)))
			agrees := a.Have(
				"on the admissible triples M is p read through the numbering",
				"∀s:B. ∀v u:(num → num). s ∈ J ∧ v ∈ T.labels(s) ∧ u ∈ U.labels(s) ⇒ M(s, v, u) = p(k(s, v, u))",
				Derive(func(b *Argument) {
					s := b.FixAs[B]("s")
					v := b.FixAs[Fun[Nat, Nat]]("v")
					u := b.FixAs[Fun[Nat, Nat]]("u")
					admissible := b.Assume()
					numbered := b.Conjuncts(
						GroupPremises(admissible, numbering.At(s, v, u)),
						"the triple is numbered below n",
						"d reads the triple back from its number")
					entry := b.Have(
						"below n, p at the number of the triple is M at what d reads back",
						"p(k(s, v, u)) = M(fst(d(k(s, v, u))), fst(snd(d(k(s, v, u)))), snd(snd(d(k(s, v, u)))))",
						By(pDef, numbered[0]))
					b.Show(
						"and d reads back the triple itself",
						entry.Rw(),
						numbered[1].Rw(),
						Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
						Refl())
				}))
			readP := a.TermAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]]("λs:B. λv u:(num → num). p(k(s, v, u))")
			solvesG := a.Have(
				"so p solves the matrix equations over G",
				Statement{
					Binders:    "∀y:(B → num → num).",
					Hypotheses: []string{"y ∈ «Words»(J, T.labels)"},
					Conclusion: "field_ring(G).sub(T.coeff(y), " +
						"    «MatrixCoeff»(field_ring(G), J, U, λs:B. λv u:(num → num). p(k(s, v, u)), y)) = " +
						"field_ring(G).zero",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[B, Nat, Nat]]("y")
					word := b.Assume()
					equation := b.Have(
						"M and the matrices read from p agree on the labels, so both carry U to T",
						"T.coeff(y) = «MatrixCoeff»(field_ring(G), J, U, λs:B. λv u:(num → num). p(k(s, v, u)), y)",
						By(word, overG[1], overGT, overGU, agrees, At(agree, large, J, T, U, M, readP, y)))
					b.Show(
						"so their difference vanishes",
						By(
							commG,
							equation,
							word,
							overGT,
							site_tensor.OnChoiceCoeff.At(large, J, T, y),
							comm_ring.SubEqZeroIffOn.At(
								large,
								b.TermAs[A]("T.coeff(y)"),
								b.TermAs[A]("«MatrixCoeff»(field_ring(G), J, U, λs:B. λv u:(num → num). p(k(s, v, u)), y)"))))
				}))
			solvableG := a.Have(
				"so the matrix equations have a solution over G",
				"∃x:(num → A). "+
					"    ring_tuple(field_ring(G), n, x) ∧ "+
					"    (∀y:(B → num → num). "+
					"        y ∈ «Words»(J, T.labels) ⇒ "+
					"        field_ring(G).sub(T.coeff(y), "+
					"            «MatrixCoeff»(field_ring(G), J, U, λs:B. λv u:(num → num). x(k(s, v, u)), y)) = "+
					"        field_ring(G).zero)",
				Witness(p),
				By(tupleG, solvesG))
			finiteJ := a.Have(
				"there are finitely many sites",
				"finite(J)",
				By(onT, site_tensor.OnFinite.At(small, J, T)))
			wordsT := a.Conjuncts(
				GroupPremises(onT, site_tensor.WordsOfFormat.At(small, J, T)),
				"T has finitely many words",
				"a word of T picks a label of T at every site and pads off J")
			wordsU := a.Conjuncts(
				GroupPremises(onU, site_tensor.WordsOfFormat.At(small, J, U)),
				"U has finitely many words",
				"a word of U picks a label of U at every site and pads off J")
			coeffT := a.Have(
				"the coefficients of T at its words lie in F",
				"∀y:(B → num → num). y ∈ «Words»(J, T.labels) ⇒ T.coeff(y) ∈ field_ring(F).carrier",
				By(
					onT,
					At(site_tensor.OnChoiceCoeff.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), small, J, T)))
			coeffU := a.Have(
				"so do those of U",
				"∀z:(B → num → num). z ∈ «Words»(J, U.labels) ⇒ U.coeff(z) ∈ field_ring(F).carrier",
				By(
					onU,
					At(site_tensor.OnChoiceCoeff.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), small, J, U)))
			bound := a.Have(
				"the numbers of the triples that a word of T and a word of U meet lie below n",
				Statement{
					Binders: "∀s:B. ∀y z:(B → num → num).",
					Hypotheses: []string{
						"s ∈ J",
						"y ∈ «Words»(J, T.labels)",
						"z ∈ «Words»(J, U.labels)",
					},
					Conclusion: "k(s, y(s), z(s)) < n",
				},
				By(numbering, wordsT[1], wordsU[1]))
			x, solvedF := a.UnpackAs[Fun[Nat, A]](
				GroupPremises(
					closedF,
					closedG,
					inclusion,
					finiteJ,
					wordsT[0],
					wordsU[0],
					coeffT,
					coeffU,
					bound,
					solvableG,
					polynomial_system_descent.MatrixEquationsDescend.At(
						F,
						G,
						a.TermAs[Fun[A, A]]("λa:A. a"),
						n,
						J,
						a.TermAs[Set[Fun2[B, Nat, Nat]]]("«Words»(J, T.labels)"),
						a.TermAs[Set[Fun2[B, Nat, Nat]]]("«Words»(J, U.labels)"),
						a.TermAs[Fun[Fun2[B, Nat, Nat], A]]("T.coeff"),
						a.TermAs[Fun[Fun2[B, Nat, Nat], A]]("U.coeff"),
						a.TermAs[Fun3[B, Fun2[B, Nat, Nat], Fun2[B, Nat, Nat], Nat]](
							"λs:B. λy z:(B → num → num). k(s, y(s), z(s))"))),
				"x")
			solved := a.Conjuncts(
				solvedF,
				"x is a point of Fⁿ",
				"x solves the matrix equations over F")
			tupleF := a.Conjuncts(
				a.Unfolded(solved[0], polynomial_encoding.RingTupleDef),
				"x is padded by zero from n on",
				"below n the coordinates of x lie in F")
			paddedF := a.Unfolded(tupleF[0], vec_space.VecDef)
			segment := a.TermAs[Set[Nat]]("{j:num | j < n}")
			D, DDef := a.LetAs[Set[A]]("D", "insert(field_ring(F).zero, image(x, {j:num | j < n}))")
			finiteD := a.Have(
				"x takes finitely many values below n, so D is finite",
				"finite(D)",
				By(
					DDef,
					finite_set.FiniteInsert,
					finite_set.FiniteImage.At(x, segment),
					num_segment.FiniteBelowStrict.At(n)))
			inF := a.Have(
				"D lies in F",
				"D ⊆ field_ring(F).carrier",
				BySets(DDef, tupleF[1], commF, comm_ring.ZeroIn.At(small)))
			coordinates := a.Have(
				"every coordinate of x lies in D",
				"∀j:num. x(j) ∈ D",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Cases(b.TermAs[Bool]("j < n"))
					b.When(
						"below n, x(j) is a value of x on the numbers below n",
						func(c *Argument, below Fact) {
							c.Show(
								"so it lies in D",
								BySets(DDef, below, set_image.FunInImage.At(x, segment, j)))
						})
					b.Otherwise(
						"from n on, x(j) is zero, which lies in D",
						func(c *Argument, notBelow Fact) {
							atLeast := c.Have(
								"j is at least n",
								"n ≤ j",
								ByArith(notBelow))
							c.Show(
								"so it lies in D",
								BySets(DDef, atLeast, paddedF.At(j)))
						})
				}))
			readX := a.TermAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]]("λs:B. λv u:(num → num). x(k(s, v, u))")
			entriesInF := a.Have(
				"the matrices read from x have their entries in F",
				"∀s:B. ∀v u:(num → num). x(k(s, v, u)) ∈ field_ring(F).carrier",
				BySets(coordinates, inF))
			recovered := a.Have(
				"with the matrices read from x, U carries to T over F",
				Statement{
					Binders:    "∀y:(B → num → num).",
					Hypotheses: []string{"y ∈ «Words»(J, T.labels)"},
					Conclusion: "T.coeff(y) = " +
						"«MatrixCoeff»(field_ring(F), J, U, λs:B. λv u:(num → num). x(k(s, v, u)), y)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[B, Nat, Nat]]("y")
					word := b.Assume()
					b.Show(
						"a difference of two elements of F that vanishes is an equation",
						By(
							commF,
							word,
							coeffT,
							solved[1],
							onU,
							entriesInF,
							At(coefficientIn, small, J, U, readX, y),
							comm_ring.SubEqZeroIffOn.At(
								small,
								b.TermAs[A]("T.coeff(y)"),
								b.TermAs[A]("«MatrixCoeff»(field_ring(F), J, U, λs:B. λv u:(num → num). x(k(s, v, u)), y)"))))
				}))
			a.Show(
				"D and the matrices read from x witness the descent",
				Witness(D),
				Witness(readX),
				By(finiteD, inF, coordinates, recovered))
		})
		widen := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀K E:set(A). ∀J:set(B). ∀T:site_tensor(A, B).",
			Hypotheses: []string{
				"K ⊆ E",
				"site_tensor_on(restrict_ring(R, K), J, T)",
			},
			Conclusion: "site_tensor_on(restrict_ring(R, E), J, T)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			K, E *Expr[Set[A]],
			J *Expr[Set[B]],
			T *Expr[SiteTensor[A, B]],
			larger, overK Fact,
		) {
			coefficients := a.Simplified(overK, Fwd(site_tensor.SiteTensorOnDef))
			a.Show(
				"the coefficients of T on its words lie in K, hence in E, and both restrictions keep R's zero",
				Simp(Fwd(site_tensor.SiteTensorOnDef)),
				By(coefficients, larger, set_basic.SubsetDef.At(K, E)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			L *Expr[FieldOps[A]],
			K *Expr[Set[A]],
			J *Expr[Set[B]],
			T, U *Expr[SiteTensor[A, B]],
			closed, subfieldK, overK, overKU, restriction Fact,
		) {
			ambient := a.TermAs[RingOps[A]]("field_ring(L)")
			isField := a.Have(
				"an algebraically closed field is a field",
				"field_on(L)",
				By(closed, algebraic_closure.AlgebraicallyClosedFieldOnIff.At(L)))
			C, CDef := a.LetAs[Set[A]]("C", "algebraic_elements(L, K)")
			algebraic := a.Conjuncts(
				a.Have(
					"the elements of L algebraic over K form a subfield C containing K",
					"subfield(L, C) ∧ K ⊆ C",
					By(Normalized, isField, subfieldK, CDef, algebraic_element.AlgebraicElementsSubfield.At(L, K))),
				"C is a subfield of L",
				"C contains K")
			subfieldC, containsK := algebraic[0], algebraic[1]
			closure := a.TermAs[FieldOps[A]]("restrict_field(L, C)")
			closedC := a.Have(
				"C, with the operations of L, is an algebraically closed field",
				"algebraically_closed_field_on(restrict_field(L, C))",
				By(
					Normalized,
					isField,
					closed,
					subfieldK,
					CDef,
					algebraic_closure.AlgebraicallyClosedFieldOnIff.At(L),
					algebraic_closure.AlgebraicElementsAlgebraicallyClosed.At(L, K)))
			ringOfC := a.Have(
				"its ring is the ring of L restricted to C",
				"field_ring(restrict_field(L, C)) = restrict_ring(field_ring(L), C)",
				By(field.RestrictFieldRing.At(L, C)))
			inclusion := a.Have(
				"the inclusion of C into L is a ring homomorphism",
				"ring_homomorphism(field_ring(restrict_field(L, C)), field_ring(L), λa:A. a)",
				By(Normalized, ringOfC, isField, subfieldC, ring_homomorphism.SubfieldInclusionHom.At(L, C)))
			overCT := a.Have(
				"T is a tensor over C",
				"site_tensor_on(field_ring(restrict_field(L, C)), J, T)",
				By(Normalized, ringOfC, containsK, overK, At(widen, ambient, K, C, J, T)))
			overCU := a.Have(
				"U is a tensor over C",
				"site_tensor_on(field_ring(restrict_field(L, C)), J, U)",
				By(Normalized, ringOfC, containsK, overKU, At(widen, ambient, K, C, J, U)))
			D, M, descended := a.Unpack2As[Set[A], Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]](
				GroupPremises(
					closedC, closed, inclusion, overCT, overCU, restriction, At(descend, closure, L, J, T, U)),
				"D",
				"M")
			carried := a.Conjuncts(
				descended,
				"D is finite",
				"D lies in C",
				"the entries of M lie in D",
				"with the operations of L, M carries U to T")
			algebraicOverK := a.Have(
				"every element of C is algebraic over K",
				"C ⊆ algebraic_elements(L, K)",
				By(Normalized, CDef, set_order.SubsetRefl.At(C)))
			E, extension := a.ObtainAs[Set[A]](
				"the finitely many entries generate a finite extension E of K inside C",
				"∃E:set(A). subfield(L, E) ∧ K ⊆ E ∧ E ⊆ C ∧ D ⊆ E ∧ finite_extension(L, K, E)",
				By(
					isField,
					subfieldK,
					subfieldC,
					containsK,
					algebraicOverK,
					carried[0],
					carried[1],
					algebraic_element.FiniteSubextensionOfAlgebraic.At(L, K, C, D)),
				Named("E"))
			parts := a.Conjuncts(
				extension,
				"E is a subfield of L",
				"E contains K",
				"E lies in C",
				"E contains D",
				"E is finite over K")
			subfieldE, containsKE, containsD, finiteE := parts[0], parts[1], parts[3], parts[4]
			entriesInE := a.Have(
				"so the entries of M lie in E",
				"∀s:B. ∀v u:(num → num). M(s, v, u) ∈ E",
				BySets(carried[2], containsD))
			overE := a.Have(
				"over E the same matrices carry U to T",
				"site_restriction(restrict_ring(field_ring(L), E), J, T, U)",
				By(
					field.SubfieldCommRing.At(L, E),
					isField,
					subfieldE,
					containsKE,
					overK,
					overKU,
					At(widen, ambient, K, E, J, T),
					At(widen, ambient, K, E, J, U),
					entriesInE,
					carried[3],
					site_tensor.RestrictionByMatricesEverySite.At(
						a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), E)"), J, T, U, M)))
			a.Show(
				"E is a finite extension of K over which T restricts to U",
				Witness(E),
				By(subfieldE, containsKE, finiteE, overE))
		})
	}),
})}
