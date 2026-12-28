// placed.go — restrictions between tensors whose indices are placed at
// sites: one matrix at each site, reading the labels of the indices each
// tensor places there, takes the one tensor to the other. A map at an
// index, once the indices are placed, is one map at the site of the index.

package index_placement

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupChoices — for a tensor whose indices outside I carry the one label
// λk. 0, packing is a bijection from the choices of T's labels on I onto the
// choices of the grouped tensor's labels on any S containing the image of I,
// and it keeps the coefficient. A choice t packs at the site b
// the family it places there, a choice over the indices placed at b; off S
// no index of I is placed, so the grouped tensor has the one label λk. 0
// there and its choices over S are its choices over every site, the pack of
// t among them. Conversely a grouped choice z packs at each site a choice
// over the indices placed there; reading the label of the index i off z at
// x(i) unpacks z to a choice of T's labels, whose pack is z again, and
// unpacking a pack gives the choice back. So unpacking is a two-sided
// inverse, and the grouped coefficient at a pack is T's at what it packs.
var GroupChoices = groupChoicesThm{family.Add(registry.ProofEntry{
	Name: "GroupChoices",
	Key:  "prop_8e7aedd9c18588b8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀I:set(num). ∀S:set(B). ∀T:site_tensor(A, num). ∀x:(num → B).",
		Hypotheses: []string{
			"∀i:num. i ∉ I ⇒ T.labels(i) = {λk:num. 0}",
			"image(x, I) ⊆ S",
		},
		Conclusion: "injective_on(indexed_functions(I, λi:num. λk:num. 0, T.labels), «pack»(x)) ∧ " +
			"image(«pack»(x), indexed_functions(I, λi:num. λk:num. 0, T.labels)) = " +
			"indexed_functions(S, λs:B. λk:num. 0, site_group(R, T, x).labels) ∧ " +
			"(∀t:(num → num → num). " +
			"    t ∈ indexed_functions(I, λi:num. λk:num. 0, T.labels) ⇒ " +
			"    site_group(R, T, x).coeff(«pack»(x, t)) = T.coeff(t))",
		Abbrev: Abbrev{
			// The choices over the indices x places at b.
			{Name: "choices", Text: "λb:B. indexed_functions({i:num | x(i) = b}, λi:num. λk:num. 0, T.labels)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		I *Expr[Set[Nat]],
		S *Expr[Set[B]],
		T *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		outside, inS Fact,
	) {
		single := a.Have(
			"off S no index of I is placed at b, so the one choice over the indices placed there is λi. λk. 0",
			"∀b:B. b ∉ S ⇒ «choices»(b) = {λi:num. λk:num. 0}",
			Derive(func(a *Argument) {
				a.FixAs[B]()
				offS := a.Assume()
				a.Show(
					"an index placed at b lies outside I and carries the one label λk. 0",
					Simp(Fwd(set_basic.Extension), Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(offS, outside, inS))
			}))
		outsideLabels := a.Have(
			"so off S the grouped tensor has the one label λk. 0, the pack of λi. λk. 0",
			"∀b:B. b ∉ S ⇒ site_group(R, T, x).labels(b) = {λk:num. 0}",
			Derive(func(a *Argument) {
				a.FixAs[B]()
				a.Assume()
				a.Show(
					"the packs of the one choice λi. λk. 0",
					Simp(Fwd(single)),
					BySets(LabelPackZero))
			}))
		everySite := a.Have(
			"and its choices over S are its choices over every site",
			"indexed_functions(S, λs:B. λk:num. 0, site_group(R, T, x).labels) = "+
				"indexed_functions(𝕌, λs:B. λk:num. 0, site_group(R, T, x).labels)",
			By(outsideLabels, indexed_functions.IndexedFunctionsSingletonFactors, set_order.SubsetUniv))
		anySite := a.Have(
			"a choice of a label at every site is a choice over every site",
			Statement{
				Binders:    "∀X:(B → set(num → num)). ∀f:(B → num → num).",
				Hypotheses: []string{"∀b:B. f(b) ∈ X(b)"},
				Conclusion: "f ∈ indexed_functions(𝕌, λs:B. λk:num. 0, X)",
			},
			Derive(func(a *Argument) {
				a.FixAs[Fun[B, Set[Fun[Nat, Nat]]]]()
				a.FixAs[Fun2[B, Nat, Nat]]()
				labelled := a.Assume()
				a.Show(
					"no site lies outside every site",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					By(labelled, set_basic.InUniv))
			}))
		unpackPack := a.Have(
			"the pack of t holds t(i, j) at the place num_pair(i, "+
				"j) of the site x(i), so unpacking it gives t back",
			"∀t:(num → num → num). (λi:num. λj:num. «pack»(x, t, x(i), num_pair(i, j))) = t",
			Simp(Fwd(LabelPackEval)),
			Basic())
		packedPicks := a.Have(
			"at each site b the family a choice t places at b is a choice over the indices placed there",
			Statement{
				Binders:    "∀t:(num → num → num).",
				Hypotheses: []string{"t ∈ indexed_functions(I, λi:num. λk:num. 0, T.labels)"},
				Conclusion: "∀b:B. «at»(x, t, b) ∈ «choices»(b)",
			},
			Derive(func(a *Argument) {
				a.FixAs[Fun2[Nat, Nat, Nat]]()
				chosen := a.Assume()
				a.FixAs[B]()
				a.Show(
					"on the indices placed at b the family has t's labels, labels of T, and λk. 0 elsewhere",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(a.Unfolded(chosen, indexed_functions.IndexedFunctionsDef), outside))
			}))
		packed := a.Have(
			"so the pack of a choice of T's labels on I is a choice of the grouped tensor's labels on S",
			Statement{
				Binders:    "∀t:(num → num → num).",
				Hypotheses: []string{"t ∈ indexed_functions(I, λi:num. λk:num. 0, T.labels)"},
				Conclusion: "«pack»(x, t) ∈ indexed_functions(S, λs:B. λk:num. 0, site_group(R, T, x).labels)",
			},
			Derive(func(a *Argument) {
				t := a.FixAs[Fun2[Nat, Nat, Nat]]()
				chosen := a.Assume()
				a.Show(
					"it picks one of the grouped tensor's labels at every site",
					everySite.Rw(),
					By(chosen, packedPicks.At(t), anySite))
			}))
		picks := a.Have(
			"conversely a choice z of the grouped tensor's labels on S "+
				"packs at each site a choice over the indices placed there",
			Statement{
				Binders:    "∀z:(B → num → num).",
				Hypotheses: []string{"z ∈ indexed_functions(S, λs:B. λk:num. 0, site_group(R, T, x).labels)"},
				Conclusion: "∀b:B. ∃w:(num → num → num). w ∈ «choices»(b) ∧ z(b) = label_pack(w)",
			},
			Derive(func(a *Argument) {
				z := a.FixAs[Fun2[B, Nat, Nat]]()
				grouped := a.Assume()
				b := a.FixAs[B]()
				a.Show(
					"z picks at b one of the grouped tensor's labels there, the packs of those choices",
					By(
						everySite,
						grouped,
						indexed_functions.IndexedFunctionsCoordinate.At(
							a.TermAs[Set[B]]("𝕌"),
							a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0"),
							a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("site_group(R, T, x).labels"),
							b,
							z),
						set_basic.InUniv))
			}))
		unpacked := a.Have(
			"so reading the label of each index i off z at x(i) unpacks z to a choice of T's labels on I",
			Statement{
				Binders:    "∀z:(B → num → num).",
				Hypotheses: []string{"z ∈ indexed_functions(S, λs:B. λk:num. 0, site_group(R, T, x).labels)"},
				Conclusion: "(λi:num. λj:num. z(x(i), num_pair(i, j))) ∈ " +
					"indexed_functions(I, λi:num. λk:num. 0, T.labels)",
			},
			Derive(func(a *Argument) {
				z := a.FixAs[Fun2[B, Nat, Nat]]()
				grouped := a.Assume()
				labelled := a.Have(
					"z packs at x(i) a choice w over the indices placed "+
						"there, and the label read off is w(i), a label of T",
					"∀i:num. (λj:num. z(x(i), num_pair(i, j))) ∈ T.labels(i)",
					Derive(func(a *Argument) {
						i := a.FixAs[Nat]()
						w, chosen := a.UnpackAs[Fun2[Nat, Nat, Nat]](GroupPremises(grouped, picks.At(z, x.Apply(i))), "w")
						read := a.Have(
							"the pack at x(i) reads back w(i)",
							"(λj:num. z(x(i), num_pair(i, j))) = w(i)",
							By(chosen, At(LabelPackEval, w, i)))
						a.Show(
							"i is placed at x(i), so w(i) is a label of T",
							ByIndex(read, chosen))
					}))
				a.Show(
					"on I the labels read off are T's, and off I T's one label is λk. 0",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(labelled, outside))
			}))
		repacked := a.Have(
			"and packing the unpacking of z gives z back: at each site b it packs the choice z packs there",
			Statement{
				Binders:    "∀z:(B → num → num).",
				Hypotheses: []string{"z ∈ indexed_functions(S, λs:B. λk:num. 0, site_group(R, T, x).labels)"},
				Conclusion: "«pack»(x, λi:num. λj:num. z(x(i), num_pair(i, j))) = z",
			},
			Derive(func(a *Argument) {
				z := a.FixAs[Fun2[B, Nat, Nat]]()
				grouped := a.Assume()
				a.Do(Funext())
				b := a.FixAs[B]("b")
				a.FixAs[Nat]()
				_, chosen := a.UnpackAs[Fun2[Nat, Nat, Nat]](GroupPremises(grouped, picks.At(z, b)), "w")
				parts := a.Conjuncts(
					chosen,
					"w is a choice over the indices placed at b",
					"z(b) is the pack of w")
				choiceW, packOfW := parts[0], parts[1]
				placedAtB := a.Have(
					"the family the unpacking places at b is w: at an index "+
						"placed at b it reads w off z(b), elsewhere both are λk. 0",
					"(λi:num. COND(x(i) = b, λj:num. z(x(i), num_pair(i, j)), λk:num. 0)) = w",
					By(packOfW, a.Unfolded(choiceW, indexed_functions.IndexedFunctionsDef), LabelPackEval))
				a.Show(
					"so its pack at b is the pack of w, which is z(b)",
					By(placedAtB, packOfW))
			}))
		a.Show(
			"unpacking is a two-sided inverse of packing between the "+
				"two sets of choices, and packing keeps the coefficient",
			SplitConj(
				Case(
					"packing is a bijection between the choices of T's labels on I and the grouped ones on S",
					By(
						unpackPack,
						repacked,
						packed,
						unpacked,
						Where(
							functions.TwoSidedInverseBijection,
							"g",
							a.TermAs[Fun[Fun2[B, Nat, Nat], Fun2[Nat, Nat, Nat]]](
								"λz:(B → num → num). λi:num. λj:num. z(x(i), num_pair(i, j))")))),
				Case(
					"the grouped coefficient at the pack of t is T's at the "+
						"families t places at the sites, read off in the fibres: t",
					Derive(func(a *Argument) {
						t := a.FixAs[Fun2[Nat, Nat, Nat]]()
						chosen := a.Assume()
						a.Show(
							"the pack of t packs at each site the family t "+
								"places there, a choice over the indices placed there",
							By(
								chosen,
								packedPicks.At(t),
								GroupCoeffPacking.At(R, T, x, a.TermAs[Fun3[B, Nat, Nat, Nat]]("«at»(x, t)"))))
					})),
			))
	}),
})}

// PlacedRestriction — a tensor T whose indices are placed by x at the sites
// of S is a restriction of a tensor U whose indices are placed there by y,
// when T's coefficients are U's transformed by one matrix N(s) at each site:
// the entry at s reads the families of labels each tensor places at s. The
// grouped tensors are tensors on S. A choice Y of the grouped T's labels on S
// is the pack of a choice t of T's labels, where the grouped coefficient is
// T's at t; that is the sum over U's choices u of the products of N, and the
// labels packed at s read back as the families placed there, so the sum is
// over the packs of U's choices, which are exactly the grouped U's choices
// on S. That is the matrix formula with the matrix at s reading its two labels
// back, and RestrictionByMatricesEverySite makes the grouped T a restriction
// of the grouped U on S.
var PlacedRestriction = placedRestrictionThm{family.Add(registry.ProofEntry{
	Name: "PlacedRestriction",
	Key:  "prop_7c9af8dedaf80cfa",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀I K:set(num). " +
			"∀S:set(B). " +
			"∀T U:site_tensor(A, num). " +
			"∀x y:(num → B). " +
			"∀N:(B → (num → num → num) → (num → num → num) → A).",
		Hypotheses: []string{
			"site_tensor_on(R, I, T)",
			"site_tensor_on(R, K, U)",
			"finite(S)",
			"image(x, I) ⊆ S",
			"image(y, K) ⊆ S",
			"∀s:B. ∀p q:(num → num → num). N(s, p, q) ∈ R.carrier",
			"∀t:(num → num → num). " +
				"    t ∈ indexed_functions(I, λi:num. λk:num. 0, T.labels) ⇒ " +
				"    T.coeff(t) = " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        indexed_functions(K, λi:num. λk:num. 0, U.labels), " +
				"        λu:(num → num → num). " +
				"            module_sum(R.mul, R.one, S, λs:B. N(s, «at»(x, t, s), «at»(y, u, s))) * U.coeff(u))",
		},
		Conclusion: "site_restriction(R, S, site_group(R, T, x), site_group(R, U, y))",
		Abbrev: Abbrev{
			// The product of the entries the matrices read off two choices of grouped
			// labels.
			{Name: "matrixProduct", Text: "λY:(B → num → num). λZ:(B → num → num). " +
				"    module_sum(R.mul, " +
				"        R.one, " +
				"        S, " +
				"        λs:B. N(s, «at»(x, «unpack»(Y(s)), s), «at»(y, «unpack»(Z(s)), s)))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I, K *Expr[Set[Nat]],
		S *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, Nat]],
		x, y *Arrow[Nat, B],
		N *Expr[Fun3[B, Op[Nat], Op[Nat], A]],
		onT, onU, finiteS, inSx, inSy, entries, formula Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		groupedT := a.Have(
			"T's indices grouped at their sites make a tensor on the image of I, so on S",
			"site_tensor_on(R, S, site_group(R, T, x))",
			By(onT, inSx, finiteS, Read(GroupOn, R).At(I, T, x), site_tensor.OnMono))
		groupedU := a.Have(
			"and U's on S likewise",
			"site_tensor_on(R, S, site_group(R, U, y))",
			By(onU, inSy, finiteS, Read(GroupOn, R).At(K, U, y), site_tensor.OnMono))
		packingT := a.Conjuncts(
			GroupPremises(site_tensor.OnOutside.Read(onT), inSx, At(GroupChoices, ring, I, S, T, x)),
			"packing T's choices of labels on I is one-to-one",
			"onto the grouped T's choices on S",
			"and keeps the coefficient")
		ontoT, keepsT := packingT[1], packingT[2]
		packingU := a.Conjuncts(
			GroupPremises(site_tensor.OnOutside.Read(onU), inSy, At(GroupChoices, ring, K, S, U, y)),
			"packing U's choices of labels on K is one-to-one",
			"onto the grouped U's choices on S",
			"and keeps the coefficient")
		oneToOneU, ontoU, keepsU := packingU[0], packingU[1], packingU[2]
		finiteChoices := a.Have(
			"U has finitely many choices of labels on K",
			"finite(indexed_functions(K, λi:num. λk:num. 0, U.labels))",
			ByIndex(site_tensor.OnFinite.Read(onU), site_tensor.OnLabelsFinite.Read(onU)))
		readBack := a.Have(
			"the family a label packed at s holds, placed back at s, is the family placed there",
			"∀z:(num → B). ∀t:(num → num → num). ∀s:B. "+
				"    «at»(z, «unpack»(label_pack(«at»(z, t, s))), s) = «at»(z, t, s)",
			Simp(Fwd(LabelPackEval)),
			Basic())
		grouped := a.Have(
			"the grouped coefficients satisfy the matrix formula, the matrix at s reading its two labels back",
			Statement{
				Binders:    "∀Y:(B → num → num).",
				Hypotheses: []string{"Y ∈ indexed_functions(S, λs:B. λk:num. 0, site_group(R, T, x).labels)"},
				Conclusion: "site_group(R, T, x).coeff(Y) = " +
					"module_sum(R.add, " +
					"    R.zero, " +
					"    indexed_functions(S, λs:B. λk:num. 0, site_group(R, U, y).labels), " +
					"    λZ:(B → num → num). «matrixProduct»(Y, Z) * site_group(R, U, y).coeff(Z))",
			},
			Derive(func(a *Argument) {
				a.FixAs[Fun2[B, Nat, Nat]]()
				inY := a.Assume()
				t, packs := a.ObtainAs[Fun2[Nat, Nat, Nat]](
					"Y is the pack of a choice t of T's labels on I",
					"∃t:(num → num → num). Y = «pack»(x, t) ∧ t ∈ indexed_functions(I, λi:num. λk:num. 0, T.labels)",
					By(inY, ontoT, set_basic.InImage))
				parts := a.Conjuncts(
					packs,
					"Y is the pack of t",
					"t is a choice of T's labels on I")
				isPack, chosen := parts[0], parts[1]
				termwise := a.Have(
					"at a choice u of U's labels, each packed label reads back as its "+
						"family, and the grouped coefficient at the pack of u is U's at u",
					Statement{
						Binders:    "∀u:(num → num → num).",
						Hypotheses: []string{"u ∈ indexed_functions(K, λi:num. λk:num. 0, U.labels)"},
						Conclusion: "module_sum(R.mul, R.one, S, λs:B. N(s, «at»(x, t, s), «at»(y, u, s))) * " +
							"U.coeff(u) = " +
							"«matrixProduct»(Y, «pack»(y, u)) * site_group(R, U, y).coeff(«pack»(y, u))",
					},
					Derive(func(a *Argument) {
						u := a.FixAs[Fun2[Nat, Nat, Nat]]()
						chosenU := a.Assume()
						a.Show(
							"Y packs t, and each packed label reads back as its family",
							isPack.Rw(),
							By(chosenU, keepsU.At(u), readBack))
					}))
				terms := a.Have(
					"each term of the sum over the grouped U's choices lies in the carrier",
					"∀Z:(B → num → num). «matrixProduct»(Y, Z) * site_group(R, U, y).coeff(Z) ∈ R.carrier",
					By(
						finiteS,
						entries,
						groupedU,
						site_tensor.OnCoeffIn.Read(R),
						comm_ring.MulIn.Read(R),
						finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(R))))
				a.Show(
					"T's coefficient at t, by the formula, reindexed along the packing of U's choices",
					CalcEq(
						Leg(
							a.TermAs[A]("T.coeff(t)"),
							"Y packs t, where the grouped coefficient is T's",
							isPack.Rw(),
							By(chosen, keepsT.At(t))),
						Leg(
							a.TermAs[A](
								"module_sum(R.add, "+
									"    R.zero, "+
									"    indexed_functions(K, λi:num. λk:num. 0, U.labels), "+
									"    λu:(num → num → num). "+
									"        module_sum(R.mul, R.one, S, λs:B. N(s, «at»(x, t, s), «at»(y, u, s))) * U.coeff(u))"),
							"the formula at t",
							By(chosen, formula.At(t))),
						Leg(
							a.TermAs[A](
								"module_sum(R.add, "+
									"    R.zero, "+
									"    indexed_functions(K, λi:num. λk:num. 0, U.labels), "+
									"    λu:(num → num → num). "+
									"        «matrixProduct»(Y, «pack»(y, u)) * site_group(R, U, y).coeff(«pack»(y, u)))"),
							"term by term",
							By(termwise, finite_sum.ModuleSumCongruence)),
						FinalLeg(
							"packing U's choices onto the grouped ones reindexes the sum",
							By(
								ontoU,
								oneToOneU,
								finiteChoices,
								terms,
								finite_sum.ModuleSumImage.Read(comm_ring.AddMonoidOn.Read(R)).At(
									a.TermAs[Set[Fun2[Nat, Nat, Nat]]]("indexed_functions(K, λi:num. λk:num. 0, U.labels)"),
									a.TermAs[Fun[Fun2[Nat, Nat, Nat], Fun2[B, Nat, Nat]]]("«pack»(y)"),
									a.TermAs[Fun[Fun2[B, Nat, Nat], A]](
										"λZ:(B → num → num). «matrixProduct»(Y, Z) * site_group(R, U, y).coeff(Z)"))))))
			}))
		a.Show(
			"the matrix at each site of S, reading its two labels back, takes the grouped U to the grouped T",
			By(
				groupedT,
				groupedU,
				entries,
				grouped,
				site_tensor.RestrictionByMatricesEverySite.Read(R).At(
					S,
					a.TermAs[SiteTensor[A, B]]("site_group(R, T, x)"),
					a.TermAs[SiteTensor[A, B]]("site_group(R, U, y)"),
					a.TermAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]](
						"λs:B. λv:(num → num). λw:(num → num). N(s, «at»(x, «unpack»(v), s), «at»(y, «unpack»(w), s))"))))
	}),
})}

// NetworkRestriction — a restriction by a network of local gates: T, placed by
// x, is a restriction of U, placed by y, when T's coefficient at a choice t is
// the sum over U's choices u of the product of the gate factors F(g, t, u) of a
// finite set G of gates times U's coefficient, each gate g sitting at the site
// σ(g) of S and reading only the families of labels the two tensors place
// there. The matrix at a site is the product of the gates sitting there. A gate
// sitting at s reads at the families placed at s what it reads at t and u, so
// the product over the sites of the matrices at those families is the product
// over the sites of the gates' products at t and u, which is the product over
// all the gates grouped by their sites (ModuleSumFibres). That is the
// hypothesis of PlacedRestriction at these matrices.
var NetworkRestriction = networkRestrictionThm{family.Add(registry.ProofEntry{
	Name: "NetworkRestriction",
	Key:  "prop_47b733bf35cfefe7",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀I K G:set(num). " +
			"∀S:set(B). " +
			"∀T U:site_tensor(A, num). " +
			"∀x y σ:(num → B). " +
			"∀F:(num → (num → num → num) → (num → num → num) → A).",
		Hypotheses: []string{
			"site_tensor_on(R, I, T)",
			"site_tensor_on(R, K, U)",
			"finite(S)",
			"image(x, I) ⊆ S",
			"image(y, K) ⊆ S",
			"finite(G)",
			"image(σ, G) ⊆ S",
			"∀g:num. ∀t u:(num → num → num). g ∈ G ⇒ F(g, t, u) ∈ R.carrier",
			"∀g:num. ∀t u:(num → num → num). g ∈ G ⇒ F(g, t, u) = F(g, «at»(x, t, σ(g)), «at»(y, u, σ(g)))",
			"∀t:(num → num → num). " +
				"    t ∈ indexed_functions(I, λi:num. λk:num. 0, T.labels) ⇒ " +
				"    T.coeff(t) = " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        indexed_functions(K, λi:num. λk:num. 0, U.labels), " +
				"        λu:(num → num → num). module_sum(R.mul, R.one, G, λg:num. F(g, t, u)) * U.coeff(u))",
		},
		Conclusion: "site_restriction(R, S, site_group(R, T, x), site_group(R, U, y))",
		Abbrev: Abbrev{
			// The matrix at the site s: the product of the gates sitting there.
			{Name: "matrix", Text: "λs:B. λp:(num → num → num). λq:(num → num → num). " +
				"    module_sum(R.mul, R.one, {g:num | g ∈ G ∧ σ(g) = s}, λg:num. F(g, p, q))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I, K, G *Expr[Set[Nat]],
		S *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, Nat]],
		x, y, σ *Arrow[Nat, B],
		F *Expr[Fun3[Nat, Op[Nat], Op[Nat], A]],
		onT, onU, finiteS, inSx, inSy, finiteG, inSσ, gates, local, formula Fact,
	) {
		products := comm_ring.MulMonoidOn.Read(R)
		entries := a.Have(
			"the matrix at each site, a product of carrier members, lies in the carrier",
			"∀s:B. ∀p q:(num → num → num). «matrix»(s, p, q) ∈ R.carrier",
			By(finiteG, gates, finite_set.FiniteRestrict, finite_sum.ModuleSumIn.Read(products)))
		sitting := a.Have(
			"a gate sitting at s reads at the families placed at s what it reads at t and u",
			Statement{
				Binders: "∀t u:(num → num → num). ∀s:B. ∀g:num.",
				Hypotheses: []string{
					"g ∈ G",
					"σ(g) = s",
				},
				Conclusion: "F(g, «at»(x, t, s), «at»(y, u, s)) = F(g, t, u)",
			},
			Derive(func(a *Argument) {
				t := a.FixAs[Fun2[Nat, Nat, Nat]]()
				u := a.FixAs[Fun2[Nat, Nat, Nat]]()
				a.FixAs[B]()
				g := a.FixAs[Nat]()
				placed := a.Conjuncts(
					a.Assume(),
					"g is a gate",
					"sitting at s")
				isGate, atS := placed[0], placed[1]
				a.Show(
					"s is the gate's own site, where it reads only the families placed there",
					By(Normalized, local.At(g, t, u), isGate, atS))
			}))
		weight := a.Have(
			"the product over the sites of the matrices at the "+
				"families placed there is the product of all the gates",
			"∀t u:(num → num → num). "+
				"    module_sum(R.mul, R.one, S, λs:B. «matrix»(s, «at»(x, t, s), «at»(y, u, s))) = "+
				"    module_sum(R.mul, R.one, G, λg:num. F(g, t, u))",
			Derive(func(a *Argument) {
				t := a.FixAs[Fun2[Nat, Nat, Nat]]()
				u := a.FixAs[Fun2[Nat, Nat, Nat]]()
				atSites := a.Have(
					"at each site the matrix at the families placed there is the matrix at t and u",
					"∀s:B. «matrix»(s, «at»(x, t, s), «at»(y, u, s)) = «matrix»(s, t, u)",
					a.ForEach(func(s *Expr[B]) Action {
						return By(sitting.At(t, u, s), finite_sum.ModuleSumCongruence)
					}))
				a.Show(
					"grouping the gates by their sites",
					CalcEq(
						Leg(
							a.TermAs[A]("module_sum(R.mul, R.one, S, λs:B. «matrix»(s, t, u))"),
							"site by site",
							By(atSites, finite_sum.ModuleSumCongruence)),
						FinalLeg(
							"the gates are the fibres of σ over the sites, which contain its image",
							By(finiteG, finiteS, inSσ, gates, finite_sum.ModuleSumFibres.Read(products)))))
			}))
		grouped := a.Have(
			"so T's coefficients are U's transformed by the matrices",
			Statement{
				Binders:    "∀t:(num → num → num).",
				Hypotheses: []string{"t ∈ indexed_functions(I, λi:num. λk:num. 0, T.labels)"},
				Conclusion: "T.coeff(t) = " +
					"module_sum(R.add, " +
					"    R.zero, " +
					"    indexed_functions(K, λi:num. λk:num. 0, U.labels), " +
					"    λu:(num → num → num). " +
					"        module_sum(R.mul, R.one, S, λs:B. «matrix»(s, «at»(x, t, s), «at»(y, u, s))) * " +
					"        U.coeff(u))",
			},
			Derive(func(a *Argument) {
				t := a.FixAs[Fun2[Nat, Nat, Nat]]()
				chosen := a.Assume()
				a.Show(
					"the formula at t, the product of the gates grouped by their sites",
					By(weight, chosen, formula.At(t)))
			}))
		a.Show(
			"the matrices at the sites take the grouped U to the grouped T",
			By(
				onT,
				onU,
				finiteS,
				inSx,
				inSy,
				entries,
				grouped,
				Read(PlacedRestriction, R).At(
					I, K, S, T, U, x, y, a.TermAs[Fun3[B, Op[Nat], Op[Nat], A]]("«matrix»"))))
	}),
})}

// GroupMap — a linear map at an index i of I, once the indices are placed at
// sites, is a restriction of the placed tensor: it acts at the site of i, on
// the one factor that reads i. The map is a network of gates, one at each index
// of I sitting at the site of its index: M at i and the identity at every other
// index, each reading the labels of its own index alone. At a choice t of the
// mapped tensor's labels, the gates' product at t with a label w of T put at i
// is M(t(i), w), every other gate comparing equal labels; at any other choice
// of T's labels some gate compares two different labels and the product is
// zero. So the sum over T's choices runs, one to one, over t with each label of
// T at i put there, and is the sum the map at i makes, the mapped tensor's
// coefficient at t; NetworkRestriction turns the gates into the restriction.
var GroupMap = groupMapThm{family.Add(registry.ProofEntry{
	Name: "GroupMap",
	Key:  "prop_c2033a76bba1406c",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀I:set(num). " +
			"∀i:num. " +
			"∀L:set(num → num). " +
			"∀M:((num → num) → (num → num) → A). " +
			"∀T:site_tensor(A, num). " +
			"∀x:(num → B).",
		Hypotheses: []string{
			"site_tensor_on(R, I, T)",
			"i ∈ I",
			"finite(L)",
			"∀v u:(num → num). M(v, u) ∈ R.carrier",
		},
		Conclusion: "site_restriction(R, " +
			"    image(x, I), " +
			"    site_group(R, site_map(R, i, L, M, T), x), " +
			"    site_group(R, T, x))",
		Abbrev: Abbrev{
			// The gate at the index j, M at i and the identity elsewhere, and the
			// product of the gates.
			{Name: "gate", Text: "λj:num. λt:(num → num → num). λu:(num → num → num). " +
				"    COND(j = i, M(t(j), u(j)), COND(t(j) = u(j), R.one, R.zero))"},
			{Name: "gateProduct", Text: "λt:(num → num → num). λu:(num → num → num). " +
				"    module_sum(R.mul, R.one, I, λj:num. «gate»(j, t, u))"},
			// t with the label w put at the index i.
			{Name: "put", Text: "λt:(num → num → num). λw:(num → num). λj:num. COND(j = i, w, t(j))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[Nat]],
		i *Expr[Nat],
		L *Expr[Set[Fun[Nat, Nat]]],
		M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
		T *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		onI, iInI, finiteL, entries Fact,
	) {
		products := comm_ring.MulMonoidOn.Read(R)
		sums := comm_ring.AddMonoidOn.Read(R)
		finiteI, finiteLabels, outside := site_tensor.OnFinite.Read(onI),
			site_tensor.OnLabelsFinite.Read(onI),
			site_tensor.OnOutside.Read(onI)
		coeffIn, coeffOut := site_tensor.OnChoiceCoeff.Read(onI), site_tensor.OnOffChoiceZero.Read(onI)
		gates := a.Have(
			"every gate, an entry of M, one or zero, lies in the carrier",
			"∀g:num. ∀t u:(num → num → num). «gate»(g, t, u) ∈ R.carrier",
			By(entries, comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R)))
		local := a.Have(
			"each gate reads only the labels at its own index, which the families placed at its site keep",
			Statement{
				Binders:    "∀g:num. ∀t u:(num → num → num).",
				Hypotheses: []string{"g ∈ I"},
				Conclusion: "«gate»(g, t, u) = «gate»(g, «at»(x, t, x(g)), «at»(x, u, x(g)))",
			},
			Basic())
		terms := a.Have(
			"each term of a sum over T's choices, a product of "+
				"gates times a coefficient of T, lies in the carrier",
			"∀t u:(num → num → num). «gateProduct»(t, u) * T.coeff(u) ∈ R.carrier",
			By(
				finiteI,
				gates,
				coeffIn,
				coeffOut,
				comm_ring.ZeroIn.Read(R),
				comm_ring.MulIn.Read(R),
				finite_sum.ModuleSumIn.Read(products)))
		formula := a.Have(
			"the mapped tensor's coefficient at t sums, over T's "+
				"choices u, the product of the gates times T's coefficient",
			Statement{
				Binders:    "∀t:(num → num → num).",
				Hypotheses: []string{"t ∈ indexed_functions(I, λj:num. λk:num. 0, site_map(R, i, L, M, T).labels)"},
				Conclusion: "site_map(R, i, L, M, T).coeff(t) = " +
					"module_sum(R.add, " +
					"    R.zero, " +
					"    indexed_functions(I, λj:num. λk:num. 0, T.labels), " +
					"    λu:(num → num → num). «gateProduct»(t, u) * T.coeff(u))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]()
				chosen := b.Assume()
				put := b.TermAs[Fun[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]]]("«put»(t)")
				labelsAtI := b.TermAs[Set[Fun[Nat, Nat]]]("T.labels(i)")
				choices := b.TermAs[Set[Fun2[Nat, Nat, Nat]]]("indexed_functions(I, λj:num. λk:num. 0, T.labels)")
				term := b.TermAs[Fun[Fun2[Nat, Nat, Nat], A]](
					"λu:(num → num → num). «gateProduct»(t, u) * T.coeff(u)")
				labelled := b.Have(
					"t puts a label of L at i and a label of T at every other index",
					"t(i) ∈ L ∧ (∀j:num. j ≠ i ⇒ t(j) ∈ T.labels(j))",
					BySets(b.Unfolded(chosen, indexed_functions.IndexedFunctionsDef), outside, iInI))
				atPut := b.Have(
					"at t with a label w put at i every gate but the one at "+
						"i compares equal labels, so the product is M(t(i), w)",
					"∀w:(num → num). «gateProduct»(t, «put»(t, w)) = M(t(i), w)",
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Nat]]()
						factors := c.TermAs[Fun[Nat, A]]("λj:num. «gate»(j, t, «put»(t, w))")
						ones := c.Have(
							"at an index of I other than i the gate compares t's label with itself, and is one",
							"∀j:num. j ∈ delete(I, i) ⇒ «gate»(j, t, «put»(t, w)) = R.one",
							BySets())
						c.Show(
							"the product splits into the gate at i, M(t(i), w), and the product of ones",
							CalcEq(
								Leg(
									c.TermAs[A](
										"«gate»(i, t, «put»(t, w)) * "+
											"module_sum(R.mul, R.one, delete(I, i), λj:num. «gate»(j, t, «put»(t, w)))"),
									"split the gate at i off the product",
									By(finiteI, iInI, gates, finite_sum.ModuleSumDelete.Read(products).At(I, i, factors))),
								FinalLeg(
									"the gate at i is M(t(i), w) and the other gates are one",
									By(
										ones,
										finiteI,
										entries,
										finite_set.FiniteDeleteImp,
										finite_sum.ModuleSumIdentity.Read(products).At(c.TermAs[Set[Nat]]("delete(I, i)"), factors),
										At(comm_monoid.RightIdentityOn.Read(products), c.TermAs[A]("M(t(i), w)"))))))
					}))
				putIn := b.Have(
					"t with a label of T put at i is a choice of T's labels on I",
					"∀w:(num → num). w ∈ T.labels(i) ⇒ «put»(t, w) ∈ indexed_functions(I, λj:num. λk:num. 0, T.labels)",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(labelled, outside, iInI))
				oneToOne := b.Have(
					"putting a label at i is one-to-one, the label put being read back at i",
					"injective_on(T.labels(i), «put»(t))",
					By(functions.InjectiveOnDef))
				offPuts := b.Have(
					"at any other choice u of T's labels some gate compares two different labels, and the term is zero",
					Statement{
						Binders: "∀u:(num → num → num).",
						Hypotheses: []string{
							"u ∈ indexed_functions(I, λj:num. λk:num. 0, T.labels)",
							"u ∉ image(«put»(t), T.labels(i))",
						},
						Conclusion: "«gateProduct»(t, u) * T.coeff(u) = R.zero",
					},
					Derive(func(c *Argument) {
						u := c.FixAs[Fun2[Nat, Nat, Nat]]()
						parts := c.Conjuncts(
							c.Assume(),
							"u is a choice of T's labels on I",
							"and not t with a label put at i")
						chosenU, other := parts[0], parts[1]
						apart := c.Have(
							"u differs from t at an index of I other than i, else it would be t with its own label put at i",
							"∃j:num. j ∈ I ∧ j ≠ i ∧ t(j) ≠ u(j)",
							By(
								other,
								chosenU,
								iInI,
								putIn.At(c.TermAs[Fun[Nat, Nat]]("u(i)")),
								indexed_functions.IndexedFunctionsCoordinate.At(
									I,
									c.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. λk:num. 0"),
									c.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("T.labels"),
									i,
									u),
								indexed_functions.IndexedFunctionsExtensional.At(
									I,
									c.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. λk:num. 0"),
									c.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("T.labels"),
									u,
									c.TermAs[Fun2[Nat, Nat, Nat]]("«put»(t, u(i))")),
								set_basic.InImage.At(put, labelsAtI, u)))
						j, differs := c.UnpackAs[Nat](apart, "j")
						factors := c.TermAs[Fun[Nat, A]]("λg:num. «gate»(g, t, u)")
						zero := c.Have(
							"the gate at j compares the different labels t(j) and u(j) and is zero, and so is the product",
							"«gateProduct»(t, u) = R.zero",
							By(
								finiteI,
								differs,
								gates,
								comm_ring.MulLeftZeroOn.Read(R),
								finite_sum.ModuleSumAbsorbing.Read(products).At(I, j, c.TermAs[A]("R.zero"), factors)))
						c.Show(
							"and zero times T's coefficient is zero",
							By(zero, chosenU, coeffIn, comm_ring.MulLeftZeroOn.Read(R)))
					}))
				b.Show(
					"the map at i sums over T's labels at i, which are t's "+
						"puts, and the other choices of T's labels add nothing",
					CalcEq(
						Leg(
							b.TermAs[A](
								"module_sum(R.add, R.zero, T.labels(i), λw:(num → num). M(t(i), w) * T.coeff(«put»(t, w)))"),
							"the map at i sums, over T's labels w at i, M(t(i), w) times T's coefficient at t with w put at i",
							Simp(Fwd(site_tensor.SiteMapDef)),
							By(labelled)),
						Leg(
							b.TermAs[A](
								"module_sum(R.add, "+
									"    R.zero, "+
									"    T.labels(i), "+
									"    λw:(num → num). «gateProduct»(t, «put»(t, w)) * T.coeff(«put»(t, w)))"),
							"M(t(i), w) is the product of the gates at t with w put at i",
							By(atPut, finite_sum.ModuleSumCongruence)),
						Leg(
							b.TermAs[A](
								"module_sum(R.add, "+
									"    R.zero, "+
									"    image(«put»(t), T.labels(i)), "+
									"    λu:(num → num → num). «gateProduct»(t, u) * T.coeff(u))"),
							"putting at i is one-to-one, so the sum runs over the puts",
							By(finiteLabels, oneToOne, terms, finite_sum.ModuleSumImage.Read(sums).At(labelsAtI, put, term))),
						FinalLeg(
							"T has finitely many choices of labels, the puts are among them, and off them every term vanishes",
							By(
								finiteI,
								finiteLabels,
								indexed_functions.IndexedFunctionsFinite.At(
									I,
									b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. λk:num. 0"),
									b.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("T.labels")),
								putIn,
								set_image.ImageSubsetIff,
								terms,
								offPuts,
								finite_sum.ModuleSumSupport.Read(sums).At(
									choices, b.TermAs[Set[Fun2[Nat, Nat, Nat]]]("image(«put»(t), T.labels(i))"), term)))))
			}))
		a.Show(
			"the gates at the indices of I, each at the site of its "+
				"index, take the placed tensor to the placed mapped tensor",
			By(
				onI,
				iInI,
				finiteL,
				entries,
				finiteI,
				gates,
				local,
				formula,
				Read(site_tensor.MapOn, R).At(I, i, L, M, T),
				finite_set.FiniteImage.At(x, I),
				set_order.SubsetRefl.At(a.TermAs[Set[B]]("image(x, I)")),
				Read(NetworkRestriction, R).At(
					I,
					I,
					I,
					a.TermAs[Set[B]]("image(x, I)"),
					a.TermAs[SiteTensor[A, Nat]]("site_map(R, i, L, M, T)"),
					T,
					x,
					x,
					x,
					a.TermAs[Fun3[Nat, Op[Nat], Op[Nat], A]]("«gate»"))))
	}),
})}

// GroupMapAtSite — a linear map M at an index i of a tensor on I, once the indices are placed at
// sites by x, is one linear map at the site x(i) of the placed tensor. Its new labels there are those
// of the placed mapped tensor, and its matrix reads two packed labels at i: where they agree at
// every other index, the entry of M at their labels at i, and zero elsewhere. Off x(i) no label
// moves. At a choice of the placed labels, the pack of a choice t of the mapped tensor's labels, the
// placed coefficient is the mapped one, the sum over T's labels u at i of M(t(i), u) times T's
// coefficient at t updated at i; the map at x(i) sums over the packed labels at x(i), and only the
// packs of t updated at i by some u survive its matrix, one for each u, with the same term.
var GroupMapAtSite = groupMapAtSiteThm{family.Add(registry.ProofEntry{
	Name: "GroupMapAtSite",
	Key:  "prop_d65a2d52eaaf51de",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀I:set(num). " +
			"∀i:num. " +
			"∀L:set(num → num). " +
			"∀M:((num → num) → (num → num) → A). " +
			"∀T:site_tensor(A, num). " +
			"∀x:(num → B).",
		Hypotheses: []string{
			"site_tensor_on(R, I, T)",
			"i ∈ I",
			"finite(L)",
			"∀v u:(num → num). M(v, u) ∈ R.carrier",
		},
		Conclusion: "«grouped» = " +
			"site_map(R, x(i), «grouped».labels(x(i)), «packedMatrix»(R, i, M), site_group(R, T, x))",
		Abbrev: Abbrev{
			// The mapped tensor, and placed at sites.
			{Name: "mapped", Text: "site_map(R, i, L, M, T)"},
			{Name: "grouped", Text: "site_group(R, «mapped», x)"},
			// M read on packed labels: where two packed labels agree at every index but i, the entry
			// of M at their labels at i; zero elsewhere.
			{Name: "packedMatrix", Text: "λR:ring_ops(A). " +
				"λi:num. " +
				"λM:((num → num) → (num → num) → A). " +
				"λv w:(num → num). " +
				"    COND(∀j:num. j ≠ i ⇒ «unpack»(v, j) = «unpack»(w, j), " +
				"        M(«unpack»(v, i), «unpack»(w, i)), " +
				"        R.zero)"},
			// The choice t with the label of the index i replaced by u, and its pack at x(i).
			{Name: "update", Text: "λt:(num → num → num). λi:num. λu:(num → num). λj:num. " +
				"    COND(j = i, u, t(j))"},
			{Name: "updatePack", Text: "λt:(num → num → num). λu:(num → num). " +
				"    «pack»(x, «update»(t, i, u), x(i))"},
			// The map at x(i) of the placed T, and the term at the label w of the sum it makes at the
			// pack of a choice t.
			{Name: "atSite", Text: "site_map(R, " +
				"    x(i), " +
				"    «grouped».labels(x(i)), " +
				"    «packedMatrix»(R, i, M), " +
				"    site_group(R, T, x))"},
			{Name: "term", Text: "λt:(num → num → num). λw:(num → num). " +
				"    «packedMatrix»(R, i, M, «pack»(x, t, x(i)), w) * " +
				"    site_group(R, T, x).coeff(λs:B. COND(s = x(i), w, «pack»(x, t, s)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A pack holds the label of the index j at the places num_pair(j, k).
		readBack := ctx.Lemma(
			"∀y:(num → num → num). ∀j:num. «unpack»(label_pack(y), j) = y(j)",
			func(a *Argument, y *Arrow2[Nat, Nat, Nat], j *Expr[Nat]) {
				a.Show(
					"the pack holds y(j, k) at num_pair(j, k)",
					Simp(Fwd(LabelPackEval)),
					Basic())
			})
		packedReadBack := ctx.Lemma(
			"∀x:(num → B). ∀t:(num → num → num). ∀s:B. ∀j:num. "+
				"    «unpack»(«pack»(x, t, s), j) = COND(x(j) = s, t(j), λk:num. 0)",
			func(a *Argument, x *Arrow[Nat, B], t *Arrow2[Nat, Nat, Nat], s *Expr[B], j *Expr[Nat]) {
				a.Show(
					"the pack at s holds t's label of j when x places j at s, the empty label otherwise",
					Simp(Fwd(LabelPackEval)),
					Basic())
			})
		// Updating a choice at i changes its pack at the site of i alone.
		updatedElsewhere := ctx.Lemma(Statement{
			Binders:    "∀x:(num → B). ∀t:(num → num → num). ∀i:num. ∀u:(num → num). ∀s:B.",
			Hypotheses: []string{"s ≠ x(i)"},
			Conclusion: "«pack»(x, «update»(t, i, u), s) = «pack»(x, t, s)",
		}, func(
			a *Argument,
			x *Arrow[Nat, B],
			t *Arrow2[Nat, Nat, Nat],
			i *Expr[Nat],
			u *Expr[Fun[Nat, Nat]],
			s *Expr[B],
			off Fact,
		) {
			same := a.Have(
				"x places i elsewhere, so at the indices placed at s the update reads t",
				"(λj:num. COND(x(j) = s, «update»(t, i, u, j), λk:num. 0)) = "+
					"(λj:num. COND(x(j) = s, t(j), λk:num. 0))",
				By(off))
			a.Show(
				"and the two choices pack alike",
				By(same))
		})
		// Off the site of i the placed labels do not move.
		offSite := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀i:num. " +
				"∀L:set(num → num). " +
				"∀M:((num → num) → (num → num) → A). " +
				"∀T:site_tensor(A, num). " +
				"∀x:(num → B). " +
				"∀s:B.",
			Hypotheses: []string{"s ≠ x(i)"},
			Conclusion: "«grouped».labels(s) = site_group(R, T, x).labels(s)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			i *Expr[Nat],
			L *Expr[Set[Fun[Nat, Nat]]],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			T *Expr[SiteTensor[A, Nat]],
			x *Arrow[Nat, B],
			s *Expr[B],
			off Fact,
		) {
			fibre := a.Have(
				"no index placed at s is i, and the map keeps T's labels at every other index",
				"∀j:num. x(j) = s ⇒ «mapped».labels(j) = T.labels(j)",
				By(off, site_tensor.SiteMapLabels.At(R, i, L, M, T)))
			choices := a.Have(
				"so the mapped tensor and T offer the same choices over those indices",
				"indexed_functions({j:num | x(j) = s}, λj:num. λk:num. 0, «mapped».labels) = "+
					"indexed_functions({j:num | x(j) = s}, λj:num. λk:num. 0, T.labels)",
				By(fibre, indexed_functions.IndexedFunctionsCongruence))
			a.Show(
				"and the same packs",
				By(choices, SiteGroupDef, site_tensor.SiteLabelsDef))
		})
		// The sum the map at x(i) makes at the pack of a choice t is the sum M makes at t: the
		// labels at x(i) whose term survives the matrix are the packs of t updated at i.
		reindex := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀I:set(num). " +
				"∀i:num. " +
				"∀M:((num → num) → (num → num) → A). " +
				"∀T:site_tensor(A, num). " +
				"∀x:(num → B). " +
				"∀t:(num → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, I, T)",
				"∀v u:(num → num). M(v, u) ∈ R.carrier",
				"∀j:num. j ≠ i ⇒ t(j) ∈ T.labels(j)",
			},
			Conclusion: "module_sum(R.add, R.zero, site_group(R, T, x).labels(x(i)), «term»(t)) = " +
				"module_sum(R.add, R.zero, T.labels(i), λu:(num → num). M(t(i), u) * T.coeff(«update»(t, i, u)))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			I *Expr[Set[Nat]],
			i *Expr[Nat],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			T *Expr[SiteTensor[A, Nat]],
			x *Arrow[Nat, B],
			t *Arrow2[Nat, Nat, Nat],
			onT, entries, offI Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			onGrouped := a.Have(
				"placed at sites, T is a tensor on the sites of I",
				"site_tensor_on(R, image(x, I), site_group(R, T, x))",
				ByStructure(R, onT))
			finite := a.Have(
				"both sums run over finitely many labels",
				"finite(site_group(R, T, x).labels(x(i))) ∧ finite(T.labels(i))",
				ByStructure(onGrouped, onT))
			coefficients := a.Have(
				"every coefficient of the placed T lies in the ring",
				"∀z:(B → num → num). site_group(R, T, x).coeff(z) ∈ R.carrier",
				By(onGrouped, site_tensor.OnCoeffIn.Read(R)))
			choices := a.Have(
				"t updated at i by a label of T chooses T's labels over the indices placed at every site",
				Statement{
					Binders:    "∀u:(num → num). ∀s:B.",
					Hypotheses: []string{"u ∈ T.labels(i)"},
					Conclusion: "(λj:num. COND(x(j) = s, «update»(t, i, u, j), λk:num. 0)) ∈ " +
						"indexed_functions({j:num | x(j) = s}, λj:num. λk:num. 0, T.labels)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("u")
					b.FixAs[B]("s")
					label := b.Assume()
					b.Show(
						"t's labels off i and u at i",
						Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
						BySets(offI, label))
				}))
			updates := a.Have(
				"so t updated at i by a label of T packs at x(i) to a label of the placed T",
				"∀u:(num → num). u ∈ T.labels(i) ⇒ «updatePack»(t, u) ∈ site_group(R, T, x).labels(x(i))",
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[Nat, Nat]]("u")
					label := b.Assume()
					b.Show(
						"the pack of a choice over the indices placed at x(i) is a label there",
						By(label, choices.At(u, x.Apply(i)), SiteGroupLabelPack))
				}))
			into := a.Have(
				"so the packs of the updates lie among the labels at x(i)",
				"image(«updatePack»(t), T.labels(i)) ⊆ site_group(R, T, x).labels(x(i))",
				By(updates, set_image.ImageSubsetIff))
			oneToOne := a.Have(
				"an update is read back at i, so different labels give different packs",
				"injective_on(T.labels(i), «updatePack»(t))",
				Unfold(functions.InjectiveOnDef),
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("u")
					b.FixAs[Fun[Nat, Nat]]("w")
					packsAlike := b.Assume()
					b.Show(
						"read the two packs back at i",
						By(
							packsAlike,
							At(packedReadBack, x, b.TermAs[Fun2[Nat, Nat, Nat]]("«update»(t, i, u)"), x.Apply(i), i),
							At(packedReadBack, x, b.TermAs[Fun2[Nat, Nat, Nat]]("«update»(t, i, w)"), x.Apply(i), i)))
				}))
			terms := a.Have(
				"every term lies in the ring: an entry of M or zero, times a coefficient of the placed T",
				"∀w:(num → num). «term»(t, w) ∈ R.carrier",
				By(entries, coefficients, comm_ring.MulIn.Read(R), comm_ring.ZeroIn.Read(R)))
			agreeing := a.Have(
				"a label at x(i) that reads t at every index but i is the pack of an update of t",
				Statement{
					Binders: "∀w:(num → num).",
					Hypotheses: []string{
						"w ∈ site_group(R, T, x).labels(x(i))",
						"∀j:num. j ≠ i ⇒ «unpack»(«pack»(x, t, x(i)), j) = «unpack»(w, j)",
					},
					Conclusion: "w ∈ image(«updatePack»(t), T.labels(i))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("w")
					given := b.Conjuncts(
						b.Assume(),
						"w is a label at x(i)",
						"and reads t at every index but i")
					label, agree := given[0], given[1]
					y, chosen := b.ObtainAs[Fun2[Nat, Nat, Nat]](
						"w packs a choice y of T's labels over the indices placed at x(i)",
						"∃y:(num → num → num). "+
							"    y ∈ indexed_functions({j:num | x(j) = x(i)}, λj:num. λk:num. 0, T.labels) ∧ w = label_pack(y)",
						By(label, SiteGroupLabel))
					parts := b.Conjuncts(
						chosen,
						"y is such a choice",
						"and w is its pack")
					choice, pack := parts[0], parts[1]
					readAgree := b.Have(
						"at every index but i, y reads t where x places the index at x(i), the empty label elsewhere",
						"∀j:num. j ≠ i ⇒ COND(x(j) = x(i), t(j), λk:num. 0) = y(j)",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							other := c.Assume()
							c.Show(
								"read w and the pack of t back at j",
								By(other, agree.At(j), pack, At(readBack, y, j), At(packedReadBack, x, t, x.Apply(i), j)))
						}))
					updated := b.Have(
						"so y is t updated at i by y(i), on the indices placed at x(i)",
						"y = λj:num. COND(x(j) = x(i), «update»(t, i, y(i), j), λk:num. 0)",
						By(readAgree))
					atI := b.Have(
						"x places i at x(i), so y(i) is a label of T at i",
						"y(i) ∈ T.labels(i)",
						ByIndex(choice))
					packs := b.Have(
						"and w is the pack of that update",
						"w = «updatePack»(t, y(i))",
						By(updated, pack))
					b.Show(
						"w lies among the packs of the updates",
						By(
							atI,
							packs,
							set_image.FunInImage.At(
								b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("«updatePack»(t)"),
								b.TermAs[Set[Fun[Nat, Nat]]]("T.labels(i)"),
								b.TermAs[Fun[Nat, Nat]]("y(i)"))))
				}))
			vanish := a.Have(
				"off the packs of the updates every term vanishes",
				Statement{
					Binders: "∀w:(num → num).",
					Hypotheses: []string{
						"w ∈ site_group(R, T, x).labels(x(i))",
						"w ∉ image(«updatePack»(t), T.labels(i))",
					},
					Conclusion: "«term»(t, w) = R.zero",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Fun[Nat, Nat]]("w")
					given := b.Conjuncts(
						b.Assume(),
						"w is a label at x(i)",
						"outside the packs of the updates")
					label, outside := given[0], given[1]
					b.Cases(b.Term("∀j:num. j ≠ i ⇒ «unpack»(«pack»(x, t, x(i)), j) = «unpack»(w, j)"))
					b.When(
						"a label reading t at every index but i would be the pack of an update",
						func(c *Argument, agree Fact) {
							c.Show(
								"and w is none",
								By(label, agree, outside, agreeing.At(w)))
						})
					b.Otherwise(
						"so w differs from the pack of t at an index other than i, where the matrix is zero",
						func(c *Argument, differs Fact) {
							zero := c.Have(
								"the entry of the matrix is zero",
								"«packedMatrix»(R, i, M, «pack»(x, t, x(i)), w) = R.zero",
								By(differs))
							c.Show(
								"and zero times a coefficient is zero",
								By(zero, coefficients, comm_ring.MulLeftZeroOn.Read(R)))
						})
				}))
			entry := a.Have(
				"at the pack of an update by u the matrix reads M at t(i) and u",
				"∀u:(num → num). «packedMatrix»(R, i, M, «pack»(x, t, x(i)), «updatePack»(t, u)) = M(t(i), u)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("u")
					updatedT := b.TermAs[Fun2[Nat, Nat, Nat]]("«update»(t, i, u)")
					agree := b.Have(
						"the two packs read the same label at every index but i",
						"∀j:num. j ≠ i ⇒ «unpack»(«pack»(x, t, x(i)), j) = «unpack»(«updatePack»(t, u), j)",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							other := c.Assume()
							c.Show(
								"at an index other than i the update is t",
								By(other, At(packedReadBack, x, t, x.Apply(i), j), At(packedReadBack, x, updatedT, x.Apply(i), j)))
						}))
					b.Show(
						"and at i they read t(i) and u",
						By(agree, At(packedReadBack, x, t, x.Apply(i), i), At(packedReadBack, x, updatedT, x.Apply(i), i)))
				}))
			coefficient := a.Have(
				"at the pack of an update the placed coefficient is T's at the update",
				Statement{
					Binders:    "∀u:(num → num).",
					Hypotheses: []string{"u ∈ T.labels(i)"},
					Conclusion: "site_group(R, T, x).coeff( " +
						"    λs:B. COND(s = x(i), «updatePack»(t, u), «pack»(x, t, s))) = " +
						"T.coeff(«update»(t, i, u))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[Nat, Nat]]("u")
					label := b.Assume()
					sitewise := b.Have(
						"off x(i) the packs of t are those of the update",
						"∀s:B. COND(s = x(i), «updatePack»(t, u), «pack»(x, t, s)) = «pack»(x, «update»(t, i, u), s)",
						Derive(func(c *Argument) {
							s := c.FixAs[B]("s")
							c.Cases(c.Term("s = x(i)"))
							c.When(
								"at x(i) both are the pack of the update",
								func(d *Argument, at Fact) {
									d.Show(
										"the site is x(i)",
										By(at))
								})
							c.Otherwise(
								"elsewhere the update packs as t does",
								func(d *Argument, other Fact) {
									d.Show(
										"x places i at x(i) alone",
										By(other, At(updatedElsewhere, x, t, i, u, s)))
								})
						}))
					packs := b.Have(
						"so the packs of t with the update at x(i) are the packs of the update",
						"(λs:B. COND(s = x(i), «updatePack»(t, u), «pack»(x, t, s))) = "+
							"(λs:B. «pack»(x, «update»(t, i, u), s))",
						By(sitewise))
					b.Show(
						"packing a choice keeps its coefficient",
						packs.Rw(),
						By(
							label,
							choices.At(u),
							At(GroupCoeffPacking,
								ops,
								T,
								x,
								b.TermAs[Fun3[B, Nat, Nat, Nat]]("λs:B. λj:num. COND(x(j) = s, «update»(t, i, u, j), λk:num. 0)"))))
				}))
			values := a.Have(
				"term by term, the update by u gives M(t(i), u) times T's coefficient at the update",
				Statement{
					Binders:    "∀u:(num → num).",
					Hypotheses: []string{"u ∈ T.labels(i)"},
					Conclusion: "«term»(t, «updatePack»(t, u)) = M(t(i), u) * T.coeff(«update»(t, i, u))",
				},
				By(entry, coefficient))
			a.Show(
				"sum over the labels of T at i through the packs of the updates",
				CalcEq(
					Leg(
						a.TermAs[A](
							"module_sum(R.add, R.zero, T.labels(i), λu:(num → num). «term»(t, «updatePack»(t, u)))"),
						"only the packs of the updates contribute, each once",
						ByModuleSum(R, finite, into, oneToOne, terms, vanish)),
					FinalLeg(
						"and each contributes M's entry times T's coefficient",
						ByModuleSum(values))))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			I *Expr[Set[Nat]],
			i *Expr[Nat],
			L *Expr[Set[Fun[Nat, Nat]]],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			T *Expr[SiteTensor[A, Nat]],
			x *Arrow[Nat, B],
			onT, active, finiteL, entries Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			onMapped := a.Have(
				"the map keeps T a tensor on I",
				"site_tensor_on(R, I, «mapped»)",
				By(onT, active, finiteL, entries, site_tensor.MapOn.Read(R)))
			onGrouped := a.Have(
				"placed at sites, the mapped tensor is a tensor on the sites of I",
				"site_tensor_on(R, image(x, I), «grouped»)",
				ByStructure(R, onMapped))
			onGroupedT := a.Have(
				"and so is T",
				"site_tensor_on(R, image(x, I), site_group(R, T, x))",
				ByStructure(R, onT))
			site := a.Have(
				"x(i) is a site of the image of I",
				"x(i) ∈ image(x, I)",
				By(active, set_image.FunInImage.At(x, I, i)))
			labelsAt := a.Have(
				"at x(i) the map at the site takes the placed mapped tensor's labels, and elsewhere neither moves",
				"∀s:B. «grouped».labels(s) = «atSite».labels(s)",
				Derive(func(b *Argument) {
					s := b.FixAs[B]("s")
					b.Cases(b.Term("s = x(i)"))
					b.When(
						"at x(i) both carry the placed mapped tensor's labels",
						func(c *Argument, at Fact) {
							c.Show(
								"by the labels of a site map",
								By(at, site_tensor.SiteMapLabels))
						})
					b.Otherwise(
						"off x(i) both carry the placed T's labels",
						func(c *Argument, other Fact) {
							c.Show(
								"by the labels of a site map and of the placed mapped tensor",
								By(other, At(offSite, ops, i, L, M, T, x, s), site_tensor.SiteMapLabels))
						})
				}))
			labels := a.Have(
				"so the two carry the same labels",
				"«grouped».labels = «atSite».labels",
				By(labelsAt))
			matrixIn := a.Have(
				"the entries of the matrix at x(i) lie in the ring",
				"∀v w:(num → num). «packedMatrix»(R, i, M, v, w) ∈ R.carrier",
				By(entries, comm_ring.ZeroIn.Read(R)))
			finiteNew := a.Have(
				"finitely many labels at x(i)",
				"finite(«grouped».labels(x(i)))",
				ByStructure(onGrouped))
			onAtSite := a.Have(
				"the map at x(i) keeps the placed T a tensor on the sites of I",
				"site_tensor_on(R, image(x, I), «atSite»)",
				By(onGroupedT, site, finiteNew, matrixIn, site_tensor.MapOn.Read(R)))
			offI := a.Have(
				"off I the mapped tensor has the one label λk. 0",
				"∀j:num. j ∉ I ⇒ «mapped».labels(j) = {λk:num. 0}",
				By(onMapped, site_tensor.OnOutside))
			packing := a.Have(
				"packing is onto the choices of the placed mapped tensor's labels, and keeps the coefficients",
				"image(λt:(num → num → num). λs:B. «pack»(x, t, s), "+
					"    indexed_functions(I, λj:num. λk:num. 0, «mapped».labels)) = "+
					"indexed_functions(image(x, I), λs:B. λk:num. 0, «grouped».labels) ∧ "+
					"(∀t:(num → num → num). "+
					"    t ∈ indexed_functions(I, λj:num. λk:num. 0, «mapped».labels) ⇒ "+
					"    «grouped».coeff(λs:B. «pack»(x, t, s)) = «mapped».coeff(t))",
				By(
					offI,
					set_order.SubsetRefl,
					GroupChoices.At(
						ops, I, a.TermAs[Set[B]]("image(x, I)"), a.TermAs[SiteTensor[A, Nat]]("«mapped»"), x)))
			packingParts := a.Conjuncts(
				packing,
				"packing is onto the choices",
				"and keeps the coefficients")
			onto, keeps := packingParts[0], packingParts[1]
			coefficients := a.Have(
				"the placed mapped tensor and the map at x(i) have the same coefficients",
				"∀z:(B → num → num). «grouped».coeff(z) = «atSite».coeff(z)",
				Derive(func(b *Argument) {
					z := b.FixAs[Fun2[B, Nat, Nat]]("z")
					b.Cases(b.Term("z ∈ indexed_functions(image(x, I), λs:B. λk:num. 0, «grouped».labels)"))
					b.Otherwise(
						"off the choices of labels both coefficients are zero",
						func(c *Argument, notChoice Fact) {
							c.Show(
								"the two carry the same labels",
								By(notChoice, labels, onGrouped, onAtSite, site_tensor.OnOffChoiceZero))
						})
					b.When(
						"a choice of labels is the pack of a choice t of the mapped tensor's labels",
						func(c *Argument, choice Fact) {
							inImage := c.Have(
								"z is a pack of a choice of the mapped tensor's labels",
								"z ∈ "+
									"image(λt:(num → num → num). λs:B. «pack»(x, t, s), "+
									"    indexed_functions(I, λj:num. λk:num. 0, «mapped».labels))",
								By(onto, choice))
							t, picked := c.ObtainAs[Fun2[Nat, Nat, Nat]](
								"z packs a choice t of the mapped tensor's labels",
								"∃t:(num → num → num). "+
									"    t ∈ indexed_functions(I, λj:num. λk:num. 0, «mapped».labels) ∧ z = (λs:B. «pack»(x, t, s))",
								By(
									inImage,
									set_basic.InImage.At(
										c.TermAs[Fun[Fun2[Nat, Nat, Nat], Fun2[B, Nat, Nat]]](
											"λt:(num → num → num). λs:B. «pack»(x, t, s)"),
										c.TermAs[Set[Fun2[Nat, Nat, Nat]]]("indexed_functions(I, λj:num. λk:num. 0, «mapped».labels)"),
										z)))
							tParts := c.Conjuncts(
								picked,
								"t is such a choice",
								"and z is its pack")
							chosen, isPack := tParts[0], tParts[1]
							offIndex := c.Have(
								"at every index but i, t reads a label of T",
								"∀j:num. j ≠ i ⇒ t(j) ∈ T.labels(j)",
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									other := d.Assume()
									d.Show(
										"t reads the mapped tensor's labels, which are T's off i",
										By(
											other,
											onMapped,
											chosen,
											site_tensor.WordLabelAtSite.At(ops, I, d.TermAs[SiteTensor[A, Nat]]("«mapped»"), t, j),
											site_tensor.SiteMapLabels.At(ops, i, L, M, T)))
								}))
							packedT := c.TermAs[Fun2[B, Nat, Nat]]("λs:B. «pack»(x, t, s)")
							atSiteChoice := c.Have(
								"the pack of t is a choice of the labels of the map at x(i)",
								"(λs:B. «pack»(x, t, s)) ∈ indexed_functions(image(x, I), λs:B. λk:num. 0, «atSite».labels)",
								By(choice, labels, isPack))
							c.Show(
								"read both coefficients at the pack of t",
								isPack.Rw(),
								CalcEq(
									Leg(
										c.TermAs[A]("«mapped».coeff(t)"),
										"packing keeps the coefficient",
										By(chosen, keeps.At(t))),
									Leg(
										c.TermAs[A](
											"module_sum(R.add, R.zero, T.labels(i), λu:(num → num). M(t(i), u) * T.coeff(«update»(t, i, u)))"),
										"the map at i applies the row of M at t(i)",
										By(onT, active, chosen, site_tensor.SiteMapCoefficient.At(ops, I, T, i, L, M, t))),
									Leg(
										c.TermAs[A]("module_sum(R.add, R.zero, site_group(R, T, x).labels(x(i)), «term»(t))"),
										"which is the sum the map at x(i) makes at the pack of t",
										By(R, onT, entries, offIndex, At(reindex, ops, I, i, M, T, x, t))),
									FinalLeg(
										"the map at x(i) applies the matrix row at the pack of t",
										By(
											onGroupedT,
											site,
											atSiteChoice,
											site_tensor.SiteMapCoefficient.At(
												ops,
												c.TermAs[Set[B]]("image(x, I)"),
												c.TermAs[SiteTensor[A, B]]("site_group(R, T, x)"),
												x.Apply(i),
												c.TermAs[Set[Fun[Nat, Nat]]]("«grouped».labels(x(i))"),
												c.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«packedMatrix»(R, i, M)"),
												packedT)))))
						})
				}))
			coefficientsEq := a.Have(
				"so the two have the same coefficients",
				"«grouped».coeff = «atSite».coeff",
				By(coefficients))
			a.Show(
				"a tensor is its labels and its coefficients",
				By(labels, coefficientsEq, site_tensor.SiteTensorData.Ext))
		})
	}),
})}

// GroupRestriction — placing indices at sites keeps restrictions: a
// restriction of U on the indices I, with the indices placed by x, is a
// restriction of the placed U on the sites the indices of I are placed at.
// Read by the definition, U is a tensor on I and maps, each at an index of I,
// take U to T one after another. Each map keeps a tensor on I (MapOn), and
// placed it is a restriction of the placed tensor (GroupMap); restrictions
// compose, so rule induction along the maps carries both through any number
// of them. With no map at all T is U, whose placing is a tensor on the image
// of I (GroupOn) and a restriction of itself.
var GroupRestriction = groupRestrictionThm{family.Add(registry.ProofEntry{
	Name: "GroupRestriction",
	Key:  "prop_b1fec8d1d70dc626",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀I:set(num). ∀T U:site_tensor(A, num). ∀x:(num → B).",
		Hypotheses: []string{"site_restriction(R, I, T, U)"},
		Conclusion: "site_restriction(R, image(x, I), site_group(R, T, x), site_group(R, U, x))",
		Abbrev: Abbrev{
			// One map at an index of I takes Y to X.
			{Name: "oneMap", Text: "λX:site_tensor(A, num). " +
				"λY:site_tensor(A, num). " +
				"∃s:num. " +
				"∃L:set(num → num). " +
				"∃M:((num → num) → (num → num) → A). " +
				"    s ∈ I ∧ finite(L) ∧ (∀v u:(num → num). M(v, u) ∈ R.carrier) ∧ X = site_map(R, s, L, M, Y)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[Nat]],
		T, U *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, B],
		restriction Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		sites := a.TermAs[Set[B]]("image(x, I)")
		oneMap := a.TermAs[Fun2[SiteTensor[A, Nat], SiteTensor[A, Nat], Bool]]("«oneMap»")
		maps := a.Conjuncts(
			a.Unfolded(restriction, site_tensor.SiteRestrictionDef),
			"U is a tensor on I",
			"and maps, each at an index of I, take U to T")
		onU, reaches := maps[0], maps[1]
		placed := a.Have(
			"maps at indices of I applied one after another keep a tensor "+
				"on I, and placed they are a restriction of the placed tensor",
			Statement{
				Binders: "∀X Y:site_tensor(A, num).",
				Hypotheses: []string{
					"transitive_closure(«oneMap», X, Y)",
					"site_tensor_on(R, I, Y)",
				},
				Conclusion: "site_tensor_on(R, I, X) ∧ " +
					"site_restriction(R, image(x, I), site_group(R, X, x), site_group(R, Y, x))",
			},
			ByInduction(closure.TransitiveClosureInduct,
				Case(
					"a single map at an index s of I keeps a tensor on I, "+
						"and placed it is a restriction of the placed tensor",
					Derive(func(b *Argument) {
						b.FixAs[SiteTensor[A, Nat]]("X")
						Y := b.FixAs[SiteTensor[A, Nat]]("Y")
						step := b.Assume()
						onY := b.Assume()
						s, L, M, mapped := b.Unpack3As[Nat, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
							step, "s", "L", "M")
						b.Show(
							"X is the map at s applied to Y",
							By(
								Normalized,
								mapped,
								onY,
								Read(site_tensor.MapOn, R).At(I, s, L, M, Y),
								Read(GroupMap, R).At(I, s, L, M, Y, x)))
					})),
				Case(
					"two runs of such maps, one after the other, are one run, and their restrictions compose",
					Derive(func(b *Argument) {
						b.FixAs[SiteTensor[A, Nat]]("X")
						b.FixAs[SiteTensor[A, Nat]]("Y")
						b.FixAs[SiteTensor[A, Nat]]("Z")
						runs := b.Assume()
						onZ := b.Assume()
						b.Show(
							"Z on I puts Y on I and then X, and the two placed restrictions compose",
							By(
								runs,
								onZ,
								At(
									site_tensor.RestrictionTrans,
									ring,
									sites,
									b.TermAs[SiteTensor[A, B]]("site_group(R, X, x)"),
									b.TermAs[SiteTensor[A, B]]("site_group(R, Y, x)"),
									b.TermAs[SiteTensor[A, B]]("site_group(R, Z, x)"))))
					}))))
		a.Show(
			"T is U, whose placing is a restriction of itself, or comes from U by such maps",
			By(
				reaches,
				onU,
				placed.At(T, U),
				Read(GroupOn, R).At(I, U, x),
				At(site_tensor.RestrictionRefl, ring, sites, a.TermAs[SiteTensor[A, B]]("site_group(R, U, x)")),
				closure.ReflexiveTransitiveClosureDef.At(oneMap, T, U)))
	}),
})}
