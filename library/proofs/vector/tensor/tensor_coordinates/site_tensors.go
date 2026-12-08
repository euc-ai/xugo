// site_tensors.go — the site tensors of coordinate arrays: the coefficients
// of a tensor on K as an array on K, and the tensor product and the one-site
// maps read through the juxtaposition of two arrays.

package tensor_coordinates

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// CoeffArray — the coefficients of a tensor on K are an array on K, read over
// any labels that are the tensor's at the sites of K: they vanish off its
// choices of labels over K, which are finitely many and are the choices of
// those labels, and they lie in the ring.
var CoeffArray = coeffArrayThm{family.Add(registry.ProofEntry{
	Name: "CoeffArray",
	Key:  "prop_460523bb4c4db0d9",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀K:set(B). ∀T:site_tensor(A, B). ∀L:(B → set(num → num)).",
		Hypotheses: []string{
			"site_tensor_on(R, K, T)",
			"∀s:B. s ∈ K ⇒ L(s) = T.labels(s)",
		},
		Conclusion: "T.coeff ∈ («coords»(L, K)).carrier",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		K *Expr[Set[B]],
		T *Expr[site_tensor.SiteTensor[A, B]],
		L *Expr[Fun[B, Set[Fun[Nat, Nat]]]],
		onK, agree Fact,
	) {
		noLabel := a.TermAs[labelChoice]("λs:B. λk:num. 0")
		labelsOfT := a.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("T.labels")
		support := a.Have(
			"T vanishes off its choices of labels over K",
			"fun_support(R.zero, T.coeff) ⊆ «box»(T.labels, K)",
			BySets(site_tensor.OnOffChoiceZero.Read(onK)))
		a.Show(
			"those choices are finitely many and are the choices "+
				"of L's labels, and the coefficients lie in the ring",
			Simp(Fwd(free_module.FreeModuleRecordDef), Fwd(function_module.FiniteSuppMember)),
			By(
				site_tensor.OnFinite.Read(onK),
				site_tensor.OnLabelsFinite.Read(onK),
				site_tensor.OnChoiceCoeff.Read(onK),
				site_tensor.OnOffChoiceZero.Read(onK),
				agree,
				support,
				comm_ring.ZeroIn.Read(R),
				indexed_functions.IndexedFunctionsCongruence.At(K, noLabel, L, labelsOfT),
				indexed_functions.IndexedFunctionsFinite.At(K, noLabel, labelsOfT),
				finite_set.FiniteSubset.At(
					a.TermAs[Set[labelChoice]]("fun_support(R.zero, T.coeff)"),
					a.TermAs[Set[labelChoice]]("«box»(T.labels, K)"))))
	}),
})}

// JoinProduct — for an array u on S and an array v on J ∖ S, the tensor on J
// whose coefficients are their juxtaposition and the tensor product of the
// tensors u and v are each a restriction of the other: they differ only in
// how a label at a site is spelled. A label w of L at a site of S is, in the
// product, the pair of w with λk. 0, and at a site of J ∖ S the pair of λk. 0
// with w; the half of a product's label on its site's side of the cut takes it
// back, and the two relabelings are inverse. Relabeled site by site, a choice
// y of labels over J becomes the pairing of its part on S with its part on
// J ∖ S, where the product's coefficient is u's at the one part times v's at
// the other: the juxtaposition's at y. So the two restrict to each other
// (RestrictionBothWays).
var JoinProduct = joinProductThm{family.Add(registry.ProofEntry{
	Name: "JoinProduct",
	Key:  "prop_eaf5ec7a1a320ce1",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀L:(B → set(num → num)). ∀u v:((B → num → num) → A).",
		Hypotheses: []string{
			"finite(J)",
			"S ⊆ J",
			"∀s:B. finite(L(s))",
			"u ∈ («coords»(L, S)).carrier",
			"v ∈ («coords»(L, J ∖ S)).carrier",
		},
		Conclusion: "site_restriction(R, J, «juxtaposed», «product») ∧ " +
			"site_restriction(R, J, «product», «juxtaposed»)",
		Abbrev: Abbrev{
			{Name: "juxtaposed", Text: "«onSites»(L, J, «join»(L, u, v))"},
			{Name: "product", Text: "site_product(R, «onSites»(L, S, u), «onSites»(L, J ∖ S, v))"},
			// A label w at the site s as a label of the product: w in the half
			// of the pair on s's side of the cut, λk. 0 in the other.
			{Name: "pairing", Text: "λs:B. λw:(num → num). " +
				"    label_pair(COND(s ∈ S, w, λk:num. 0), COND(s ∈ J ∖ S, w, λk:num. 0))"},
			// And back: the half of a label of the product on s's side of the cut.
			{Name: "half", Text: "λs:B. λw:(num → num). COND(s ∈ S, λk:num. w(2 * k), λk:num. w(2 * k + 1))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		boxOfArray := ctx.Lemma(
			"∀K:set(B). ∀L:(B → set(num → num)). ∀w:((B → num → num) → A). "+
				"    «box»(«onSites»(L, K, w).labels, K) = «box»(L, K)",
			func(
				a *Argument,
				K *Expr[Set[B]],
				L *Expr[Fun[B, Set[Fun[Nat, Nat]]]],
				w *Expr[Fun[Fun2[B, Nat, Nat], A]],
			) {
				a.Show(
					"the tensor's labels are L's at the sites of K, and a choice over K reads its labels only there",
					Simp(Fwd(site_tensor.SiteLabelsDef)),
					By(indexed_functions.IndexedFunctionsCongruence.At(
						K,
						a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0"),
						a.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("λt:B. COND(t ∈ K, L(t), {λk:num. 0})"),
						L)))
			})
		arrayOn := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀K:set(B). ∀L:(B → set(num → num)). ∀w:((B → num → num) → A).",
			Hypotheses: []string{
				"finite(K)",
				"∀s:B. finite(L(s))",
				"∀y:(B → num → num). w(y) ∈ R.carrier",
				"∀y:(B → num → num). y ∉ «box»(L, K) ⇒ w(y) = R.zero",
			},
			Conclusion: "site_tensor_on(R, K, «onSites»(L, K, w))",
		}, func(
			a *Argument,
			R *Expr[module_record.RingOps[A]],
			K *Expr[Set[B]],
			L *Expr[Fun[B, Set[Fun[Nat, Nat]]]],
			w *Expr[Fun[Fun2[B, Nat, Nat], A]],
			finiteK, finiteL, inCarrier, zeroOff Fact,
		) {
			a.Show(
				"the labels are L's on K and λk. 0 off K, finitely many, and the "+
					"coefficients are w's, in the carrier and zero off the choices over K",
				Simp(
					Fwd(site_tensor.SiteTensorOnDef),
					Fwd(site_tensor.SiteLabelsDef),
					Fwd(site_tensor.SiteCoeffDef)),
				By(finiteK, finiteL, inCarrier, zeroOff, At(boxOfArray, K, L, w), finite_set.FiniteSing))
		})
		pairLabel := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀T U:site_tensor(A, B). ∀s:B. ∀p q:(num → num).",
			Hypotheses: []string{
				"p ∈ T.labels(s)",
				"q ∈ U.labels(s)",
			},
			Conclusion: "label_pair(p, q) ∈ site_product(R, T, U).labels(s)",
		}, func(
			a *Argument,
			R *Expr[module_record.RingOps[A]],
			T, U *Expr[site_tensor.SiteTensor[A, B]],
			s *Expr[B],
			p, q *Arrow[Nat, Nat],
			inT, inU Fact,
		) {
			a.Show(
				"the product's labels at s are the pairs of a label of each factor there",
				Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef)),
				BySets(inT, inU))
		})
		partLabels := ctx.Lemma(Statement{
			Binders: "∀K J:set(B). " +
				"∀L:(B → set(num → num)). " +
				"∀w:((B → num → num) → A). " +
				"∀y:(B → num → num). " +
				"∀s:B.",
			Hypotheses: []string{
				"K ⊆ J",
				"y ∈ «box»(L, J)",
			},
			Conclusion: "normalize_on(K, λk:num. 0, y, s) ∈ «onSites»(L, K, w).labels(s)",
		}, func(
			a *Argument,
			K, J *Expr[Set[B]],
			L *Expr[Fun[B, Set[Fun[Nat, Nat]]]],
			w *Expr[Fun[Fun2[B, Nat, Nat], A]],
			y *Arrow2[B, Nat, Nat],
			s *Expr[B],
			inside, choice Fact,
		) {
			a.Show(
				"on K the part of y is y's label, one of L's since "+
					"K lies in J; off K it is λk. 0, the one label there",
				Simp(Fwd(site_tensor.SiteLabelsDef), Fwd(functions.NormalizeOnDef)),
				CondRewrite(),
				BySets(inside, choice, indexed_functions.IndexedFunctionsCoordinate))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J, S *Expr[Set[B]],
			L *Expr[Fun[B, Set[Fun[Nat, Nat]]]],
			u, v *Expr[Fun[Fun2[B, Nat, Nat], A]],
			finiteJ, cut, finiteL, uIn, vIn Fact,
		) {
			ring := a.TermAs[module_record.RingOps[A]]("R")
			rest := a.TermAs[Set[B]]("J ∖ S")
			join := a.TermAs[Fun[Fun2[B, Nat, Nat], A]]("«join»(L, u, v)")
			first := a.TermAs[site_tensor.SiteTensor[A, B]]("«onSites»(L, S, u)")
			second := a.TermAs[site_tensor.SiteTensor[A, B]]("«onSites»(L, J ∖ S, v)")
			juxtaposed := a.TermAs[site_tensor.SiteTensor[A, B]]("«juxtaposed»")
			product := a.TermAs[site_tensor.SiteTensor[A, B]]("«product»")
			uArray := a.Simplified(
				uIn,
				Fwd(free_module.FreeModuleRecordDef),
				Fwd(function_module.FiniteSuppDef))
			vArray := a.Simplified(
				vIn,
				Fwd(free_module.FreeModuleRecordDef),
				Fwd(function_module.FiniteSuppDef))
			onFirst := a.Have(
				"u, an array on S, is a tensor on S, a finite part of J",
				"site_tensor_on(R, S, «onSites»(L, S, u))",
				By(finiteJ, cut, finiteL, uArray, finite_set.FiniteSubset.At(S, J), At(arrayOn, ring, S, L, u)))
			onSecond := a.Have(
				"and v a tensor on J ∖ S",
				"site_tensor_on(R, J ∖ S, «onSites»(L, J ∖ S, v))",
				By(finiteJ, finiteL, vArray, finite_set.FiniteDiff.At(J, S), At(arrayOn, ring, rest, L, v)))
			onProduct := a.Have(
				"both are tensors on J, which contains S and J ∖ S, and so is their product",
				"site_tensor_on(R, J, «product»)",
				By(
					finiteJ,
					cut,
					onFirst,
					onSecond,
					set_order.SubsetDiff.At(J, S),
					At(site_tensor.OnMono, ring, S, J, first),
					At(site_tensor.OnMono, ring, rest, J, second),
					Read(site_tensor.ProductOn, R)))
			entries := a.Have(
				"the juxtaposition's entries lie in the carrier: products of entries of u and v, or zero",
				"∀y:(B → num → num). «join»(L, u, v, y) ∈ R.carrier",
				By(uArray, vArray, comm_ring.MulIn.Read(R), comm_ring.ZeroIn.Read(R)))
			onJuxtaposed := a.Have(
				"so the juxtaposition, zero off the choices over J, is a tensor on J",
				"site_tensor_on(R, J, «juxtaposed»)",
				By(finiteJ, finiteL, entries, At(arrayOn, ring, J, L, join)))
			forth := a.Have(
				"pairing takes the juxtaposition's labels at a site of J to the product's",
				"∀s:B. ∀w:(num → num). s ∈ J ∧ w ∈ «juxtaposed».labels(s) ⇒ «pairing»(s, w) ∈ «product».labels(s)",
				Derive(func(b *Argument) {
					s := b.FixAs[B]("s")
					b.FixAs[Fun[Nat, Nat]]("w")
					label := b.Assume()
					halves := b.Have(
						"w on its side of the cut and λk. 0 on the other are labels of the two factors at s",
						"COND(s ∈ S, w, λk:num. 0) ∈ «onSites»(L, S, u).labels(s) ∧ "+
							"COND(s ∈ J ∖ S, w, λk:num. 0) ∈ «onSites»(L, J ∖ S, v).labels(s)",
						Simp(Fwd(site_tensor.SiteLabelsDef)),
						BySets(label))
					b.Show(
						"so their pair is a label of the product at s",
						By(
							halves,
							At(
								pairLabel,
								ring,
								first,
								second,
								s,
								b.TermAs[Fun[Nat, Nat]]("COND(s ∈ S, w, λk:num. 0)"),
								b.TermAs[Fun[Nat, Nat]]("COND(s ∈ J ∖ S, w, λk:num. 0)"))))
				}))
			back := a.Have(
				"the half of a label of the product at a site of J is a label "+
					"of the juxtaposition, and pairing it gives the label back",
				Statement{
					Binders:    "∀s:B. ∀w:(num → num).",
					Hypotheses: []string{"s ∈ J", "w ∈ «product».labels(s)"},
					Conclusion: "«half»(s, w) ∈ «juxtaposed».labels(s) ∧ «pairing»(s, «half»(s, w)) = w",
				},
				Derive(func(b *Argument) {
					b.FixAs[B]("s")
					b.FixAs[Fun[Nat, Nat]]("w")
					parts := b.Conjuncts(
						b.Assume(),
						"s lies in J",
						"w is a label of the product at s")
					_, _, paired := b.Unpack2(
						b.Simplified(parts[1], Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef)), "p", "q")
					pair := b.Conjuncts(
						paired,
						"p is a label of the first factor at s",
						"q is a label of the second",
						"w pairs p with q")
					b.Show(
						"the half of w on s's side of the cut is p or q, a label of L, "+
							"and the other half is λk. 0, so pairing the one half back gives w",
						pair[2].Rw(),
						Simp(Fwd(site_tensor.LabelPairEval), Fwd(site_tensor.SiteLabelsDef)),
						By(parts[0], pair[0], pair[1], set_basic.InDiff, set_basic.InSing))
				}))
			coefficients := a.Have(
				"at a choice y of the juxtaposition's labels its "+
					"coefficient is the product's at y relabeled by pairing",
				Statement{
					Binders:    "∀y:(B → num → num).",
					Hypotheses: []string{"y ∈ «box»(«juxtaposed».labels, J)"},
					Conclusion: "«juxtaposed».coeff(y) = " +
						"«product».coeff(λs:B. COND(s ∈ J, «pairing»(s, y(s)), λk:num. 0))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[B, Nat, Nat]]("y")
					choice := b.Assume()
					copied := b.Have(
						"relabeled by pairing, y pairs its part on S with its part on "+
							"the rest of J; off J both parts are λk. 0, whose pair is λk. 0",
						"(λs:B. COND(s ∈ J, «pairing»(s, y(s)), λk:num. 0)) = "+
							"(λs:B. label_pair(normalize_on(S, λk:num. 0, y, s), normalize_on(J ∖ S, λk:num. 0, y, s)))",
						Funext(),
						Simp(Fwd(functions.NormalizeOnDef)),
						BySets(cut, site_tensor.LabelPairZero))
					b.Show(
						"there the product's coefficient is u's at y's part on S "+
							"times v's at its part on J ∖ S, the juxtaposition's at y",
						copied.Rw(),
						By(
							choice,
							At(boxOfArray, J, L, join),
							cut,
							set_order.SubsetDiff.At(J, S),
							At(partLabels, S, J, L, u, y),
							At(partLabels, rest, J, L, v, y),
							site_tensor.ProductCoeffPairing.At(
								ring,
								first,
								second,
								b.TermAs[Fun2[B, Nat, Nat]]("normalize_on(S, λk:num. 0, y)"),
								b.TermAs[Fun2[B, Nat, Nat]]("normalize_on(J ∖ S, λk:num. 0, y)")),
							site_tensor.SiteCoeffDef))
				}))
			a.Show(
				"pairing and halving are inverse relabelings that keep the "+
					"coefficients, so each tensor is a restriction of the other",
				By(
					onJuxtaposed,
					onProduct,
					forth,
					back,
					coefficients,
					site_tensor.RestrictionBothWays.Read(R).At(
						J,
						juxtaposed,
						product,
						a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("«pairing»"),
						a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("«half»"))))
		})
	}),
})}

// SiteMapJoin — a linear map M at a site s of S, with the labels K there
// afterwards, acts on the juxtaposition of an array u on S and an array v on
// J ∖ S through u alone: it is the juxtaposition of M applied to u with v. In
// the coordinates of CutTensorIsomorphism the map reads as f ⊗ id, for f what
// M does to the arrays on S, taking u ⊗ v to f(u) ⊗ v. Both sides carry K
// at s, L's labels at the other sites of J and λk. 0 off J, so they agree
// once their coefficients do at every choice y. At a choice of the new labels
// over J the map sums, over the labels w of L at s, M(y(s), w) times the
// juxtaposition at y with w put at s: u at y's part on S with w put at s,
// times v at y's part on J ∖ S, which a label put at s leaves alone. v's
// factor comes out of the sum, and what is left is M applied to u at y's
// part on S, a choice of the new labels over S. At any other y the right side
// is zero, and so is the left: y fails the map's test, a label of K at s and
// one of the tensor at every other site, which a choice of the new labels
// would pass.
var SiteMapJoin = siteMapJoinThm{family.Add(registry.ProofEntry{
	Name: "SiteMapJoin",
	Key:  "prop_a6414ef38886d195",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J S:set(B). " +
			"∀L:(B → set(num → num)). " +
			"∀s:B. " +
			"∀K:set(num → num). " +
			"∀M:((num → num) → (num → num) → A). " +
			"∀u v:((B → num → num) → A).",
		Hypotheses: []string{
			"S ⊆ J",
			"s ∈ S",
			"finite(L(s))",
			"∀p q:(num → num). M(p, q) ∈ R.carrier",
			"u ∈ («coords»(L, S)).carrier",
			"v ∈ («coords»(L, J ∖ S)).carrier",
		},
		Conclusion: "site_map(R, s, K, M, «onSites»(L, J, «join»(L, u, v))) = " +
			"«onSites»(«relabeled», J, «join»(«relabeled», site_map(R, s, K, M, «onSites»(L, S, u)).coeff, v))",
		Abbrev: Abbrev{
			// The labels after the map: K at s, L's at every other site.
			{Name: "relabeled", Text: "λt:B. COND(t = s, K, L(t))"},
			// The choice y with the label w put at s.
			{Name: "put", Text: "λy:(B → num → num). λw:(num → num). λt:B. COND(t = s, w, y(t))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		L *Expr[Fun[B, Set[Fun[Nat, Nat]]]],
		s *Expr[B],
		K *Expr[Set[Fun[Nat, Nat]]],
		M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
		u, v *Expr[coordArray],
		cut, sInS, finiteL, entries, uIn, vIn Fact,
	) {
		relabeled := a.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("«relabeled»")
		zero := a.TermAs[Fun[Nat, Nat]]("λk:num. 0")
		sInJ := a.Have(
			"s lies in S, a part of J",
			"s ∈ J",
			BySets(sInS, cut))
		labels := a.Have(
			"both sides carry K at s, L's labels at the other sites of J and λk. 0 off J",
			"site_map(R, s, K, M, «onSites»(L, J, «join»(L, u, v))).labels = "+
				"«onSites»(«relabeled», "+
				"    J, "+
				"    «join»(«relabeled», site_map(R, s, K, M, «onSites»(L, S, u)).coeff, v)).labels",
			Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteLabelsDef)),
			By(sInJ))
		values := a.Have(
			"the entries of the arrays u and v lie in the ring",
			"∀z:(B → num → num). u(z) ∈ R.carrier ∧ v(z) ∈ R.carrier",
			By(uIn, vIn, function_module.FiniteSuppMember))
		passes := a.Have(
			"a choice of the new labels over a set of sites Q holding s "+
				"passes the test of the map at s on a tensor with L's labels on Q",
			Statement{
				Binders:    "∀Q:set(B). ∀z:(B → num → num).",
				Hypotheses: []string{"s ∈ Q", "z ∈ «box»(«relabeled», Q)"},
				Conclusion: "z(s) ∈ K ∧ (∀t:B. t ≠ s ⇒ z(t) ∈ COND(t ∈ Q, L(t), {λk:num. 0}))",
			},
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			By(set_basic.InSing))
		parts := a.Have(
			"a label put at s, a site of S, is put into the part on S and leaves the part on J ∖ S alone",
			"∀y:(B → num → num). ∀w:(num → num). "+
				"    normalize_on(S, λk:num. 0, «put»(y, w)) = «put»(normalize_on(S, λk:num. 0, y), w) ∧ "+
				"    normalize_on(J ∖ S, λk:num. 0, «put»(y, w)) = normalize_on(J ∖ S, λk:num. 0, y)",
			Simp(Fwd(functions.NormalizeOnDef)),
			BySets(sInS))
		coefficients := a.Have(
			"the two sides have the same coefficient at every choice y",
			"site_map(R, s, K, M, «onSites»(L, J, «join»(L, u, v))).coeff = "+
				"«onSites»(«relabeled», "+
				"    J, "+
				"    «join»(«relabeled», site_map(R, s, K, M, «onSites»(L, S, u)).coeff, v)).coeff",
			Funext(),
			Derive(func(b *Argument) {
				y := b.FixAs[labelChoice]("y")
				b.Cases(b.Term("y ∈ «box»(«relabeled», J)"))
				b.When(
					"y is a choice of the new labels over J",
					func(c *Argument, chosen Fact) {
						part := c.TermAs[labelChoice]("normalize_on(S, λk:num. 0, y)")
						rest := c.TermAs[labelChoice]("normalize_on(J ∖ S, λk:num. 0, y)")
						putIn := c.Have(
							"with a label w of L put at s, y is a choice of L's labels over J",
							"∀w:(num → num). w ∈ L(s) ⇒ «put»(y, w) ∈ «box»(L, J)",
							Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
							BySets(sInJ, c.Unfolded(chosen, indexed_functions.IndexedFunctionsDef)))
						terms := c.Have(
							"each term of the map's sum is M(y(s), w) times u's entry at "+
								"y's part on S with w put at s times v's at y's part on J ∖ S",
							Statement{
								Binders:    "∀w:(num → num).",
								Hypotheses: []string{"w ∈ L(s)"},
								Conclusion: "M(y(s), w) * «join»(L, u, v, «put»(y, w)) = " +
									"M(y(s), w) * u(«put»(normalize_on(S, λk:num. 0, y), w)) * v(normalize_on(J ∖ S, λk:num. 0, y))",
							},
							Derive(func(d *Argument) {
								w := d.FixAs[Fun[Nat, Nat]]("w")
								label := d.Assume()
								joined := d.Have(
									"y with w put at s is a choice of L's labels over J whose "+
										"parts are y's part on S with w put at s and y's part on J ∖ S",
									"«join»(L, u, v, «put»(y, w)) = "+
										"u(«put»(normalize_on(S, λk:num. 0, y), w)) * v(normalize_on(J ∖ S, λk:num. 0, y))",
									By(putIn.At(w), label, parts.At(y, w)))
								d.Show(
									"the three factors regroup in the ring",
									ByArith(
										R,
										joined,
										values.At(d.TermAs[labelChoice]("«put»(normalize_on(S, λk:num. 0, y), w)")),
										values.At(rest),
										entries.At(d.TermAs[Fun[Nat, Nat]]("y(s)"), w)))
							}))
						c.Show(
							"the map sums over L's labels at s; v's entry at y's part "+
								"on J ∖ S comes out of the sum, leaving the map's sum on u",
							CalcEq(
								Leg(
									c.TermAs[A](
										"module_sum(R.add, R.zero, L(s), λw:(num → num). M(y(s), w) * «join»(L, u, v, «put»(y, w)))"),
									"y passes the map's test, and the tensor's labels at s, a site of J, are L's",
									Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteCoeffDef), Fwd(site_tensor.SiteLabelsDef)),
									By(passes.At(J, y), sInJ, chosen)),
								Leg(
									c.TermAs[A](
										"module_sum(R.add, "+
											"    R.zero, "+
											"    L(s), "+
											"    λw:(num → num). "+
											"        M(y(s), w) * "+
											"        u(«put»(normalize_on(S, λk:num. 0, y), w)) * "+
											"        v(normalize_on(J ∖ S, λk:num. 0, y)))"),
									"term by term",
									By(terms, finite_sum.ModuleSumCongruence)),
								Leg(
									c.TermAs[A](
										"module_sum(R.add, "+
											"    R.zero, "+
											"    L(s), "+
											"    λw:(num → num). M(y(s), w) * u(«put»(normalize_on(S, λk:num. 0, y), w))) * "+
											"v(normalize_on(J ∖ S, λk:num. 0, y))"),
									"v's entry comes out of the finite sum",
									By(
										finiteL,
										values,
										entries,
										comm_ring.MulIn.Read(R),
										ring.RightDistribSumOn.Read(comm_ring.RingOn.Read(R)).AsFact().At(
											c.TermAs[Set[Fun[Nat, Nat]]]("L(s)"),
											c.TermAs[A]("v(normalize_on(J ∖ S, λk:num. 0, y))"),
											c.TermAs[Fun[Fun[Nat, Nat], A]](
												"λw:(num → num). M(y(s), w) * u(«put»(normalize_on(S, λk:num. 0, y), w))")))),
								FinalLeg(
									"y's part on S, a choice of the new labels over S with y's label at s, passes the map's test on u",
									Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteCoeffDef), Fwd(site_tensor.SiteLabelsDef)),
									By(
										passes.At(S, part),
										sInS,
										chosen,
										cut,
										At(BoxRestrict, J, S, relabeled, y),
										functions.NormalizeOnDef.At(S, zero, y)))))
					})
				b.Otherwise(
					"y is no choice of the new labels over J",
					func(c *Argument, notChosen Fact) {
						inBox := c.Have(
							"were y to pass the map's test, it would be a choice of the new labels over J",
							"y(s) ∈ K ∧ (∀t:B. t ≠ s ⇒ y(t) ∈ COND(t ∈ J, L(t), {λk:num. 0})) ⇒ y ∈ «box»(«relabeled», J)",
							Derive(func(d *Argument) {
								test := d.Conjuncts(
									d.Assume(),
									"y puts a label of K at s",
									"and a label of the tensor at every other site")
								offJ := d.Have(
									"off J, which holds s, the tensor's one label is λk. 0",
									"∀t:B. t ∉ J ⇒ y(t) = λk:num. 0",
									By(test[1], sInJ, set_basic.InSing))
								d.Show(
									"so y puts a label of K at s, one of L at every other site of J and λk. 0 off J",
									Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
									By(test[0], test[1], offJ, sInJ))
							}))
						c.Show(
							"so the map's coefficient at y is zero, as the right side is",
							Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteCoeffDef), Fwd(site_tensor.SiteLabelsDef)),
							By(notChosen, inBox))
					})
			}))
		a.Show(
			"tensors with the same labels and coefficients are equal",
			By(labels, coefficients, site_tensor.SiteTensorData.Ext))
	}),
})}
