// site_maps.go — the labels of a tensor after a map at one site.
//
// The map at one site whose matrix is that of a map of labels carries a word to the word relabeled
// at that site.
//
// The map at one site by the diagonal matrix that keeps some labels carries a tensor to the tensor
// of its format that keeps its coefficients at those labels.

package site_tensor

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteMapLabels — a map at the site s gives the tensor the labels L at s and leaves its labels at
// every other site as they are.
var SiteMapLabels = siteMapLabelsThm{family.Add(registry.ProofEntry{
	Name: "SiteMapLabels",
	Key:  "prop_be2d576d6782a042",
	Build: family.Theorem(
		"∀R:ring_ops(A). "+
			"∀s:B. "+
			"∀L:set(num → num). "+
			"∀M:((num → num) → (num → num) → A). "+
			"∀T:site_tensor(A, B). "+
			"    site_map(R, s, L, M, T).labels(s) = L ∧ "+
			"    (∀t:B. t ≠ s ⇒ site_map(R, s, L, M, T).labels(t) = T.labels(t))",
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			s *Expr[B],
			L *Expr[Set[Fun[Nat, Nat]]],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			T *Expr[SiteTensor[A, B]],
		) {
			a.Show(
				"the mapped tensor's labels are L at s and T's elsewhere",
				By(SiteMapDef, SiteLabelsDef))
		}),
})}

// WordMap — the map at the site s onto the labels N by the matrix of a map ψ of labels carries the
// word of a choice w to the word of w with its label at s replaced by ψ of it, the labels at s
// becoming N: in the row of the matrix at a choice y only the old label w(s) meets the word, so the
// row sum is one exactly where y is the relabeled word, and the relabeled word is a choice of the new
// labels.
var WordMap = wordMapThm{family.Add(registry.ProofEntry{
	Name: "WordMap",
	Key:  "prop_d9f0d69d8a8e0b6f",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀L:(B → set(num → num)). " +
			"∀w:(B → num → num). " +
			"∀s:B. " +
			"∀N:set(num → num). " +
			"∀ψ:((num → num) → num → num).",
		Hypotheses: []string{
			"finite(L(s))",
			"∀t:B. w(t) ∈ L(t)",
			"ψ(w(s)) ∈ N",
		},
		Conclusion: "site_map(R, s, N, label_matrix(R, ψ), site_word(R, L, w)) = " +
			"site_word(R, λt:B. COND(t = s, N, L(t)), «moved»)",
		Abbrev: Abbrev{
			{Name: "moved", Text: "λt:B. COND(t = s, ψ(w(s)), w(t))"},
			{Name: "at", Text: "λy:(B → num → num). λu:(num → num). λt:B. COND(t = s, u, y(t))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		L *Arrow[B, Set[Fun[Nat, Nat]]],
		w *Arrow[B, Fun[Nat, Nat]],
		s *Expr[B],
		N *Expr[Set[Fun[Nat, Nat]]],
		ψ *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
		finiteLabels, choice, image Fact,
	) {
		indicator := a.Have(
			"a value one or zero lies in the ring",
			"∀P:bool. COND(P, R.one, R.zero) ∈ R.carrier",
			By(comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R)))
		relabeled := a.Have(
			"a choice is the relabeled word exactly when it reads "+
				"ψ(w(s)) at s and gives back w once w(s) is put there",
			"∀y:(B → num → num). y = «moved» ⇔ y(s) = ψ(w(s)) ∧ «at»(y, w(s)) = w",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[B, Nat, Nat]]("y")
				b.Iff()
				b.Forward(
					"the relabeled word reads ψ(w(s)) at s and w elsewhere",
					func(c *Argument, moved Fact) {
						c.Show(
							"so it is w again once w(s) is put back",
							By(moved))
					})
				b.Backward(
					"a choice reading ψ(w(s)) at s and w elsewhere",
					func(c *Argument, agrees Fact) {
						c.Show(
							"is the relabeled word",
							By(agrees))
					})
			}))
		offWord := a.Have(
			"in the row at y, a label u other than w(s) puts the choice off the word, so its term vanishes",
			Statement{
				Binders:    "∀y:(B → num → num). ∀u:(num → num).",
				Hypotheses: []string{"u ≠ w(s)"},
				Conclusion: "label_matrix(R, ψ, y(s), u) * COND(«at»(y, u) = w, R.one, R.zero) = R.zero",
			},
			Simp(Fwd(LabelMatrixDef)),
			By(comm_ring.MulRightZeroOn.Read(R), indicator))
		atWord := a.Have(
			"the term at w(s) is one exactly at the relabeled word",
			"∀y:(B → num → num). "+
				"    label_matrix(R, ψ, y(s), w(s)) * COND(«at»(y, w(s)) = w, R.one, R.zero) = "+
				"    COND(y = «moved», R.one, R.zero)",
			Simp(Fwd(LabelMatrixDef)),
			By(
				comm_ring.MulRightZeroOn.Read(R),
				comm_ring.MulLeftZeroOn.Read(R),
				comm_ring.OneIn.Read(R),
				comm_ring.ZeroIn.Read(R),
				comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(R)),
				indicator,
				relabeled))
		row := a.Have(
			"so the row sum at y is one exactly at the relabeled word",
			"∀y:(B → num → num). "+
				"    module_sum(R.add, "+
				"        R.zero, "+
				"        L(s), "+
				"        λu:(num → num). label_matrix(R, ψ, y(s), u) * COND(«at»(y, u) = w, R.one, R.zero)) = "+
				"    COND(y = «moved», R.one, R.zero)",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[B, Nat, Nat]]("y")
				terms := b.Have(
					"every term of the row lies in the ring",
					"∀u:(num → num). label_matrix(R, ψ, y(s), u) * COND(«at»(y, u) = w, R.one, R.zero) ∈ R.carrier",
					Simp(Fwd(LabelMatrixDef)),
					By(comm_ring.MulIn.Read(R), indicator))
				b.Show(
					"only the label w(s) of L(s) contributes",
					By(
						finiteLabels,
						choice.At(s),
						offWord.At(y),
						atWord.At(y),
						terms,
						finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(R)).At(
							b.TermAs[Set[Fun[Nat, Nat]]]("L(s)"),
							b.TermAs[Fun[Nat, Nat]]("w(s)"),
							b.TermAs[Fun[Fun[Nat, Nat], A]](
								"λu:(num → num). label_matrix(R, ψ, y(s), u) * COND(«at»(y, u) = w, R.one, R.zero)"))))
			}))
		formula := a.Have(
			"at a choice y the map reads the row sum where y lies in the new labels, and zero elsewhere",
			"∀y:(B → num → num). "+
				"    site_map(R, s, N, label_matrix(R, ψ), site_word(R, L, w)).coeff(y) = "+
				"    COND(y(s) ∈ N ∧ (∀t:B. t ≠ s ⇒ y(t) ∈ L(t)), "+
				"        module_sum(R.add, "+
				"            R.zero, "+
				"            L(s), "+
				"            λu:(num → num). label_matrix(R, ψ, y(s), u) * COND(«at»(y, u) = w, R.one, R.zero)), "+
				"        R.zero)",
			By(SiteMapDef, SiteWordDef, SiteLabelsDef, SiteCoeffDef))
		atMoved := a.Have(
			"the relabeled word lies in the new labels, so there the coefficient is one",
			"site_map(R, s, N, label_matrix(R, ψ), site_word(R, L, w)).coeff(«moved») = R.one",
			By(
				formula.At(a.TermAs[Fun2[B, Nat, Nat]]("«moved»")),
				row.At(a.TermAs[Fun2[B, Nat, Nat]]("«moved»")),
				choice,
				image))
		coefficients := a.Have(
			"the coefficients of the map at the word are those of the relabeled word",
			"∀y:(B → num → num). "+
				"    site_map(R, s, N, label_matrix(R, ψ), site_word(R, L, w)).coeff(y) = "+
				"    COND(y = «moved», R.one, R.zero)",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[B, Nat, Nat]]("y")
				b.Cases(Equal(y, b.TermAs[Fun2[B, Nat, Nat]]("«moved»")))
				b.When(
					"at the relabeled word the coefficient is one",
					func(c *Argument, isMoved Fact) {
						c.Show(
							"as the word's is",
							By(isMoved, atMoved))
					})
				b.Otherwise(
					"at any other choice the row sum is zero",
					func(c *Argument, notMoved Fact) {
						c.Show(
							"and so is the coefficient",
							By(notMoved, formula.At(y), row.At(y)))
					})
			}))
		labels := a.Have(
			"the map's labels are N at s and L elsewhere, the relabeled word's",
			"site_map(R, s, N, label_matrix(R, ψ), site_word(R, L, w)).labels = "+
				"site_word(R, λt:B. COND(t = s, N, L(t)), «moved»).labels",
			By(SiteMapDef, SiteWordDef, SiteLabelsDef))
		a.Show(
			"the two tensors have one format and one set of coefficients",
			By(coefficients, labels, SiteTensorData.Ext, SiteWordDef, SiteCoeffDef))
	}),
})}

// SiteMapKeepsLabels — the map at the site s whose matrix is the diagonal of ones at the labels of
// V and zeros elsewhere carries a tensor U on J to the tensor Q of U's format that has U's
// coefficient at a choice whose label at s lies in V and zero at every other choice. In the row of
// the matrix at a choice y of U's labels only the label y(s) contributes, so the row sum is U's
// coefficient at y where y(s) lies in V and zero elsewhere, as Q's coefficient is; off U's labels
// both tensors vanish.
var SiteMapKeepsLabels = siteMapKeepsLabelsThm{family.Add(registry.ProofEntry{
	Name: "SiteMapKeepsLabels",
	Key:  "prop_90d7ba97fa9a775f",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀U Q:site_tensor(A, B). ∀s:B. ∀V:set(num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, U)",
			"site_tensor_on(R, J, Q)",
			"Q.labels = U.labels",
			"∀y:(B → num → num). y(s) ∈ V ⇒ Q.coeff(y) = U.coeff(y)",
			"∀y:(B → num → num). y(s) ∉ V ⇒ Q.coeff(y) = R.zero",
		},
		Conclusion: "site_map(R, s, U.labels(s), «keep», U) = Q",
		Abbrev: Abbrev{
			{Name: "keep", Text: "λu v:(num → num). COND(u = v ∧ v ∈ V, R.one, R.zero)"},
			{Name: "at", Text: "λy:(B → num → num). λu:(num → num). λt:B. COND(t = s, u, y(t))"},
			{Name: "row", Text: "λy:(B → num → num). " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        U.labels(s), " +
				"        λu:(num → num). «keep»(y(s), u) * U.coeff(«at»(y, u)))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		U, Q *Expr[SiteTensor[A, B]],
		s *Expr[B],
		V *Expr[Set[Fun[Nat, Nat]]],
		onU, onQ, sameLabels, kept, dropped Fact,
	) {
		inRing := a.Have(
			"the coefficients of U lie in the ring",
			"∀z:(B → num → num). U.coeff(z) ∈ R.carrier",
			By(onU, OnCoeffIn.Read(R)))
		finiteLabels := a.Have(
			"U has finitely many labels at s",
			"finite(U.labels(s))",
			By(onU, SiteTensorOnDef))
		row := a.Have(
			"the row sum at a choice y with a label of U at s is U's "+
				"coefficient at y where y(s) lies in V, and zero elsewhere",
			"∀y:(B → num → num). y(s) ∈ U.labels(s) ⇒ «row»(y) = COND(y(s) ∈ V, U.coeff(y), R.zero)",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[B, Nat, Nat]]("y")
				inLabels := b.Assume()
				back := b.Have(
					"putting y(s) back at s gives y",
					"«at»(y, y(s)) = y",
					BySets())
				terms := b.Have(
					"every term of the row lies in the ring",
					"∀u:(num → num). «keep»(y(s), u) * U.coeff(«at»(y, u)) ∈ R.carrier",
					By(comm_ring.MulIn.Read(R), comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R), inRing))
				offDiagonal := b.Have(
					"off the diagonal the matrix is zero",
					"∀u:(num → num). u ≠ y(s) ⇒ «keep»(y(s), u) = R.zero",
					BySets())
				others := b.Have(
					"so the term of a label other than y(s) vanishes",
					"∀u:(num → num). u ∈ U.labels(s) ∧ u ≠ y(s) ⇒ «keep»(y(s), u) * U.coeff(«at»(y, u)) = R.zero",
					By(comm_ring.MulLeftZeroOn.Read(R), inRing, offDiagonal))
				diagonal := b.Have(
					"the term at y(s) is U's coefficient at y where y(s) lies in V, and zero elsewhere",
					"«keep»(y(s), y(s)) * U.coeff(«at»(y, y(s))) = COND(y(s) ∈ V, U.coeff(y), R.zero)",
					By(
						inRing,
						back,
						comm_ring.MulLeftZeroOn.Read(R),
						comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(R))))
				single := b.Have(
					"the row sum is its term at y(s)",
					"«row»(y) = «keep»(y(s), y(s)) * U.coeff(«at»(y, y(s)))",
					ByModuleSum(finiteLabels, inLabels, terms, others, R))
				b.Show(
					"which is the value claimed",
					By(single, diagonal))
			}))
		formula := a.Have(
			"at a choice y the map reads the row sum where y carries labels of U, and zero elsewhere",
			"∀y:(B → num → num). "+
				"    site_map(R, s, U.labels(s), «keep», U).coeff(y) = "+
				"    COND(y(s) ∈ U.labels(s) ∧ (∀t:B. t ≠ s ⇒ y(t) ∈ U.labels(t)), «row»(y), R.zero)",
			By(SiteMapDef, SiteCoeffDef))
		labels := a.Have(
			"the map keeps the labels of U, which are those of Q",
			"site_map(R, s, U.labels(s), «keep», U).labels = Q.labels",
			By(sameLabels, SiteMapDef, SiteLabelsDef))
		coefficients := a.Have(
			"the coefficients of the map are those of Q",
			"∀y:(B → num → num). site_map(R, s, U.labels(s), «keep», U).coeff(y) = Q.coeff(y)",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[B, Nat, Nat]]("y")
				offLabels := b.Have(
					"off the labels of U the tensor Q, with those labels, vanishes",
					"¬(y(s) ∈ U.labels(s) ∧ (∀t:B. t ≠ s ⇒ y(t) ∈ U.labels(t))) ⇒ Q.coeff(y) = R.zero",
					Derive(func(c *Argument) {
						outside := c.Assume()
						c.Show(
							"a nonzero coefficient of a tensor on J sits on its labels",
							By(outside, sameLabels, onQ, At(NonzeroAtLabels, c.TermAs[RingOps[A]]("R"), J, Q, y)))
					}))
				b.Show(
					"on the labels the row sum is U's coefficient or zero, as Q's coefficient is",
					By(formula.At(y), row.At(y), kept.At(y), dropped.At(y), offLabels))
			}))
		a.Show(
			"the two tensors have one format and one set of coefficients",
			By(coefficients, labels, SiteTensorData.Ext))
	}),
})}

// SiteMapCoefficient — a local map at a site s, by a matrix M from the labels of the tensor at s to
// new labels L, has at a word y the coefficient obtained by applying the row of M at y's label at s
// to the tensor's coefficients at the words that put each label u of s in y's place; and each of
// those words is a word of the tensor.
var SiteMapCoefficient = siteMapCoefficientThm{family.Add(registry.ProofEntry{
	Name: "SiteMapCoefficient",
	Key:  "prop_6577af7013fab3dc",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(B). " +
			"∀T:site_tensor(A, B). " +
			"∀s:B. " +
			"∀L:set(num → num). " +
			"∀M:((num → num) → (num → num) → A). " +
			"∀y:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"s ∈ J",
			"y ∈ «Words»(J, site_map(R, s, L, M, T).labels)",
		},
		Conclusion: "site_map(R, s, L, M, T).coeff(y) = " +
			"module_sum(R.add, " +
			"    R.zero, " +
			"    T.labels(s), " +
			"    λu:(num → num). M(y(s), u) * T.coeff(«updated»(y, s, u))) ∧ " +
			"(∀u:(num → num). u ∈ T.labels(s) ⇒ «updated»(y, s, u) ∈ «Words»(J, T.labels))",
		Abbrev: Abbrev{
			// The words on the sites J with labels L: a label of L(s) at every site s of J, the empty label off J.
			{Name: "Words", Text: "λJ:set(B). λL:(B → set(num → num)). " +
				"    indexed_functions(J, λs:B. λk:num. 0, L)"},
			// The word x with its label at the site s replaced by w.
			{Name: "updated", Text: "λx:(B → num → num). λs:B. λw:(num → num). λt:B. COND(t = s, w, x(t))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		s *Expr[B],
		L *Expr[Set[Fun[Nat, Nat]]],
		M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
		y *Arrow2[B, Nat, Nat],
		onT, active, word Fact,
	) {
		mapped := a.Simplified(
			word,
			Fwd(SiteMapDef),
			Fwd(SiteLabelsDef),
			Fwd(indexed_functions.IndexedFunctionsDef))
		kept := a.Have(
			"y reads a label of T at every other site",
			"∀t:B. t ≠ s ⇒ y(t) ∈ T.labels(t)",
			Derive(func(b *Argument) {
				t := b.FixAs[B]("t")
				other := b.Assume()
				b.Show(
					"read y at t, where off J T's only label is the empty label",
					BySets(other, mapped, onT, OnOutside.At(R, J, T, t)))
			}))
		a.Show(
			"read the local map's coefficient, and the words it sums over",
			SplitConj(
				Case(
					"the local map applies the row of M at y(s) to T's coefficients",
					Simp(Fwd(SiteMapDef), Fwd(SiteCoeffDef)),
					By(active, mapped, kept)),
				Case(
					"putting a label u of T at s gives a word of T",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Nat]]("u")
						label := b.Assume()
						b.Show(
							"only the label at s changes",
							Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
							BySets(active, kept, mapped, label))
					}))))
	}),
})}
