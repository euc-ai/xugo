// site_family_sum.go — the sum of a family of tensors: its coefficient at a choice of labels is the
// sum of the members' there, and where one member alone is not zero it is that member's; a family of
// one format sums to that format; the sum reads the family on its index set only; a sum over one
// index is the tensor there; a sum of finitely many tensors on S, at least one, is a tensor on S; a
// fresh term adds by the binary sum, and a disjoint union of index sets sums by the sum of the two
// sums; the sum keeps a family cut down to another's labels; and a site map commutes with it.

package tensor_family

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteFamilySumCoeff — the sum of a family of tensors has, at every choice of labels, the sum of
// its members' coefficients there.
var SiteFamilySumCoeff = siteFamilySumCoeffThm{family.Add(registry.ProofEntry{
	Name: "SiteFamilySumCoeff",
	Key:  "prop_a939491f0ad4ec2e",
	Build: family.Theorem(
		"∀R:ring_ops(A). ∀E:set(D). ∀T:(D → site_tensor(A, B)). ∀y:(B → num → num). "+
			"    site_family_sum(R, E, T).coeff(y) = module_sum(R.add, R.zero, E, λe:D. T(e).coeff(y))",
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			E *Expr[Set[D]],
			T *Arrow[D, SiteTensor[A, B]],
			y *Arrow2[B, Nat, Nat],
		) {
			a.Show(
				"the sum's coefficient is the sum of the coefficients",
				Simp(Fwd(SiteFamilySumDef), Fwd(site_tensor.SiteCoeffDef)),
				Refl())
		}),
})}

// SiteFamilySumOneTerm — where every member but one of a finite family of tensors vanishes at a
// choice of labels, the sum of the family reads there the coefficient of that member: the
// coefficient of the sum is the sum of the coefficients, elements of the ring of which only one may
// differ from zero.
var SiteFamilySumOneTerm = siteFamilySumOneTermThm{family.Add(registry.ProofEntry{
	Name: "SiteFamilySumOneTerm",
	Key:  "prop_10956d1c8460cb",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀E:set(D). ∀T:(D → site_tensor(A, B)). ∀x:D. ∀y:(B → num → num).",
		Hypotheses: []string{
			"finite(E)",
			"x ∈ E",
			"∀e:D. e ∈ E ⇒ T(e).coeff(y) ∈ R.carrier",
			"∀e:D. e ∈ E ∧ e ≠ x ⇒ T(e).coeff(y) = R.zero",
		},
		Conclusion: "site_family_sum(R, E, T).coeff(y) = T(x).coeff(y)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		E *Expr[Set[D]],
		T *Arrow[D, SiteTensor[A, B]],
		x *Expr[D],
		y *Arrow2[B, Nat, Nat],
		finiteE, inE, inRing, vanish Fact,
	) {
		a.Show(
			"the coefficient of the sum is the sum of the coefficients, "+
				"of which only the one at x may differ from zero",
			Simp(Fwd(SiteFamilySumDef), Fwd(site_tensor.SiteCoeffDef)),
			By(
				finiteE,
				inE,
				inRing,
				vanish,
				finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(R)).At(
					E,
					x,
					a.TermAs[Fun[D, A]]("λe:D. T(e).coeff(y)"))))
	}),
})}

// SiteFamilySumLabels — the sum of a nonempty family with common labels
// has those labels. At each site the union contains the label set of the
// chosen member, and every other member contributes the same set.
var SiteFamilySumLabels = siteFamilySumLabelsThm{family.Add(registry.ProofEntry{
	Name: "SiteFamilySumLabels",
	Key:  "prop_32f99116e8882067",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀E:set(D). ∀T:(D → site_tensor(A, B)). ∀e:D.",
		Hypotheses: []string{
			"e ∈ E",
			"∀d:D. d ∈ E ⇒ T(d).labels = T(e).labels",
		},
		Conclusion: "site_family_sum(R, E, T).labels = T(e).labels",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		E *Expr[Set[D]],
		T *Arrow[D, SiteTensor[A, B]],
		e *Expr[D],
		inE, format Fact,
	) {
		a.Show(
			"at each site the union of the members' common label set is that set",
			Simp(Fwd(SiteFamilySumDef), Fwd(site_tensor.SiteLabelsDef)),
			BySets(inE, format))
	}),
})}

// SiteFamilySumCongruence — a sum of a family of tensors reads the family
// on its index set only: two families that agree there bring the same
// labels to every site, and their coefficients are sums of the same terms.
var SiteFamilySumCongruence = siteFamilySumCongruenceThm{family.Add(registry.ProofEntry{
	Name: "SiteFamilySumCongruence",
	Key:  "prop_49a937da696c64c4",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀E:set(D). ∀T U:(D → site_tensor(A, B)).",
		Hypotheses: []string{"∀e:D. e ∈ E ⇒ T(e) = U(e)"},
		Conclusion: "site_family_sum(R, E, T) = site_family_sum(R, E, U)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		E *Expr[Set[D]],
		T, U *Arrow[D, SiteTensor[A, B]],
		agree Fact,
	) {
		labels := a.Have(
			"the summands bring the same label sets to every site",
			"∀s:B. {T(e).labels(s) | e | e ∈ E} = {U(e).labels(s) | e | e ∈ E}",
			Derive(func(b *Argument) {
				b.Fix()
				sameLabels := b.Have(
					"summands that agree have the same labels at s",
					"∀e:D. e ∈ E ⇒ T(e).labels(s) = U(e).labels(s)",
					By(Normalized, agree))
				b.Show(
					"the label sets are the images of E under two maps that agree on E",
					Simp(Fwd(set_image.SimpleImage)),
					By(sameLabels, set_image.ImageCongruence))
			}))
		coefficients := a.Have(
			"each coefficient is a sum over E of the same terms",
			"∀y:(B → num → num). "+
				"    module_sum(R.add, R.zero, E, λe:D. T(e).coeff(y)) = "+
				"    module_sum(R.add, R.zero, E, λe:D. U(e).coeff(y))",
			By(agree, finite_sum.ModuleSumCongruence))
		a.Show(
			"tensors with the same labels and coefficients are equal",
			Simp(
				Fwd(SiteFamilySumDef),
				Fwd(site_tensor.SiteTensorData.Ext),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef)),
			By(labels, coefficients))
	}),
})}

// SiteFamilySumSingle — the sum of a family of tensors over one index is the
// tensor at that index: at each site its labels are that tensor's, and each
// coefficient is a sum of one element of the ring.
var SiteFamilySumSingle = siteFamilySumSingleThm{family.Add(registry.ProofEntry{
	Name: "SiteFamilySumSingle",
	Key:  "prop_99ef3f58febb5c3c",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀e:D. ∀T:(D → site_tensor(A, B)).",
		Hypotheses: []string{"∀y:(B → num → num). T(e).coeff(y) ∈ R.carrier"},
		Conclusion: "site_family_sum(R, {e}, T) = T(e)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		e *Expr[D],
		T *Arrow[D, SiteTensor[A, B]],
		inRing Fact,
	) {
		labels := a.Have(
			"at each site the labels are those of T(e)",
			"∀s:B. ⋃{T(d).labels(s) | d | d ∈ {e}} = T(e).labels(s)",
			BySets())
		coefficients := a.Have(
			"and each coefficient is a sum of one element of the ring",
			"∀y:(B → num → num). module_sum(R.add, R.zero, {e}, λd:D. T(d).coeff(y)) = T(e).coeff(y)",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
				b.Show(
					"a sum over {e} is its one term",
					By(
						inRing.At(y),
						finite_sum.ModuleSumSingle.Read(comm_ring.AddMonoidOn.Read(R)).At(
							b.TermAs[Set[D]]("{e}"),
							e,
							b.TermAs[Fun[D, A]]("λd:D. T(d).coeff(y)")),
						set_order.SubsetRefl,
						set_basic.InSing))
			}))
		a.Show(
			"tensors with the same labels and coefficients are equal",
			Simp(
				Fwd(SiteFamilySumDef),
				Fwd(site_tensor.SiteTensorData.Ext),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef)),
			By(labels, coefficients))
	}),
})}

// SiteFamilySumOn — a sum of finitely many tensors on S, at least one, is a
// tensor on S: at each site its labels are the union of finitely many finite
// label sets, off S each of them is the empty label alone, a coefficient is a
// finite sum of elements of the ring, and off the choices of the sum's labels
// each tensor of the family is off the choices of its own labels and vanishes.
var SiteFamilySumOn = siteFamilySumOnThm{family.Add(registry.ProofEntry{
	Name:       "SiteFamilySumOn",
	Key:        "prop_b21722064a5ef540",
	Structural: true,
	Reading:    "A sum of a finite nonempty family of tensors on S is a tensor on S.",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀S:set(B). ∀E:set(D). ∀T:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"finite(E)",
			"E ≠ ∅",
			"∀e:D. e ∈ E ⇒ site_tensor_on(R, S, T(e))",
		},
		Conclusion: "site_tensor_on(R, S, site_family_sum(R, E, T))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		T *Arrow[D, SiteTensor[A, B]],
		finiteE, nonempty, onEach Fact,
	) {
		first, inE := a.ObtainAs[D](
			"E has a member",
			"∃e:D. e ∈ E",
			BySets(nonempty),
			Named("e₀"))
		finiteLabels := a.Have(
			"at each site the sum has the labels of finitely many tensors, finitely many of each",
			"∀s:B. finite(site_family_sum(R, E, T).labels(s))",
			Simp(Fwd(SiteFamilySumDef), Fwd(site_tensor.SiteLabelsDef), Fwd(set_image.SimpleImage)),
			Derive(func(b *Argument) {
				b.FixAs[B]()
				each := b.Have(
					"each tensor of the family has finitely many labels at s",
					"∀t:set(num → num). t ∈ image(λe:D. T(e).labels(s), E) ⇒ finite(t)",
					Simp(Fwd(set_image.ForallInImage)),
					By(onEach, site_tensor.OnLabelsFinite))
				b.Show(
					"a finite union of finite sets",
					By(
						finiteE,
						each,
						finite_set.FiniteUnions,
						At(finite_set.FiniteImage, b.TermAs[Fun[D, Set[Fun[Nat, Nat]]]]("λe:D. T(e).labels(s)"), E)))
			}))
		outside := a.Have(
			"off S every tensor of the family has the empty label alone, and so has the sum",
			"∀s:B. s ∉ S ⇒ site_family_sum(R, E, T).labels(s) = {λk:num. 0}",
			Derive(func(b *Argument) {
				b.FixAs[B]()
				off := b.Assume()
				each := b.Have(
					"each tensor of the family has the empty label alone there",
					"∀e:D. e ∈ E ⇒ T(e).labels(s) = {λk:num. 0}",
					By(off, onEach, site_tensor.OnOutside))
				b.Show(
					"and the family is not empty",
					Simp(Fwd(SiteFamilySumDef), Fwd(site_tensor.SiteLabelsDef)),
					BySets(each, inE))
			}))
		inCarrier := a.Have(
			"each coefficient of the sum is a finite sum of elements of the ring",
			"∀y:(B → num → num). site_family_sum(R, E, T).coeff(y) ∈ R.carrier",
			Simp(Fwd(SiteFamilySumDef), Fwd(site_tensor.SiteCoeffDef)),
			By(
				finiteE,
				onEach,
				finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(R)),
				site_tensor.OnCoeffIn.Read(R)))
		zeroOff := a.Have(
			"off the choices of the sum's labels each tensor of the family vanishes, and so does the sum",
			Statement{
				Binders: "∀y:(B → num → num).",
				Hypotheses: []string{
					"y ∉ indexed_functions(S, λs:B. λk:num. 0, site_family_sum(R, E, T).labels)",
				},
				Conclusion: "site_family_sum(R, E, T).coeff(y) = R.zero",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[B, Fun[Nat, Nat]]]()
				off := b.Assume()
				offUnion := b.Simplified(
					off,
					Fwd(SiteFamilySumDef),
					Fwd(site_tensor.SiteLabelsDef),
					Fwd(indexed_functions.IndexedFunctionsDef))
				offEach := b.Have(
					"a choice of one tensor's labels is a choice of the sum's labels, so y is none",
					"∀e:D. e ∈ E ⇒ y ∉ indexed_functions(S, λs:B. λk:num. 0, T(e).labels)",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(offUnion))
				zeros := b.Have(
					"so each tensor of the family vanishes at y",
					"∀e:D. e ∈ E ⇒ T(e).coeff(y) = R.zero",
					By(offEach, onEach, site_tensor.OnOffChoiceZero))
				b.Show(
					"a finite sum of zeros",
					Simp(Fwd(SiteFamilySumDef), Fwd(site_tensor.SiteCoeffDef)),
					By(finiteE, zeros, finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(R))))
			}))
		a.Show(
			"so the sum is a tensor on S, S being finite as the sites of T(e₀)",
			Simp(Fwd(site_tensor.SiteTensorOnDef)),
			By(finiteLabels, outside, onEach.At(first), inE, inCarrier, zeroOff, site_tensor.OnFinite))
	}),
})}

// SiteFamilySumInsert — the sum of a nonempty finite family has the common
// labels of its tensors. Inserting a fresh index with the same labels adds
// its tensor to that sum, one coefficient at a time.
var SiteFamilySumInsert = siteFamilySumInsertThm{family.Add(registry.ProofEntry{
	Name: "SiteFamilySumInsert",
	Key:  "prop_c34face30604c2a0",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀E:set(D). ∀e:D. ∀T:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"finite(E)",
			"E ≠ ∅",
			"e ∉ E",
			"∀d:D. d ∈ E ⇒ T(d).labels = T(e).labels",
			"∀d:D. d ∈ insert(e, E) ⇒ ∀y:(B → num → num). T(d).coeff(y) ∈ R.carrier",
		},
		Conclusion: "site_family_sum(R, E, T).labels = T(e).labels ∧ " +
			"site_family_sum(R, insert(e, E), T) = site_sum(R, T(e), site_family_sum(R, E, T))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		E *Expr[Set[D]],
		e *Expr[D],
		T *Arrow[D, SiteTensor[A, B]],
		finite, nonempty, fresh, commonLabels, inRing Fact,
	) {
		coefficients := a.Have(
			"at each choice of labels the new summand contributes its coefficient once",
			"∀y:(B → num → num). "+
				"    module_sum(R.add, R.zero, insert(e, E), λd:D. T(d).coeff(y)) = "+
				"    T(e).coeff(y) + module_sum(R.add, R.zero, E, λd:D. T(d).coeff(y))",
			a.ForEach(func(_ *Expr[Fun[B, Fun[Nat, Nat]]]) Action {
				return ByModuleSum(R, finite, fresh, inRing, set_basic.InInsert)
			}))
		a.Show(
			"both unions of labels give the common labels, and the coefficients add pointwise",
			Simp(
				Fwd(SiteFamilySumDef),
				Fwd(site_tensor.SiteSumDef),
				Fwd(site_tensor.SiteTensorData.Ext),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef),
				Fwd(function_module.FunAddDef)),
			BySets(nonempty, commonLabels, coefficients))
	}),
})}

// SiteFamilySumDisjointUnion — the sum of a family of tensors with common labels over the union of two
// disjoint finite index sets, the first not empty, is the sum of the two sums. Both have the
// family's common labels, the first set having an index to read them at, and at each choice of
// labels the finite sum of the coefficients over a disjoint union is the sum of the two finite
// sums (finite_sum.ModuleSumDisjointUnion).
var SiteFamilySumDisjointUnion = siteFamilySumDisjointUnionThm{family.Add(registry.ProofEntry{
	Name: "SiteFamilySumDisjointUnion",
	Key:  "prop_4db53ecc03e1e4af",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀E F:set(D). ∀T:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"finite(E)",
			"finite(F)",
			"E ≠ ∅",
			"disjoint(E, F)",
			"∀d e:D. d ∈ E ∪ F ∧ e ∈ E ∪ F ⇒ T(d).labels = T(e).labels",
			"∀d:D. d ∈ E ∪ F ⇒ ∀y:(B → num → num). T(d).coeff(y) ∈ R.carrier",
		},
		Conclusion: "site_family_sum(R, E ∪ F, T) = " +
			"site_sum(R, site_family_sum(R, E, T), site_family_sum(R, F, T))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		E, F *Expr[Set[D]],
		T *Arrow[D, SiteTensor[A, B]],
		finiteE, finiteF, nonempty, apart, commonLabels, inRing Fact,
	) {
		coefficients := a.Have(
			"at each choice of labels the coefficients add up over the union as over the two sets",
			"∀y:(B → num → num). "+
				"    module_sum(R.add, R.zero, E ∪ F, λd:D. T(d).coeff(y)) = "+
				"    module_sum(R.add, R.zero, E, λd:D. T(d).coeff(y)) + "+
				"    module_sum(R.add, R.zero, F, λd:D. T(d).coeff(y))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
				members := b.Have(
					"the coefficients at the indices of either set lie in the ring",
					"∀x:D. x ∈ E ∨ x ∈ F ⇒ T(x).coeff(y) ∈ R.carrier",
					BySets(inRing))
				b.Show(
					"a finite sum over a disjoint union is the sum of the two sums",
					By(
						finiteE,
						finiteF,
						apart,
						members,
						finite_sum.ModuleSumDisjointUnion.Read(comm_ring.AddMonoidOn.Read(R)).At(
							E, F, b.TermAs[Fun[D, A]]("λd:D. T(d).coeff(y)"))))
			}))
		a.Show(
			"both unions of labels give the common labels, and the coefficients add pointwise",
			Simp(
				Fwd(SiteFamilySumDef),
				Fwd(site_tensor.SiteSumDef),
				Fwd(site_tensor.SiteTensorData.Ext),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef),
				Fwd(function_module.FunAddDef)),
			BySets(nonempty, commonLabels, coefficients))
	}),
})}

// SiteFamilySumCut — a sum keeps a family of tensors cut down to some of
// another family's labels, where the first family has one format: the union
// of T's labels at a site is inside the union of U's, and a choice of the
// union of T's labels is a choice of each T(e)'s, all of them having the same
// labels, where T(e) and U(e) agree, so the two sums add the same terms.
var SiteFamilySumCut = siteFamilySumCutThm{family.Add(registry.ProofEntry{
	Name: "SiteFamilySumCut",
	Key:  "prop_68f2cdfde1b7e248",
	Reading: "If each T(e) has its labels among U(e)'s and agrees with U(e) on " +
		"them, and the T(e) share one format, the same holds of the two sums over E.",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀E:set(D). ∀T U:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"∀e:D. e ∈ E ⇒ site_cut(T(e), U(e))",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ T(d).labels = T(e).labels",
		},
		Conclusion: "site_cut(site_family_sum(R, E, T), site_family_sum(R, E, U))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		E *Expr[Set[D]],
		T, U *Arrow[D, SiteTensor[A, B]],
		cutEach, format Fact,
	) {
		cut := a.Unfolded(cutEach, site_tensor.SiteCutDef)
		labels := a.Have(
			"the union of T's labels at a site lies in the union of U's",
			"∀s:B. site_family_sum(R, E, T).labels(s) ⊆ site_family_sum(R, E, U).labels(s)",
			Simp(Fwd(SiteFamilySumDef), Fwd(site_tensor.SiteLabelsDef), Fwd(set_image.SimpleImage)),
			By(cut, set_image.UnionsImageMonotone))
		coefficients := a.Have(
			"on a choice of the union of T's labels the sums agree",
			Statement{
				Binders: "∀y:(B → num → num).",
				Hypotheses: []string{
					"∀s:B. y(s) ∈ site_family_sum(R, E, T).labels(s)",
				},
				Conclusion: "site_family_sum(R, E, T).coeff(y) = site_family_sum(R, E, U).coeff(y)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[B, Fun[Nat, Nat]]]()
				inUnion := b.Assume()
				each := b.Have(
					"y is a choice of each T(e)'s labels, all of them being one format",
					"∀e:D. e ∈ E ⇒ ∀s:B. y(s) ∈ T(e).labels(s)",
					Derive(func(c *Argument) {
						e := c.FixAs[D]()
						inE := c.Assume()
						s := c.FixAs[B]()
						d, carrier := c.ObtainAs[D](
							"some T(d) carries y(s)",
							"∃d:D. d ∈ E ∧ y(s) ∈ T(d).labels(s)",
							BySets(inUnion.At(s)),
							Named("d"))
						c.Show(
							"and T(e) has T(d)'s labels",
							By(Normalized, format.At(d, e), inE, carrier))
					}))
				agreeEach := b.Have(
					"so each T(e) agrees with U(e) at y",
					"∀e:D. e ∈ E ⇒ T(e).coeff(y) = U(e).coeff(y)",
					By(each, cut))
				b.Show(
					"and the two sums add the same terms",
					Simp(Fwd(SiteFamilySumDef), Fwd(site_tensor.SiteCoeffDef)),
					By(agreeEach, finite_sum.ModuleSumCongruence))
			}))
		a.Show(
			"the first sum has the smaller label sets and the same coefficients on those labels",
			Simp(Fwd(site_tensor.SiteCutDef)),
			By(labels, coefficients))
	}),
})}

// SiteFamilySumMap — a site map commutes with the sum of a family of tensors with common labels: both
// sides carry the labels of the map at one member; at a choice of labels the map reads, the sum
// over the family of the rows of the matrix against the members is, by exchanging the two finite
// sums and taking the entry of the matrix out of the inner one, the row of the matrix against the
// sum; at any other choice both coefficients vanish.
var SiteFamilySumMap = siteFamilySumMapThm{family.Add(registry.ProofEntry{
	Name: "SiteFamilySumMap",
	Key:  "prop_d3a5f173d5282103",
	Reading: "A site map applied to every member of a family of one format " +
		"and summed is the same site map applied to the sum of the family.",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀E:set(D). " +
			"∀Z:(D → site_tensor(A, B)). " +
			"∀s:B. " +
			"∀L:set(num → num). " +
			"∀M:((num → num) → (num → num) → A).",
		Hypotheses: []string{
			"finite(E)",
			"E ≠ ∅",
			"∀e:D. e ∈ E ⇒ site_tensor_on(R, J, Z(e))",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ Z(d).labels = Z(e).labels",
			"∀u v:(num → num). M(u, v) ∈ R.carrier",
		},
		Conclusion: "site_family_sum(R, E, λe:D. site_map(R, s, L, M, Z(e))) = " +
			"site_map(R, s, L, M, site_family_sum(R, E, Z))",
		Abbrev: Abbrev{
			// A choice of labels y with its label at s replaced by u.
			{Name: "at", Text: "λy:(B → num → num). λu:(num → num). λt:B. COND(t = s, u, y(t))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		E *Expr[Set[D]],
		Z *Arrow[D, SiteTensor[A, B]],
		s *Expr[B],
		L *Expr[Set[Fun[Nat, Nat]]],
		M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
		finiteE, nonempty, onJ, format, entries Fact,
	) {
		_, inE := a.ObtainAs[D](
			"a member e₀ of the family",
			"∃e:D. e ∈ E",
			BySets(nonempty),
			Named("e₀"))
		sumLabels := a.Have(
			"the sum of the family has the labels of each member",
			"site_family_sum(R, E, Z).labels = Z(e₀).labels",
			By(format, inE, SiteFamilySumLabels))
		mappedFormat := a.Have(
			"the mapped members have one format too",
			"∀d:D. d ∈ E ⇒ site_map(R, s, L, M, Z(d)).labels = site_map(R, s, L, M, Z(e₀)).labels",
			By(format, inE, site_tensor.SiteMapDef, site_tensor.SiteLabelsDef))
		mappedSumLabels := a.Have(
			"so their sum has the labels of the map at e₀",
			"site_family_sum(R, E, λe:D. site_map(R, s, L, M, Z(e))).labels = "+
				"site_map(R, s, L, M, Z(e₀)).labels",
			By(mappedFormat, inE, SiteFamilySumLabels))
		sameLabels := a.Have(
			"and so has the map at the sum",
			"site_family_sum(R, E, λe:D. site_map(R, s, L, M, Z(e))).labels = "+
				"site_map(R, s, L, M, site_family_sum(R, E, Z)).labels",
			By(sumLabels, mappedSumLabels, site_tensor.SiteMapDef, site_tensor.SiteLabelsDef))
		onAtE0 := a.Have(
			"e₀ is a tensor on J",
			"site_tensor_on(R, J, Z(e₀))",
			By(onJ, inE))
		finiteLabels := a.Have(
			"so it has finitely many labels at s",
			"finite(Z(e₀).labels(s))",
			By(At(site_tensor.OnLabelsFinite.Read(onAtE0), s)))
		coefficientsIn := a.Have(
			"the members' coefficients lie in the ring",
			"∀e:D. ∀w:(B → num → num). e ∈ E ⇒ Z(e).coeff(w) ∈ R.carrier",
			By(onJ, site_tensor.OnCoeffIn.Read(R)))
		labelsAtS := a.Have(
			"at s in particular",
			"site_family_sum(R, E, Z).labels(s) = Z(e₀).labels(s)",
			By(Normalized, sumLabels))
		sumCoefficient := a.Have(
			"the coefficient of the sum is the sum of the members' coefficients",
			"∀w:(B → num → num). "+
				"    site_family_sum(R, E, Z).coeff(w) = module_sum(R.add, R.zero, E, λe:D. Z(e).coeff(w))",
			By(SiteFamilySumCoeff))
		coefficients := a.Have(
			"the two sides have the same coefficient at every choice of labels",
			"∀y:(B → num → num). "+
				"    site_family_sum(R, E, λe:D. site_map(R, s, L, M, Z(e))).coeff(y) = "+
				"    site_map(R, s, L, M, site_family_sum(R, E, Z)).coeff(y)",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[B, Nat, Nat]]("y")
				b.Cases(b.TermAs[Bool]("y(s) ∈ L ∧ (∀t:B. t ≠ s ⇒ y(t) ∈ Z(e₀).labels(t))"))
				b.When(
					"where the map reads the labels, exchange the sum over the family with the row",
					func(c *Argument, reads Fact) {
						rows := c.Have(
							"at each member the map reads the row of M at y(s) against the member",
							Statement{
								Binders:    "∀e:D.",
								Hypotheses: []string{"e ∈ E"},
								Conclusion: "site_map(R, s, L, M, Z(e)).coeff(y) = " +
									"module_sum(R.add, R.zero, Z(e₀).labels(s), λu:(num → num). M(y(s), u) * Z(e).coeff(«at»(y, u)))",
							},
							By(format, inE, reads, site_tensor.SiteMapDef, site_tensor.SiteCoeffDef))
						distributed := c.Have(
							"an entry of M comes out of a sum over the family",
							"∀u:(num → num). "+
								"    M(y(s), u) * module_sum(R.add, R.zero, E, λe:D. Z(e).coeff(«at»(y, u))) = "+
								"    module_sum(R.add, R.zero, E, λe:D. M(y(s), u) * Z(e).coeff(«at»(y, u)))",
							By(finiteE, entries, coefficientsIn, ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(R))))
						c.Show(
							"the sum of the rows against the members is the row against the sum",
							CalcEq(
								Leg(
									c.TermAs[A]("module_sum(R.add, "+
										"    R.zero, "+
										"    E, "+
										"    λe:D. "+
										"        module_sum(R.add, "+
										"            R.zero, "+
										"            Z(e₀).labels(s), "+
										"            λu:(num → num). M(y(s), u) * Z(e).coeff(«at»(y, u))))"),
									"the coefficient of the sum is the sum of the members' rows",
									By(rows, SiteFamilySumCoeff, finite_sum.ModuleSumCongruence)),
								Leg(
									c.TermAs[A]("module_sum(R.add, "+
										"    R.zero, "+
										"    Z(e₀).labels(s), "+
										"    λu:(num → num). module_sum(R.add, R.zero, E, λe:D. M(y(s), u) * Z(e).coeff(«at»(y, u))))"),
									"exchange the two finite sums",
									By(
										comm_ring.MulIn.Read(R),
										finiteE,
										entries,
										coefficientsIn,
										finiteLabels,
										At(
											finite_sum.ModuleSumSwap.Read(comm_ring.AddMonoidOn.Read(R)),
											E,
											c.TermAs[Set[Fun[Nat, Nat]]]("Z(e₀).labels(s)"),
											c.TermAs[Fun2[D, Fun[Nat, Nat], A]](
												"λe:D. λu:(num → num). M(y(s), u) * Z(e).coeff(«at»(y, u))")))),
								Leg(
									c.TermAs[A]("module_sum(R.add, "+
										"    R.zero, "+
										"    Z(e₀).labels(s), "+
										"    λu:(num → num). M(y(s), u) * module_sum(R.add, R.zero, E, λe:D. Z(e).coeff(«at»(y, u))))"),
									"take the entry of M out of each inner sum",
									By(distributed, finite_sum.ModuleSumCongruence)),
								FinalLeg(
									"the row of M against the sum, whose labels at s are those of e₀",
									By(sumCoefficient, labelsAtS, sumLabels, reads, site_tensor.SiteMapDef, site_tensor.SiteCoeffDef))))
					})
				b.Otherwise(
					"elsewhere both coefficients vanish",
					func(c *Argument, misses Fact) {
						vanish := c.Have(
							"the map vanishes there at each member",
							"∀e:D. e ∈ E ⇒ site_map(R, s, L, M, Z(e)).coeff(y) = R.zero",
							By(misses, format, inE, site_tensor.SiteMapDef, site_tensor.SiteCoeffDef))
						zeros := c.Have(
							"so the sum over the family is a sum of zeros",
							"site_family_sum(R, E, λe:D. site_map(R, s, L, M, Z(e))).coeff(y) = R.zero",
							By(
								finiteE,
								vanish,
								SiteFamilySumCoeff,
								finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(R))))
						c.Show(
							"and the map at the sum, which has the labels of e₀, vanishes there too",
							By(misses, zeros, sumLabels, site_tensor.SiteMapDef, site_tensor.SiteCoeffDef))
					})
			}))
		a.Show(
			"tensors with the same labels and coefficients are equal",
			By(sameLabels, coefficients, site_tensor.SiteTensorData.Ext))
	}),
})}
