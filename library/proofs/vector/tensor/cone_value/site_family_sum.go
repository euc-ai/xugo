// site_family_sum.go — the sum of a family of tensors: it reads the family on
// its index set only; a sum of finitely many tensors on S, at least one, is a
// tensor on S; and it keeps a family cut down to some of another family's
// labels.

package cone_value

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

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

// SiteFamilySumOn — a sum of finitely many tensors on S, at least one, is a
// tensor on S: at each site its labels are the union of finitely many finite
// label sets, off S each of them is the one label λk. 0, a coefficient is a
// finite sum of elements of the ring, and off the choices of the sum's labels
// each tensor of the family is off the choices of its own labels and vanishes.
var SiteFamilySumOn = siteFamilySumOnThm{family.Add(registry.ProofEntry{
	Name:    "SiteFamilySumOn",
	Key:     "prop_b21722064a5ef540",
	Reading: "A sum of a finite nonempty family of tensors on S is a tensor on S.",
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
			"off S every tensor of the family has the one label λk. 0, and so has the sum",
			"∀s:B. s ∉ S ⇒ site_family_sum(R, E, T).labels(s) = {λk:num. 0}",
			Derive(func(b *Argument) {
				b.FixAs[B]()
				off := b.Assume()
				each := b.Have(
					"each tensor of the family has the one label there",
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

// SiteFamilySumCut — a sum keeps a family of tensors cut down to some of
// another family's labels, where the first family has one format: the union
// of T's labels at a site is inside the union of U's, and a choice of the
// union of T's labels is a choice of each T(e)'s, all of them having the same
// labels, where T(e) and U(e) agree, so the two sums add the same terms.
var SiteFamilySumCut = siteFamilySumCutThm{family.Add(registry.ProofEntry{
	Name: "SiteFamilySumCut",
	Key:  "prop_fd897fd23f80fd0",
	Reading: "If each T(e) has its labels among U(e)'s and agrees with U(e) on " +
		"them, and the T(e) share one format, the same holds of the two sums over E.",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀E:set(D). ∀T U:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"∀e:D. " +
				"    e ∈ E ⇒ " +
				"    (∀s:B. T(e).labels(s) ⊆ U(e).labels(s)) ∧ " +
				"    (∀y:(B → num → num). (∀s:B. y(s) ∈ T(e).labels(s)) ⇒ T(e).coeff(y) = U(e).coeff(y))",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ T(d).labels = T(e).labels",
		},
		Conclusion: "(∀s:B. site_family_sum(R, E, T).labels(s) ⊆ site_family_sum(R, E, U).labels(s)) ∧ " +
			"(∀y:(B → num → num). " +
			"    (∀s:B. y(s) ∈ site_family_sum(R, E, T).labels(s)) ⇒ " +
			"    site_family_sum(R, E, T).coeff(y) = site_family_sum(R, E, U).coeff(y))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		E *Expr[Set[D]],
		T, U *Arrow[D, SiteTensor[A, B]],
		cut, format Fact,
	) {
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
			"both",
			By(labels, coefficients))
	}),
})}
