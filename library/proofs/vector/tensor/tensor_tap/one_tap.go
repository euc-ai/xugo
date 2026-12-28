// one_tap.go — a tensor T beside one tap of it: T read on the legs of the tap and placed with
// the tap's sites, and what T with one tap of g carries.

package tensor_tap

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// UntappedTensorOnTapLegs — let T be a tensor on the legs below m and U a tensor on the legs below
// m + 1 with T's labels below m, the legs of T standing at sites z of the plane and the leg m, the
// tap, at a point b of the plane. Then T is a tensor on the m + 1 legs as well, the first m being
// among them (site_tensor.OnMono), with the empty label alone at the tap, which is not one of its
// legs; so off the tap U and T have the same labels, both having the empty label alone past it. The
// m + 1 legs stand in the plane, and T placed with the tap's sites is T placed at its own, the two
// placements agreeing on the legs of T (index_placement.GroupCongruence).
var UntappedTensorOnTapLegs = untappedTensorOnTapLegsThm{family.Add(registry.ProofEntry{
	Name: "UntappedTensorOnTapLegs",
	Key:  "prop_78c051ff80df21ed",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀m:num. " +
			"∀T U:site_tensor(A, num). " +
			"∀z:(num → num → real). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"site_tensor_on(R, {j:num | j < m}, T)",
			"site_tensor_on(R, {j:num | j < m + 1}, U)",
			"∀j:num. j < m ⇒ U.labels(j) = T.labels(j)",
			"∀j:num. j < m ⇒ z(j) ∈ vec_plane",
			"b ∈ vec_plane",
		},
		Conclusion: "site_tensor_on(R, {j:num | j < m + 1}, T) ∧ " +
			"T.labels(m) = {λk:num. 0} ∧ " +
			"(∀j:num. j ≠ m ⇒ U.labels(j) = T.labels(j)) ∧ " +
			"(∀i:num. i ∈ {j:num | j < m + 1} ⇒ «tapSites»(i) ∈ vec_plane) ∧ " +
			"site_group(R, T, «tapSites») = site_group(R, T, z)",
		Abbrev: Abbrev{
			// The sites of the legs of U: those of T where they stand, and the tap at b.
			{Name: "tapSites", Text: "λj:num. COND(j < m, z(j), b)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		m *Expr[Nat],
		T, U *Expr[SiteTensor[A, Nat]],
		z *Arrow2[Nat, Nat, Real],
		b *Arrow[Nat, Real],
		onT, onU, labelsBelow, legsInPlane, tapInPlane Fact,
	) {
		legs := a.TermAs[Set[Nat]]("{j:num | j < m}")
		tapLegs := a.TermAs[Set[Nat]]("{j:num | j < m + 1}")
		tapSites := a.TermAs[Fun2[Nat, Nat, Real]]("«tapSites»")
		inside := a.Have(
			"the m legs of T are among the m + 1 legs of U, j < m ≤ m + 1",
			"{j:num | j < m} ⊆ {j:num | j < m + 1}",
			BySets(nat_order.LessThanLessEqTrans, nat_order.LessEqAdd.At(m, a.TermAs[Nat]("1"))))
		widerT := a.Have(
			"so T is a tensor on the m + 1 legs as well",
			"site_tensor_on(R, {j:num | j < m + 1}, T)",
			By(onT, inside, site_tensor.OnMono, num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("m + 1"))))
		outside := a.Have(
			"T has the empty label alone off its legs",
			"∀i:num. i ∉ {j:num | j < m} ⇒ T.labels(i) = {λk:num. 0}",
			By(onT, site_tensor.OnOutside))
		blank := a.Have(
			"so at the tap, which is not below m, T has the empty label alone",
			"T.labels(m) = {λk:num. 0}",
			ByArith(outside.At(m)))
		offTap := a.Have(
			"off the tap U and T have the same labels",
			"∀j:num. j ≠ m ⇒ U.labels(j) = T.labels(j)",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				other := c.Assume()
				c.Cases(c.TermAs[Bool]("j < m"))
				c.When(
					"a leg of T",
					func(d *Argument, below Fact) {
						d.Show(
							"carries the labels it has in U",
							By(below, labelsBelow.At(j)))
					})
				c.Otherwise(
					"past the tap",
					func(d *Argument, past Fact) {
						d.Show(
							"both have the empty label alone",
							ByArith(
								past,
								other,
								onT,
								onU,
								site_tensor.OnOutside.At(R, legs, T, j),
								site_tensor.OnOutside.At(R, tapLegs, U, j)))
					})
			}))
		placed := a.Have(
			"the legs of U stand in the plane, T's at their sites and the tap at b",
			"∀i:num. i ∈ {j:num | j < m + 1} ⇒ «tapSites»(i) ∈ vec_plane",
			By(legsInPlane, tapInPlane))
		agree := a.Have(
			"on T's legs the two placements agree",
			"∀i:num. i ∈ {j:num | j < m} ⇒ «tapSites»(i) = z(i)",
			BySets())
		sameT := a.Have(
			"so T placed with the tap's sites is T placed at its own",
			"site_group(R, T, «tapSites») = site_group(R, T, z)",
			By(outside, agree, index_placement.GroupCongruence.At(R, legs, T, tapSites, z)))
		a.Show(
			"T on the tap's legs, its labels at the tap and off it, the sites and the placement",
			By(widerT, blank, offTap, placed, sameT))
	}),
})}

// untappedTensorFacts names what UntappedTensorOnTapLegs concludes of a tensor T beside a tap U
// of it.
type untappedTensorFacts struct {
	wider  Fact // T is a tensor on the m + 1 legs
	blank  Fact // with the empty label alone at the tap
	offTap Fact // off the tap U has T's labels
	placed Fact // the m + 1 legs stand in the plane
	sameT  Fact // T placed with the tap's sites is T placed at its own
}

// untappedTensorClauses reads the clauses of UntappedTensorOnTapLegs at a given tap apart.
func untappedTensorClauses(a *Argument, untapped Fact) untappedTensorFacts {
	c := a.Conjuncts(
		untapped,
		"T is a tensor on the m + 1 legs as well",
		"with the empty label alone at the tap",
		"off the tap U and T have the same labels",
		"the m + 1 legs stand in the plane",
		"and T placed with the tap's sites is T placed at its own")
	return untappedTensorFacts{
		wider:  c[0],
		blank:  c[1],
		offTap: c[2],
		placed: c[3],
		sameT:  c[4],
	}
}

// oneTapFacts states what U, the Let name of T with one tap of g, carries: it is a tensor on the
// m + 1 legs, with T's labels below m and the q letters at the tap, and its coefficient is T's at
// the choice cut at m where the tap carries the label of g there and the empty label lies past it,
// zero elsewhere (tensor_family.TappedTensorOn, tensor_family.SiteTappedOnce).
func oneTapFacts(
	a *Argument,
	oneTap Fact,
	isField field.FieldFact[on.K],
	onT, gBelow Fact,
) (onU, labelsBelow, labelsTap, coefficients Fact) {
	K := a.TermAs[FieldOps[A]]("K")
	m := a.TermAs[Nat]("m")
	q := a.TermAs[Nat]("q")
	T := a.TermAs[SiteTensor[A, Nat]]("T")
	g := a.TermAs[Fun[Op[Nat], Nat]]("g")
	once := a.Conjuncts(
		At(tensor_family.SiteTappedOnce, a.TermAs[RingOps[A]]("field_ring(K)"), m, q, T, g),
		"T with one tap has T's labels below m",
		"the q letters at the tap",
		"and T's coefficient at the cut where the tap carries g, zero elsewhere")
	onU = a.Have(
		"U, T with one tap of g, is a tensor on the m + 1 legs",
		"site_tensor_on(field_ring(K), {j:num | j < m + 1}, U)",
		oneTap.Rw(),
		By(isField, onT, gBelow, At(tensor_family.TappedTensorOn, K, m, q, a.TermAs[Nat]("1"), T, g)))
	labelsBelow = a.Have(
		"below m U carries T's labels",
		"∀j:num. j < m ⇒ U.labels(j) = T.labels(j)",
		oneTap.Rw(),
		By(once[0]))
	labelsTap = a.Have(
		"U carries the labels of the numbers below q at the tap",
		"U.labels(m) = number_labels(q)",
		oneTap.Rw(),
		By(once[1]))
	coefficients = a.Have(
		"U reads T at the choice cut at m where the tap carries the label "+
			"of g there and the empty label lies past it, and zero elsewhere",
		"∀y:(num → num → num). "+
			"    U.coeff(y) = "+
			"    COND(y(m) = number_label(g(label_cut(m, y))) ∧ (∀j:num. m < j ⇒ y(j) = λk:num. 0), "+
			"        T.coeff(label_cut(m, y)), "+
			"        K.zero)",
		oneTap.Rw(),
		By(once[2]))
	return onU, labelsBelow, labelsTap, coefficients
}
