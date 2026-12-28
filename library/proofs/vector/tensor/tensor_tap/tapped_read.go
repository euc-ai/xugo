// tapped_read.go — taps of a value that each read it off the labels placed at their own site do not
// raise the functional.

package tensor_tap

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// TappedReadFree — let T be a nonzero tensor on m legs and g a value below q read off its labels,
// and let T with k taps of g stand at the sites s, each tap m + i reading the label of g off the
// labels placed at its own site: a map H(i, ·) of the labels at s(m + i), the tap's own left out,
// gives the label of g wherever T does not vanish at the cut. Then the taps do not raise the
// functional. By induction on the count: with no tap the tensor is T (tensor_family.TappedTensorNone),
// and the tensor with one tap more is the one before with a leg m + n whose label is H(n, ·) of the
// others, wherever it does not vanish (tensor_family.TappedTensorStep); such a leg does not raise
// the value (tensor_functional.ReadIndexAtSiteBound).
var TappedReadFree = tappedReadFreeThm{family.Add(registry.ProofEntry{
	Name: "TappedReadFree",
	Key:  "prop_e442b782a34a94eb",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m q k:num. " +
			"∀T:site_tensor(A, num). " +
			"∀g:((num → num → num) → num). " +
			"∀s:(num → num → real). " +
			"∀H:(num → (num → num → num) → num → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"site_nonzero(field_ring(K), T)",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
			"∀j:num. j < m + k ⇒ s(j) ∈ vec_plane",
			"∀i:num. ∀w v:(num → num → num). " +
				"    i < k ∧ (∀j:num. j ≠ m + i ∧ s(j) = s(m + i) ⇒ w(j) = v(j)) ⇒ H(i, w) = H(i, v)",
			"∀i:num. ∀w:(num → num → num). " +
				"    i < k ∧ T.coeff(label_cut(m, w)) ≠ K.zero ⇒ H(i, w) = number_label(g(label_cut(m, w)))",
		},
		Conclusion: "p(site_group(field_ring(K), «tapped»(k), s)) ≤ p(site_group(field_ring(K), T, s))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		m, q, k *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		g *Arrow[Op[Nat], Nat],
		s *Arrow2[Nat, Nat, Real],
		H *Arrow2[Nat, Op[Nat], Fun[Nat, Nat]],
		functional tensor_functional.TensorFunctionalFact[on.K],
		onT, nonzeroT, below, inPlane, local, reads Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		noTaps := a.Have(
			"with no tap the tapped tensor is T",
			"«tapped»(0) = T",
			By(onT, At(tensor_family.TappedTensorNone, K, m, q, T, g)))

		droppedAt := a.Have(
			"past a leg c where a choice carries the empty label, "+
				"dropping the label at c is cutting the choice at c",
			Statement{
				Binders:    "∀c:num. ∀w:(num → num → num).",
				Hypotheses: []string{"∀j:num. c < j ⇒ w(j) = λl:num. 0"},
				Conclusion: "(λj:num. COND(j = c, λl:num. 0, w(j))) = label_cut(c, w)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("c")
				b.FixAs[Op[Nat]]("w")
				zeroPast := b.Assume()
				b.Show(
					"index by index",
					Simp(Fwd(tensor_family.LabelCutDef)),
					Funext(),
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						d.FixAs[Nat]("l")
						d.Cases(d.TermAs[Bool]("j < c"))
						d.When(
							"before c both read w",
							func(e *Argument, before Fact) {
								e.Show(
									"w's label",
									ByArith(before))
							})
						d.Otherwise(
							"from c on both read the empty label",
							func(e *Argument, notBefore Fact) {
								e.Cases(e.TermAs[Bool]("j = c"))
								e.When(
									"at c",
									func(f *Argument, atC Fact) {
										f.Show(
											"the empty label on both sides",
											ByArith(atC))
									})
								e.Otherwise(
									"past c the choice carries the empty label",
									func(f *Argument, notC Fact) {
										beyond := f.Have(
											"j lies past c",
											"c < j",
											ByArith(notBefore, notC))
										f.Show(
											"the empty label",
											By(Normalized, notBefore, notC, beyond, zeroPast.At(j)))
									})
							})
					}))
			}))
		lowered := a.Have(
			"up to k, each count of taps is valued at most as T",
			"∀n:num. n ≤ k ⇒ p(site_group(field_ring(K), «tapped»(n), s)) ≤ p(site_group(field_ring(K), T, s))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.Induct(n)
				b.Base(
					"no tap: the tensor is T",
					noTaps.Rw(),
					ByArith())
				b.Step(
					"one tap more, on the leg m + n, reading g off the labels at its site",
					func(c *Argument, fewer Fact) {
						more := c.Assume()
						nBelow := c.Have(
							"the new tap's number n lies below k",
							"n < k",
							ByArith(more))
						legsAfter := c.TermAs[Set[Nat]]("{j:num | j < m + (n + 1)}")
						before := c.TermAs[SiteTensor[A, Nat]]("«tapped»(n)")
						after := c.TermAs[SiteTensor[A, Nat]]("«tapped»(n + 1)")
						onTaps := c.Have(
							"T with n and with n + 1 taps are tensors on m + (n + 1) legs, not zero with n",
							"site_tensor_on(field_ring(K), {j:num | j < m + n}, «tapped»(n)) ∧ "+
								"site_tensor_on(field_ring(K), {j:num | j < m + (n + 1)}, «tapped»(n + 1)) ∧ "+
								"site_nonzero(field_ring(K), «tapped»(n))",
							By(
								isField,
								below,
								nonzeroT,
								onT,
								At(tensor_family.TappedTensorOn, K, m, q, n, T, g),
								At(tensor_family.TappedTensorOn, K, m, q, c.TermAs[Nat]("n + 1"), T, g),
								At(tensor_family.TappedTensorNonzero, K, m, q, n, T, g)))
						earlierLegs := c.Have(
							"a leg before m + n lies before m + (n + 1)",
							"∀j:num. j < m + n ⇒ j < m + (n + 1)",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("j")
								leg := d.Assume()
								d.Show(
									"one more",
									ByArith(leg))
							}))
						inside := c.Have(
							"so the legs of T with n taps are among the m + (n + 1)",
							"{j:num | j < m + n} ⊆ {j:num | j < m + (n + 1)}",
							BySets(earlierLegs))
						wider := c.Have(
							"so T with n taps is a tensor on the m + (n + 1) legs too",
							"site_tensor_on(field_ring(K), {j:num | j < m + (n + 1)}, «tapped»(n))",
							By(
								onTaps,
								inside,
								site_tensor.OnMono,
								num_segment.FiniteBelowStrict.At(c.TermAs[Nat]("m + (n + 1)"))))
						labels := c.Have(
							"the new leg is empty with n taps, and off it the labels agree",
							"«tapped»(n).labels(m + n) = {λl:num. 0} ∧ "+
								"(∀j:num. j ≠ m + n ⇒ «tapped»(n + 1).labels(j) = «tapped»(n).labels(j))",
							ByArith(site_tensor.SiteLabelsDef))
						step := c.Have(
							"the n + 1 taps are the n taps and one more leg carrying g at their cut",
							"∀y:(num → num → num). "+
								"    «tapped»(n + 1).coeff(y) = "+
								"    COND(y(m + n) = number_label(g(label_cut(m, label_cut(m + n, y)))) ∧ "+
								"        (∀j:num. m + n < j ⇒ y(j) = λl:num. 0), "+
								"        «tapped»(n).coeff(label_cut(m + n, y)), "+
								"        K.zero)",
							By(At(tensor_family.TappedTensorStep, K, m, q, n, T, g)))
						readStep := c.Have(
							"wherever it does not vanish, the new leg carries the label H reads off the others at its site",
							"∀w:(num → num → num). "+
								"    «tapped»(n + 1).coeff(w) = "+
								"    COND(w(m + n) = H(n, w), «tapped»(n).coeff(λj:num. COND(j = m + n, λl:num. 0, w(j))), K.zero)",
							Derive(func(d *Argument) {
								w := d.FixAs[Op[Nat]]("w")
								d.Cases(d.TermAs[Bool]("∀j:num. m + n < j ⇒ w(j) = λl:num. 0"))
								d.When(
									"w carries the empty label past the new leg",
									func(e *Argument, zeroPast Fact) {
										dropped := e.Have(
											"dropping the new leg's label is cutting w at m + n",
											"(λj:num. COND(j = m + n, λl:num. 0, w(j))) = label_cut(m + n, w)",
											By(zeroPast, droppedAt.At(e.TermAs[Nat]("m + n"), w)))
										cutTwice := e.Have(
											"cutting at m + n and then at m is cutting at m",
											"label_cut(m, label_cut(m + n, w)) = label_cut(m, w)",
											By(
												e.Have(
													"m is at most m + n",
													"m ≤ m + n",
													ByArith()),
												tensor_family.LabelCutTwice.At(m, e.TermAs[Nat]("m + n"), w)))
										e.Cases(e.TermAs[Bool]("T.coeff(label_cut(m, w)) = K.zero"))
										e.When(
											"T vanishes at the cut: both sides are zero",
											func(f *Argument, vanishes Fact) {
												zeroBefore := f.Have(
													"T with n taps vanishes at w cut at m + n",
													"«tapped»(n).coeff(label_cut(m + n, w)) = K.zero",
													By(Normalized, cutTwice, vanishes))
												f.Show(
													"zero",
													dropped.Rw(),
													By(step.At(w), zeroBefore))
											})
										e.Otherwise(
											"T does not vanish at the cut: H reads the label of g there",
											func(f *Argument, nonzero Fact) {
												read := f.Have(
													"the label H reads at w",
													"H(n, w) = number_label(g(label_cut(m, w)))",
													By(nBelow, nonzero, reads.At(n, w)))
												f.Show(
													"so the two tests agree",
													dropped.Rw(),
													By(step.At(w), zeroPast, cutTwice, read))
											})
									})
								d.Otherwise(
									"w carries another label past the new leg",
									func(e *Argument, other Fact) {
										_, witness := e.ObtainAs[Nat](
											"an index j past m + n where w carries another label",
											"∃j:num. m + n < j ∧ w(j) ≠ (λl:num. 0)",
											By(other))
										parts := e.Conjuncts(
											witness,
											"j lies past m + n",
											"w carries another label there")
										jPast, otherLabel := parts[0], parts[1]
										placedPast := e.Have(
											"so j is at least m + n and is not the new leg",
											"m + n ≤ j ∧ j ≠ m + n",
											ByArith(jPast))
										tappedZero := e.Have(
											"T with n + 1 taps vanishes at w",
											"«tapped»(n + 1).coeff(w) = K.zero",
											By(step.At(w), other))
										droppedZero := e.Have(
											"and T with n taps at w with the new leg's label dropped, which still carries it at j",
											"«tapped»(n).coeff(λj:num. COND(j = m + n, λl:num. 0, w(j))) = K.zero",
											By(placedPast, otherLabel))
										e.Show(
											"both sides are zero",
											By(tappedZero, droppedZero))
									})
							}))
						readHere := c.Have(
							"H(n, ·) reads only the labels at the site of the new leg",
							"∀w v:(num → num → num). (∀j:num. j ≠ m + n ∧ s(j) = s(m + n) ⇒ w(j) = v(j)) ⇒ H(n, w) = H(n, v)",
							Derive(func(d *Argument) {
								w := d.FixAs[Op[Nat]]("w")
								v := d.FixAs[Op[Nat]]("v")
								agree := d.Assume()
								d.Show(
									"n is below k",
									By(nBelow, agree, local.At(n, w, v)))
							}))
						placed := c.Have(
							"the m + (n + 1) legs stand in the plane",
							"∀i:num. i ∈ {j:num | j < m + (n + 1)} ⇒ s(i) ∈ vec_plane",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								leg := d.Assume()
								below := d.Have(
									"i lies below m + (n + 1)",
									"i < m + (n + 1)",
									BySets(leg))
								within := d.Have(
									"so below m + k",
									"i < m + k",
									ByArith(below, more))
								d.Show(
									"a leg of the k taps",
									By(within, inPlane.At(i)))
							}))
						newBelow := c.Have(
							"the new leg lies below m + (n + 1)",
							"m + n < m + (n + 1)",
							ByArith())
						newLeg := c.Have(
							"so it is among the m + (n + 1) legs",
							"m + n ∈ {j:num | j < m + (n + 1)}",
							BySets(newBelow))
						oneMore := c.Have(
							"so the new leg does not raise the value",
							"p(site_group(field_ring(K), «tapped»(n + 1), s)) ≤ p(site_group(field_ring(K), «tapped»(n), s))",
							By(
								functional,
								wider,
								onTaps,
								newLeg,
								labels,
								readStep,
								readHere,
								placed,
								At(
									tensor_functional.ReadIndexAtSiteBound,
									K,
									ν,
									p,
									legsAfter,
									before,
									after,
									c.TermAs[Nat]("m + n"),
									c.TermAs[Fun[Op[Nat], Fun[Nat, Nat]]]("λw:(num → num → num). H(n, w)"),
									s)))
						earlier := c.Have(
							"by induction n taps are valued at most as T",
							"p(site_group(field_ring(K), «tapped»(n), s)) ≤ p(site_group(field_ring(K), T, s))",
							ByArith(more, fewer))
						c.Show(
							"so are n + 1",
							ByArith(oneMore, earlier))
					})
			}))
		all := a.Have(
			"k is a count up to k",
			"k ≤ k",
			ByArith())
		a.Show(
			"at k taps",
			By(all, lowered.At(k)))
	}),
})}
