// split.go — the exterior split of an index: a wire carrying the labels of
// one degree of the exterior algebra, adjoined to a tensor, splits along the
// anticommutation relation of the creation and the contraction. Each half is a
// general term «term»(V, m, α, β, Q, L, E) whose entry is a sum over the middle
// values, read here with the wire's ends exchanged and as a tensor on the
// indices and the wire's two ends.

package placed_networks

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/exterior_basis"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// ExteriorSplitSum — adjoining to V a wire between two fresh indices α and β
// that carries the labels of the exterior algebra on Q generators at degree l,
// where V's labels at the index m are among those of 0, …, Q − 1, gives the
// sum of two tensors: in each the old label j at m is summed against the entry
// of D_j L_i, or of L_i D_j, between the labels at β and α, and the new label i
// stands at m. It is the anticommutation relation D_j L_i + L_i D_j = δ_ij I
// read on V. Summed against any vector w over j, the two entries give δ_ab w(i)
// (the section below). Both sides carry the wired labels. At a choice y whose
// labels at m, β and α are those of i, b and a, the two terms sum to δ_ab times
// V's coefficient with i at m, which is y's own label there, and the wire's
// coefficient is V's at y exactly when its ends agree, that is when a = b. At
// any other choice both terms vanish, and so does the wire's coefficient: where
// its ends agree on a label of the degree, the label at m is not one of V's,
// and V's coefficients vanish off its choices of labels.
var ExteriorSplitSum = exteriorSplitSumThm{family.Add(registry.ProofEntry{
	Name: "ExteriorSplitSum",
	Key:  "prop_56106409397839a5",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀I:set(num). ∀V:site_tensor(A, num). ∀m α β Q l:num.",
		Hypotheses: []string{
			"site_tensor_on(R, I, V)",
			"m ∈ I",
			"α ∉ I",
			"β ∉ I",
			"V.labels(m) ⊆ number_labels(Q)",
		},
		Conclusion: "«wired»(V, α, β, «level»(Q, l)) = " +
			"site_sum(R, «first»(V, m, α, β, Q, l), «second»(V, m, α, β, Q, l))",
		Abbrev: Abbrev{
			// The choice y with the wire's ends cleared.
			{Name: "cleared", Text: "λy:(num → num → num). λs:num. COND(s = α ∨ s = β, λk:num. 0, y(s))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The anticommutator summed against a vector: for each j the (b, a)
		// entries of D_j L_i and L_i D_j add to δ_ij δ_ab, so against w(j) the
		// sum over j keeps the one term j = i.
		contracted := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀Q i b a:num. ∀w:(num → A).",
			Hypotheses: []string{
				"i < Q",
				"b < nat_pow(2, Q)",
				"a < nat_pow(2, Q)",
				"∀j:num. j < Q ⇒ w(j) ∈ R.carrier",
			},
			Conclusion: "module_sum(R.add, " +
				"    R.zero, " +
				"    {j:num | j < Q}, " +
				"    λj:num. «contractAfterCreate»(j) * w(j)) + " +
				"module_sum(R.add, R.zero, {j:num | j < Q}, λj:num. «createAfterContract»(j) * w(j)) = " +
				"COND(a = b, w(i), R.zero)",
			Abbrev: Abbrev{
				// The products of entries along the paths through g, and their
				// sums: the (b, a) entries of D_j L_i and of L_i D_j.
				{Name: "contractCreate", Text: "λj:num. λg:num. " +
					"    exterior_contract(R, Q, j, b, g) * exterior_create(R, Q, i, g, a)"},
				{Name: "createContract", Text: "λj:num. λg:num. " +
					"    exterior_create(R, Q, i, b, g) * exterior_contract(R, Q, j, g, a)"},
				{Name: "contractAfterCreate", Text: "λj:num. " +
					"    module_sum(R.add, R.zero, {g:num | g < nat_pow(2, Q)}, «contractCreate»(j))"},
				{Name: "createAfterContract", Text: "λj:num. " +
					"    module_sum(R.add, R.zero, {g:num | g < nat_pow(2, Q)}, «createContract»(j))"},
			},
		}, func(
			arg *Argument,
			R comm_ring.CommRingFact[on.R],
			Q, i, b, a *Expr[Nat],
			w *Arrow[Nat, A],
			iBelow, bBelow, aBelow, wIn Fact,
		) {
			masks := arg.TermAs[Set[Nat]]("{g:num | g < nat_pow(2, Q)}")
			generators := arg.TermAs[Set[Nat]]("{j:num | j < Q}")
			finiteMasks := num_segment.FiniteBelowStrict.At(arg.TermAs[Nat]("nat_pow(2, Q)"))
			finiteGenerators := num_segment.FiniteBelowStrict.At(Q)
			entries := arg.Have(
				"every product of a contraction entry and a creation entry lies in the ring",
				"∀j g:num. «contractCreate»(j, g) ∈ R.carrier ∧ «createContract»(j, g) ∈ R.carrier",
				By(Read(exterior_basis.CreateContractIn, R), comm_ring.MulIn.Read(R)))
			sums := arg.Have(
				"and so do their sums over g",
				"∀j:num. «contractAfterCreate»(j) ∈ R.carrier ∧ «createAfterContract»(j) ∈ R.carrier",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("j")
					c.Show(
						"each is a finite sum of members of the ring",
						By(
							entries,
							finiteMasks,
							finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(R)).At(
								masks, c.TermAs[Fun[Nat, A]]("«contractCreate»(j)")),
							finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(R)).At(
								masks, c.TermAs[Fun[Nat, A]]("«createContract»(j)"))))
				}))
			termwise := arg.Have(
				"for each j below Q the two entries times w(j) add to δ_ij δ_ab times w(j)",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < Q"},
					Conclusion: "«contractAfterCreate»(j) * w(j) + «createAfterContract»(j) * w(j) = " +
						"COND(i = j ∧ a = b, w(j), R.zero)",
				},
				Derive(func(c *Argument) {
					j := c.FixAs[Nat]("j")
					jBelow := c.Assume()
					anticommutator := c.Have(
						"the two entries add to the entry of D_j L_i + L_i D_j, which is δ_ij δ_ab",
						"«contractAfterCreate»(j) + «createAfterContract»(j) = COND(i = j ∧ a = b, R.one, R.zero)",
						By(
							iBelow,
							jBelow,
							aBelow,
							bBelow,
							entries,
							finiteMasks,
							Read(exterior_basis.ExteriorAnticommutator, R).At(Q, i, j, b, a),
							finite_sum.ModuleSumAdd.Read(comm_ring.AddMonoidOn.Read(R)).At(
								masks,
								c.TermAs[Fun[Nat, A]]("«contractCreate»(j)"),
								c.TermAs[Fun[Nat, A]]("«createContract»(j)"))))
					c.Show(
						"w(j) distributes over the two, and δ_ij δ_ab times w(j) is w(j) or zero",
						By(
							anticommutator,
							sums.At(j),
							jBelow,
							wIn.At(j),
							comm_ring.RightDistribOn.Read(R).AsFact().At(
								c.TermAs[A]("«contractAfterCreate»(j)"),
								c.TermAs[A]("«createAfterContract»(j)"),
								w.Apply(j)),
							comm_ring.MulLeftZeroOn.Read(R).AsFact().At(w.Apply(j)),
							comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(R)).AsFact().At(w.Apply(j))))
				}))
			arg.Show(
				"summed over j the anticommutator keeps the term j = i, δ_ab w(i)",
				CalcEq(
					Leg(
						arg.TermAs[A]("module_sum(R.add, "+
							"    R.zero, "+
							"    {j:num | j < Q}, "+
							"    λj:num. «contractAfterCreate»(j) * w(j) + «createAfterContract»(j) * w(j))"),
						"the two sums over j merge termwise",
						By(
							sums,
							wIn,
							finiteGenerators,
							comm_ring.MulIn.Read(R),
							finite_sum.ModuleSumAdd.Read(comm_ring.AddMonoidOn.Read(R)).At(
								generators,
								arg.TermAs[Fun[Nat, A]]("λj:num. «contractAfterCreate»(j) * w(j)"),
								arg.TermAs[Fun[Nat, A]]("λj:num. «createAfterContract»(j) * w(j)")))),
					Leg(
						arg.TermAs[A](
							"module_sum(R.add, R.zero, {j:num | j < Q}, λj:num. COND(i = j ∧ a = b, w(j), R.zero))"),
						"term by term, δ_ij δ_ab times w(j)",
						By(termwise, finite_sum.ModuleSumCongruence)),
					FinalLeg(
						"only the term j = i survives",
						By(
							iBelow,
							wIn,
							finiteGenerators,
							comm_ring.ZeroIn.Read(R),
							finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(R)).At(
								generators,
								i,
								arg.TermAs[Fun[Nat, A]]("λj:num. COND(i = j ∧ a = b, w(j), R.zero)"))))))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			R comm_ring.CommRingFact[on.R],
			I *Expr[Set[Nat]],
			V *Expr[site_tensor.SiteTensor[A, Nat]],
			m, α, β, Q, l *Expr[Nat],
			onI, mInI, αOut, βOut, mLabels Fact,
		) {
			offChoices := site_tensor.OnOffChoiceZero.Read(onI)
			coefficients := arg.Have(
				"the wired coefficients are the sums of the two terms' coefficients",
				"«wired»(V, α, β, «level»(Q, l)).coeff = "+
					"fun_add(R.add, «first»(V, m, α, β, Q, l).coeff, «second»(V, m, α, β, Q, l).coeff)",
				Derive(func(b *Argument) {
					b.Do(Funext())
					b.FixAs[Fun2[Nat, Nat, Nat]]("y")
					b.Do(Simp(Fwd(site_tensor.SiteCoeffDef), Fwd(function_module.FunAddDef)))
					b.Cases(b.Term("y(m) ∈ V.labels(m) ∧ y(α) ∈ «level»(Q, l) ∧ y(β) ∈ «level»(Q, l)"))
					b.When(
						"where y carries one of V's labels at m and labels of the degree at the wire's ends",
						func(c *Argument, guard Fact) {
							labels := c.Conjuncts(
								guard,
								"y(m) is one of V's labels at m",
								"y(α) is a label of the degree",
								"y(β) is a label of the degree")
							i, iLabel := c.UnpackAs[Nat](
								c.Have(
									"V's labels at m are labels of numbers below Q",
									"y(m) ∈ number_labels(Q)",
									BySets(labels[0], mLabels)),
								"i")
							a, aLabel := c.UnpackAs[Nat](labels[1], "a")
							b, bLabel := c.UnpackAs[Nat](labels[2], "b")
							places := c.Have(
								"so y reads i, a and b at the first place of m, α and β",
								"y(m, 0) = i ∧ y(α, 0) = a ∧ y(β, 0) = b",
								By(iLabel, aLabel, bLabel, site_tensor.NumberLabelDef))
							// The goal now reads i, a and b where it read y at the first place,
							// and the two terms past their guard, which holds.
							c.Do(Simp(Fwd(places)))
							relabelled := c.Have(
								"putting the label of i at m changes nothing, y(m) being that label already",
								"«relabelled»(y, i) = «cleared»(y)",
								By(iLabel, mInI, αOut, βOut))
							c.Show(
								"both sides are δ_ab times V's coefficient at y with the wire's ends cleared",
								CalcEq(
									Leg(
										c.TermAs[A]("COND(a = b, V.coeff(«cleared»(y)), R.zero)"),
										"the wire's ends carry the labels of a and b, which agree exactly when a = b",
										By(guard, bLabel, aLabel, site_tensor.NumberLabelDef)),
									Leg(
										c.TermAs[A]("COND(a = b, V.coeff(«relabelled»(y, i)), R.zero)"),
										"with the label of i put at m the choice is the same",
										By(relabelled)),
									FinalLeg(
										"the anticommutator summed against V's coefficients with j at m",
										By(
											iLabel,
											aLabel,
											bLabel,
											onI,
											site_tensor.OnCoeffIn.Read(R),
											Read(contracted, R).At(
												Q,
												i,
												b,
												a,
												c.TermAs[Fun[Nat, A]]("λj:num. V.coeff(«relabelled»(y, j))"))))))
						})
					b.Otherwise(
						"elsewhere both terms vanish, and so does the wired coefficient",
						func(c *Argument, fails Fact) {
							vanishes := c.Have(
								"where the wire's ends agree on a label of the "+
									"degree, V's coefficient at y with them cleared is zero",
								"y(α) ∈ «level»(Q, l) ∧ y(α) = y(β) ⇒ V.coeff(«cleared»(y)) = R.zero",
								Derive(func(d *Argument) {
									ends := d.Assume()
									offLabels := d.Have(
										"then y(β) is a label of the degree too, so y(m) is not one of V's labels",
										"y(m) ∉ V.labels(m)",
										By(fails, ends))
									cleared := d.TermAs[Fun2[Nat, Nat, Nat]]("«cleared»(y)")
									noLabel := d.TermAs[Fun2[Nat, Nat, Nat]]("λs:num. λk:num. 0")
									labelsOfV := d.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("V.labels")
									outside := d.Have(
										"the cleared choice carries y(m) at m, an index of "+
											"I apart from α and β: it is no choice of V's labels",
										"«cleared»(y) ∉ indexed_functions(I, λs:num. λk:num. 0, V.labels)",
										By(
											offLabels,
											mInI,
											αOut,
											βOut,
											indexed_functions.IndexedFunctionsCoordinate.At(I, noLabel, labelsOfV, m, cleared)))
									d.Show(
										"and off V's choices of labels its coefficients vanish",
										By(offChoices.At(cleared), outside))
								}))
							zero := c.MemberOf[on.R](c.TermAs[A]("R.zero"), comm_ring.ZeroIn.Read(R))
							c.Show(
								"both sides are zero",
								CalcEq(
									Leg(
										c.TermAs[A]("R.zero"),
										"the wired coefficient is zero",
										By(vanishes)),
									FinalLeg(
										"and the two terms are zero off their guard, zero plus zero being zero",
										By(fails, comm_monoid.LeftIdentityOn.Read(comm_ring.AddMonoidOn.Read(R)).At(zero)))))
						})
				}))
			arg.Show(
				"tensors with the same labels and coefficients are equal",
				By(coefficients, site_tensor.SiteSumDef, site_tensor.SiteTensorData.Ext))
		})
	}),
})}

// ExteriorTermSwap — exchanging the two ends of the wire changes nothing: the tensor
// with the wire α–β adjoined is the one with β–α, and a term of the split read
// between β and α is the term with the entry function transposed. The wired
// labels and the wired guard, that the ends agree on a label of L, are
// symmetric in α and β. On those labels the term's guard is symmetric too, and
// the transposed entry function, handed the label at α before the one at β,
// is E at the same labels.
var ExteriorTermSwap = exteriorTermSwapThm{family.Add(registry.ProofEntry{
	Name: "ExteriorTermSwap",
	Key:  "prop_9316e9f84e876f8c",
	Build: family.Theorem(
		"∀R:ring_ops(A). "+
			"∀V:site_tensor(A, num). "+
			"∀m α β Q:num. "+
			"∀L:set(num → num). "+
			"∀E:(num → num → num → num → A). "+
			"    «wired»(V, α, β, L) = «wired»(V, β, α, L) ∧ "+
			"    «term»(V, m, α, β, Q, L, E) = "+
			"    «term»(V, m, β, α, Q, L, λi:num. λb:num. λa:num. λj:num. E(i, a, b, j))",
		func(
			a *Argument,
			R *Expr[module_record.RingOps[A]],
			V *Expr[site_tensor.SiteTensor[A, Nat]],
			m, α, β, Q *Expr[Nat],
			L *Expr[Set[Fun[Nat, Nat]]],
			E *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, A]]],
		) {
			wired := a.Have(
				"the wired labels and the wired guard are symmetric in the two ends",
				"«wired»(V, α, β, L) = «wired»(V, β, α, L)",
				By(site_tensor.SiteTensorData.Ext))
			term := a.Have(
				"on the wired labels the term's guard is symmetric in the two "+
					"ends, and the transposed entries read the ends back in E's order",
				"«term»(V, m, α, β, Q, L, E) = "+
					"«term»(V, m, β, α, Q, L, λi:num. λb:num. λa:num. λj:num. E(i, a, b, j))",
				wired.Rw(),
				Simp(Fwd(site_tensor.SiteTensorData.Ext)),
				By(wired))
			a.Show(
				"both read their two ends alike",
				By(wired, term))
		}),
})}

// ExteriorTermNonzero — where a term of the exterior split whose entries lie in the
// ring is nonzero, so is the tensor V it is drawn from: the term's coefficient
// at y is a finite sum over j of entries times coefficients of V, so were every
// coefficient of V zero, each entry times zero would be zero, and so would the
// sum.
var ExteriorTermNonzero = exteriorTermNonzeroThm{family.Add(registry.ProofEntry{
	Name: "ExteriorTermNonzero",
	Key:  "prop_69b5c07c64c7e4f9",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀V:site_tensor(A, num). " +
			"∀m α β Q:num. " +
			"∀L:set(num → num). " +
			"∀E:(num → num → num → num → A). " +
			"∀y:(num → num → num).",
		Hypotheses: []string{
			"∀i r s j:num. E(i, r, s, j) ∈ R.carrier",
			"«term»(V, m, α, β, Q, L, E).coeff(y) ≠ R.zero",
		},
		Conclusion: "site_nonzero(R, V)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		m, α, β, Q *Expr[Nat],
		L *Expr[Set[Fun[Nat, Nat]]],
		E *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, A]]],
		y *Arrow2[Nat, Nat, Nat],
		entries, nonzero Fact,
	) {
		vanishing := a.Have(
			"were every coefficient of V zero, the term's coefficient at y would be a sum of zeros",
			"(∀z:(num → num → num). V.coeff(z) = R.zero) ⇒ «term»(V, m, α, β, Q, L, E).coeff(y) = R.zero",
			Derive(func(b *Argument) {
				zeros := b.Assume()
				b.Show(
					"each entry times zero is zero, and so is their sum over j",
					Simp(Fwd(site_tensor.SiteCoeffDef), Fwd(zeros)),
					By(
						entries,
						comm_ring.MulRightZeroOn.Read(R),
						num_segment.FiniteBelowStrict.At(Q),
						finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(R)).At(
							b.TermAs[Set[Nat]]("{j:num | j < Q}"),
							b.TermAs[Fun[Nat, A]]("λj:num. E(y(m, 0), y(β, 0), y(α, 0), j) * R.zero"))))
			}))
		a.Show(
			"the term is nonzero at y, so V is nonzero somewhere",
			By(nonzero, vanishing, site_tensor.SiteNonzeroDef))
	}),
})}

// ExteriorSplitEntriesIn — the entries of D_j L_i and of L_i D_j, the products of the
// exterior contraction and creation matrices on Q generators, lie in the ring:
// each is a finite sum of products of exterior entries, which lie in the ring.
var ExteriorSplitEntriesIn = exteriorSplitEntriesInThm{family.Add(registry.ProofEntry{
	Name: "ExteriorSplitEntriesIn",
	Key:  "prop_3449259c638ded1b",
	Build: family.Theorem(
		"∀R:comm_ring_on(A). ∀Q i r s j:num. "+
			"    module_sum(R.add, "+
			"        R.zero, "+
			"        {g:num | g < nat_pow(2, Q)}, "+
			"        λg:num. exterior_contract(R, Q, j, r, g) * exterior_create(R, Q, i, g, s)) ∈ "+
			"    R.carrier ∧ "+
			"    module_sum(R.add, "+
			"        R.zero, "+
			"        {g:num | g < nat_pow(2, Q)}, "+
			"        λg:num. exterior_create(R, Q, i, r, g) * exterior_contract(R, Q, j, g, s)) ∈ "+
			"    R.carrier",
		func(a *Argument, R comm_ring.CommRingFact[on.R], Q, i, r, s, j *Expr[Nat]) {
			masks := a.TermAs[Set[Nat]]("{g:num | g < nat_pow(2, Q)}")
			sumIn := finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(R))
			a.Show(
				"each is a finite sum of products of ring elements",
				By(
					Read(exterior_basis.CreateContractIn, R),
					comm_ring.MulIn.Read(R),
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("nat_pow(2, Q)")),
					sumIn.At(
						masks,
						a.TermAs[Fun[Nat, A]]("λg:num. exterior_contract(R, Q, j, r, g) * exterior_create(R, Q, i, g, s)")),
					sumIn.At(
						masks,
						a.TermAs[Fun[Nat, A]](
							"λg:num. exterior_create(R, Q, i, r, g) * exterior_contract(R, Q, j, g, s)"))))
		}),
})}

// ExteriorTermOn — a term of the exterior split whose entries lie in the ring,
// its wire carrying finitely many labels, is a tensor on I and the wire's two
// ends. Its labels, those of L at the ends and V's elsewhere, are finitely many,
// and off I and the ends they are V's one label λk. 0. Its coefficient at a
// choice y with one of V's labels at m and labels of L at the ends is a finite
// sum over j below Q of entries times V's coefficient at y with the label of j
// put at m and the ends cleared, so it lies in the ring, and it is zero at every
// other choice. At a choice off the wired ones whose labels at m, α and β are as
// asked, y with the label of j put at m is no choice of V's labels for any j,
// since away from m, α and β it is y; so V's coefficients there vanish, and with
// them the sum.
var ExteriorTermOn = exteriorTermOnThm{family.Add(registry.ProofEntry{
	Name: "ExteriorTermOn",
	Key:  "prop_b6bd10f6f94e6f12",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀I:set(num). " +
			"∀V:site_tensor(A, num). " +
			"∀m α β Q:num. " +
			"∀L:set(num → num). " +
			"∀E:(num → num → num → num → A).",
		Hypotheses: []string{
			"site_tensor_on(R, I, V)",
			"m ∈ I",
			"α ∉ I",
			"β ∉ I",
			"finite(L)",
			"∀i r s j:num. E(i, r, s, j) ∈ R.carrier",
		},
		Conclusion: "site_tensor_on(R, I ∪ {α, β}, «term»(V, m, α, β, Q, L, E))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[Nat]],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		m, α, β, Q *Expr[Nat],
		L *Expr[Set[Fun[Nat, Nat]]],
		E *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, A]]],
		onI, mInI, αOut, βOut, finiteL, entriesIn Fact,
	) {
		finiteI, finiteLabels := site_tensor.OnFinite.Read(onI), site_tensor.OnLabelsFinite.Read(onI)
		outside, offChoices := site_tensor.OnOutside.Read(onI), site_tensor.OnOffChoiceZero.Read(onI)
		finiteJ := num_segment.FiniteBelowStrict.At(Q)
		sums := a.Have(
			"each sum over j, a finite sum of products of ring elements, lies in the ring",
			"∀y:(num → num → num). "+
				"    module_sum(R.add, "+
				"        R.zero, "+
				"        {j:num | j < Q}, "+
				"        λj:num. E(y(m, 0), y(β, 0), y(α, 0), j) * V.coeff(«relabelled»(y, j))) ∈ "+
				"    R.carrier",
			By(
				finiteJ,
				entriesIn,
				onI,
				site_tensor.OnCoeffIn.Read(R),
				comm_ring.MulIn.Read(R),
				finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(R))))
		backOn := a.Have(
			"a choice with V's label at m and L's at the ends whose "+
				"relabelling at m is one of V's choices is one of the wired choices",
			Statement{
				Binders: "∀y:(num → num → num). ∀j:num.",
				Hypotheses: []string{
					"y(m) ∈ V.labels(m)",
					"y(α) ∈ L",
					"y(β) ∈ L",
					"«relabelled»(y, j) ∈ indexed_functions(I, λs:num. λk:num. 0, V.labels)",
				},
				Conclusion: "y ∈ indexed_functions(I ∪ {α, β}, λs:num. λk:num. 0, «wired»(V, α, β, L).labels)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				b.FixAs[Nat]("j")
				given := b.Conjuncts(
					b.Assume(),
					"y carries one of V's labels at m",
					"a label of L at α",
					"and one at β",
					"and relabelled at m it is a choice of V's labels")
				vChoice := b.Conjuncts(
					b.Unfolded(given[3], indexed_functions.IndexedFunctionsDef),
					"which carries V's label at each index of I",
					"and the one label λk. 0 off I")
				onSites := b.Have(
					"at m, at the ends and at the other indices of I, "+
						"where y is its relabelling, y carries a wired label",
					"∀i:num. i ∈ I ∪ {α, β} ⇒ y(i) ∈ COND(i = α ∨ i = β, L, V.labels(i))",
					BySets(mInI, αOut, βOut, given[0], given[1], given[2], vChoice[0]))
				offSites := b.Have(
					"off I and the ends y is its relabelling, which carries λk. 0 there",
					"∀i:num. i ∉ I ∪ {α, β} ⇒ y(i) = λk:num. 0",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						outside := c.Assume()
						c.Show(
							"i lies outside I, so is none of m, α and β, and y(i) is the relabelled choice's λk. 0",
							BySets(vChoice[1].At(i), outside, mInI))
					}))
				b.Show(
					"so y is a choice of the wired labels",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					By(onSites, offSites))
			}))
		vanishes := a.Have(
			"off the wired choices, where the labels at m and the ends are as asked, the sum over j is zero",
			Statement{
				Binders: "∀y:(num → num → num).",
				Hypotheses: []string{
					"y(m) ∈ V.labels(m)",
					"y(α) ∈ L",
					"y(β) ∈ L",
					"y ∉ indexed_functions(I ∪ {α, β}, λs:num. λk:num. 0, «wired»(V, α, β, L).labels)",
				},
				Conclusion: "module_sum(R.add, " +
					"    R.zero, " +
					"    {j:num | j < Q}, " +
					"    λj:num. E(y(m, 0), y(β, 0), y(α, 0), j) * V.coeff(«relabelled»(y, j))) = " +
					"R.zero",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				off := b.Assume()
				terms := b.Have(
					"each term is zero: y relabelled at m is no choice of V's labels, y "+
						"being none of the wired choices, so V's coefficient there vanishes",
					"∀j:num. E(y(m, 0), y(β, 0), y(α, 0), j) * V.coeff(«relabelled»(y, j)) = R.zero",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						relabelled := c.TermAs[Fun2[Nat, Nat, Nat]]("«relabelled»(y, j)")
						entry := c.TermAs[A]("E(y(m, 0), y(β, 0), y(α, 0), j)")
						c.Show(
							"the entry times zero is zero",
							By(
								off,
								backOn.At(y, j),
								offChoices.At(relabelled),
								entriesIn.At(c.TermAs[Nat]("y(m, 0)"), c.TermAs[Nat]("y(β, 0)"), c.TermAs[Nat]("y(α, 0)"), j),
								comm_ring.MulRightZeroOn.Read(R).AsFact().At(entry)))
					}))
				b.Show(
					"a finite sum of zeros is zero",
					By(finiteJ, terms, finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(R))))
			}))
		a.Show(
			"the wired labels and these coefficients meet the five conditions on I and the ends",
			Simp(Fwd(site_tensor.SiteTensorOnDef)),
			SplitConjAll(
				Case(
					"I and the two ends are finitely many",
					By(
						finiteI,
						finite_set.FiniteUnion.At(I, a.TermAs[Set[Nat]]("{α, β}")),
						finite_set.FiniteInsert.At(α, a.TermAs[Set[Nat]]("{β}")),
						finite_set.FiniteSing.At(β))),
				Case(
					"the labels are those of L at the ends and V's elsewhere, finitely many either way",
					By(finiteL, finiteLabels)),
				Case(
					"an index outside I and the ends keeps V's one label λk. 0",
					BySets(outside)),
				Case(
					"a coefficient is a sum over j or zero, in the ring either way",
					By(sums, comm_ring.ZeroIn.Read(R))),
				Case(
					"off the wired choices either the labels at m and the ends are not as asked or the sum vanishes",
					By(vanishes)),
			))
	}),
})}

// ExteriorLevelCard — the labels of the exterior algebra on Q generators at degree l
// are finitely many, binomial(Q, l) in number: they are the labels of the
// numbers below 2^Q with l binary digits, which lie among the finitely many
// numbers below 2^Q and are binomial(Q, l) in number, and a number label
// holds its number at place 0, so distinct numbers give distinct labels.
var ExteriorLevelCard = exteriorLevelCardThm{family.Add(registry.ProofEntry{
	Name: "ExteriorLevelCard",
	Key:  "prop_77ef69d7f1d928b9",
	Build: family.Theorem(Statement{
		Binders:    "∀Q l:num.",
		Conclusion: "finite(«level»(Q, l)) ∧ card(«level»(Q, l)) = binomial(Q, l)",
		Abbrev: Abbrev{
			{Name: "numbers", Text: "{e:num | e < nat_pow(2, Q) ∧ card(exterior_mask(Q, e)) = l}"},
		},
	},
		func(a *Argument, Q, l *Expr[Nat]) {
			zero := a.TermAs[Nat]("0")
			oneToOne := a.Have(
				"number_label is one-to-one on the numbers below 2^Q with l digits",
				"injective_on(«numbers», number_label)",
				Unfold(functions.InjectiveOnDef),
				Derive(func(b *Argument) {
					x, y := b.FixAs[Nat](), b.FixAs[Nat]()
					same := b.Assume()
					b.Show(
						"at place 0 the two equal labels hold x and y, so x = y",
						By(same, site_tensor.NumberLabelDef.At(x, zero), site_tensor.NumberLabelDef.At(y, zero)))
				}))
			numbers := a.TermAs[Set[Nat]]("«numbers»")
			finite := a.Have(
				"the numbers below 2^Q with l digits lie among the finitely many numbers below 2^Q",
				"finite(«numbers»)",
				BySets(
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("nat_pow(2, Q)")),
					finite_set.FiniteSubset.At(numbers, a.TermAs[Set[Nat]]("{x:num | x < nat_pow(2, Q)}"))))
			label := a.TermAs[Fun[Nat, Fun[Nat, Nat]]]("number_label")
			a.Show(
				"the labels at degree l are the one-to-one image of these binomial(Q, l) numbers",
				By(
					finite,
					oneToOne,
					set_image.SimpleImage.At(label, numbers),
					finite_set.FiniteImage.At(label, numbers),
					cardinality.CardImageInj.At(label, numbers),
					At(exterior_basis.MaskLevelCard, Q, l)))
		}),
})}

// ExteriorSplitTermsOn — the two terms of the exterior split of an index m of a tensor
// on I are tensors on I and the wire's two ends. Each is the term of the split
// on the labels of degree l, finitely many (ExteriorLevelCard), at the entries of
// D_j L_i or of L_i D_j, which lie in the ring (ExteriorSplitEntriesIn); such a term is
// a tensor on I and the wire's ends (ExteriorTermOn).
var ExteriorSplitTermsOn = exteriorSplitTermsOnThm{family.Add(registry.ProofEntry{
	Name: "ExteriorSplitTermsOn",
	Key:  "prop_6f38125d1af151e4",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀I:set(num). ∀V:site_tensor(A, num). ∀m α β Q l:num.",
		Hypotheses: []string{
			"site_tensor_on(R, I, V)",
			"m ∈ I",
			"α ∉ I",
			"β ∉ I",
		},
		Conclusion: "site_tensor_on(R, I ∪ {α, β}, «first»(V, m, α, β, Q, l)) ∧ " +
			"site_tensor_on(R, I ∪ {α, β}, «second»(V, m, α, β, Q, l))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[Nat]],
		V *Expr[site_tensor.SiteTensor[A, Nat]],
		m, α, β, Q, l *Expr[Nat],
		onI, mInI, αOut, βOut Fact,
	) {
		level := a.TermAs[Set[Fun[Nat, Nat]]]("«level»(Q, l)")
		firstEntries := a.TermAs[Fun[Nat, Fun3[Nat, Nat, Nat, A]]](
			"λi:num. λr:num. λs:num. λj:num. " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        {g:num | g < nat_pow(2, Q)}, " +
				"        λg:num. exterior_contract(R, Q, j, r, g) * exterior_create(R, Q, i, g, s))")
		secondEntries := a.TermAs[Fun[Nat, Fun3[Nat, Nat, Nat, A]]](
			"λi:num. λr:num. λs:num. λj:num. " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        {g:num | g < nat_pow(2, Q)}, " +
				"        λg:num. exterior_create(R, Q, i, r, g) * exterior_contract(R, Q, j, g, s))")
		a.Show(
			"each is the split's term on the finitely many labels of degree l at entries in the ring",
			By(
				onI,
				mInI,
				αOut,
				βOut,
				At(ExteriorLevelCard, Q, l),
				Read(ExteriorSplitEntriesIn, R),
				Read(ExteriorTermOn, R).At(I, V, m, α, β, Q, level, firstEntries),
				Read(ExteriorTermOn, R).At(I, V, m, α, β, Q, level, secondEntries)))
	}),
})}
