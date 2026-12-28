// factor_form.go — tensors of the factor form: a juxtaposition is of the form over each of its two
// blocks, the other block's coefficient being the factor.

package index_placement

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteFactorFormJuxtaposeFirst — a juxtaposition is of the factor form over its first block: U
// beside X reads U on the legs below m, each in its own place, and the factor is X's coefficient at
// the labels of the legs from m on, where U carries only the label λk. 0 from the leg m on. The
// juxtaposition carries U's labels below m, its coefficient is U's at the labels below m times X's
// at the labels from m on, and no leg m + j is a leg below m.
var SiteFactorFormJuxtaposeFirst = siteFactorFormJuxtaposeFirstThm{family.Add(registry.ProofEntry{
	Name: "SiteFactorFormJuxtaposeFirst",
	Key:  "prop_4372ef278f79a7f3",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀m:num. ∀U X:site_tensor(A, num).",
		Hypotheses: []string{"∀j:num. m ≤ j ⇒ U.labels(j) = {λk:num. 0}"},
		Conclusion: "site_factor_form(R, " +
			"    site_juxtapose(R, m, U, X), " +
			"    U, " +
			"    λj:num. j, " +
			"    m, " +
			"    λy:(num → num → num). X.coeff(λj:num. y(m + j)))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		m *Expr[Nat],
		U, X *Expr[SiteTensor[A, Nat]],
		pastLegs Fact,
	) {
		kept := a.Have(
			"the legs below m keep their places, one-to-one",
			"injective_on({j:num | j < m}, λj:num. j)",
			By(functions.InjectiveOnDef))
		labels := a.Have(
			"below m the juxtaposition carries U's labels",
			"∀j:num. j < m ⇒ site_juxtapose(R, m, U, X).labels(j) = U.labels(j)",
			By(tensor_family.SiteJuxtaposeDef, site_tensor.SiteLabelsDef))
		reads := a.Have(
			"X's coefficient at the labels from m on reads no leg below m",
			Statement{
				Binders:    "∀y z:(num → num → num).",
				Hypotheses: []string{"∀k:num. (∀j:num. j < m ⇒ k ≠ j) ⇒ y(k) = z(k)"},
				Conclusion: "X.coeff(λj:num. y(m + j)) = X.coeff(λj:num. z(m + j))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				b.FixAs[Fun2[Nat, Nat, Nat]]("z")
				agree := b.Assume()
				same := b.Have(
					"y and z agree on the legs from m on",
					"(λj:num. y(m + j)) = (λj:num. z(m + j))",
					Derive(func(c *Argument) {
						c.Do(Funext())
						c.FixAs[Nat]("j")
						c.FixAs[Nat]("i")
						apart := c.Have(
							"the leg m + j is no leg below m",
							"∀l:num. l < m ⇒ m + j ≠ l",
							ByArith())
						c.Show(
							"so y and z agree there",
							By(agree.At(c.TermAs[Nat]("m + j")), apart))
					}))
				b.Show(
					"so X's coefficient is read at one choice",
					By(Normalized, same))
			}))
		coefficient := a.Have(
			"the juxtaposition's coefficient is U's at the labels below m times X's at those from m on",
			"∀y:(num → num → num). "+
				"    site_juxtapose(R, m, U, X).coeff(y) = "+
				"    U.coeff(λj:num. COND(j < m, y(j), λk:num. 0)) * X.coeff(λj:num. y(m + j))",
			By(tensor_family.SiteJuxtaposeDef, site_tensor.SiteCoeffDef))
		a.Show(
			"the five clauses of the factor form",
			Unfold(SiteFactorFormDef),
			By(kept, pastLegs, labels, reads, coefficient))
	}),
})}

// SiteFactorFormJuxtaposeSecond — a juxtaposition is of the factor form over its second block: L on
// l legs beside U reads U on the legs l + j, j < m, and the factor is L's coefficient at the labels
// below l where the choice has only the label λk. 0 from the leg l + m on, and zero elsewhere. U
// carries only the label λk. 0 from the leg m on and its coefficient vanishes where a label from the
// leg m on is not λk. 0, so where the choice is λk. 0 past l + m the juxtaposition reads U on its m
// legs alone, and elsewhere both sides vanish; the coefficients lie in a commutative ring.
var SiteFactorFormJuxtaposeSecond = siteFactorFormJuxtaposeSecondThm{family.Add(registry.ProofEntry{
	Name: "SiteFactorFormJuxtaposeSecond",
	Key:  "prop_3bc5a6219dfbf614",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀l m:num. ∀L U:site_tensor(A, num).",
		Hypotheses: []string{
			"∀j:num. m ≤ j ⇒ U.labels(j) = {λk:num. 0}",
			"∀y:(num → num → num). L.coeff(y) ∈ R.carrier",
			"∀y:(num → num → num). U.coeff(y) ∈ R.carrier",
			"∀y:(num → num → num). ∀j:num. m ≤ j ∧ y(j) ≠ (λk:num. 0) ⇒ U.coeff(y) = R.zero",
		},
		Conclusion: "site_factor_form(R, site_juxtapose(R, l, L, U), U, λj:num. l + j, m, «cofactor»)",
		Abbrev: Abbrev{
			// L's coefficient on the legs below l where the labels from the leg l + m on are λk. 0, and
			// zero elsewhere.
			{Name: "cofactor", Text: "λy:(num → num → num). " +
				"    COND(∀i:num. l + m ≤ i ⇒ y(i) = (λk:num. 0), " +
				"        L.coeff(λj:num. COND(j < l, y(j), λk:num. 0)), " +
				"        R.zero)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		l, m *Expr[Nat],
		L, U *Expr[SiteTensor[A, Nat]],
		pastLegs, coeffL, coeffU, vanishes Fact,
	) {
		newLegs := a.Have(
			"a leg l + j is past L's legs and is U's leg j",
			"∀j:num. ¬(l + j < l) ∧ l + j - l = j",
			ByArith())
		moved := a.Have(
			"U's legs are moved by l, one-to-one",
			"injective_on({j:num | j < m}, λj:num. l + j)",
			ByArith(functions.InjectiveOnDef))
		juxtLabels := a.Have(
			"a juxtaposition carries L's labels below l and U's from l on",
			"∀j:num. site_juxtapose(R, l, L, U).labels(j) = COND(j < l, L.labels(j), U.labels(j - l))",
			By(tensor_family.SiteJuxtaposeDef, site_tensor.SiteLabelsDef))
		labels := a.Have(
			"on the leg l + j the juxtaposition carries U's labels at j",
			"∀j:num. j < m ⇒ site_juxtapose(R, l, L, U).labels(l + j) = U.labels(j)",
			By(newLegs, juxtLabels))
		juxtCoeff := a.Have(
			"and multiplies L's coefficient below l by U's from l on",
			"∀y:(num → num → num). "+
				"    site_juxtapose(R, l, L, U).coeff(y) = "+
				"    L.coeff(λi:num. COND(i < l, y(i), λk:num. 0)) * U.coeff(λi:num. y(l + i))",
			By(tensor_family.SiteJuxtaposeDef, site_tensor.SiteCoeffDef))
		reads := a.Have(
			"the factor reads the labels off the legs l + j alone",
			Statement{
				Binders:    "∀y z:(num → num → num).",
				Hypotheses: []string{"∀k:num. (∀j:num. j < m ⇒ k ≠ l + j) ⇒ y(k) = z(k)"},
				Conclusion: "«cofactor»(y) = «cofactor»(z)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				b.FixAs[Fun2[Nat, Nat, Nat]]("z")
				agree := b.Assume()
				apart := b.Have(
					"a leg of L, or a leg past l + m, is no leg l + j",
					"∀k:num. k < l ∨ l + m ≤ k ⇒ (∀j:num. j < m ⇒ k ≠ l + j)",
					ByArith())
				leftAgree := b.Have(
					"y and z agree on the legs of L",
					"(λj:num. COND(j < l, y(j), λk:num. 0)) = (λj:num. COND(j < l, z(j), λk:num. 0))",
					Funext(),
					By(agree, apart))
				farAgree := b.Have(
					"and past l + m",
					"∀k:num. l + m ≤ k ⇒ y(k) = z(k)",
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						far := c.Assume()
						c.Show(
							"k is no leg l + j",
							By(far, agree.At(k), apart.At(k)))
					}))
				b.Cases(b.TermAs[Bool]("∀i:num. l + m ≤ i ⇒ y(i) = (λk:num. 0)"))
				b.When(
					"y is λk. 0 past l + m",
					func(c *Argument, yZero Fact) {
						zZero := c.Have(
							"so is z",
							"∀i:num. l + m ≤ i ⇒ z(i) = (λk:num. 0)",
							By(Normalized, yZero, farAgree))
						c.Show(
							"both factors are L's coefficient on the one left part",
							By(yZero, zZero, leftAgree))
					})
				b.Otherwise(
					"y is not λk. 0 past l + m",
					func(c *Argument, yNotZero Fact) {
						zNotZero := c.Have(
							"nor is z",
							"¬(∀i:num. l + m ≤ i ⇒ z(i) = (λk:num. 0))",
							By(yNotZero, farAgree))
						c.Show(
							"both factors are zero",
							By(yNotZero, zNotZero))
					})
			}))
		coefficient := a.Have(
			"the juxtaposition's coefficient is U's on the legs l + j times the factor",
			"∀y:(num → num → num). "+
				"    site_juxtapose(R, l, L, U).coeff(y) = "+
				"    U.coeff(λj:num. COND(j < m, y(l + j), λk:num. 0)) * «cofactor»(y)",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				left := b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < l, y(j), λk:num. 0)")
				b.Cases(b.TermAs[Bool]("∀i:num. l + m ≤ i ⇒ y(i) = (λk:num. 0)"))
				b.When(
					"y is λk. 0 past l + m",
					func(c *Argument, zeroPast Fact) {
						past := c.Have(
							"so y is λk. 0 on the legs l + j with j past m",
							"∀j:num. ¬(j < m) ⇒ y(l + j) = (λk:num. 0)",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("j")
								off := d.Assume()
								far := d.Have(
									"l + j lies past l + m",
									"l + m ≤ l + j",
									ByArith(off))
								d.Show(
									"where y is λk. 0",
									By(far, zeroPast.At(d.TermAs[Nat]("l + j"))))
							}))
						cut := c.Have(
							"so y read on U's legs below m is y read from l on",
							"(λj:num. COND(j < m, y(l + j), λk:num. 0)) = (λj:num. y(l + j))",
							By(past))
						c.Show(
							"the coefficient is L's times U's, in either order",
							cut.Rw(),
							ByArith(
								R,
								zeroPast,
								juxtCoeff.At(y),
								coeffL.At(left),
								coeffU.At(c.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. y(l + j)"))))
					})
				b.Otherwise(
					"y is not λk. 0 past l + m",
					func(c *Argument, notZero Fact) {
						_, far := c.ObtainAs[Nat](
							"a leg i past l + m where y is not λk. 0",
							"∃i:num. l + m ≤ i ∧ ¬(y(i) = (λk:num. 0))",
							By(notZero),
							Named("i"))
						back := c.Have(
							"i is the leg l + (i - l), and i - l lies past m",
							"l + (i - l) = i ∧ m ≤ i - l",
							ByArith(far))
						zero := c.Have(
							"so U has zero coefficient at y read from l on",
							"U.coeff(λj:num. y(l + j)) = R.zero",
							By(
								far,
								back,
								vanishes.At(c.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. y(l + j)"), c.TermAs[Nat]("i - l"))))
						factorZero := c.Have(
							"and the factor is zero",
							"«cofactor»(y) = R.zero",
							By(notZero))
						c.Show(
							"both sides vanish",
							ByArith(
								R,
								factorZero,
								zero,
								juxtCoeff.At(y),
								coeffL.At(left),
								coeffU.At(c.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < m, y(l + j), λk:num. 0)"))))
					})
			}))
		a.Show(
			"the five clauses of the factor form",
			Unfold(SiteFactorFormDef),
			By(moved, pastLegs, labels, reads, coefficient))
	}),
})}
