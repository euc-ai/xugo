// godement_pull_positive.go — pushing the first lift of a chain along an
// arrow commutes with taking a prefix of positive length and with deleting
// an entry at a positive position.

package godement_trees

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementPullPositivePrefix — pushing the first lift of a chain along f commutes with taking a
// prefix of positive length.
var GodementPullPositivePrefix = godementPullPositivePrefixThm{family.Add(registry.ProofEntry{
	Name: "GodementPullPositivePrefix", Key: "prop_99e2eb27f7659d14",
	Build: family.Theorem(Statement{
		Binders:    "∀a:(I → M → Z → Z). ∀f:M. ∀c:prod(num,num→prod(I,Z)). ∀j:num.",
		Hypotheses: []string{"0 < j", "j ≤ fst(c)"},
		Conclusion: "«pref»(«pushPath»(c), j) = «pushPath»(«pref»(c, j))",
		Abbrev: Abbrev{
			{Name: "push", Text: "λq:prod(I,Z). (fst(q),a(fst(q),f,snd(q)))"},
			{Name: "pushPath", Text: "λc:prod(num,num→prod(I,Z)). " +
				"    (fst(c), λm:num. COND(m = 0 ∧ 0 < fst(c), «push»(snd(c,0)), snd(c,m)))"},
			{Name: "pref", Text: "godement_chain_prefix"},
		},
	}, func(
		b *Argument,
		a *Expr[Fun3[I, M, Z, Z]],
		f *Expr[M],
		c *Expr[liftPath],
		j *Expr[Nat],
		positive, bound Fact,
	) {
		cPositive := b.Have(
			"the original path has positive length",
			"0 < fst(c)",
			ByArith(positive, bound))
		b.Show(
			"pushing the first entry commutes with taking a positive-length prefix",
			Simp(Fwd(GodementChainPrefixDef), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(carrier.TupleTakeDef)),
			Congr(),
			Funext(),
			Derive(func(d *Argument) {
				d.FixAs[Nat]("m")
				d.Cases(d.Term("m = 0"))
				d.When(
					"the first entry is pushed in both paths",
					func(e *Argument, first Fact) {
						e.Show(
							"the first entry is retained by the positive prefix",
							By(positive, cPositive, first))
					})
				d.Otherwise(
					"the later entries are unaltered",
					func(e *Argument, later Fact) {
						e.Show(
							"all other entries are unchanged by pushing",
							By(later))
					})
			}))
	}),
})}

// GodementPullPositiveDelete — pushing the first lift of a chain along f commutes with deleting
// an entry at a positive position.
var GodementPullPositiveDelete = godementPullPositiveDeleteThm{family.Add(registry.ProofEntry{
	Name: "GodementPullPositiveDelete", Key: "prop_7fcab13f5464159b",
	Build: family.Theorem(Statement{
		Binders:    "∀a:(I → M → Z → Z). ∀f:M. ∀c:prod(num,num→prod(I,Z)). ∀j:num.",
		Hypotheses: []string{"0 < j", "j < fst(c)"},
		Conclusion: "«del»(«pushPath»(c), j) = «pushPath»(«del»(c, j))",
		Abbrev: Abbrev{
			{Name: "push", Text: "λq:prod(I,Z). (fst(q),a(fst(q),f,snd(q)))"},
			{Name: "pushPath", Text: "λc:prod(num,num→prod(I,Z)). " +
				"    (fst(c), λm:num. COND(m = 0 ∧ 0 < fst(c), «push»(snd(c,0)), snd(c,m)))"},
			{Name: "del", Text: "godement_chain_delete"},
		},
	}, func(
		b *Argument,
		a *Expr[Fun3[I, M, Z, Z]],
		f *Expr[M],
		c *Expr[liftPath],
		j *Expr[Nat],
		positive, bound Fact,
	) {
		cPositive := b.Have(
			"the original path and its deletion have positive lengths",
			"0 < fst(c) ∧ 0 < fst(c) - 1",
			ByArith(positive, bound))
		b.Show(
			"pushing the first entry commutes with deleting a later entry",
			Simp(
				Fwd(GodementChainDeleteDef),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
				Fwd(carrier.TupleTakeDef),
				Fwd(carrier.TupleDeleteDef)),
			Congr(),
			Funext(),
			Derive(func(d *Argument) {
				d.FixAs[Nat]("m")
				d.Cases(d.Term("m = 0"))
				d.When(
					"the first entry is pushed in both paths",
					func(e *Argument, first Fact) {
						e.Show(
							"deletion leaves the first entry in place",
							By(positive, cPositive, first))
					})
				d.Otherwise(
					"the later entries are shifted equally",
					func(e *Argument, later Fact) {
						index := e.Have(
							"the shifted index is also nonzero",
							"COND(m < j, m, m + 1) ≠ 0",
							ByArith(Normalized, later))
						e.Show(
							"only the first entry is pushed, and it is at a different index",
							By(later, index))
					})
			}))
	}),
})}
