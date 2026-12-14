// kummer_transition.go — the l-th power carries the l·n-th roots of unity
// among the functions regular on an object of the étale site to the n-th
// roots of unity.

package curve_etale_first_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/registry"
)

// RootsOfUnityPowerIn — the l-th power of an l·n-th root of unity among the
// functions regular on an object is an n-th root of unity: the integers act on
// the units by powers, and n·(l·u) = (l·n)·u.
var RootsOfUnityPowerIn = rootsOfUnityPowerInThm{family.Add(registry.ProofEntry{
	Name: "RootsOfUnityPowerIn",
	Key:  "prop_5afd206c84779f30",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀n l:num. ∀u:A.",
		Hypotheses: []string{
			"module_on(int_ring, etale_units(F, U))",
			"u ∈ etale_roots_of_unity(F, l * n, U).carrier",
		},
		Conclusion: "monoid_pow(F.mul, F.one, u, l) ∈ etale_roots_of_unity(F, n, U).carrier",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		U *Expr[siteObject],
		n, l *Expr[Nat],
		u *Expr[A],
		units, root Fact,
	) {
		unitsU := a.TermAs[ModuleOps[Int, A]]("etale_units(F, U)")
		ln := a.TermAs[Nat]("l * n")
		a.Show(
			"n times the l-th power of u is l·n times u, which is the one",
			Simp(Fwd(curve_etale_sheaves.RootsOfUnityTorsion), Fwd(module_record.RestrictModuleDef)),
			By(
				units,
				root,
				curve_etale_sheaves.RootsOfUnityTorsion.At(F, ln, U),
				At(module.SmulIn, a.Term("int_ring"), unitsU, a.Term("int_of_num(l)"), u),
				At(module.SmulMul, a.Term("int_ring"), unitsU, a.Term("int_of_num(n)"), a.Term("int_of_num(l)"), u),
				int_ring.IntegerRingCarrierUniversal,
				int_embed.OfNumMul.At(n, l),
				nat_arith.MulSym.At(n, l),
				int_embed.EmbedNonneg.At(l),
				int_embed.OfNumRetract.At(l),
				int_embed.EmbedNonneg.At(n),
				int_embed.OfNumRetract.At(n),
				int_embed.EmbedNonneg.At(ln),
				int_embed.OfNumRetract.At(ln)))
	}),
})}
