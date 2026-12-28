package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/registry"
)

// SitesAttach — attaching power queries from the origin to the
// depths b(j) keeps the sites of a context inside a set A that holds its
// sites and every depth: by induction on the number of queries, each adds
// its own depth and nothing else.
var SitesAttach = sitesAttachThm{family.Add(registry.ProofEntry{
	Name: "SitesAttach",
	Key:  "prop_ad5c9468121d0c64",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀r:real. " +
			"∀A:set(num → real). " +
			"∀C:cone_context(rational_function(complex)). " +
			"∀I:(num → prod(real, real)). " +
			"∀τ:(num → num → rational_function(complex)). " +
			"∀u:(num → rational_function(complex)). " +
			"∀b:(num → num → real). " +
			"∀f:(num → (num → num) → num). " +
			"∀i:num.",
		Hypotheses: []string{"cone_sites(C, r) ⊆ A", "∀j:num. b(j) ∈ A"},
		Conclusion: "cone_sites(probe_list_attach(window_field(S, z), C, «probe», f, i), r) ⊆ A",
		Abbrev: Abbrev{
			{Name: "probe", Text: "λj:num. " +
				"    power_query(window_field(S, z), " +
				"        window_group(S, z), " +
				"        I(j), " +
				"        τ(j), " +
				"        u(j), " +
				"        S.modulus(z), " +
				"        depth_site(&0), " +
				"        b(j))"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		r *Expr[Real],
		A *Expr[Set[Fun[Nat, Real]]],
		C *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		I *Arrow[Nat, Prod[Real, Real]],
		τ *Arrow2[Nat, Nat, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
		u *Arrow[Nat, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
		b *Arrow2[Nat, Nat, Real],
		f *Arrow2[Nat, Fun[Nat, Nat], Nat],
		i *Expr[Nat],
		inside, depths Fact,
	) {
		a.Induct(i)
		a.Base(
			"Start with the original context",
			func(a *Argument) {
				a.Do(Simp(Fwd(probe_lattice.ProbeListAttachDef)))
				a.Do(By(inside))
			})
		a.Step(
			"Enlarge by one site from the set",
			func(a *Argument, previous Fact) {
				next := a.Have(
					"The next probe adds only its own site",
					"cone_sites(probe_list_attach(window_field(S, z), C, «probe», f, suc(i)), r) = "+
						"cone_sites(probe_list_attach(window_field(S, z), C, «probe», f, i), r) ∪ {b(i)}",
					Derive(func(a *Argument) {
						a.Do(Simp(Fwd(probe_lattice.ProbeListAttachDef)))
						attached := a.Simplified(At(
							PowerSite,
							S,
							z,
							r,
							a.Term("probe_list_attach(window_field(S, z), C, «probe», f, i)"),
							a.Term("I(i)"),
							a.Term("τ(i)"),
							a.Term("u(i)"),
							a.Term("b(i)"),
							a.Term("λx:(num → num). f(i, cone_assignment_pull(C.arity, λj:num. j, x))")))
						a.Do(By(attached))
					}))
				a.Do(BySets(next, previous, At(depths, a.Term("i"))))
			})
	}),
})}
