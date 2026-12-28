package initial_kit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PatchKnitCopy — an assembly of dart-knit records over a disk patch U is a copy of U: the vertices
// the records lie over carry the assembly's port map isomorphically onto the pairing τ of U. The
// first key of a socket names the dart of U below it, so the reversed socket across μ(d) says that
// μ carries the dart over d to the dart over τ(d); the roots are the vertices over T(0), at most
// one, so PortCovering makes the vertices of the assembly lie over distinct vertices of U and over
// all of them.
var PatchKnitCopy = patchKnitCopyThm{family.Add(registry.ProofEntry{
	Name: "PatchKnitCopy",
	Key:  "prop_94803c1831eae844",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(num). " +
			"∀τ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀T:(num → num). " +
			"∀R:set(A). " +
			"∀ρ:(A → num). " +
			"∀φ:(A → num → C). " +
			"∀t:(A → num). " +
			"∀V:set(num). " +
			"∀f:(num → A). " +
			"∀μ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"port_patch(U, τ, n, λi:num. (T(i), 0))",
			"image(ρ, R) ⊆ U",
			"∀a:A. ∀i:num. a ∈ R ⇒ (t(a) = i + 1 ⇔ i < n ∧ ρ(a) = T(i))",
			"knit_assembly(R, t, «dart sockets», V, f, μ)",
		},
		Conclusion: "port_isomorphism(V, μ, U, τ, λv:num. ρ(f(v)))",
	}, func(
		a *Argument,
		U *Expr[Set[Nat]],
		τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		n *Expr[Nat],
		T *Arrow[Nat, Nat],
		R *Expr[Set[A]],
		ρ *Arrow[A, Nat],
		φ *Arrow2[A, Nat, C],
		t *Arrow[A, Nat],
		V *Expr[Set[Nat]],
		f *Arrow[Nat, A],
		μ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		patch, lying, labels, assembled Fact,
	) {
		assembly := a.Conjuncts(
			a.Unfolded(assembled, disk_knit.KnitAssemblyDef),
			"V is finite",
			"and not empty",
			"its records lie in R",
			"μ is a port map on V",
			"joining the sockets",
			"with at most one root")
		nonempty, records, portMap, rooted := assembly[1], assembly[2], assembly[3], assembly[5]
		reversed := a.Unfolded(assembly[4], disk_knit.SocketsJoinedDef)
		base := a.Conjuncts(
			a.Unfolded(patch, port_map.PortPatchDef),
			"τ is a port map on U",
			"U is connected",
			"there is a terminal",
			"the terminals are distinct",
			"and open")
		zero := a.TermAs[Nat]("0")
		rootVertex := a.Have(
			"the first terminal (T(0), 0) is an open dart of U, at the vertex T(0)",
			"T(0) ∈ U",
			By(
				Normalized,
				base[2],
				base[4],
				pairs.Fst,
				At(
					port_map.PortBoundaryOpenStub,
					U,
					τ,
					n,
					zero,
					a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (T(i), 0)"))))
		π := a.TermAs[Fun[Nat, Nat]]("λv:num. ρ(f(v))")
		covering := a.Have(
			"μ follows the pairing of U through the vertices the records lie over",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ (ρ(f(fst(μ(d)))), snd(μ(d))) = τ((ρ(f(fst(d))), snd(d)))",
			Derive(func(q *Argument) {
				d := q.FixAs[Prod[Nat, Nat]]("d")
				dart := q.Assume()
				pair := func(text string) *Expr[Prod[Nat, Nat]] { return q.TermAs[Prod[Nat, Nat]](text) }
				key := func(text string) *Expr[Prod[Prod[Nat, Nat], C]] {
					return q.TermAs[Prod[Prod[Nat, Nat], C]](
						text)
				}
				here := key("((ρ(f(fst(d))), snd(d)), φ(f(fst(d)), snd(d)))")
				across := key("(τ((ρ(f(fst(d))), snd(d))), φ(f(fst(d)), snd(d)))")
				q.Show(
					"the first key of the socket at μ(d) is the second key of the socket at d",
					By(
						reversed.At(d),
						dart,
						pairs.PairSwapDef,
						pairs.Fst.At(here, across),
						pairs.Snd.At(here, across),
						pairs.PairEq.At(
							key("((ρ(f(fst(μ(d)))), snd(μ(d))), φ(f(fst(μ(d))), snd(μ(d))))"),
							key("(τ((ρ(f(fst(μ(d)))), snd(μ(d)))), φ(f(fst(μ(d))), snd(μ(d))))"),
							across,
							here),
						pairs.PairEq.At(
							pair("(ρ(f(fst(μ(d)))), snd(μ(d)))"),
							q.TermAs[C]("φ(f(fst(μ(d))), snd(μ(d)))"),
							pair("τ((ρ(f(fst(d))), snd(d)))"),
							q.TermAs[C]("φ(f(fst(d)), snd(d))"))))
			}))
		roots := a.Have(
			"the roots of the assembly are its vertices over T(0)",
			"{v:num | v ∈ V ∧ t(f(v)) = 1} = {v:num | v ∈ V ∧ ρ(f(v)) = T(0)}",
			Derive(func(q *Argument) {
				q.Do(Simp(Fwd(set_basic.Extension)))
				q.FixAs[Nat]("x")
				pointwise := q.Have(
					"a vertex has label 1 exactly when its record lies over T(0)",
					"x ∈ V ⇒ (t(f(x)) = 1 ⇔ ρ(f(x)) = T(0))",
					Derive(func(r *Argument) {
						inV := r.Assume()
						record := r.Have(
							"its record lies in R",
							"f(x) ∈ R",
							BySets(inV, records))
						r.Show(
							"as the labels say at 0",
							ByArith(labels.At(r.TermAs[A]("f(x)"), r.TermAs[Nat]("0")), base[2], record))
					}))
				q.Show(
					"pointwise",
					BySets(pointwise))
			}))
		over := a.Have(
			"the records lie over vertices of U, at most one over T(0)",
			"image(λv:num. ρ(f(v)), V) ⊆ U ∧ card({v:num | v ∈ V ∧ ρ(f(v)) = T(0)}) ≤ 1",
			SplitConj(
				Case(
					"the records lie in R, over vertices of U",
					BySets(records, lying)),
				Case(
					"and the roots are at most one",
					By(rooted, roots))))
		carried := a.Have(
			"so the vertices the records lie over carry μ dart by dart to τ",
			Statement{
				Binders: "∀d:prod(num, num).",
				Hypotheses: []string{
					"d ∈ port_darts(V)",
				},
				Conclusion: "port_dart_map(λv:num. ρ(f(v)), μ(d)) = τ(port_dart_map(λv:num. ρ(f(v)), d))",
			},
			By(covering, port_map.PortDartMapDef))
		a.Show(
			"so the vertices of V lie over distinct vertices of U and over all of them (PortCovering)",
			By(
				GroupPremises(
					base[0],
					base[1],
					portMap,
					nonempty,
					over,
					carried,
					rootVertex,
					At(port_map.PortCovering, U, V, τ, μ, π, T.Apply(zero)))))
	}),
})}
