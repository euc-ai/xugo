package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchApplyIntegral preserves integral batch vectors for an integral matrix.
var BatchApplyIntegral = batchApplyIntegralThm{family.Add(registry.ProofEntry{
	Name: "BatchApplyIntegral",
	Key:  "prop_7df4bd8fb5811ca2",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀N:num. ∀m:(num → num → complex). ∀v:(num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"∀i j:num. i < N ∧ j < N ⇒ m(i, j) ∈ nf_integers(E).carrier",
			"v ∈ batch_vectors(E, N)",
		},
		Conclusion: "batch_apply(N, m, v) ∈ batch_vectors(E, N)",
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			N *Expr[Nat],
			m *Arrow2[Nat, Nat, Complex],
			v *Arrow[Nat, Complex],
			host, matrix, vector Fact,
		) {
			R := a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)")
			ring := a.Have(
				"The integers of E form a ring",
				"comm_ring_on(nf_integers(E))",
				By(host, number_field_places.IntegersCommRing.At(E)))
			operations := number_field_places.HostComplexArithmetic.At(E)
			addition := a.Have(
				"Addition of integers is complex addition",
				"comm_monoid_on(nf_integers(E).carrier, complex_add, &0)",
				By(Normalized, host, operations, ring, comm_ring.AddMonoidOn.At(R)))
			entries := a.Unfolded(vector, BatchVectorsDef)
			rows := a.Have(
				"Each row has integral dot product with the vector",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < N"},
					Conclusion: "module_sum(complex_add, &0, {j:num | j < N}, λj:num. m(i, j) * v(j)) ∈ " +
						"nf_integers(E).carrier",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					row := b.Assume()
					terms := b.Have(
						"The factors in every summand are integers",
						"∀j:num. j ∈ {k:num | k < N} ⇒ m(i, j) * v(j) ∈ nf_integers(E).carrier",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							column := c.Assume()
							c.Show(
								"Use closure under multiplication",
								By(
									Normalized,
									host,
									ring,
									operations,
									row,
									column,
									entries,
									matrix.At(i, j),
									comm_ring.MulIn.At(R, c.TermAs[Complex]("m(i, j)"), v.Apply(j))))
						}))
					b.Show(
						"Sum over the finite row",
						By(num_segment.FiniteBelowStrict.At(N), terms, finite_sum.ModuleSumIn.Read(addition)))
				}))
			a.Show(
				"Pad the result by zeros outside the batch",
				Simp(Fwd(BatchApplyDef), Fwd(BatchVectorsDef)),
				ByArith(rows))
		}),
})}

// RawLeafIntegral ensures that every transformed letter has a local digit class.
var RawLeafIntegral = rawLeafIntegralThm{family.Add(registry.ProofEntry{
	Name: "RawLeafIntegral",
	Key:  "prop_c071ed00ab3091c1",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀l a:num.",
		Hypotheses: []string{
			"batch_ring_on(E, Θ, x, G, δ, μ)",
			"tree_packet_on(E, x, G, B)",
			"l ≤ window_far_leaves(x)",
			"a ∈ B.letters(l)",
		},
		Conclusion: "batch_apply(calibration_batch(G), μ(l), B.decode(l, a)) ∈ " +
			"batch_vectors(E, calibration_batch(G))",
	},
		func(
			arg *Argument,
			E *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			x *Expr[Real],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			B *Expr[TreePacket],
			l, a *Expr[Nat],
			batch, tree, leaf, letter Fact,
		) {
			ring := arg.Unfolded(batch, BatchRingOnDef)
			host := arg.Have(
				"The batch field is a number field",
				"nf_host(E)",
				By(ring, number_field_places.NfGaloisDef.At(E)))
			inhabited := arg.Have(
				"The degree counts embeddings and is positive",
				"nf_embeddings(E) ≠ ∅",
				ByArith(
					host,
					number_field_places.EmbeddingCount.At(E),
					number_field_places.DegreePositive.At(E),
					cardinality.CardEqZero.At(arg.TermAs[Set[Fun[Complex, Complex]]]("nf_embeddings(E)"))))
			_, embedding := arg.ObtainAs[Fun[Complex, Complex]](
				"Choose one embedding to read the matrix condition",
				"∃u:(complex → complex). u ∈ nf_embeddings(E)",
				BySets(inhabited))
			integral := arg.Have(
				"All entries of the leaf matrix are integral",
				Statement{
					Binders:    "∀i j:num.",
					Hypotheses: []string{"i < calibration_batch(G)", "j < calibration_batch(G)"},
					Conclusion: "μ(l, i, j) ∈ nf_integers(E).carrier",
				},
				By(leaf, embedding, ring))
			vector := arg.Have(
				"The letter decodes to a batch vector",
				"B.decode(l, a) ∈ batch_vectors(E, calibration_batch(G))",
				By(tree, leaf, letter, TreePacketOnDef.At(E, x, G, B)))
			arg.Show(
				"Apply the integral matrix to the decoded letter",
				By(
					host,
					integral,
					vector,
					BatchApplyIntegral.At(E,
						arg.TermAs[Nat]("calibration_batch(G)"),
						arg.TermAs[Fun2[Nat, Nat, Complex]]("μ(l)"),
						arg.TermAs[Fun[Nat, Complex]]("B.decode(l, a)"))))
		}),
})}
