package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// FrameOutputQuotient — one finite quotient distinguishes every output
// on the frame. The choice is independent of the requested tap depth
// and of any limit system in which the frame will be used.
var FrameOutputQuotient = frameOutputQuotientThm{family.Add(registry.ProofEntry{
	Name: "FrameOutputQuotient",
	Key:  "prop_391cc039956ac35c",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀F:set(num). " +
			"∀p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀T:window_test. " +
			"∀w:((num → num) → num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"digit_frame(E, x, G, F, p, d, a₁, a₂, δ)",
			"δ ∈ nf_integers(E).carrier",
			"∀i:num. i < T.arity ⇒ finite(T.alphabet(i))",
			"∀y:(num → num). y ∈ «inputs» ⇒ w(y) ∈ batch_vectors(E, calibration_batch(G))",
		},
		Conclusion: "∃X:group_ops(num). ∃φ:((num → int) → num). ∃β:(num → num → num). " +
			"    literal_quotient(batch_structure(E, calibration_batch(G), δ), " +
			"        calibration_batch(G) * nf_degree(E), " +
			"        X, " +
			"        φ, " +
			"        β) ∧ " +
			"    (∀y z:(num → num). " +
			"        y ∈ «inputs» ∧ z ∈ «inputs» ⇒ " +
			"        (φ(batch_coordinates(E, w(y))) = φ(batch_coordinates(E, w(z))) ⇔ w(y) = w(z)))",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "cone_assignments(window_test_body(E, T))"},
			{Name: "outputs", Text: "image(w, «inputs»)"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		x *Expr[Real],
		G *Expr[Nat],
		F *Expr[Set[Nat]],
		p, d, a1, a2 *Expr[Nat],
		δ *Expr[Complex],
		T *Expr[WindowTest],
		w *Arrow2[Fun[Nat, Nat], Nat, Complex],
		host, frame, integer, letters, output Fact,
	) {
		finite := a.Have(
			"There are finitely many assignments to the frame",
			"finite(«inputs»)",
			Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(window_product_formula.WindowTestBodyDef)),
			BySets(
				letters,
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("T.arity")),
				indexed_functions.IndexedFunctionsFinite))
		rangeFinite := a.Have(
			"Consequently the range of the output is finite",
			"finite(«outputs»)",
			By(finite, finite_set.FiniteImage.At(w, a.TermAs[Set[Fun[Nat, Nat]]]("«inputs»"))))
		batches := a.Have(
			"Every output is an integral batch",
			"«outputs» ⊆ batch_vectors(E, calibration_batch(G))",
			BySets(output))
		place := a.Conjuncts(
			GroupPremises(host, frame, DigitFramePrime.At(E, x, G, F, p, d, a1, a2, δ)),
			"The batch has positive length",
			"The shift is nonzero",
			"There is a prime above p with shift of order one")
		P, order := a.UnpackAs[Set[Complex]](place[2], "P")
		local := a.Conjuncts(
			order,
			"The chosen ideal is prime",
			"It lies over p",
			"The shift has order one")
		X, φ, β, quotient := a.Unpack3As[GroupOps[Nat], Fun[Fun[Nat, Int], Nat], Fun2[Nat, Nat, Nat]](
			GroupPremises(host, local[0], place[0], integer, place[1], local[2], rangeFinite, batches,
				BatchLiteralSeparatesFinite.At(
					E, P, a.TermAs[Nat]("calibration_batch(G)"), δ, a.TermAs[Set[Fun[Nat, Complex]]]("«outputs»"))),
			"X", "φ", "β")
		parts := a.Conjuncts(
			quotient,
			"Reduction through the literal product",
			"Separation of all outputs")
		distinct := a.Unfolded(parts[1], functions.InjectiveOnDef)
		reaches := a.Have(
			"Each assignment contributes its output to the separating set",
			"∀y:(num → num). y ∈ «inputs» ⇒ w(y) ∈ «outputs»",
			BySets())
		a.Take(X)
		a.Take(φ)
		a.Take(β)
		a.Show(
			"The quotient distinguishes precisely the different outputs",
			SplitConj(Case(
				"The reduction is a literal quotient",
				By(parts[0])),
				Case(
					"Both outputs lie in the set of injectivity",
					Derive(func(b *Argument) {
						y := b.FixAs[Fun[Nat, Nat]]("y")
						z := b.FixAs[Fun[Nat, Nat]]("z")
						valid := b.Assume()
						b.Show(
							"Apply injectivity to the two outputs",
							By(
								valid,
								reaches.At(y),
								reaches.At(z),
								distinct.At(b.TermAs[Fun[Nat, Complex]]("w(y)"), b.TermAs[Fun[Nat, Complex]]("w(z)"))))
					}))))
	}),
})}
