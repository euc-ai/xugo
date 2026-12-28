// jet_frame_limit.go — the rescaled system of a frame of jets
// is a limit system for the calculus of probes.

package arithmetic_jet

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// JetFrameLimitSystem — the system of a frame of jets is a limit system for the calculus of probes:
// along its ultrafilter some sequence tends to infinity, and on a large set of indices the price of
// the index is a tensor functional for its valuation. The systems of the frame are a rescaled limit
// system, so their rescaled system, the system of the frame, is a window system (RescaledSystemOn),
// and a window system is a limit system (WindowSystemLimit).
var JetFrameLimitSystem = jetFrameLimitSystemThm{family.Add(registry.ProofEntry{
	Name: "JetFrameLimitSystem",
	Key:  "prop_70c8979fd35dfc3b",
	Reading: "The calculus of probes along an ultrafilter applies to " +
		"the system of a frame of jets: its ultrafilter is an ultrafilter " +
		"and the price of a large set of its indices is a tensor functional.",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). ∀𝒥:jet_frame(D).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
		},
		Conclusion: "probe_limit_system(jet_system(𝒥).filter, " +
			"    window_field(jet_system(𝒥)), " +
			"    window_valuation(jet_system(𝒥)), " +
			"    window_price(jet_system(𝒥)))",
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		𝒥 *Expr[JetFrame[D]],
		frame Fact,
	) {
		_, rescaled := a.Obtain(
			"the systems of the frame are a rescaled limit system at some scales t",
			"∃t:(num → real). rescaled_limit_system(H, 𝒥.prime, t, 𝒥.filter, 𝒥.system)",
			By(frame, JetFrameOnDef),
			Named("t"))
		window := a.Have(
			"so their rescaled system, the system of the frame, is a window system",
			"window_system_on(H, 𝒥.prime, jet_system(𝒥))",
			By(rescaled, tensor_window.RescaledSystemOn, JetSystemDef))
		a.Show(
			"and a window system is a limit system for the calculus of probes",
			By(window, tensor_window.WindowSystemLimit))
	}),
})}
