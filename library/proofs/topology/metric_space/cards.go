package metric_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

var HomeomorphicMetrizable = homeomorphicMetrizableThm{family.Add(registry.ProofEntry{
	Name:    "HomeomorphicMetrizable",
	Key:     "prop_e5e87cb775b4b6cd",
	Reading: "A space homeomorphic to a metrizable space is metrizable.",
	Deps:    []registry.EntryLike{},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀S:set(set(B)). ∀f:(A → B).",
		Hypotheses: []string{
			"homeomorphic_map(T, S, f)",
			"metrizable_space(S)",
		},
		Conclusion: "metrizable_space(T)",
	},
		"Pull the distance back along f: the distance of two points is that of their images. "+
			"It is a metric on the points of T because f is injective there. An open set of T is "+
			"the preimage of its image, which is open because the inverse is continuous, and "+
			"preimages of open sets are open, so the open sets of T are the preimages of the "+
			"open sets of S, which are the unions of balls of the pulled-back distance."),
})}
