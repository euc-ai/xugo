// between.go — a point between two others: z at the fraction t of the way
// from a to b, its defining conditions read one at a time.

package metric_space

import (
	"github.com/euc-ai/xugo/library/registry"
)

// BetweenStartIn — the start of the way is a point of M.
var BetweenStartIn = betweenStartInThm{family.Add(registry.ProofEntry{
	Name:  "BetweenStartIn",
	Key:   "prop_b2d87311fdfa99a7",
	Build: MetricBetweenDef.Entry().Conjunct("a ∈ M"),
})}

// BetweenEndIn — the end of the way is a point of M.
var BetweenEndIn = betweenEndInThm{family.Add(registry.ProofEntry{
	Name:  "BetweenEndIn",
	Key:   "prop_c909f1fd92b68c84",
	Build: MetricBetweenDef.Entry().Conjunct("b ∈ M"),
})}

// BetweenPointIn — the point between them is a point of M.
var BetweenPointIn = betweenPointInThm{family.Add(registry.ProofEntry{
	Name:  "BetweenPointIn",
	Key:   "prop_d92e496eb6e2351d",
	Build: MetricBetweenDef.Entry().Conjunct("z ∈ M"),
})}

// BetweenFractionNonneg — the fraction of the way is not negative.
var BetweenFractionNonneg = betweenFractionNonnegThm{family.Add(registry.ProofEntry{
	Name:  "BetweenFractionNonneg",
	Key:   "prop_ed542835abb39a05",
	Build: MetricBetweenDef.Entry().Conjunct("&0 ≤ t"),
})}

// BetweenFractionAtMostOne — the fraction of the way is at most one.
var BetweenFractionAtMostOne = betweenFractionAtMostOneThm{family.Add(registry.ProofEntry{
	Name:  "BetweenFractionAtMostOne",
	Key:   "prop_9e2812f88f3a81e9",
	Build: MetricBetweenDef.Entry().Conjunct("t ≤ &1"),
})}

// BetweenDistanceFromStart — the point lies the fraction t of the distance
// from the start.
var BetweenDistanceFromStart = betweenDistanceFromStartThm{family.Add(registry.ProofEntry{
	Name:  "BetweenDistanceFromStart",
	Key:   "prop_f0a651423fabb902",
	Build: MetricBetweenDef.Entry().Conjunct("d(a, z) = t * d(a, b)"),
})}

// BetweenDistanceToEnd — and the rest of the way, the fraction 1 − t of the
// distance, from the end.
var BetweenDistanceToEnd = betweenDistanceToEndThm{family.Add(registry.ProofEntry{
	Name:  "BetweenDistanceToEnd",
	Key:   "prop_ca64441a9d29cd23",
	Build: MetricBetweenDef.Entry().Conjunct("d(z, b) = (&1 - t) * d(a, b)"),
})}
