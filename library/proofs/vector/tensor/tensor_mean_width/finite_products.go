package tensor_mean_width

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductOverThreePoints — in a commutative ring, the product of g over three distinct points is
// g(x)·(g(y)·g(z)): the product over {z} is g(z), and each further point, outside the set already
// taken, multiplies in its value.
var ProductOverThreePoints = productOverThreePointsThm{family.Add(registry.ProofEntry{
	Name: "ProductOverThreePoints",
	Key:  "prop_d130d2416e34ad4a",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀x y z:B. ∀g:(B → A).",
		Hypotheses: []string{
			"x ≠ y",
			"y ≠ z",
			"z ≠ x",
			"g(x) ∈ R.carrier",
			"g(y) ∈ R.carrier",
			"g(z) ∈ R.carrier",
		},
		Conclusion: "module_sum(R.mul, R.one, {x, y, z}, g) = g(x) * (g(y) * g(z))",
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		x, y, z *Expr[B],
		g *Arrow[B, A],
		xy, yz, zx, gx, gy, gz Fact,
	) {
		products := comm_ring.MulMonoidOn.Read(R)
		last := arg.TermAs[Set[B]]("{z}")
		lastTwo := arg.TermAs[Set[B]]("{y, z}")
		yOutside := arg.Have(
			"y is not z",
			"y ∉ {z}",
			BySets(yz))
		xOutside := arg.Have(
			"x is neither y nor z",
			"x ∉ {y, z}",
			BySets(xy, zx))
		finiteLast := arg.Have(
			"{z} is finite",
			"finite({z})",
			By(finite_set.FiniteSing.At(z)))
		finiteLastTwo := arg.Have(
			"so is {y, z}",
			"finite({y, z})",
			By(finiteLast, finite_set.FiniteInsert.At(y, last)))
		single := arg.Have(
			"the product over {z} is g(z)",
			"module_sum(R.mul, R.one, {z}, g) = g(z)",
			By(
				gz,
				finite_sum.ModuleSumSingle.Read(products).At(last, z, g),
				set_order.SubsetRefl.At(last),
				set_basic.InSing.At(z, z)))
		withY := arg.Have(
			"inserting y multiplies in g(y)",
			"module_sum(R.mul, R.one, {y, z}, g) = g(y) * module_sum(R.mul, R.one, {z}, g)",
			BySets(yOutside, finiteLast, gy, gz, finite_sum.ModuleSumInsert.Read(products).At(last, y, g)))
		withX := arg.Have(
			"inserting x multiplies in g(x)",
			"module_sum(R.mul, R.one, {x, y, z}, g) = g(x) * module_sum(R.mul, R.one, {y, z}, g)",
			BySets(
				xOutside,
				finiteLastTwo,
				gx,
				gz,
				gy,
				finite_sum.ModuleSumInsert.Read(products).At(lastTwo, x, g)))
		arg.Show(
			"so the product over the three points is their three values",
			By(withX, withY, single))
	}),
})}
