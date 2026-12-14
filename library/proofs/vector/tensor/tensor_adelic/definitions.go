package tensor_adelic

import (
	"github.com/euc-ai/xugo/library/registry"
)

var TensorPriceTopologyDef = tensorPriceTopologyDefThm{family.Define(registry.DefEntry{
	Name:  "TensorPriceTopologyDef",
	Key:   "prop_a91ccaed383aebf7",
	Deps:  []registry.EntryLike{},
	Const: "tensor_price_topology",
	Type:  "set(set((site_tensor(complex, num → real) → real)))",
	Equations: []string{
		"tensor_price_topology = " +
			"subtopology(indexed_product_topology(tensor_price_domain, " +
			"        λT:site_tensor(complex, num → real). real_of_num(0), " +
			"        λT:site_tensor(complex, num → real). real_topology), " +
			"    tensor_price_box)",
	},
})}
