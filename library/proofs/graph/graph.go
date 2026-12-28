// Package graph is the aggregator for the chapters about graphs: simple
// undirected graphs, directed acyclic and mixed graphs with the
// separation theory read on them, the hypercube, and port maps with
// the disks they bound.
package graph

import (
	_ "github.com/euc-ai/xugo/library/proofs/graph/d_connection"
	_ "github.com/euc-ai/xugo/library/proofs/graph/d_separation"
	_ "github.com/euc-ai/xugo/library/proofs/graph/dag"
	_ "github.com/euc-ai/xugo/library/proofs/graph/greedy_basis_tree"
	_ "github.com/euc-ai/xugo/library/proofs/graph/hypercube"
	_ "github.com/euc-ai/xugo/library/proofs/graph/latent_projection"
	_ "github.com/euc-ai/xugo/library/proofs/graph/mixed_graph"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/fast_separator"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/panel_certificate"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/panel_naming"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/quantile_separator"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/catalog_round"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_bundle_round"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_compression"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_crossing"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_gluing"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_window_connection"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/initial_kit"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/kit_deck"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_catalog"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_recode"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_reset"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_window"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/next_kit"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/polygon_web"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/slab_round"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/slab_weights"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_euler"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/port_sparsity"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/port_surgery"
	_ "github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
)
