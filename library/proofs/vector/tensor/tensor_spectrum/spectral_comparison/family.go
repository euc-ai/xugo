package spectral_comparison

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/cut_rank"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed spectral_comparison.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements spell the words and the
// tensors on the sites of tensor_restriction and the cuts of cut_rank, and
// read cut_rank's table, which carries tensor_restriction's; its own table
// names the restriction classes and the topology of the spectrum.
var family = registry.NewFamily(
	"vector/tensor/tensor_spectrum/spectral_comparison", familyCNF).WithCoerceDomain(
	RealDomain).WithOuterAbbrev(cut_rank.ChapterAbbrev).WithAbbrev(Abbrev{
	// The restriction classes of the tensors on J, their sum, product and order read at representatives,
	// their zero, unit and numerals, and the Strassen order they make.
	{Name: "tensorClasses", Text: "λR:ring_ops(A). λJ:set(B). " +
		"    quotient_on(«tensorDomain»(R, J), «mutualRestriction»(R, J))"},
	{Name: "restrictionRelation", Text: "λR:ring_ops(A). λJ:set(B). " +
		"    relation_on(«tensorDomain»(R, J), «mutualRestriction»(R, J))"},
	{Name: "restrictionClass", Text: "λR:ring_ops(A). λJ:set(B). λT:site_tensor(A, B). " +
		"    equivalence_class(«restrictionRelation»(R, J), T)"},
	{Name: "representative", Text: "λC:set(site_tensor(A, B)). (εt:site_tensor(A, B). t ∈ C)"},
	{Name: "classSum", Text: "λR:ring_ops(A). λJ:set(B). λC D:set(site_tensor(A, B)). " +
		"    «restrictionClass»(R, J, site_direct_sum(R, J, «representative»(C), «representative»(D)))"},
	{Name: "classProduct", Text: "λR:ring_ops(A). λJ:set(B). λC D:set(site_tensor(A, B)). " +
		"    «restrictionClass»(R, J, site_product(R, «representative»(C), «representative»(D)))"},
	{Name: "classOrder", Text: "λR:ring_ops(A). λJ:set(B). λC D:set(site_tensor(A, B)). " +
		"    site_restriction(R, J, «representative»(C), «representative»(D))"},
	{Name: "zeroClass", Text: "λR:ring_ops(A). λJ:set(B). " +
		"    «restrictionClass»(R, J, site_diagonal(R, J, ∅))"},
	{Name: "unitClass", Text: "λR:ring_ops(A). λJ:set(B). «restrictionClass»(R, J, site_unit(R))"},
	{Name: "numeralClass", Text: "λR:ring_ops(A). λJ:set(B). λn:num. " +
		"    monoid_pow(«classSum»(R, J), «zeroClass»(R, J), «unitClass»(R, J), n)"},
	{Name: "powerClass", Text: "λR:ring_ops(A). λJ:set(B). λT:site_tensor(A, B). λn:num. " +
		"    monoid_pow(«classProduct»(R, J), «unitClass»(R, J), «restrictionClass»(R, J, T), n)"},
	{Name: "tensorOrder", Text: "λR:ring_ops(A). λJ:set(B). " +
		"    mk_strassen(«tensorClasses»(R, J), " +
		"        «classSum»(R, J), " +
		"        «classProduct»(R, J), " +
		"        «zeroClass»(R, J), " +
		"        «unitClass»(R, J), " +
		"        «classOrder»(R, J))"},
	{Name: "tensorStrassenOrder", Text: "λR:ring_ops(A). λJ:set(B). " +
		"    strassen_order_on(«tensorOrder»(R, J))"},
	// The topology of pointwise convergence on the functions of the tensors on J: the product of real
	// lines over them.
	{Name: "pointwiseTopology", Text: "indexed_product_topology(«tensorDomain»(R, J), " +
		"    λX:site_tensor(A, B). &0, " +
		"    λX:site_tensor(A, B). real_topology)"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev); it carries the tables of
// cut_rank and tensor_restriction it reads.
var ChapterAbbrev = family.ChapterAbbrev()
