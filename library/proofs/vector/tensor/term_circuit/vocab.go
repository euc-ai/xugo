// vocab.go — the chapter's two datatypes as phantoms of the typed term
// surface, declared beside their mints (ext/holtype_phantom.go).

package term_circuit

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// GateTerm is `gate_term(D)`: the terms over numbered inputs built by
// homomorphisms, sums and multiplication gates, whose maps and groups are
// sequences on the index type D.
type GateTerm[Index ext.TypePhantom] struct{}

func (GateTerm[Index]) Reify() ext.HolType {
	return MakeType("gate_term", ext.HolTypeOf[Index]())
}

// LiteralTerm is `literal_term(D)`: the terms over numbered literal inputs
// built by scalars, sums, enlargements of the sector and multiplication
// gates with a slack, whose scalars are sequences on the index type D.
type LiteralTerm[Index ext.TypePhantom] struct{}

func (LiteralTerm[Index]) Reify() ext.HolType {
	return MakeType("literal_term", ext.HolTypeOf[Index]())
}
