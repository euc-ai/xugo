// vocab.go — the chapter's record type as a phantom of the typed term
// surface, declared beside its mint (ext/holtype_phantom.go).

package window_product_formula

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
)

// WindowTest is `window_test`: a body of taps on finitely many variables
// and two finite lists of readings on values the body taps, masks on values
// in finite abelian groups and windows on values that carry numbers.
type WindowTest struct{}

func (WindowTest) Reify() ext.HolType {
	return MakeType("window_test")
}
