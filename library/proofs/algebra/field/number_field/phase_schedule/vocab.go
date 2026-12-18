// vocab.go — the chapter's two record types as phantoms of the typed term
// surface, declared beside their mints (ext/holtype_phantom.go).

package phase_schedule

import "github.com/euc-ai/xugo/ext"

// FillerTable is `filler_table`: the fillers of one level, by group and
// step, with each step's prime, place and multipliers.
type FillerTable struct{}

func (FillerTable) Reify() ext.HolType { return ext.MakeType("filler_table") }

// BandPositions is `band_positions`: where the candidates and the fillers
// of every level lie in logarithmic output frequency.
type BandPositions struct{}

func (BandPositions) Reify() ext.HolType { return ext.MakeType("band_positions") }
