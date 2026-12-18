// definitions.go — the chapter's constants: the signal price, the signal code and the copied
// labels, decoding, the digit axis, centered labels, the label tensor and what a label holds.

package tensor_reveal

import (
	"github.com/euc-ai/xugo/library/registry"
)

var SignalPriceDef = signalPriceDefThm{family.Define(registry.DefEntry{
	Name: "SignalPriceDef",
	Key:  "prop_ea892524dd273a53",
	Deps: []registry.EntryLike{
		LabelTensorDef,
	},
	Const: "signal_price",
	Type: "ring_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"real",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"    signal_price(R, H, E, V) = H(label_tensor(R, E, V))",
	},
})}

var SignalCodeDef = signalCodeDefThm{family.Define(registry.DefEntry{
	Name:  "SignalCodeDef",
	Key:   "prop_32d12c9eb4b76f76",
	Deps:  []registry.EntryLike{},
	Const: "signal_code",
	Type:  "set(num) → (num → B) → num → num",
	Equations: []string{
		"∀E:set(num). ∀z:(num → B). ∀e:num. " +
			"    signal_code(E, z, e) = (εc:(B → num). injective_on(image(z, E), c))(z(e))",
	},
})}

var SignalCopyDef = signalCopyDefThm{family.Define(registry.DefEntry{
	Name: "SignalCopyDef",
	Key:  "prop_9d28e99a279de5d4",
	Deps: []registry.EntryLike{
		SignalCodeDef,
	},
	Const: "signal_copy",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → B) → " +
		"set(num → real) → " +
		"(num → real) → " +
		"num → " +
		"(num → num)",
	Equations: []string{
		"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀S:set(num → real). " +
			"∀x:(num → real). " +
			"∀e:num. " +
			"    signal_copy(E, V, z, S, x, e) = " +
			"    COND(x ∈ S, label_pair(V(x, e), number_label(signal_code(E, z, e))), V(x, e))",
	},
})}

var DecodesSignalDef = decodesSignalDefThm{family.Define(registry.DefEntry{
	Name:  "DecodesSignalDef",
	Key:   "prop_4228074aa70498bd",
	Deps:  []registry.EntryLike{},
	Const: "decodes_signal",
	Type:  "set(num) → ((num → real) → num → num → num) → (num → B) → set(num → real) → bool",
	Equations: []string{
		"∀E:set(num). ∀V:((num → real) → num → num → num). ∀z:(num → B). ∀S:set(num → real). " +
			"    decodes_signal(E, V, z, S) ⇔ " +
			"    ∀x:(num → real). ∀a b:num. x ∈ S ∧ a ∈ E ∧ b ∈ E ∧ V(x, a) = V(x, b) ⇒ z(a) = z(b)",
	},
})}

var DigitAxisDef = digitAxisDefThm{family.Define(registry.DefEntry{
	Name:  "DigitAxisDef",
	Key:   "prop_2d620be884bb32ce",
	Deps:  []registry.EntryLike{},
	Const: "digit_axis",
	Type:  "real → (num → real)",
	Equations: []string{
		"∀x:real. digit_axis(x) = λi:num. COND(i = 0, x, &0)",
	},
})}

var CenteredLabelsDef = centeredLabelsDefThm{family.Define(registry.DefEntry{
	Name: "CenteredLabelsDef",
	Key:  "prop_162e602ffc2cfddc",
	Deps: []registry.EntryLike{
		DigitAxisDef,
	},
	Const: "centered_labels",
	Type:  "set(num) → ((num → real) → num → num → num) → bool",
	Equations: []string{
		"∀E:set(num). ∀V:((num → real) → num → num → num). " +
			"    centered_labels(E, V) ⇔ " +
			"    finite(E) ∧ " +
			"    E ≠ ∅ ∧ " +
			"    finite({u:(num → real) | ∃e:num. e ∈ E ∧ V(u, e) ≠ (λi:num. 0)}) ∧ " +
			"    (∀u:(num → real). ∀e:num. u ∉ vec_plane ∨ e ∉ E ⇒ V(u, e) = (λi:num. 0)) ∧ " +
			"    (∀e f:num. e ∈ E ∧ f ∈ E ∧ V(digit_axis(&0), e) = V(digit_axis(&0), f) ⇒ e = f)",
	},
})}

var LabelTensorDef = labelTensorDefThm{family.Define(registry.DefEntry{
	Name:  "LabelTensorDef",
	Key:   "prop_5e55126cda32d153",
	Deps:  []registry.EntryLike{},
	Const: "label_tensor",
	Type:  "ring_ops(A) → set(num) → ((num → real) → num → num → num) → site_tensor(A, num → real)",
	Equations: []string{
		"∀R:ring_ops(A). ∀E:set(num). ∀V:((num → real) → num → num → num). " +
			"    label_tensor(R, E, V) = " +
			"    site_tensor_of(λu:(num → real). image(V(u), E), " +
			"        λz:((num → real) → num → num). " +
			"            COND(∃e:num. e ∈ E ∧ (∀u:(num → real). z(u) = V(u, e)), R.one, R.zero))",
	},
})}
