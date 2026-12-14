package tensor_activation

import (
	"github.com/euc-ai/xugo/library/registry"
)

var SensorRowDef = sensorRowDefThm{family.Define(registry.DefEntry{
	Name:  "SensorRowDef",
	Key:   "prop_e312a6fd65916bee",
	Deps:  []registry.EntryLike{},
	Const: "sensor_row",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → num)",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"    sensor_row(S) = fst(snd(S))",
	},
})}

var SensorInputDef = sensorInputDefThm{family.Define(registry.DefEntry{
	Name:  "SensorInputDef",
	Key:   "prop_592e85a9005d9b27",
	Deps:  []registry.EntryLike{},
	Const: "sensor_input",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → (num → complex))",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"    sensor_input(S) = fst(snd(snd(S)))",
	},
})}

var SensorSlopeDef = sensorSlopeDefThm{family.Define(registry.DefEntry{
	Name:  "SensorSlopeDef",
	Key:   "prop_4f5fe46f4f2d7368",
	Deps:  []registry.EntryLike{},
	Const: "sensor_slope",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real)",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"    sensor_slope(S) = snd(snd(snd(S)))",
	},
})}

var SensorPartDef = sensorPartDefThm{family.Define(registry.DefEntry{
	Name:  "SensorPartDef",
	Key:   "prop_bb108e374d041958",
	Deps:  []registry.EntryLike{},
	Const: "sensor_part",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"set(num) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real))))",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). ∀J:set(num). " +
			"    sensor_part(S, J) = (J, snd(S))",
	},
})}

var SensorGapDef = sensorGapDefThm{family.Define(registry.DefEntry{
	Name:  "SensorGapDef",
	Key:   "prop_fa6148be7ca593f",
	Deps:  []registry.EntryLike{},
	Const: "sensor_gap",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"(num → real) → " +
		"real",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"∀y:(num → real). " +
			"    sensor_gap(S, x, y) = sup({real_of_num(0)} ∪ image(λi:num. |x(i) - y(i)|, fst(S)))",
	},
})}

var SensorDirectionDef = sensorDirectionDefThm{family.Define(registry.DefEntry{
	Name:  "SensorDirectionDef",
	Key:   "prop_dcce8b0ad468adef",
	Deps:  []registry.EntryLike{},
	Const: "sensor_direction",
	Type:  "field_ops(complex) → (set(complex) → num → num) → set(complex) → num → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀a:(set(complex) → num → num). ∀v:set(complex). ∀i:num. " +
			"    sensor_direction(K, a, v, i) = &a(v, i) * tag_unit(nf_below(K, v))",
	},
})}

var SensorRowsDef = sensorRowsDefThm{family.Define(registry.DefEntry{
	Name: "SensorRowsDef",
	Key:  "prop_30049477184dc9c5",
	Deps: []registry.EntryLike{
		SensorRowDef,
	},
	Const: "sensor_rows",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"set(num)",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"    sensor_rows(S) = image(sensor_row(S), fst(S))",
	},
})}

var SensorWidthDef = sensorWidthDefThm{family.Define(registry.DefEntry{
	Name: "SensorWidthDef",
	Key:  "prop_a0e87553426bd1f9",
	Deps: []registry.EntryLike{
		SensorInputDef,
	},
	Const: "sensor_width",
	Type: "field_ops(complex) → " +
		"set(num) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"num → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀E:set(num). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀j:num. " +
			"∀h:real. " +
			"    sensor_width(K, E, S, j, h) ⇔ " +
			"    &0 ≤ h ∧ (∀e:num. e ∈ E ⇒ integral_width(K, sensor_input(S, j, e), h))",
	},
})}

var SensorClauseDef = sensorClauseDefThm{family.Define(registry.DefEntry{
	Name: "SensorClauseDef",
	Key:  "prop_95403a6f703281b9",
	Deps: []registry.EntryLike{
		SensorRowDef,
		SensorSlopeDef,
	},
	Const: "sensor_clause",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"num → " +
		"bool → " +
		"real → " +
		"real",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"∀j:num. " +
			"∀h:bool. " +
			"∀s:real. " +
			"    sensor_clause(S, x, j, h, s) = " +
			"    sup(image(λi:num. sensor_slope(S, i) * s + x(i), " +
			"            {i:num | i ∈ fst(S) ∧ sensor_row(S, i) = j ∧ (h ⇔ &0 < sensor_slope(S, i))}))",
	},
})}

var SensorExtendsDef = sensorExtendsDefThm{family.Define(registry.DefEntry{
	Name: "SensorExtendsDef",
	Key:  "prop_6050950d44b5a362",
	Deps: []registry.EntryLike{
		SensorInputDef,
		SensorRowDef,
		SensorSlopeDef,
	},
	Const: "sensor_extends",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"bool",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"∀T:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀y:(num → real). " +
			"    sensor_extends(S, x, T, y) ⇔ " +
			"    fst(S) ⊆ fst(T) ∧ " +
			"    (∀i:num. " +
			"        i ∈ fst(S) ⇒ " +
			"        sensor_row(T, i) = sensor_row(S, i) ∧ " +
			"        sensor_input(T, i) = sensor_input(S, i) ∧ " +
			"        sensor_slope(T, i) = sensor_slope(S, i) ∧ " +
			"        y(i) = x(i)) ∧ " +
			"    (∀i:num. i ∈ fst(T) ∖ fst(S) ⇒ sensor_row(T, i) ∉ fst(S))",
	},
})}

var SensorFormDef = sensorFormDefThm{family.Define(registry.DefEntry{
	Name: "SensorFormDef",
	Key:  "prop_af4773592543166f",
	Deps: []registry.EntryLike{
		SensorSlopeDef,
	},
	Const: "sensor_form",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"num → " +
		"num → " +
		"real",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"∀i:num. " +
			"∀j:num. " +
			"    sensor_form(S, x, i, j) = COND(j = 0, sensor_slope(S, i), COND(j = 2, x(i), &0))",
	},
})}

var SensorDummyDef = sensorDummyDefThm{family.Define(registry.DefEntry{
	Name: "SensorDummyDef",
	Key:  "prop_9f3d8a988fbce6eb",
	Deps: []registry.EntryLike{
		SensorRowDef,
		SensorSlopeDef,
	},
	Const: "sensor_dummy",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real))))",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"    sensor_dummy(S) = " +
			"    (fst(S), (sensor_row(S), ((λi e:num. complex_of_real(&0)), sensor_slope(S))))",
	},
})}

var SensorGainDef = sensorGainDefThm{family.Define(registry.DefEntry{
	Name: "SensorGainDef",
	Key:  "prop_d9ca9058421e109",
	Deps: []registry.EntryLike{
		SensorDirectionDef,
	},
	Const: "sensor_gain",
	Type:  "field_ops(complex) → set(set(complex)) → (set(complex) → num → num) → num → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀L:set(set(complex)). ∀a:(set(complex) → num → num). ∀i:num. " +
			"    sensor_gain(K, L, a, i) = " +
			"    real_sum(L, λv:set(complex). nf_weight(K, v) * sensor_direction(K, a, v, i))",
	},
})}

var SensorTapsDef = sensorTapsDefThm{family.Define(registry.DefEntry{
	Name: "SensorTapsDef",
	Key:  "prop_9b04af5df8eccbd0",
	Deps: []registry.EntryLike{
		SensorRowsDef,
	},
	Const: "sensor_taps",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"set(num)",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"    sensor_taps(S) = fst(S) ∖ sensor_rows(S)",
	},
})}

var SensorSignalDef = sensorSignalDefThm{family.Define(registry.DefEntry{
	Name: "SensorSignalDef",
	Key:  "prop_9854d050ea1c5e67",
	Deps: []registry.EntryLike{
		SensorInputDef,
		SensorRowDef,
		SensorRowsDef,
		SensorSlopeDef,
	},
	Const: "sensor_signal",
	Type: "set(num) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"num → " +
		"(num → (num → num) → complex)",
	Equations: []string{
		"∀E:set(num). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀i:num. " +
			"    sensor_signal(E, S, i) = " +
			"    COND(&0 < sensor_slope(S, i), " +
			"        tag_signals(complex_ring, E, sensor_rows(S)).sub( " +
			"            tag_label(E, sensor_input(S, sensor_row(S, i))), tag_row(E, sensor_row(S, i))), " +
			"        tag_row(E, sensor_row(S, i)))",
	},
})}

var SensorErrorDef = sensorErrorDefThm{family.Define(registry.DefEntry{
	Name: "SensorErrorDef",
	Key:  "prop_23661c4d805e1c0c",
	Deps: []registry.EntryLike{
		SensorPartDef,
		SensorRowsDef,
	},
	Const: "sensor_error",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"set(num) → " +
		"real → " +
		"real → " +
		"real → " +
		"(num → real) → " +
		"real",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀J:set(num). " +
			"∀U:real. " +
			"∀h:real. " +
			"∀f:real. " +
			"∀d:(num → real). " +
			"    sensor_error(S, J, U, h, f, d) = " +
			"    U + &4 * exp(h - f) * real_sum(sensor_rows(sensor_part(S, J)), λi:num. &1 / d(i))",
	},
})}

var SensorTentDef = sensorTentDefThm{family.Define(registry.DefEntry{
	Name: "SensorTentDef",
	Key:  "prop_fb8956b6f71d1907",
	Deps: []registry.EntryLike{
		SensorClauseDef,
	},
	Const: "sensor_tent",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"num → " +
		"real → " +
		"real",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"∀j:num. " +
			"∀s:real. " +
			"    sensor_tent(S, x, j, s) = min(sensor_clause(S, x, j, ⊤, s), sensor_clause(S, x, j, ⊥, s))",
	},
})}

var SensorCutDef = sensorCutDefThm{family.Define(registry.DefEntry{
	Name: "SensorCutDef",
	Key:  "prop_f7cfd107cd36bfac",
	Deps: []registry.EntryLike{
		SensorClauseDef,
	},
	Const: "sensor_cut",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"num → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"∀j:num. " +
			"∀d:real. " +
			"    sensor_cut(S, x, j, d) ⇔ " +
			"    &0 < d ∧ " +
			"    (∀s:real. " +
			"        s ≤ d ⇒ " +
			"        sensor_clause(S, x, j, ⊤, s) < &0 ∧ " +
			"        sensor_clause(S, x, j, ⊤, s) < sensor_clause(S, x, j, ⊥, s))",
	},
})}

var SensorDataDef = sensorDataDefThm{family.Define(registry.DefEntry{
	Name: "SensorDataDef",
	Key:  "prop_9dbd1dfcba98e",
	Deps: []registry.EntryLike{
		SensorInputDef,
		SensorRowDef,
		SensorRowsDef,
		SensorSlopeDef,
		SensorTapsDef,
	},
	Const: "sensor_data",
	Type: "field_ops(complex) → " +
		"set(num) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀E:set(num). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"    sensor_data(K, E, S, x) ⇔ " +
			"    finite(fst(S)) ∧ " +
			"    0 ∉ fst(S) ∧ " +
			"    sensor_rows(S) ⊆ fst(S) ∧ " +
			"    (∀j:num. " +
			"        j ∈ sensor_rows(S) ⇒ " +
			"        sensor_row(S, j) = j ∧ " +
			"        sensor_slope(S, j) < &0 ∧ " +
			"        image(sensor_input(S, j), E) ⊆ nf_integers(K).carrier ∧ " +
			"        (∃i:num. i ∈ fst(S) ∧ sensor_row(S, i) = j ∧ &0 < sensor_slope(S, i))) ∧ " +
			"    (∀i:num. " +
			"        i ∈ sensor_taps(S) ⇒ " +
			"        sensor_slope(S, i) ≠ &0 ∧ " +
			"        x(i) < x(sensor_row(S, i)) ∧ " +
			"        (&0 < sensor_slope(S, i) ⇒ x(i) < &0))",
	},
})}

var SensorSystemDef = sensorSystemDefThm{family.Define(registry.DefEntry{
	Name: "SensorSystemDef",
	Key:  "prop_9c5c1eeac6f24794",
	Deps: []registry.EntryLike{
		SensorFormDef,
		SensorRowsDef,
		SensorSignalDef,
		SensorTapsDef,
	},
	Const: "sensor_system",
	Type: "set(num) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real))))",
	Equations: []string{
		"∀E:set(num). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"    sensor_system(E, S, x) = " +
			"    (image(λi:num. (i, sensor_form(S, x, i)), sensor_rows(S)), " +
			"        image(λi:num. (sensor_signal(E, S, i), sensor_form(S, x, i)), sensor_taps(S)))",
	},
})}

var SensorSectorDef = sensorSectorDefThm{family.Define(registry.DefEntry{
	Name: "SensorSectorDef",
	Key:  "prop_d855d73f98b6176c",
	Deps: []registry.EntryLike{
		SensorFormDef,
		SensorRowsDef,
		SensorSignalDef,
		SensorTapsDef,
	},
	Const: "sensor_sector",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"num → " +
		"(num → num) → " +
		"site_tensor(complex, num → real)",
	Equations: []string{
		"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"∀N:num. " +
			"∀d:(num → num). " +
			"    sensor_sector(E, V, S, x, N, d) = " +
			"    tag_sector(E, " +
			"        V, " +
			"        sensor_rows(S), " +
			"        sensor_taps(S), " +
			"        sensor_signal(E, S), " +
			"        sensor_form(S, x), " +
			"        (λe:num. formal_series_ring(complex_ring, ∅).one), " +
			"        N, " +
			"        d)",
	},
})}

var SensorActiveDef = sensorActiveDefThm{family.Define(registry.DefEntry{
	Name: "SensorActiveDef",
	Key:  "prop_89d50d945fc4587e",
	Deps: []registry.EntryLike{
		SensorClauseDef,
		SensorRowDef,
		SensorSlopeDef,
		SensorTentDef,
	},
	Const: "sensor_active",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"num → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"∀i:num. " +
			"∀s:real. " +
			"    sensor_active(S, x, i, s) ⇔ " +
			"    i ∈ fst(S) ∧ " +
			"    &0 ≤ sensor_tent(S, x, sensor_row(S, i), s) ∧ " +
			"    sensor_tent(S, x, sensor_row(S, i), s) = " +
			"    sensor_clause(S, x, sensor_row(S, i), &0 < sensor_slope(S, i), s) ∧ " +
			"    sensor_clause(S, x, sensor_row(S, i), &0 < sensor_slope(S, i), s) = " +
			"    sensor_slope(S, i) * s + x(i)",
	},
})}

var SensorNetDef = sensorNetDefThm{family.Define(registry.DefEntry{
	Name: "SensorNetDef",
	Key:  "prop_afa5d615780d9409",
	Deps: []registry.EntryLike{
		SensorDummyDef,
		SensorSystemDef,
	},
	Const: "sensor_net",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"num → " +
		"real",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"∀t:num. " +
			"    sensor_net(H, E, V, S, x, t) = " +
			"    sup(tag_scores(H, " +
			"            E, " +
			"            V, " +
			"            sensor_system(E, S, x), " +
			"            (λe:num. formal_series_ring(complex_ring, ∅).one), " +
			"            &t)) - " +
			"    sup(tag_scores(H, " +
			"            E, " +
			"            V, " +
			"            sensor_system(E, sensor_dummy(S), x), " +
			"            (λe:num. formal_series_ring(complex_ring, ∅).one), " +
			"            &t)) + " +
			"    H(label_tensor(complex_ring, E, V))",
	},
})}

var SensorPeakDef = sensorPeakDefThm{family.Define(registry.DefEntry{
	Name: "SensorPeakDef",
	Key:  "prop_2ed1827255af89af",
	Deps: []registry.EntryLike{
		SensorInputDef,
		SensorPartDef,
		SensorSystemDef,
		SensorTentDef,
	},
	Const: "sensor_peak",
	Type: "field_ops(complex) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"set(num) → " +
		"num → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"∀J:set(num). " +
			"∀i:num. " +
			"∀b:real. " +
			"    sensor_peak(K, E, V, S, x, J, i, b) ⇔ " +
			"    ∃g:((num → real) → real). " +
			"        tag_read(field_ring(K), " +
			"            E, " +
			"            V, " +
			"            sensor_system(E, sensor_part(S, fst(S) ∖ J), x), " +
			"            tag_label(E, sensor_input(S, i)), " +
			"            g) ∧ " +
			"        (∀X:(num → real). digit_plane(X) ⇒ &0 ≤ g(X) ∧ sensor_tent(S, x, i, X(0)) ≤ g(X) + b)",
	},
})}

var SensorNearDef = sensorNearDefThm{family.Define(registry.DefEntry{
	Name: "SensorNearDef",
	Key:  "prop_d311d5a23ccffec8",
	Deps: []registry.EntryLike{
		SensorRowsDef,
		SensorSectorDef,
		SensorSystemDef,
		SensorTapsDef,
	},
	Const: "sensor_near",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"∀t:num. " +
			"∀N:num. " +
			"∀d:(num → num). " +
			"∀ε:real. " +
			"    sensor_near(H, E, V, S, x, t, N, d, ε) ⇔ " +
			"    0 < t ∧ " +
			"    0 < N ∧ " +
			"    site_nonzero(complex_ring, sensor_sector(E, V, S, x, N, d)) ∧ " +
			"    sup(tag_scores(H, " +
			"            E, " +
			"            V, " +
			"            sensor_system(E, S, x), " +
			"            (λe:num. formal_series_ring(complex_ring, ∅).one), " +
			"            &t)) ≤ " +
			"    (H(sensor_sector(E, V, S, x, N, d)) + " +
			"        (real_sum(sensor_taps(S), λi:num. &d(i) * x(i)) - " +
			"            real_sum(sensor_rows(S), λi:num. &d(i) * x(i))) / " +
			"        &t) / " +
			"    &N + " +
			"    ε",
	},
})}

var SensorLiveDef = sensorLiveDefThm{family.Define(registry.DefEntry{
	Name: "SensorLiveDef",
	Key:  "prop_7717f78034094f3d",
	Deps: []registry.EntryLike{
		SensorActiveDef,
	},
	Const: "sensor_live",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"num → " +
		"bool",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"∀i:num. " +
			"    sensor_live(S, x, i) ⇔ ∃s:real. sensor_active(S, x, i, s)",
	},
})}

var SensorBarDef = sensorBarDefThm{family.Define(registry.DefEntry{
	Name: "SensorBarDef",
	Key:  "prop_60aaed30bee6e05",
	Deps: []registry.EntryLike{
		SensorNetDef,
	},
	Const: "sensor_bar",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"real",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"    sensor_bar(H, E, V, S, x) = real_limsup(sensor_net(H, E, V, S, x))",
	},
})}

var SensorLimitDef = sensorLimitDefThm{family.Define(registry.DefEntry{
	Name: "SensorLimitDef",
	Key:  "prop_d8b7c65502b2691b",
	Deps: []registry.EntryLike{
		SensorNearDef,
		SensorRowDef,
		SensorRowsDef,
		SensorSlopeDef,
		SensorTapsDef,
	},
	Const: "sensor_limit",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → (num → num)) → " +
		"(num → real) → " +
		"(num → real) → " +
		"bool",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"∀t:(num → num). " +
			"∀N:(num → num). " +
			"∀D:(num → (num → num)). " +
			"∀k:(num → real). " +
			"∀a:(num → real). " +
			"    sensor_limit(H, E, V, S, x, t, N, D, k, a) ⇔ " +
			"    (∀l:num. t(l) < t(l + 1)) ∧ " +
			"    (∃ε:(num → real). " +
			"        ε ⟶ real_of_num(0) ∧ (∀l:num. sensor_near(H, E, V, S, x, t(l), N(l), D(l), ε(l)))) ∧ " +
			"    (∀j:num. " +
			"        j ∈ sensor_rows(S) ⇒ " +
			"        (λl:num. " +
			"            (real_sum({i:num | i ∈ sensor_taps(S) ∧ sensor_row(S, i) = j}, λi:num. &D(l, i)) - " +
			"                &D(l, j)) / " +
			"            &(t(l) * N(l))) ⟶ " +
			"        k(j) ∧ " +
			"        (λl:num. " +
			"            real_sum( " +
			"                {i:num | i ∈ sensor_taps(S) ∧ sensor_row(S, i) = j ∧ &0 < sensor_slope(S, i)}, " +
			"                λi:num. &D(l, i)) / " +
			"            &(t(l) * N(l))) ⟶ " +
			"        a(j))",
	},
})}

var SensorCoverDef = sensorCoverDefThm{family.Define(registry.DefEntry{
	Name: "SensorCoverDef",
	Key:  "prop_8cf4a1d13d9e271c",
	Deps: []registry.EntryLike{
		SensorActiveDef,
		SensorInputDef,
		SensorPartDef,
		SensorRowDef,
		SensorSystemDef,
		SensorTentDef,
	},
	Const: "sensor_cover",
	Type: "field_ops(complex) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"set(num) → " +
		"num → " +
		"set(set(complex)) → " +
		"(set(complex) → num → num) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"∀J:set(num). " +
			"∀m:num. " +
			"∀L:set(set(complex)). " +
			"∀a:(set(complex) → num → num). " +
			"    sensor_cover(K, E, V, S, x, J, m, L, a) ⇔ " +
			"    J ⊆ fst(S) ∧ " +
			"    (∀i:num. i ∈ fst(S) ⇒ (i ∈ J ⇔ sensor_row(S, i) ∈ J)) ∧ " +
			"    1 ≤ m ∧ " +
			"    finite(L) ∧ " +
			"    (∀v:set(complex). " +
			"        v ∈ L ⇒ " +
			"        nf_prime(K, v) ∧ " +
			"        m < nf_below(K, v) ∧ " +
			"        (∀i:num. " +
			"            i ∈ J ⇒ " +
			"            a(v, i) ≤ m ∧ " +
			"            (0 < a(v, i) ⇒ " +
			"                ∃δ:real. " +
			"                    &0 < δ ∧ " +
			"                    (∀ε:real. " +
			"                        &0 < ε ⇒ " +
			"                        ∃U:prod(set(prod(num, (num → real))), " +
			"                                set(prod((num → (num → num) → complex), (num → real)))). " +
			"                        ∃d:real. " +
			"                        ∃g:((num → real) → real). " +
			"                            tag_path(tensor_valuation_ring(K, v), " +
			"                                E, " +
			"                                V, " +
			"                                sensor_system(E, sensor_part(S, fst(S) ∖ J), x), " +
			"                                U, " +
			"                                d) ∧ " +
			"                            d ≤ ε ∧ " +
			"                            tag_valid(tensor_valuation_ring(K, v), " +
			"                                E, " +
			"                                V, " +
			"                                U, " +
			"                                m, " +
			"                                nf_below(K, v), " +
			"                                tag_label(E, sensor_input(S, sensor_row(S, i))), " +
			"                                a(v, i), " +
			"                                g) ∧ " +
			"                            (∀s:real. ∀Y:(num → real). " +
			"                                sensor_active(S, x, i, s) ∧ digit_plane(Y) ∧ |s - Y(0)| < δ ⇒ " +
			"                                sensor_tent(S, x, sensor_row(S, i), Y(0)) + δ ≤ g(Y))))))",
	},
})}

var SensorChargedDef = sensorChargedDefThm{family.Define(registry.DefEntry{
	Name: "SensorChargedDef",
	Key:  "prop_a633ad68532780eb",
	Deps: []registry.EntryLike{
		SensorDataDef,
		SensorExtendsDef,
		SensorLimitDef,
		SensorRowsDef,
		SensorWidthDef,
	},
	Const: "sensor_charged",
	Type: "field_ops(complex) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"∀U:real. " +
			"    sensor_charged(K, H, E, V, S, x, U) ⇔ " +
			"    &0 ≤ U ∧ " +
			"    (∃h:(num → real). " +
			"        (∀j:num. j ∈ sensor_rows(S) ⇒ sensor_width(K, E, S, j, h(j))) ∧ " +
			"        (∀T:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"        ∀y:(num → real). " +
			"        ∀t:(num → num). " +
			"        ∀N:(num → num). " +
			"        ∀D:(num → (num → num)). " +
			"        ∀k:(num → real). " +
			"        ∀a:(num → real). " +
			"            sensor_data(K, E, T, y) ∧ " +
			"            sensor_extends(S, x, T, y) ∧ " +
			"            sensor_limit(H, E, V, T, y, t, N, D, k, a) ⇒ " +
			"            real_sum(sensor_rows(S), λj:num. entropy_cost(a(j), h(j), k(j))) ≤ U))",
	},
})}

var SensorInstallDef = sensorInstallDefThm{family.Define(registry.DefEntry{
	Name: "SensorInstallDef",
	Key:  "prop_2fad740e6438d931",
	Deps: []registry.EntryLike{
		SensorChargedDef,
		SensorCoverDef,
		SensorCutDef,
		SensorDataDef,
		SensorPartDef,
		SensorRowsDef,
		SensorWidthDef,
	},
	Const: "sensor_install",
	Type: "field_ops(complex) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"set(num) → " +
		"num → " +
		"set(set(complex)) → " +
		"(set(complex) → num → num) → " +
		"real → " +
		"real → " +
		"real → " +
		"(num → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀x:(num → real). " +
			"∀J:set(num). " +
			"∀m:num. " +
			"∀L:set(set(complex)). " +
			"∀a:(set(complex) → num → num). " +
			"∀U:real. " +
			"∀h:real. " +
			"∀f:real. " +
			"∀d:(num → real). " +
			"    sensor_install(K, H, E, V, S, x, J, m, L, a, U, h, f, d) ⇔ " +
			"    nf_host(K) ∧ " +
			"    adelic_comparison(H) ∧ " +
			"    centered_labels(E, V) ∧ " +
			"    sensor_data(K, E, S, x) ∧ " +
			"    sensor_cover(K, E, V, S, x, J, m, L, a) ∧ " +
			"    sensor_charged(K, H, E, V, sensor_part(S, fst(S) ∖ J), x, U) ∧ " +
			"    &0 ≤ h ∧ " +
			"    h ≤ f ∧ " +
			"    (∀i:num. " +
			"        i ∈ sensor_rows(sensor_part(S, J)) ⇒ " +
			"        sensor_width(K, E, S, i, h) ∧ sensor_cut(S, x, i, d(i)))",
	},
})}
