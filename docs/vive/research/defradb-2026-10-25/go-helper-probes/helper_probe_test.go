package connor

import (
	"encoding/json"
	"testing"
)

type probeOperatorKey string

func (key probeOperatorKey) PropertyAndOperator(data any, _ string) (KeyResult, error) {
	return KeyResult{Data: data, Operator: string(key)}, nil
}

func (key probeOperatorKey) Equal(other FilterKey) bool {
	value, ok := other.(probeOperatorKey)
	return ok && value == key
}

func TestDefraLensGoHelperProbe(t *testing.T) {
	type result struct {
		Case string `json:"case"`
		Got bool `json:"got"`
		Want bool `json:"want"`
		Error string `json:"error,omitempty"`
	}
	check := func(name string, got bool, err error, want bool) {
		t.Helper()
		value := result{Case: name, Got: got, Want: want}
		if err != nil {
			value.Error = err.Error()
		}
		encoded, encodeErr := json.Marshal(value)
		if encodeErr != nil {
			t.Fatal(encodeErr)
		}
		t.Log(string(encoded))
		if err != nil || got != want {
			t.Errorf("%s: got %v, %v; want %v, nil", name, got, err, want)
		}
	}
	got, err := gt(int64(9007199254740992), int64(9007199254740993))
	check("int64_gt_above_2pow53", got, err, true)
	got, err = eq("2026-10-25T00:00:00Z", "2026-10-24T17:00:00-07:00", true)
	check("different_strings_same_rfc3339_instant", got, err, false)
	got, err = eq(int64(9007199254740993), float64(9007199254740992), true)
	check("mixed_numeric_equality_above_2pow53", got, err, false)
	condition := map[FilterKey]any{probeOperatorKey(GreaterOp): int64(100)}
	got, err = all(condition, []int64{})
	check("all_gt100_empty_array", got, err, true)
	got, err = all(condition, []int64{101})
	check("all_gt100_matching_array", got, err, true)
	got, err = all(condition, []int64{0})
	check("all_gt100_nonmatching_array", got, err, false)
}
