#!/usr/bin/env python3
"""Validate one query-policy executable using 24 single-repetition calls.

The row ranges and poll counts are independently derived from pinned Rust76,
not from the executable under test. See QUERY_EXPECTATIONS.md in the study
packet. This script never chooses benchmark repetitions or compares timings.
"""

import argparse
from functools import cache
import json
from pathlib import Path
import subprocess


RUST_PIN = "76e33a06a85d4e5108a59f2aac92070df70e51de"
PAYLOAD = "x" * 64
MASK = (1 << 64) - 1
INDEXED_CASES = {"empty_indexed", "single_indexed", "indexed_page"}

# Compact serde JSON fields are d, k, o; keys contains the mapped rank field.
# Tokens are base64url without padding. These are literal expected outputs.
TOKENS = {
    0: "eyJkIjoicXVlcnktcG9saWN5LTAwMDAwMDAwIiwiayI6eyJyYW5rIjowfSwibyI6IiJ9",
    1984: "eyJkIjoicXVlcnktcG9saWN5LTAwMDAxOTg0IiwiayI6eyJyYW5rIjoxOTg0fSwibyI6IiJ9",
    2047: "eyJkIjoicXVlcnktcG9saWN5LTAwMDAyMDQ3IiwiayI6eyJyYW5rIjoyMDQ3fSwibyI6IiJ9",
    4032: "eyJkIjoicXVlcnktcG9saWN5LTAwMDA0MDMyIiwiayI6eyJyYW5rIjo0MDMyfSwibyI6IiJ9",
    4095: "eyJkIjoicXVlcnktcG9saWN5LTAwMDA0MDk1IiwiayI6eyJyYW5rIjo0MDk1fSwibyI6IiJ9",
    65472: "eyJkIjoicXVlcnktcG9saWN5LTAwMDY1NDcyIiwiayI6eyJyYW5rIjo2NTQ3Mn0sIm8iOiIifQ",
    65535: "eyJkIjoicXVlcnktcG9saWN5LTAwMDY1NTM1IiwiayI6eyJyYW5rIjo2NTUzNX0sIm8iOiIifQ",
}

# name: (first rank, exclusive stop, public next calls, child polls,
#        page flags (hasNext, hasPrev), or None for a LimitNode)
CASES = {
    "empty_limit": (0, 0, 1, 1, None),
    "immediate_stop": (0, 0, 1, 0, None),
    "single_row": (0, 1, 2, 1, None),
    "offset_page": (2048, 2112, 65, 2112, None),
    "exhausted_offset": (0, 0, 1, 4097, None),
    "full_stream": (0, 65536, 65537, 65537, None),
    "empty_indexed": (0, 0, 1, 1, (True, False)),
    "single_indexed": (0, 1, 2, 2, (True, False)),
    "indexed_page": (4032, 4096, 65, 65, (True, True)),
    "slow_page": (4032, 4096, 65, 4097, (False, True)),
    "slow_boundary": (1984, 2048, 65, 2049, (True, True)),
    "slow_long": (65472, 65536, 65, 65537, (False, True)),
}

CHILD_ROWS = {
    "empty_limit": 0, "immediate_stop": 4096, "single_row": 1,
    "offset_page": 4096, "exhausted_offset": 4096, "full_stream": 65536,
    "empty_indexed": 0, "single_indexed": 1, "indexed_page": 4096,
    "slow_page": 4096, "slow_boundary": 4096, "slow_long": 65536,
}


def expected_page(spec):
    first, stop, _, _, flags = spec
    if flags is None:
        return None
    return {
        "hasNext": flags[0],
        "hasPrev": flags[1],
        "startCursor": TOKENS[first] if first < stop else None,
        "endCursor": TOKENS[stop - 1] if first < stop else None,
    }


@cache
def expected_digest(spec):
    def fold(value, word):
        return (((value << 7) | (value >> 57)) + word) & MASK

    def string(value, text):
        encoded = text.encode("utf-8")
        value = fold(value, len(encoded))
        for byte in encoded:
            value = fold(value, byte)
        return value

    value = 0
    for rank in range(spec[0], spec[1]):
        value = fold(fold(value, 8), 3)  # Row tag and field count.
        value = string(fold(fold(value, 1), 5), f"query-policy-{rank:08}")
        value = fold(fold(fold(value, 1), 2), rank)
        value = string(fold(fold(value, 1), 5), PAYLOAD)
    page = expected_page(spec)
    if page is not None:
        value = fold(fold(value, 9), int(page["hasNext"]) + 2 * int(page["hasPrev"]))
        for token in (page["startCursor"], page["endCursor"]):
            value = fold(value, int(token is not None))
            if token is not None:
                value = string(value, token)
    else:
        value = fold(value, 10)
    return value


def validate_result(actual, case, phase, mode="trace"):
    """Check observable values; retain a bounded sample of any differences."""
    first, stop, next_calls, child_polls, _ = spec = CASES[case]
    errors = []
    count = 0

    def expect(field, observed, wanted):
        nonlocal count
        # JSON equality must distinguish true from 1 and 1.0 from 1.
        if json.dumps(observed, sort_keys=True) != json.dumps(wanted, sort_keys=True):
            count += 1
            if len(errors) < 20:
                errors.append({"field": field, "expected": wanted, "actual": observed})

    if not isinstance(actual, dict):
        return {"passed": False, "error_count": 1, "errors": [{"field": "root", "error": "expected JSON object"}]}
    for field, wanted in {
        "case": case,
        "phase": phase,
        "requested": 1,
        "attempted": 1,
        "completed": 1,
        "initialized_outside_timing": int(phase == "initialized"),
        "fixture_rows": CHILD_ROWS[case] + int(case in INDEXED_CASES),
        "eligible_child_rows": CHILD_ROWS[case],
        "error": None,
        "failure_stage": None,
        "rows_total": stop - first,
        "next_calls_last": next_calls,
        "child_polls": child_polls if mode == "trace" else None,
        "digest": expected_digest(spec),
    }.items():
        expect(f"{field}.present", field in actual, True)
        expect(field, actual.get(field), wanted)

    if mode == "normal":
        for field in ("observation", "allocations"):
            expect(f"{field}.present", field in actual, True)
            expect(field, actual.get(field), None)
        return {"passed": count == 0, "error_count": count, "errors": errors}

    observation = actual.get("observation")
    if not isinstance(observation, dict):
        expect("observation", observation, {"rows": "trace rows", "page_info": expected_page(spec)})
    else:
        expect("observation.fields", sorted(observation), ["page_info", "rows"])
        expect("observation.page_info", observation.get("page_info"), expected_page(spec))
        rows = observation.get("rows")
        if not isinstance(rows, list):
            expect("observation.rows", rows, "array")
        else:
            expect("observation.rows.length", len(rows), stop - first)
            for index, rank in enumerate(range(first, stop)):
                if index == len(rows):
                    break
                expect(f"observation.rows[{index}]", rows[index],
                       [f"query-policy-{rank:08}", rank, PAYLOAD])
    return {"passed": count == 0, "error_count": count, "errors": errors}


def invoke(binary, case, phase, output, timeout, mode):
    argv = [str(binary), case, phase, "1"]
    if mode == "trace":
        argv.append("trace")
    cwd = str(Path.cwd())
    record = {"case": case, "phase": phase, "argv": argv, "cwd": cwd,
              "timeout_seconds": timeout}
    try:
        process = subprocess.Popen(argv, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        record["pid"] = process.pid
        try:
            stdout, stderr = process.communicate(timeout=timeout)
            record["timeout"] = False
        except subprocess.TimeoutExpired:
            process.kill()
            stdout, stderr = process.communicate()
            record["timeout"] = True
        record["exit"] = process.returncode
    except OSError as error:
        stdout, stderr = b"", str(error).encode()
        record.update(exit=None, timeout=False, launch_error=str(error))

    stem = f"{case}-{phase}"
    (output / f"{stem}.stdout").write_bytes(stdout)
    (output / f"{stem}.stderr").write_bytes(stderr)
    record.update(stdout=f"{stem}.stdout", stderr=f"{stem}.stderr")
    try:
        actual = json.loads(stdout)
        validation = validate_result(actual, case, phase, mode)
    except (UnicodeError, ValueError) as error:
        validation = {"passed": False, "error_count": 1, "errors": [{"field": "stdout", "error": str(error)}]}
    if record["exit"] != 0 or record["timeout"]:
        validation["passed"] = False
        validation["error_count"] += 1
        validation["errors"].append({"field": "process", "exit": record["exit"], "timeout": record["timeout"]})
    record["validation"] = validation
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True, help="New directory for raw traces and receipt")
    parser.add_argument("--mode", choices=("trace", "normal"), default="trace")
    parser.add_argument("--timeout", type=float, default=60, help="Per-invocation timeout in seconds")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    output = args.out.resolve()
    output.mkdir(parents=True, exist_ok=False)
    receipt = {"binary": str(binary), "rust_oracle_pin": RUST_PIN,
               "mode": args.mode, "repetitions": 1, "timing_fields": "ignored",
               "required_binary_cfg": "query_policy_trace" if args.mode == "trace" else None,
               "poll_assumptions": "one visible row per successful child poll; no init/start pulls",
               "calls": []}
    for case in CASES:
        for phase in ("fresh", "initialized"):
            receipt["calls"].append(invoke(binary, case, phase, output, args.timeout, args.mode))
            receipt["passed"] = all(x["validation"]["passed"] for x in receipt["calls"])
            (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    passed = sum(x["validation"]["passed"] for x in receipt["calls"])
    print(json.dumps({"passed": passed, "total": len(receipt["calls"]), "receipt": str(output / "receipt.json")}))
    return 0 if receipt["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
