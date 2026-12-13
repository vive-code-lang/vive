"""Shared nested host input and raw Rust observation for capture and numeric controls."""
import importlib.util
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
PRIVATE = Path(__file__).parent
spec = importlib.util.spec_from_file_location("host_runtime", ROOT / "surface/tests/host-fields/runtime.py")
common = importlib.util.module_from_spec(spec)
spec.loader.exec_module(common)
require, equal, run_process = common.require, common.equal, common.run_process


def host_input(name, data, schemas):
    def value(ty, data):
        kind = ty["kind"]
        if kind == "host-record":
            return host_input(ty["name"], data, schemas)
        if kind == "host-slice":
            return {"kind": "slice", "items": [value(ty["element"], item) for item in data]}
        return {"kind": {"word": "word", "bool": "boolean", "str": "text"}[kind], "value": data}

    fields = [value(f["type"], data[f["name"]]) for f in schemas[name]["fields"]]
    return {"kind": "record", "name": name, "fields": fields}


def leaf(data):
    sequence = data.get("value_sequence", [data["value"]] * 2)
    ready = str(data["ready"]).lower()
    dynamic = str("value_sequence" in data).lower()
    return f"LeafData{{value:{data['value']},ready:{ready},dynamic:{dynamic},sequence:{sequence}}}"


def backing(row):
    host = row["host"]
    mode = 1 if "rows_sequence" in host else 2 if any("value_sequence" in x for x in host["rows"]) else 0
    alternate = host.get("rows_sequence", [[], []])[1]
    def leaves(xs):
        return "&[" + ",".join(map(leaf, xs)) + "]"
    return (f"Case{{n:{row['inputs'][0]},mode:{mode},rows:{leaves(host['rows'])},"
            f"alternates:{leaves(alternate)},mirrors:{leaves(host['mirrors'])},child:{leaf(host['child'])}}},")


def observer(original, rows, entry):
    # Clone the safe wrapper's own entry call. Expose the inactive word only in the probe.
    tail = "}\npub use self::binding::evaluate;"
    begin = original.index("pub fn evaluate<")
    method = original[begin:original.index(tail, begin)]
    result = "if out.ok { Some(out.f2) } else { None }"
    require(method.count(result) == 1, f"{entry}: changed Rust word result")
    raw = method.replace("evaluate<", "observe_raw<").replace("-> Option<u64>", "-> (bool,u64)")
    raw = raw.replace(result, "(out.ok, out.f2)")
    module = original.replace(tail, raw + "}\npub use self::binding::{evaluate,observe_raw};")
    probe = (PRIVATE / "observer.rs.in").read_text().replace("@CASES@", "\n".join(map(backing, rows)))
    return module, probe
