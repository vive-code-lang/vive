"""Replay the independent host-kind facts through both checked query engines."""
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT / "core"
FACTS = json.loads(Path(__file__).with_name("host-kinds.json").read_text())


def same(actual, expected, field):
    if json.dumps(actual, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise ValueError(f"{field}: expected {expected!r}, got {actual!r}")


def compare(interface, fixture, within):
    rows = interface["nominals"]
    names = FACTS["nominal_order"]
    if within and fixture == "client":
        names = [alias for name in names for alias in (name, "definitions." + name)]
    same([row["name"] for row in rows], names, "nominal order")
    for row in rows:
        name = row["name"].removeprefix("definitions.")
        local = within and fixture == "definitions" and name in FACTS["defining_module_fields"]
        fields = FACTS["defining_module_fields"] if local else FACTS["public_fields"]
        same(row["fields"], fields[name], f"{name} fields")
        same(row["constructible"], local or FACTS["public_constructible"][name], f"{name} construction")
        same(row["resource"], name in FACTS["resource_names"], f"{name} resource")
        same(row["hostOwned"], name in FACTS["host_owned_names"], f"{name} host ownership")
        if name in FACTS["host_views"]:
            same(row["hostView"], True, f"{name} host view")
        elif "hostView" in row:
            raise ValueError(f"unexpected hostView on {name}")


def replay(command):
    results = []
    for fixture, path in FACTS["fixtures"].items():
        source = ROOT / path
        for flags in ([], ["--within"], ["--snapshot"]):
            raw = json.loads(subprocess.check_output([*command, *flags, source], cwd=CORE))
            results.append(raw)
            if flags == ["--snapshot"]:
                paths = [source] if fixture == "definitions" else [source, ROOT / FACTS["fixtures"]["definitions"]]
                same(raw["version"], 1, "snapshot version")
                same(raw["entry"], str(source), "snapshot entry")
                same(raw["sources"], [[str(p), p.read_text()] for p in paths], "snapshot sources")
                raw = raw["interface"]
            compare(raw, fixture, flags == ["--within"])
    refused = subprocess.run([*command, ROOT / FACTS["private_host_refusal"]], cwd=CORE,
                             text=True, capture_output=True)
    if refused.returncode != 1 or refused.stdout or "omit pub for a local type name" not in refused.stderr:
        raise ValueError(f"incorrect private-host refusal: {refused}")
    return results, refused.stderr


if __name__ == "__main__":
    subprocess.run(["lake", "-q", "build", "declarations"], cwd=CORE, check=True)
    same(replay([CORE / ".lake/build/bin/declarations"]),
         replay(["lake", "env", "lean", "--run", "tools/declarations.lean", "--"]), "query engines")
    print("Both engines agree on 12 host-kind queries and two refusals.")
