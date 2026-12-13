"""Exercise the public declaration query against checked library and client programs."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]


def run(path, *flags):
    return subprocess.run(
        [CORE / ".lake/build/bin/declarations", *flags, path],
        cwd=CORE, text=True, capture_output=True,
    )


def query(path, *flags):
    result = run(path, *flags)
    if result.returncode:
        raise RuntimeError(result.stderr)
    return json.loads(result.stdout)


def by_name(rows):
    return {row["name"]: row for row in rows}


def occupancy(formal):
    return formal["entry"], formal["ok"], formal["err"]


def main():
    subprocess.run(["lake", "-q", "build", "declarations", "Vive.Core.Declarations"], cwd=CORE, check=True)
    float_source = Path(__file__).with_name("finite-float.vive")
    public = query(float_source)["procedures"]
    family, *exports = query(float_source, "--within")["procedures"]
    assert [p["name"] for p in public] == ["biquad_f32_mix", "biquad_f64_mix"]
    assert all(p["params"] == [] and "finiteDomains" not in p for p in public)
    assert exports == public and family["name"] == "biquad_mix"
    assert family["params"] == ["T"] and family["finiteDomains"] == {"T": ["f32", "f64"]}
    assert all(s["ty"] == {"kind": "parameter", "name": "T"} for s in family["formals"])

    numeric = by_name(query(CORE / "tests/integration/integers/generic.vive")["procedures"])["rescale"]
    assert numeric["finiteDomains"] == {"F": ["f32", "f64"], "G": ["f32", "f64"]}

    octet = {"kind": "u8"}
    keys = by_name(query(CORE / "std/structural_keys.vive")["procedures"])
    assert by_name(keys["fold_u8"]["formals"])["key"]["ty"] == octet
    vector = by_name(query(CORE / "std/byte_vector.vive")["procedures"])
    assert by_name(vector["byte_vector_slice"]["formals"])["part"]["ty"] == {"kind": "slice", "element": octet}

    surface = CORE.parent / "surface/tests/resources"
    facts = json.loads((surface / "interface-facts.json").read_text())
    cursor = query(CORE.parent / facts["source"])
    procedures = by_name(cursor["procedures"])
    assert list(procedures) == list(facts["procedures"])
    assert all(name not in procedures for name in facts["excluded_procedures"])
    for name, expected in facts["procedures"].items():
        actual = [[s["name"], s["ty"].get("name", s["ty"]["kind"]), *occupancy(s)]
                  for s in procedures[name]["formals"]]
        assert actual == expected["slots"], (name, actual)
    nominal, = cursor["nominals"]
    assert nominal["name"] == "Cursor" and nominal["resource"]
    assert not nominal["constructible"] and nominal["fields"] == []
    assert nominal["anchor"] is None
    positions = query(CORE / "bench/scoped-records/host-boundary.vive")
    position = by_name(positions["nominals"])["HostPosition"]
    assert position["anchor"] == {"kind": "nominal", "name": "HostRoot", "arguments": []}
    assert not position["constructible"] and not position["fields"]
    make_position = by_name(positions["procedures"])["host_position"]
    output = by_name(make_position["formals"])["pos"]
    assert output["loanFrom"] == "view" and occupancy(output) == (False, True, False)
    pair_args = ["--within", surface / "pair.vive"]
    compiled = subprocess.check_output([CORE / ".lake/build/bin/declarations", *pair_args], cwd=CORE)
    interpreted = subprocess.check_output(
        ["lake", "env", "lean", "--run", "tools/declarations.lean", "--", *pair_args], cwd=CORE)
    assert compiled == interpreted
    from_client = by_name(json.loads(compiled)["procedures"])
    assert all(from_client[name] == proc for name, proc in procedures.items())
    assert all(name not in from_client for name in facts["excluded_procedures"])

    policy = by_name(query(surface / "cleanup-policy.vive")["procedures"])
    finish = by_name(policy["finish_resource"]["formals"])
    assert occupancy(finish["resource"]) == (True, False, False)
    assert occupancy(finish["error"]) == (False, False, True)
    assert occupancy(policy["read_resource"]["formals"][0]) == (True, True, True)

    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp).resolve()
        dep = directory / "library.vive"
        dep.write_text("record Leaf n:word\nrecord Branch child:Leaf\npub type Tree = Branch\nrecord Scratch x:word\n")
        assert set(by_name(query(dep)["nominals"])) == {"Branch", "Leaf"}
        dep.write_text("""pub opaque record Outer<T> secret:T read id:word
pub opaque record Position<T> anchored Outer<T> index:word
pub record First later:Later
pub record Later k:word
pub proc choose in public:word ok public err -
  return ok
end
proc hidden in - ok - err -
  return ok
end
""")
        client = directory / "client.vive"
        pair = os.path.relpath(CORE / "examples/host_owned/pair.vive", directory)
        client.write_text(f"""pub import library (choose as read)
import library (Outer, Position, First, Later)
import "{pair}" (Pair, pair_first)
proc choose in local:f64 ok local err -
  return ok
end
pub proc get_id in o:ref<Outer<word>> field?:ref<word>@o ok o field err o
  ref.field field o id
  return ok
end
""")
        interface = query(client)
        snapshot = query(client, "--snapshot")
        sources = query(client, "--sources")
        assert snapshot.pop("interface") == interface
        assert snapshot == sources and sources["version"] == 1
        assert sources["entry"] == str(client.resolve()) == sources["sources"][0][0]
        texts = dict(sources["sources"])
        assert texts[str(client)] == client.read_text() and texts[str(dep)] == dep.read_text()
        public = by_name(interface["procedures"])
        assert "choose" not in public and public["read"]["formals"][0]["ty"] == {"kind": "word"}
        data = query(client, "--within")
        names = [p["name"] for p in data["procedures"]]
        assert names.count("choose") == 1 and "hidden" not in names
        methods = by_name(data["procedures"])
        assert methods["choose"]["formals"][0]["ty"] == {"kind": "f64"}
        loan = methods["pair_first"]["formals"][1]
        assert loan["loanFrom"] == "pair" and occupancy(loan) == (False, True, False)
        assert loan["ty"] == {"kind": "ref", "element": {"kind": "parameter", "name": "T"}}
        nominals = by_name(data["nominals"])
        assert nominals["Position"]["anchor"] == {
            "kind": "nominal", "name": "Outer", "arguments": [{"kind": "parameter", "name": "T"}]
        }
        assert list(nominals).index("First") < list(nominals).index("Later")
        assert not nominals["Outer"]["constructible"]
        assert [f["name"] for f in nominals["Outer"]["fields"]] == ["id"]
        assert not nominals["Pair"]["constructible"] and not nominals["Pair"]["fields"]
        own = query(dep, "--within")
        assert by_name(own["procedures"])["choose"]["formals"][0]["ty"] == {"kind": "word"}
        own_outer = by_name(own["nominals"])["Outer"]
        assert own_outer["constructible"]
        assert [f["name"] for f in own_outer["fields"]] == ["secret", "id"]

        forbidden = directory / "forbidden.vive"
        forbidden.write_text(client.read_text().replace("ref.field field o id", "ref.field field o secret"))
        refused = run(forbidden)
        assert refused.returncode == 65 and not refused.stdout
        assert "private to its module" in refused.stderr, refused.stderr

        # Even failure in an imported private body prevents publishing a public interface.
        with dep.open("a") as stream:
            stream.write("""resource Ticket payload:word
proc abandon in t:Ticket ok - err -
  return ok
end
""")
        refused = run(client)
        assert refused.returncode == 65 and not refused.stdout
        snapshot = run(client, "--snapshot")
        assert (snapshot.returncode, snapshot.stderr, snapshot.stdout) == (65, refused.stderr, "")
        assert dict(query(client, "--sources")["sources"])[str(dep)] == dep.read_text()
        assert "'t' must be vacant" in refused.stderr, refused.stderr

        # A conditional requirement on a private generic must be expressible
        # from the client, even in a library with no method declarations.
        gateway = directory / "gateway.vive"
        gateway.write_text("""fn apply<T>(edit item:T)
  return
pub fn forward<T>(edit item:T)
  isolated invoke apply<T>(item)?
""")
        duty, = by_name(query(gateway)["procedures"])["forward"]["requirements"]
        assert (duty["kind"], duty["procedure"]) == ("selectedCall", "forward")

        malformed = directory / "malformed.vive"
        malformed.write_text("not a declaration\n")
        refused = run(malformed, "--within")
        assert refused.returncode == 65 and not refused.stdout and refused.stderr

        unavailable = directory / "unavailable.vive"
        unavailable.write_text("import missing\n")
        failure = run(unavailable)
        assert failure.returncode == 1 and not failure.stdout
        assert "missing.vive" in failure.stderr, failure.stderr

        # A diamond shares one module; its back edge reaches the entry again.
        shared = 'pub import "order-shared.vive" (shared)\n'
        imports = {"entry": 'pub import "order-left.vive" (left, shared)\npub import "order-right.vive" (right)\n',
                   "left": shared, "right": shared, "shared": 'import "order-entry.vive" (entry)\n'}
        for name, lines in imports.items():
            (directory / f"order-{name}.vive").write_text(
                f"{lines}pub proc {name} in - ok - err -\n  return ok\nend\n")
        ordered = query(directory / "order-entry.vive")["procedures"]
        assert [p["name"] for p in ordered] == ["entry", "left", "shared", "right"]
    print("Checked cursor custody, paired errors, borrowed origins, visibility and import refusal.")


if __name__ == "__main__":
    main()
