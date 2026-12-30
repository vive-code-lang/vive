"""Recover current file-local declarations and independent lowering diagnostics."""
import hashlib
import json
import os
import subprocess

from check import ROOT, run
from scoped_imports import invoke, package


def show(*args, code=0):
    result = subprocess.run([ROOT / "vive", "show", *args, "--declared", "--json"],
                            text=True, capture_output=True, timeout=30)
    assert result.returncode == code, result
    report = json.loads(result.stdout)
    assert report["checked"] is False and report["scope"] == "file-local", report
    for row in report["declarations"]:
        assert row["status"] == "unchecked", row
        assert not {"calls", "effects", "frame", "requirements", "contract", "callers"}.intersection(row), row
    return report


def islands(work):
    text = """pub domain Count = 0..=9
pub domain Index = 0..=9
pub fn consume(n:Count):Count => absent
pub fn caller(n:Count):Count => consume(n)
pub fn wrong(n:Index, fallback:Count):Count => n
pub fn healthy(n:Count):Count => n
"""
    project = package(work, "islands", text, module="packet")
    path = project / "lib.vive"
    for leaf, mismatch in [(True, True), (False, True), (True, False), (False, False)]:
        current = text if leaf else text.replace("absent", "n")
        if not mismatch:
            current = current.replace("fallback:Count):Count => n", "fallback:Count):Count => fallback")
        path.write_bytes(current.encode())
        report = show("--project", project, "--file", "lib.vive")
        errors = [(d["code"], d["line"], d["column"]) for d in report["diagnostics"]]
        expected = ([("S_NAME", 3, 34)] if leaf else []) + ([("S_TYPE", 5, 48)] if mismatch else [])
        assert errors == expected, report
        assert [d["name"] for d in report["declarations"]] == [
            "Count", "Index", "consume", "caller", "wrong", "healthy"], report
        assert report["sources"][0]["sha256"] == hashlib.sha256(current.encode()).hexdigest()
        if leaf and mismatch:
            selected = show("packet.wrong", "--project", project)
            assert selected["diagnostics"] == [report["diagnostics"][1]], selected
            row, = selected["declarations"]
            assert row["module"] == "packet" and row["body"] == "diagnostic", row
            assert row["parameters"][0] == {"name": "n", "mode": "read", "type": "Index"}, row
            assert row["success"][0]["type"] == "Count", row
            invoke(project, "signature", "--entry", "packet.wrong", error="absent")


def blocked(work):
    project = package(work, "dependent", """import unavailable
pub fn read(n:word):word => unavailable.read(n)
""", "unavailable", module="packet")
    with (project / "vive.toml").open("a") as manifest:
        manifest.write('[[module]]\nname="other"\nsources="missing"\n')
    result = show("packet.read", "--project", project)
    assert result["status"] == "blocked" and not result["incomplete"], result
    dep, = result["dependencies"]
    assert dep["name"] == "unavailable" and dep["status"] == "blocked", dep
    file, = result["sources"]
    assert file["imports"][0]["name"] == "unavailable", file
    row, = result["declarations"]
    assert row["body"] == "blocked" and row["name"] == "read", row
    assert not result["diagnostics"], result


def selection(work):
    project = package(work, "selection", "fn hidden():word => 1\n")
    with (project / "vive.toml").open("a") as manifest:
        manifest.write('[features.extra]\nsources="extra"\n')
    (project / "extra.vive").write_text("fn hidden():word => 2\n")
    first = show("hidden", "--project", project)
    assert first["status"] == "unchecked" and len(first["declarations"]) == 1, first
    both = show("hidden", "--project", project, "--feature", "extra")
    assert both["status"] == "ambiguous" and len(both["declarations"]) == 2, both
    limited = show("hidden", "--project", project, "--feature", "extra", "--limit", "1")
    assert limited["status"] == "ambiguous" and limited["truncated"], limited
    assert limited["declarations"] == both["declarations"][:1], limited
    selected = show("hidden", "--project", project, "--feature", "extra", "--file", "extra.vive")
    row, = selected["declarations"]
    assert not row["public"] and row["declaration"]["file"] == str(project / "extra.vive"), selected


def duplicates(work):
    source = work / "dup.vive"
    record = "pub record Kind fee:word=17 derive copy forget\n"
    codes = "pub codes Kind = First Second\n"
    for text, first, second in [(record + codes, "type", "codes"), (codes + record, "codes", "type")]:
        source.write_text(text + "pub variant Event = Idle | Data value:word\n")
        listing = show("--file", source)
        assert listing["status"] == "unchecked" and not listing["truncated"], listing
        assert [(d["name"], d["kind"], d["declaration"]["line"]) for d in listing["declarations"]] == [
            ("Kind", first, 1), ("Kind", second, 2), ("Event", "type", 3)], listing
        limited = show("Kind", "--file", source, "--limit", "1")
        assert limited["status"] == "ambiguous" and limited["truncated"], limited
        assert limited["declarations"] == listing["declarations"][:1], limited

    source.write_text("pub fn f(x:word):word => x\npub fn f(x:u8):u8 => x\n")
    report = show("f", "--file", source)
    assert report["status"] == "ambiguous" and not report["truncated"], report
    assert [(d["declaration"]["line"], d["parameters"][0]["type"], d["success"][0]["type"])
            for d in report["declarations"]] == [(1, "word", "word"), (2, "u8", "u8")], report
    limited = show("f", "--file", source, "--limit", "1")
    assert limited["status"] == "ambiguous" and limited["truncated"], limited
    assert limited["declarations"] == report["declarations"][:1], limited

    source.write_text("""fn f(early:u8) => early
pub fn f(late:word):word => late
pub proc raw in x:word ok = err =
  return ok
end
pub proc raw in y:u8 ok = err =
  return ok
end
fn single(value:u8) => value
""")
    listing = show("--file", source)
    first, last, left, right, single = listing["declarations"]
    assert first["result"] == "requires-inference" and "success" not in first, first
    assert first["parameters"][0]["name"] == "early" and not first["public"], first
    assert last["parameters"][0]["name"] == "late" and last["success"][0]["type"] == "word", last
    assert [d["declaration"]["line"] for d in (left, right)] == [3, 6], listing
    assert left["kind"] == right["kind"] == "physical", listing
    selected = show("single", "--file", source, "--limit", "1")
    assert selected["status"] == "unchecked" and not selected["truncated"], selected
    assert selected["declarations"] == [single] and single["body"] == "lowered-only", selected
    assert single["result"] == "requires-inference" and "success" not in single, single

    source.write_text("pub fn f(x:word):word =>\npub fn f(x:u8):u8 => x\n")
    broken = show("f", "--file", source, "--limit", "1")
    assert broken["status"] == "blocked" and broken["incomplete"] and not broken["truncated"], broken
    row, = broken["declarations"]
    assert row["declaration"]["line"] == 2 and row["parameters"][0]["type"] == "u8", row


def unfinished(work):
    source = work / "unfinished.vive"
    source.write_text("""/* pub fn ghost():word => 0 */
signature Pair(a b:word)
pub fn first(
  ..Pair
):word => a
pub fn missing():word =>
fn after():word => 3
""")
    report = show("--file", source)
    assert report["incomplete"] and report["status"] == "blocked", report
    assert report["diagnostics"][0]["code"] == "S_SYNTAX", report
    assert report["diagnostics"][0]["line"] == 6, report
    pair, first, after = report["declarations"]
    assert pair["kind"] == "signature" and pair["name"] == "Pair", pair
    assert first["name"] == "first" and [p["name"] for p in first["parameters"]] == ["a", "b"], first
    assert after["name"] == "after" and after["declaration"]["line"] == 7, after
    assert not show("missing", "--file", source, code=1)["declarations"]
    source.write_text("fn small():word => 1\nfn large():word => 2\n")
    limited = show("--file", source, "--limit", "1")
    assert limited["truncated"] and [d["name"] for d in limited["declarations"]] == ["small"], limited
    assert show("ghost", "--file", source, code=1)["status"] == "not-found"


def bounded_inputs(work):
    source = work / "oversize.vive"
    with source.open("wb") as stream:
        stream.truncate((8 << 20) + 1)
    pipe = work / "waiting.vive"
    os.mkfifo(pipe)
    for path, reason in [(source, "input bytes"), (pipe, "regular file")]:
        report = show("--file", path)
        assert report["status"] == "blocked" and report["incomplete"], report
        assert not report["sources"] and not report["declarations"], report
        error, = report["diagnostics"]
        assert error["file"] == str(path) and reason in error["message"], error


if __name__ == "__main__":
    run(islands, blocked, selection, duplicates, unfinished, bounded_inputs)
