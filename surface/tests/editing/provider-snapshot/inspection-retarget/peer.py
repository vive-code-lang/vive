from pathlib import Path
from unittest.mock import patch
import json
import os
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
tree = Path(os.environ.get("VIVE_TREE", here / "tree")).resolve()
sys.path.insert(0, str(tree))
from surface.compiler.modules import Graph
from surface.tools import edit, provider_snapshot, resource_edit

lake = os.environ.get("LAKE") or shutil.which("lake") or "/tmp/colang-toolchain/lean-4.19.0-linux/bin/lake"
fixtures = tree / "surface/tests/editing/provider-snapshot/fixtures"
rows = []
profile = sys.argv[1] if len(sys.argv) > 1 else "stock"

def run_case(name, when, change):
    root = here / ("cases-" + profile) / name
    shutil.copytree(fixtures, root)
    provider = root / "provider.vive"
    source = root / "client.vive"
    original = source.read_bytes()
    mode = source.stat().st_mode
    leaf = root / "number.vive"
    left, right = root / "number-a.vive", root / "number-b.vive"
    left.write_bytes(leaf.read_bytes())
    right.write_bytes(left.read_bytes())
    (root / "middle.vive").write_text("import number-route.vive\n")
    route = root / "number-route.vive"
    route.symlink_to(left.name)
    provider.write_text(provider.read_text().replace("import number.vive", "import middle.vive"))
    baseline = provider_snapshot.capture(provider, lake=lake)
    inspect = lambda: resource_edit.inspect(source, "choose", provider, lake=lake)
    before = inspect()
    apply = lambda: resource_edit.apply(source, "choose", before["revision"],
                                       "{ return Seed(3); }", provider, lake=lake)
    def observe():
        result = subprocess.check_output([tree / "core/.lake/build/bin/vive", "run", provider, "observe"], text=True)
        return json.loads(result)["result"]
    def mutate():
        if change == "equal-target":
            route.unlink()
            route.symlink_to(right.name)
        elif change == "body":
            previous = left.stat()
            left.write_bytes(left.read_bytes().replace(b"set value 7", b"set value 8"))
            os.utime(left, ns=(previous.st_atime_ns, previous.st_mtime_ns))
    observed = {}
    if when == "control":
        applied = apply()
        assert applied["revision"] == inspect()["revision"]
        assert source.read_bytes() == original.replace(b"{ return seed; }", b"{ return Seed(3); }")
        try:
            apply()
        except edit.EditError as e:
            assert e.code == "E_STALE"
        else:
            raise AssertionError("stale edit reapplied")
        observed["outcome"] = "applied exactly once"
    elif when == "inspection":
        check = Graph.check
        def changed_after_check(*args, **kwargs):
            result = check(*args, **kwargs)
            mutate()
            return result
        with patch.object(Graph, "check", changed_after_check):
            try:
                raced = inspect()
            except edit.EditError as e:
                observed["inspection"] = e.code
            else:
                observed["inspection"] = "returned previous revision" if raced["revision"] == before["revision"] else "new revision"
        now = inspect()
        assert now["revision"] != before["revision"]
        try:
            apply()
        except edit.EditError as e:
            assert e.code == "E_STALE"
        else:
            raise AssertionError("stale inspection authorized a write")
        observed["outcome"] = "old token refused"
    else:
        original_publish = edit.publish
        def staged(path, data, info, verify):
            if when == "staged":
                mutate()
            return original_publish(path, data, info, verify)
        if when == "before":
            mutate()
        with patch.object(edit, "publish", staged):
            try:
                apply()
            except edit.EditError as e:
                assert e.code == "E_STALE", (name, e)
                observed["outcome"] = e.code
                observed["reason"] = str(e)
            else:
                raise AssertionError("stale write accepted")
    current = provider_snapshot.capture(provider, lake=lake)
    assert baseline.interface == current.interface
    if when != "control":
        assert baseline.revision != current.revision and source.read_bytes() == original
    assert source.stat().st_mode == mode
    observed.update(case=name, graph_size=len(baseline.sources), interface_equal=True,
                    old_leaf_still_exists=left.exists(), value=observe(), original_root=source.read_bytes()==original)
    print(json.dumps(observed), flush=True)
    rows.append(observed)

cases = [("control","control","none"), ("physical-same-mtime","before","body"),
             ("transitive-equal-target","before","equal-target"),
             ("staged-body","staged","body"), ("staged-retarget","staged","equal-target"),
             ("inspection-retarget","inspection","equal-target")]
if profile == "repair":
    cases = [cases[0], cases[-1]]
for spec in cases:
    run_case(*spec)
if profile == "repair":
    assert rows[-1]["inspection"] == "E_STALE"
(here/("outcomes-" + profile + ".json")).write_text(json.dumps(rows, indent=2)+"\n")
