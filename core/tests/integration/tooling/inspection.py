"""Query admitted frames and proof boundaries on real library calls."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[3]
VIVE = CORE / ".lake/build/bin/vive"


def query(*args):
    env = {**os.environ, "LEAN_ABORT_ON_PANIC": "1"}
    return json.loads(subprocess.check_output([VIVE, *args], cwd=CORE, env=env))


def inspect(file, procedure, statement, *trials):
    line = next(i for i, row in enumerate((CORE / file).read_text().splitlines(), 1)
                if row.strip() == statement)
    return query("inspect", file, procedure, f"line:{line}",
                 *(arg for trial in trials for arg in ("--try", trial)))


def package_selectors(root):
    manifest = '[package]\nlanguage = "1"\nname = "checks"\nversion = "1"\n'
    for module in ("first", "second"):
        manifest += f'[[module]]\nname = "{module}"\nsources = ["{module}.vive"]\n'
        (root / f"{module}.vive").write_text(
            "pub domain Num = 0..9\n"
            "fn adjust(n:Num):Num => n\n"
            f"pub fn {module}_call(n:Num):Num => adjust(n)\n")
    manifest += '[[module]]\nname = "steps"\ninterface = "api.vive"\nsources = ["body.vive"]\n'
    family = "static for k in [1 2]\n"
    (root / "api.vive").write_text(family + "  pub fn step{k}(x:word) -> y:word\n")
    (root / "body.vive").write_text(family + "  implements step{k} in n{k} out?\n"
                                    "    add out n{k} {k}\n    return ok\n  end\n")
    (root / "vive.toml").write_text(manifest)
    for name in ("steps.step1", "steps.step2"):
        row, = query("coverage", root, name)["exports"]
        assert row["location"].endswith("body.vive:2"), row
        assert row["proofs"]["sourceEvaluation"]["status"] == "proved", row
    result = subprocess.run([VIVE, "coverage", root, "adjust"], text=True, capture_output=True)
    assert result.returncode == 1 and "ambiguous" in result.stderr, result
    for file in ("first.vive", "second.vive"):
        selector = file + "::adjust"
        assert selector in result.stderr, result
        row, = query("coverage", root, selector)["exports"]
        assert row["location"].endswith(file + ":2"), row
        assert query("coverage", root, row["procedure"])["exports"] == [row]
    assert query("coverage", root, "first_call") == query("coverage", root, "first.first_call")

    sync = (CORE / "std/sync.vive").read_text()
    (root / "first.vive").write_text(sync)
    (root / "second.vive").write_text(sync.replace("guard stopped == 0", "guard stopped != 0"))
    for name, status in (("first.cancel_check", "conditional"), ("second.cancel_check", "unsupported")):
        row, = query("coverage", root, name)["exports"]
        for key in ("libraryProtocols", "renderedAtomics"):
            assert row["proofs"][key]["status"] == status, (name, key)


def sibling_layout(root):
    root.mkdir()
    (root / "vive.toml").write_text('[package]\nlanguage = "1"\nname = "layout"\nversion = "1"\nsources = ["read.vive"]\n')
    (root / "row.vive").write_text(
        "pub opaque record Row open in read.vive value:word\n"
        "fn Row_value(item:&Row):word => item.value -% 1\n"
        "pub fragment Load(place dst, place item)\n  dst = item.value()\n")
    client = root / "read.vive"
    client.write_text(
        "import row (Row)\nfamily Readers\n  fn Row_value(item:&Row):word => item.value +% 1\n"
        "instantiate Readers\npub fn twice(item:&Row):word\n"
        "  let n:word\n  expand row.Load(n, item)\n  return Row_value(item) +% n\n")
    for source in (client, root):
        row, = query("coverage", source, "twice")["exports"]
        for claim in ("sourceProgram", "sourceEvaluation"):
            assert row["proofs"][claim]["status"] == "proved", row["proofs"][claim]


def policy_loan(path):
    default = """places: word
pub policy fn digest<T>(key:T) -> result
  result = 1
"""
    binding = """fn reject(key:word) -> result
  guard key > 2
  result = 7
bind digest<word> reject
"""
    caller = """pub fn go(val value, seed) -> result
  let peer:ref<word>
  ref.local peer value
  if try invoke digest(seed, result)
    return
  ref.word result peer
"""
    for override, expected in (("", 1), (binding, 4)):
        path.write_text(default + override + caller)
        assert query("run", path, "go", "4", "2")["result"] == expected
        row, = query("coverage", path, "go")["exports"]
        assert row["proofs"]["sourceProgram"]["status"] == "proved", row


def provider_clients():
    protocol = "bench/resource/owned-read/client.vive"
    fields = "tests/integration/checked_optimizer/members.vive"
    for source, entry in ((protocol, "finish"), (protocol, "retire"), (fields, "inspect"),
                          ("std/hash_set.vive", "set_insert")):
        row, = query("coverage", source, entry)["exports"]
        for key in ("selectedLink", "sourceProgram", "sourceContract", "sourceOwnership"):
            assert row["proofs"][key]["status"] == "proved", row["proofs"][key]

    for source, entry in (("std/utf8_view.vive", "utf8_string_remove"),
                          ("tests/integration/compatibility/1.0/parity.vive", "even"),
                          ("tests/integration/packages/ambient/client.vive", "flushed_products")):
        row, = query("coverage", source, entry)["exports"]
        assert row["proofs"]["sourceFramed"]["status"] == "proved", row["proofs"]["sourceFramed"]

    saved, = query("coverage", "tests/integration/linked_calls/banks.vive", "main")["exports"]
    for key in ("nativeTransfers", "selectedExecution"):
        assert saved["proofs"][key]["status"] == "proved", saved["proofs"][key]
    assert saved["proofs"]["serviceWorker"]["targetProfiles"] == 18, saved["proofs"]["serviceWorker"]

    for source, name, claim in (("bench/native/allocation-edges.vive", "probe", "renderedRelease"),
                                ("bench/slice-edit/exception.vive", "fault_case", "renderedRelease"),
                                ("tests/integration/objects/ordered_fields.vive", "ordered_fields", "renderedRelease"),
                                ("tests/integration/allocators/rows.vive", "indexed_rows", "renderedExchanges"),
                                ("tests/integration/host_text/results.vive", "lookup", "renderedDestruction")):
        row, = query("coverage", source, name)["exports"]
        assert row["proofs"][claim]["status"] == "proved", row["proofs"][claim]

    for name in ("update", "release_batch"):
        row, = query("coverage", "tests/integration/tooling/edits.vive", name)["exports"]
        for key in ("sourceOwnership", "nativeTransfers", "renderedRelease", "renderedDestruction"):
            assert row["proofs"][key]["status"] == "proved", row["proofs"][key]

    with tempfile.TemporaryDirectory() as tmp:
        client, provider = (Path(tmp) / f"{n}.vive" for n in ("client", "provider"))
        client.write_text("import provider (load_byte)\n"
                          "pub fn read(edit input:mutbytes, i:word) -> value:word ! value\n"
                          "  invoke load_byte(input, i, value)?\n")
        body = ("proc load_byte in input:mutbytes val index:word result?:word ok = result err = result\n"
                "  bytes.load result input index else rejected\n  return ok\n"
                "rejected:\n  set result 11\n  return err\nend\n")
        provider.write_text("pub " + body)
        args = ("coverage", client, "read")
        row, = query(*args)["exports"]
        proofs = row["proofs"]
        assert proofs["sourceProgram"]["workers"]["physical"] == ["load_byte"], proofs["sourceProgram"]
        assert proofs["renderedViews"]["status"] == "proved", proofs["renderedViews"]
        provider.write_text(body)
        refused = subprocess.run([VIVE, *args], cwd=CORE, capture_output=True, text=True)
        assert refused.returncode == 1 and "does not export 'load_byte'" in refused.stderr, refused


def protocol_scope(path):
    path.write_text("import std.channel, std.publication\n"
                    "namespace state\n"
                    "  pub proc keep(@tx, @pub:root) ok(@tx, @pub:root) err(@tx, @pub:root)\n"
                    "    return\n")
    entry, = query("coverage", path, "state_keep")["exports"]
    proof = entry["proofs"]["sourceProgram"]
    assert proof["status"] == "proved", proof


def library_protocols():
    for source, name in (("std/tests/sync/tasks.vive", "grouped"),
                         ("bench/concurrency/destinations/group.vive", "group")):
        entry, = query("coverage", CORE / source, name)["exports"]
        proof = entry["proofs"]["libraryProtocols"]
        assert proof["status"] == "conditional", proof["firstUnsupported"]
        assert {name, "task_group"} <= {row["sourceName"] for row in proof["instances"]}

    # A worker that executes a different number of rounds still uses task_group.
    group = CORE / "bench/concurrency/destinations/group.vive"
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / group.name
        path.write_text(group.read_text().replace("repeat rounds", "repeat (rounds +% 1)"))
        entry, = query("coverage", path, "group")["exports"]
        instances = {row["sourceName"] for row in entry["proofs"]["libraryProtocols"]["instances"]}
        assert "task_group" in instances and "group" not in instances

    jobs = CORE / "examples/resource/read-jobs.vive"
    entry, = query("coverage", jobs, "read_jobs")["exports"]
    proof = entry["proofs"]["libraryProtocols"]
    assert proof["status"] == "conditional"
    instances = {body["sourceName"]: body["targets"] for body in proof["instances"]}
    assert instances["read_jobs"] == ["vw_start", "vw_cancel", "vw_join"]
    assert instances["read_cancel"] == ["vw_cancel"]
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / jobs.name
        (path.parent / "pending-read.vive").write_text(jobs.with_name("pending-read.vive").read_text())
        path.write_text(jobs.read_text().replace("set kind saved_kind\n  set value saved_value",
                                                 "set kind saved_value\n  set value saved_kind"))
        entry, = query("coverage", path, "read_jobs")["exports"]
        proof = entry["proofs"]["libraryProtocols"]
        assert proof["status"] == "unsupported"
        assert proof["firstUnsupported"]["sourceName"] == "read_jobs"

        root = Path(tmp)
        (root / "vive.toml").write_text('[package]\nlanguage = "1"\nname = "checks"\nversion = "1"\n'
                                        '[[module]]\nname = "client"\nsources = ["body.vive"]\n'
                                        '[dependencies]\nstd = {modules = ["tasks", "sync", "slice", "slice_iter"]}\n')
        source = root / "body.vive"
        source.write_bytes((CORE / "std/tests/sync/tasks.vive").read_bytes())
        for name, method in (("client.grouped", "tasks.task_group"), ("client.pair", "tasks.task_pair")):
            entry, = query("coverage", root, name)["exports"]
            proof = entry["proofs"]["libraryProtocols"]
            assert proof["status"] == "conditional", proof
            targets = {row["sourceName"]: row["targets"] for row in proof["instances"]}
            assert method in targets and method in targets[name], targets
        source.write_bytes(Path(__file__).with_name("slices.vive").read_bytes())
        entry, = query("coverage", root, "client.skip")["exports"]
        assert entry["proofs"]["librarySemantics"]["operation"] == "slice.iter_nth_back"
        entry, = query("coverage", root, "client.ignore_skip")["exports"]
        assert "librarySemantics" not in entry["proofs"]


def forward_inputs():
    explicit, = inspect("std/crc32.vive", "crc32_ieee_update", "crc32_ieee_update_portable(..)",
                        "crc32_ieee_update_portable(src, edit crc)")["trials"]
    assert explicit["admitted"] and explicit["sameBody"], explicit
    path = Path(__file__).with_name("forward.vive")
    call = query("inspect", path, "copy", "line:12", "--shorten")
    edit = call["shorter"]
    assert call["source"][edit["start"]:edit["stop"]] == "src.first, src.second"
    assert edit["text"] == "..src" and edit["trial"]["line"].strip() == "dst.set(..src, 1)"
    assert edit["trial"]["sameBody"]
    assert edit["trial"]["calls"] == [s["call"] for s in call["sites"] if s["call"]]
    # The same call can continue or leave the match early. A policy can
    # also change while the two executable instructions remain identical.
    match = "tests/integration/source_forms/match_calls.vive"
    early, = inspect(match, "visit", "1 => tick(edit count)", "1 => return tick(edit count)")["trials"]
    assert early["admitted"] and not early["sameBody"] and "return" in early["difference"]
    policy, = inspect(match, "caller", "visit(edit early, 0)", "isolated invoke visit(edit early, 0)?")["trials"]
    assert policy["admitted"] and not policy["sameBody"] and policy["calls"][0]["requiresIsolation"]
    # Forwarding samples the same word. An explicit field loan keeps its original place.
    copy = query("inspect", path, "copy", "line:13", "--shorten", "--try", "return joined(&src.first, src.second)")
    assert copy["shorter"]["trial"]["line"].strip() == "return joined(..src)"
    assert copy["shorter"]["trial"]["sameBody"]
    loan, = copy["trials"]
    assert loan["admitted"] and not loan["sameBody"]
    for name in ("copy", "sampled_word", "sampled_float", "shared_first"):
        entry, = query("coverage", path, name)["exports"]
        proof = entry["proofs"]["sourceFramed"]
        assert proof["status"] == "proved", proof["firstUnsupported"]
    assert query("run", path, "sampled_word", "3")["result"] == 7
    assert query("run", path, "sampled_float", "bits:0xff812345")["result"] == 0x80000000
    read = query("inspect", path, "length", "line:23", "--shorten")
    assert read["shorter"]["trial"]["line"].strip() == "size = row.count"
    fill = query("inspect", path, "reset", "line:25", "--shorten")
    assert fill["shorter"]["trial"]["line"].strip() == "dst.set(src[i], ..11)"
    for line, spelling in [(27, "first second := ..src"), (29, "return ..7, 9")]:
        result = query("inspect", path, "snapshot", f"line:{line}", "--shorten")
        assert result["shorter"]["trial"]["line"].strip() == spelling
    # Inferring a byte for n changes the addition at 255.
    first = query("inspect", path, "length", "line:20", "--shorten", "--try", "n := row.count")
    trial, = first["trials"]
    assert trial["admitted"] and not trial["sameBody"] and "shorter" not in first
    inline = query("inspect", path, "pass", "line:31", "--shorten")
    edit = inline["shorter"]
    assert inline["source"][edit["start"]:edit["stop"]] == "first, second"
    assert edit["trial"]["line"].endswith("=> joined(..)")
    # A procedure-local destination can retain the widening in a single-field copy.
    copied = query("inspect", path, "count_next", "line:38", "--shorten")
    assert copied["shorter"]["trial"]["line"].strip() == "count = ..row"


def template_trial(root):
    (root / "prices.vive").write_text("""codes Price = Fee3=31 Fee5=41
codes Items columns low high:u8
  Sale 3 5
fragment Select(place dst,syntax item,syntax field)
  dst = word(Price::Fee{({item}.{field})})
pub fragment Quote(place dst,syntax picked)
  expand Select(dst,Items::Sale,picked)
""")
    app = root / "quote.vive"
    source = "import prices (Quote)\npub fn main() -> dst:word\n  dst = 0\n"
    app.write_text(source)
    edit = "expand Quote(dst,low)"
    trial, = inspect(app, "main", "dst = 0", edit)["trials"]
    saved = root / "original.vir"
    subprocess.run([VIVE, "opt", "repro", app, "main", "--out", saved], cwd=CORE, capture_output=True, check=True)
    image = json.loads(saved.read_text())
    entry = next(m for m in image["modules"] if Path(m["origin"]).name == app.name)
    entry["lines"] = source.replace("dst = 0", edit).splitlines()
    saved.write_text(json.dumps(image))
    new = root / "quoted.vir"
    refresh = subprocess.run([VIVE, "opt", "refresh", saved, "--out", new], cwd=CORE, capture_output=True, text=True)
    assert trial["admitted"] == (refresh.returncode == 0), (trial, refresh.stderr)
    if trial["admitted"]:
        assert query("opt", "replay", new, "--emit", "reference")["result"] == 31
    else:
        assert "current public report" in refresh.stderr and not new.exists(), refresh.stderr
    app.write_text(source.replace("dst = 0", edit))
    run = subprocess.run([VIVE, "run", app], cwd=CORE, capture_output=True, text=True)
    assert trial["admitted"] == (run.returncode == 0), (trial, run.stderr)
    if trial["admitted"]:
        assert json.loads(run.stdout)["result"] == 31
    else:
        assert trial["reason"] == run.stderr.strip()
        assert "current public report" in trial["reason"]


def commented_call(root):
    path = root / "comments.vive"
    path.write_text("""fn joined(first second:word):word => first + second
pub/* é */fn pass(
  first second:word
):word
  /* α
pub fn hidden
*/return/* 中 */joined(first, second) // units
""")
    result = query("inspect", path, "pass", "line:7", "--shorten")
    edit = result["shorter"]
    assert result["source"][edit["start"]:edit["stop"]] == "first, second"
    assert edit["trial"]["line"] == "*/return/* 中 */joined(..) // units"


def dormant_permissions(path):
    source = """record Policy derive copy forget
record Plain derive copy forget
opaque record Marker dispose via cleanup item:word
fn cleanup(x:word)
  return
fn store<Q>():word
  using cells := slots.init<Q>(1)
  return 5
fn idle<Q>():word => 9
method pick<R,Q>(out?:word) ok = out err =
bind pick<Policy,_> store
bind pick<Plain,_> idle
fn relay<R>():word => pick<R,Marker>()
pub proc caller in out?:word ok out err -
  set out 1
  return ok
dormant:
  call relay<Plain> out ?
  return ok
guarded:
  call.isolated relay<Plain> out ?
  return ok
storing:
  call relay<Policy> out ?
  return ok
unbound:
  call relay<word> out ?
  return ok
end
pub fn pending<R>():word => relay<R>()
pub fn fixed<R>():word => relay<Plain>()
"""

    def check(name, statement, expected, may_fault=...):
        point = inspect(path, name, statement)
        site, = [s for s in point["sites"] if s["call"]]
        if name == "caller":
            assert not site["reachable"], site
        effects = site["call"]["effects"]
        assert effects["workerSafe"] is expected and effects["isolated"] is expected, (statement, effects)
        if may_fault is not ...:
            assert effects["mayFault"] is may_fault, (statement, effects)

    def concrete_calls():
        check("caller", "call relay<Plain> out ?", True)
        check("caller", "call relay<Policy> out ?", False)
        check("caller", "call.isolated relay<Plain> out ?", True)

    path.write_text(source)
    concrete_calls()
    check("caller", "call relay<word> out ?", None)
    check("pending", "pub fn pending<R>():word => relay<R>()", None)
    check("fixed", "pub fn fixed<R>():word => relay<Plain>()", None)
    # Unrelated executable calls must not decide a dormant site's permissions.
    path.write_text(source + "pub fn keep():word => relay<Plain>() +% relay<Policy>()\n")
    concrete_calls()
    faulting = source.replace("  using cells := slots.init<Q>(1)\n  return 5", "  return trip()")
    faulting += "proc trip in out?:word ok out err -\n  fault\nend\n"
    for keep in ("", "pub fn keep():word => relay<Policy>()\n"):
        path.write_text(faulting + keep)
        check("caller", "call relay<Policy> out ?", False, True)
        check("caller", "call relay<Plain> out ?", True, False)
        check("caller", "call relay<word> out ?", None, None)

    branch = """fn choose<A,B>(n:word):word
  if n == 0 return pick<A,Marker>()
  return pick<B,Marker>()
"""
    for a, b, expected, fault in (("word", "Policy", False, True), ("Policy", "word", False, True),
                                  ("Plain", "word", None, None), ("word", "Plain", None, None)):
        call = f"call choose<{a},{b}> n out ?"
        path.write_text(faulting.replace("pub proc caller in out?", branch + "pub proc caller in n:word out?")
                        .replace("set out 1", "set out 1\n  drop n").replace("call relay<word> out ?", call))
        check("caller", call, expected, fault)


def scalar_inputs(path):
    def check(caller, line, shared, rejected, roles):
        report = inspect(path, caller, line, shared, rejected)
        original, = [s["call"] for s in report["sites"] if s.get("call")]
        yes, no = report["trials"]
        assert yes["admitted"] and not no["admitted"], report
        for call in (original, yes["calls"][0]):
            assert [b["scalarReadOnly"] for b in call["bindings"]] == roles, call
        return original

    path.write_text("""fn selected(edit a b c:word)
  let hold:word
  move c hold
  move hold c
method apply<T>(a b c:T) ok = err =
bind apply<word> selected
fn relay<T>(edit a b c:T)
  invoke apply<T>(b,c,a)?
fn forward<U>(edit a b c:word)
  invoke relay<word>(a,b,c)?
record Policy
method route<P,U>(a b c:word) ok = err =
bind route<Policy,_> forward
pub fn observe<U>(edit x y z:word)
  invoke route<Policy,U>(x,y,z)?
""")
    route = "invoke route<Policy,U>(x,y,z)?"
    call = check("observe", route, "invoke relay<word>(y,x,x)?", "invoke relay<word>(x,x,y)?", [False, True, True])
    assert call["implementation"] == dict(procedure="forward", types=["U"])
    path.write_text(path.read_text() + "bind route<Policy,word> selected\n")
    pending = inspect(path, "observe", route)
    call, = [s["call"] for s in pending["sites"] if s["call"]]
    assert call["implementation"] is None

    # Equal type arguments exclude the writer even across a helper.
    path.write_text("""fn keep<T,A,B>(edit a b:T)
  return
fn write(edit a b:word)
  a = 19
bind keep<word,i16,u32> write
fn relay<A,B>(edit a b:word)
  invoke keep<word,A,B>(a,b)?
pub fn via<V,W>(edit x y:word)
  invoke relay<V,V>(x,y)?
""")
    check("via", "invoke relay<V,V>(x,y)?",
          "invoke relay<V,V>(x,x)?", "invoke relay<V,W>(x,x)?", [True, True])

    # Unreachable calls still forward the first two protected scalars.
    # A missing implementation for the third place is independent.
    path.write_text("""method absent<T>(c:T) ok = err =
proc other<T>(c:T) ok = err =
  call absent<T> c ?
  return ok
end
proc leaf<T>(c:T) ok = err =
  return ok
end
proc pair<T>(a b:T, read c:T) ok = err =
  return ok
unused:
  call leaf<T> c ?
  return ok
end
proc route<T>(a b c:T) ok = err =
  return ok
unused:
  call pair<T> a b c ?
  call other<T> c ?
  return ok
end
pub proc via(x y z:word) ok = err =
  call route<word> x y z ?
  return ok
end
""")
    check("via", "call route<word> x y z ?",
          "call route<word> x x z ?", "call route<word> x y y ?", [True, True, False])

    # An unbound method handling the third input leaves the first two alone.
    path.write_text("""record Policy
method absent<T>(c:T) ok = err =
method route<P,T,U>(a b c:word) ok = err =
proc worker<T,U>(a b c:word) ok = err =
  call absent<word> c ?
  return ok
end
bind route<Policy,_,_> worker
pub proc via<V>(x y z:word) ok = err =
  call route<Policy,word,V> x y z ?
  return ok
end
""")
    check("via", "call route<Policy,word,V> x y z ?",
          "call route<Policy,word,V> x x z ?", "call route<Policy,word,V> x y y ?", [True, True, False])


def qualified_inputs(root):
    path = root / "bounds.vive"
    path.write_text("""signature Ends(val low:word, high:word)
record Window low high:word derive copy forget
record Request bounds:Window derive copy forget
fn width(..bounds:Ends) -> result:word => bounds.high - bounds.low
pub fn scoped(..bounds:Ends):word => width(bounds.low, bounds.high)
pub fn stored(n:word):word
  row := Request(Window(2, n))
  invoke width(3, 3, result: end)?
  view := &row.bounds.low
  invoke width(row.bounds.low, row.bounds.high, size)?
  start:word := view
  return width(row.bounds.low, row.bounds.high) +% end +% size +% start
""")
    assert query("run", path, "stored", "7")["result"] == 12
    proof = query("coverage", path, "stored")["exports"][0]["proofs"]["sourceFramed"]
    assert proof["status"] == "proved", proof["firstUnsupported"]
    names = ["bounds.low", "bounds.high"]
    for entry, line, text in [("scoped", 5, ".."), ("stored", 8, "..3"),
                              ("stored", 10, "..row"), ("stored", 12, "..row")]:
        edit = query("inspect", path, entry, f"line:{line}", "--shorten")["shorter"]
        assert edit["text"] == text and edit["trial"]["sameBody"]
        call, = edit["trial"]["calls"]
        assert [slot["formal"] for slot in call["bindings"][:2]] == names
    slots = query("inspect", path, "width", "0")["sites"][0]["slots"]
    assert [slot["sourceName"] for slot in slots[:2]] == names


def compact_bindings(root):
    path = root / "plus.vive"

    def expect(entry, line, spelling):
        edit = query("inspect", path, entry, f"line:{line}", "--shorten")["shorter"]
        assert edit["trial"]["sameBody"] and edit["trial"]["line"].strip() == spelling

    path.write_text("""places: word
record Row count:u8 derive copy forget
fn plus(row:Row, offset:word, scale:word=31, fee:word=1) -> size
  count:word := row.count
  extra:word := offset
  extra = extra +% 1
  count += 1
  extra = extra *% scale + offset
  return count + extra + fee
fn inline(row:Row, offset fee:word) => plus(row, offset)
fn step(edit n:range<0,99,u8>)
  n -= 1
fn accumulate(n:word):word
  x := 0
  for i in 0..n
    x = x + i
  if n > 3 then x = x - 1
  return x
""")
    assert "shorter" not in query("inspect", path, "plus", "line:4", "--shorten")
    expect("plus", 5, "extra := offset")
    expect("plus", 6, "extra +%= 1")
    expect("plus", 7, "count++")
    expect("inline", 10, "fn inline(row:Row, offset fee:word) => plus(..)")
    assert "shorter" not in query("inspect", path, "plus", "line:8", "--shorten")
    expect("step", 12, "n--")
    expect("accumulate", 16, "x += i")
    expect("accumulate", 17, "if n > 3 then x--")


def conditional_values(root):
    path = root / "sizes.vive"
    path.write_text("""import std.owned_vector (Vector, vector_len)
pub fn size(xs:&Vector<word>, empty:bool):word
  if !try invoke vector_len(xs, n) return 0
  x := if empty then 0 else n
  return x
pub fn first(src:bytes):word
  x := if src.len == 0 then 7 else word(src[0])
  return x
pub fn folded(a:word, pick:bool):word
  x := a
  r := &x
  val := if pick then x else a
  return val +% r
""")
    for name in ("size", "first", "folded"):
        row, = query("coverage", path, name)["exports"]
        extra = ("optimizedGraph", "selectedExecution") if name == "folded" else ()
        for key in ("sourceFramed", "sourceEvaluation", *extra):
            assert row["proofs"][key]["status"] == "proved", row["proofs"][key]


def provider_reads():
    exports = query("coverage", "tests/integration/linked_calls/provider-reads.vive")["exports"]
    status = {row["procedure"]: row["proofs"]["optimizedGraph"]["status"] for row in exports}
    assert all(status[n] == "proved" for n in ("required", "observed", "identity", "transferred")), status
    assert status["optional"] == "conditional", status


def callable_bounds():
    for case in ("bounds-only", "effects", "join"):
        row, = query("coverage", f"bench/optimizer/reach-memory/{case}.vive", "probe")["exports"]
        graph = row["proofs"]["optimizedGraph"]
        selected = row["proofs"]["selectedExecution"]
        assert graph["status"] == "proved" and graph["semantics"] == "serial", graph
        assert selected["status"] == "proved" and selected["sourceCallable"] and selected["targetCallable"], selected


def fixed_returns(path):
    # Equal exit rows let the caller map either one to success. When
    # only success supplies x, the second edge is unreachable.
    for refusal in ("x", "-"):
        path.write_text(f"""proc leaf in x?:word ok x err {refusal}
  set x 1
  return ok
end
pub proc run in x?:word ok x err -
  call leaf x -> done done
  done:
  return ok
end
""")
        row, = query("coverage", path, "run")["exports"]
        assert row["proofs"]["scheduler"]["status"] == "proved", row


def local_word_decisions(path):
    path.write_text("""proc choose in x:word ok x err x
  locals flag:word
  set flag x
  and flag flag 1
  eq flag 0 -> even odd
  even:
  set x 4
  return ok
  odd:
  set x 9
  return ok
end
pub proc run in x:word y:word ok x y err x y !{spawn}
  call choose x -> twice twice
  twice:
  fork choose choose x -> done done
  done:
  return ok
end
pub proc publish in x:word ok x err x
  locals flag:word
  shr flag x 7
  and x flag 15
  return ok
end
pub variant Answer = Empty | Ready value:word
proc keep in y:Answer ok y err y
  return ok
end
pub proc prefix in x:word y:Answer ok x y err x y
  call choose x -> done done
  done:
  return ok
end
pub proc split in x:word y:Answer ok x y err x y !{spawn}
  fork choose keep x -> done done
  done:
  return ok
end
fn ready(edit n:word):Answer => Ready(n)
pub fn via(edit n:word):Answer
  if (n & 1) == 0 return ready(edit n)
  return Ready(11)
pub fn again(edit n:word) -> result:Answer
  if (n & 1) == 0
    invoke ready(n, result) -> received, missing
    received:
    n +%= 1
    return
  missing:
  return Ready(20)
""")
    for name in ("run", "prefix", "split", "via", "again", "publish"):
        status = "unsupported" if name == "publish" else "proved"
        row, = query("coverage", path, name)["exports"]
        assert row["proofs"]["scheduler"]["status"] == status, row


def check():
    provider_reads()
    callable_bounds()
    with tempfile.TemporaryDirectory() as directory:
        package_selectors(Path(directory))
        sibling_layout(Path(directory) / "layout")
        policy_loan(Path(directory) / "fallback.vive")
        protocol_scope(Path(directory) / "grants.vive")
        compact_bindings(Path(directory))
        commented_call(Path(directory))
        template_trial(Path(directory))
        dormant_permissions(Path(directory) / "permissions.vive")
        scalar_inputs(Path(directory) / "scalar.vive")
        qualified_inputs(Path(directory))
        conditional_values(Path(directory))
        fixed_returns(Path(directory) / "returns.vive")
        local_word_decisions(Path(directory) / "local-words.vive")
    # Both files instantiate DequeScope. Only the root's private wrap is visible.
    file = "std/owned_deque.vive"
    wrap, = query("coverage", file, "deque_wrap")["exports"]
    assert query("inspect", file, "deque_wrap", "0")["procedure"] == wrap["procedure"]
    assert query("coverage", file, wrap["procedure"])["exports"] == [wrap]
    assert query("coverage", "std.owned_deque", "deque_wrap", "--waits") == query("coverage", file, "deque_wrap", "--waits")
    split = query("coverage", "spec/examples/utf8-split-outlives-pattern.vive", "main", "--waits")
    assert split["status"] == "proved", split
    chunks, = query("coverage", "bench/slice-chunks/mutable/measure.vive", "chunk_words")["exports"]
    assert chunks["proofs"]["selectedExecution"]["status"] == "proved", chunks["proofs"]["optimizedGraph"]
    bitmap, = query("coverage", "tests/integration/integers/kernels.vive", "shared_seat")["exports"]
    assert bitmap["proofs"]["nativeTransfers"]["status"] == "proved", bitmap["proofs"]["nativeTransfers"]
    scalar = query("coverage", "tests/integration/typed_lanes/maps.vive",
                   "payload_width", "--without", "loop-lowering")
    row, = scalar["exports"]
    assert scalar["symbol"] == "vive_entry" and scalar["without"] == ["loop-lowering"], scalar
    view = row["proofs"]["renderedViews"]
    assert view["status"] == "proved" and view["counts"]["workers"] == 2, view
    assert row["proofs"]["renderedExport"]["status"] == "proved"
    for file, name in (("std/byte_copy.vive", "byte_copy"), ("bench/optimizer/strip-loops/prefix.vive", "observe"),
                       ("std.bit_writer", "bits_write"), ("std.ascii_prefix", "ascii_prefix")):
        row, = query("coverage", file, name)["exports"]
        assert row["proofs"].get("renderedExport", {}).get("status") == "proved", row["proofs"]["renderedViews"]

    groups = (package_entries, typed_services, stranded_join, transaction_service, scoped_frames, joined_workers,
              isolation, library_protocols, owned_collections, byte_readers, byte_ordinals, vector_callers, integer_order, slice_callers, word_spans, provider_clients, foreign_trust,
              forward_inputs, deque_trials, library_declarations, reexported_coverage)
    with ThreadPoolExecutor() as pool:
        jobs = [pool.submit(group) for group in groups]
        for job in jobs:
            job.result()
    print("Vector and deque callers, loan origins, transaction state, per-entry proofs and foreign trust passed")


def deque_trials():
    rows = query("coverage", "tests/integration/tooling/deques.vive")["exports"]
    proofs = {row["sourceName"]: row["proofs"].get("librarySemantics") for row in rows}
    for caller, method in (("start", "init"), ("new_queue", "init"), ("pick", "get"), ("length", "len"),
                           ("runs", "runs"), ("pick_run", "run_get"),
                           ("front_or_none", "pop_front"), ("last_or_error", "into_next_back"),
                           ("drain_end", "drain_next_back"),
                           ("has", "contains"), ("has_word", "contains"),
                           ("extract", "open"), ("refill", "close"), ("join", "append"),
                           ("finish", "into_release_empty"), ("turn", "rotate_right"),
                           ("pop", "pop_back"), ("first_copy", "pop_front")):
        proof = proofs[caller]
        assert proof["status"] == "proved" and proof["operation"] == "deque." + method, proof
    assert proofs["turn"]["counts"]["maxReferenceInstructions"] > 0
    for caller in ("wrong_count", "wrong_order", "lost_failure", "wrong_key", "wrong_end", "wrong_copy", "early_stop"):
        assert proofs[caller] is None, caller

    reads = "bench/sequence-reads/deque_reads.vive"
    point = inspect(reads, "deque_reads_run", "using last := deque_back(view)",
                    "using last := deque_front(view)",
                    "using last := owned_deque.deque_pop_front(edit q)")
    site, = (s for s in point["sites"] if s["call"])
    frame = {s["name"]: s for s in site["slots"]}
    assert site["owners"] == ["q"] and frame["q"]["heldBy"] == ["view"]
    assert frame["first"]["origin"]["parents"] == ["view"] and frame["first"]["access"] == "shared"
    assert frame["last"]["state"] == "vacant"
    yes, no = point["trials"]
    assert yes["admitted"] and yes["calls"][0]["sourceName"] == "deque_front"
    result = yes["calls"][0]["bindings"][-1]
    assert result["ok"] and not result["err"] and result["origin"]["parents"] == ["view"]
    assert not no["admitted"] and "Finish using 'view'" in no["reason"]
    assert query("inspect", reads, "deque_reads_run", str(site["pc"]))["sites"] == [site]


def transaction_service():
    service = "examples/service.vive"
    point = inspect(service, "receiver", "transaction.reconcile -> finish_applied abandon_attempt",
                    "transaction.submit -> finish_applied abandon_attempt")
    assert point["sites"][0]["heldGrants"] == ["@txn:uncertain"]
    assert not point["effects"]["isolated"] and not point["trials"][0]["admitted"]
    main, = query("coverage", service, "main")["exports"]
    assert main["proofs"]["protocolExecution"]["status"] == main["proofs"]["protocolRetirement"]["status"] == "proved"
    assert main["proofs"]["protocolProgress"]["status"] == "proved"
    with tempfile.TemporaryDirectory() as tmp:
        # An ordinary procedure can return its incoming transaction.
        # The service entry requires both exits to settle that transaction.
        live = Path(tmp) / "live.vive"
        live.write_text("import std.transaction\npub proc main in @txn:fresh ok @txn:fresh err @txn:fresh\n  return ok\nend\n")
        row, = query("coverage", live, "main")["exports"]
        assert row["proofs"]["protocolExecution"]["status"] == "proved"
        assert row["proofs"]["protocolRetirement"]["status"] == "unsupported"
        # The first call of a one-slot join uses the name of a library method with a different arity.
        caller = Path(tmp) / "caller.vive"
        caller.write_text("""places: word
fn shared_release(n) -> v
  return 22
fn idle()
  return
pub fn enclosing() -> n !{spawn}
  invoke shared_release(1, n) either
  invoke parallel idle() | idle() -> done, done, done, done, done
  done:
  return n
""")
        row, = query("coverage", caller, "enclosing")["exports"]
        assert row["proofs"]["scheduledReturn"]["status"] == "proved", row
    assert "Vive.Model.Scheduler.executable_safe" in main["proofs"]["scheduler"]["theorems"]
    assert main["proofs"]["referenceFrame"]["status"] == "proved"
    assert main["proofs"]["scheduledOwnership"]["status"] == "proved", main["proofs"]["scheduledOwnership"]


def joined_workers():
    jobs = {row["procedure"]: row["proofs"] for row in query("coverage", "std/tests/sync/results.vive")["exports"]}
    moved, = query("coverage", "std/tests/sync/closures.vive", "settle")["exports"]
    jobs["settle"] = moved["proofs"]
    for name in ("outcomes", "sum_byte", "sum_point", "word_pair", "snapshot_point", "joined_steps", "split_heads",
                 "split_marks", "distribute", "paint_jobs", "weighted_pair", "four_words", "two_terms", "indexed_pair", "settle"):
        for key in ("workerSeparation", "typing", "selectedLink", "referenceFrame", "interleaving", "dispatchEntry",
                    "scheduledReturn"):
            assert jobs[name][key]["status"] == "proved", (name, key, jobs[name][key])
    for case in ("source", "records", "partial", "partition", "readers"):
        row, = query("coverage", CORE.parent / f"surface/tests/concurrency/scopes/{case}.vive", "run")["exports"]
        for key in ("dispatchEntry", "interleaving"):
            assert row["proofs"][key]["status"] == "proved", (case, key, row["proofs"][key])
    loaded, = query("coverage", "bench/optimizer/cursor-bounds/unsafe.vive", "cross_fork")["exports"]
    assert loaded["proofs"]["dispatchEntry"]["status"] == "proved", loaded["proofs"]["dispatchEntry"]
    vector, = query("coverage", "bench/concurrency/joined-scalar-views/vector.vive", "joined_vector")["exports"]
    assert vector["proofs"]["interleaving"]["status"] == "proved", vector["proofs"]["interleaving"]
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / "windows.vive"
        source.write_text("""fn stamp(edit dst:mutbytes<u16be>)
  dst[0] = 42
fn head(rows:view<word>):word
  return rows[0]
pub fn pair(edit dst:mutbytes<u16be>, rows:view<word>, lo hi:word):word !{spawn}
  invoke parallel stamp(edit dst) | head(rows[lo..hi], n)?
  return n
""")
        window, = query("coverage", source)["exports"]
        for k in ("interleaving", "dispatchEntry"):
            assert window["proofs"][k]["status"] == "proved", window["proofs"][k]
    for entry in query("coverage", "bench/concurrency/joined-bytes/fill.vive")["exports"]:
        assert all(entry["proofs"][key]["status"] == "proved"
                   for key in ("referenceFrame", "interleaving", "dispatchEntry", "scheduledReturn")), entry
    nested, = query("coverage", "bench/concurrency/owned-channel/scalar-spawn.vive", "spawn_twice")["exports"]
    assert nested["proofs"]["scheduledReturn"]["status"] == "proved"
    assert nested["proofs"]["parallelExecution"]["status"] == nested["proofs"]["interleaving"]["status"] == "proved"
    native, = query("coverage", "bench/foreign/writable-view/writes.vive", "joined")["exports"]
    assert all(native["proofs"][k]["status"] == "conditional"
               for k in ("hostedExecution", "byteAuthority", "workerSeparation", "scheduledBounds")), native
    assert nested["proofs"]["workerService"]["status"] == "proved"
    supplied = native["proofs"]["workerService"]
    assert supplied["status"] == "conditional" and supplied["service"]["providers"] == ["zero"]


def allocation_paths(proofs, count):
    for key in ("renderedWorker", "renderedExport"):
        claim = proofs[key]
        assert claim["status"] == "proved" and claim["counts"]["allocationPaths"] == count, claim


def typed_services():
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "bytes.vive"
        prefix = "A" * 131072
        source.write_text(rf"""pub fn main():word
  data:bytes := b"{prefix}\x00Z"
  copy:bytes := data
  return copy[{len(prefix) + 1}] * data.len
""")
        entry, = query("coverage", source, "main")["exports"]
        assert entry["proofs"]["renderedWorker"]["status"] == "proved", entry
        worker = entry["proofs"]["serviceWorker"]
        assert worker["status"] == "proved" and worker["faultProfiles"] == 0, worker
    entry, = query("coverage", "bench/utf8-ascii/pair.vive", "main")["exports"]
    worker = entry["proofs"]["serviceWorker"]
    assert worker["status"] == "proved" and worker["pendingProfiles"] == 0, worker
    assert 0 < worker["faultProfiles"] < worker["launchProfiles"], worker
    recursive = "spec/examples/recursive-stored-record.vive"
    for source in ("spec/examples/projected-owned-value.vive", "spec/examples/static-named-rows.vive",
                   recursive, "tests/integration/linked_calls/private-edit.vive",
                   "../surface/spec/examples/reserved-fill.vive"):
        entry, = query("coverage", source, "main")["exports"]
        worker = entry["proofs"]["serviceWorker"]
        assert worker["status"] == "proved" and worker["pendingProfiles"] == worker["faultProfiles"] == 0, worker
        if source == recursive:
            allocation_paths(entry["proofs"], 2)


def stranded_join():
    rows = query("coverage", "design/protocol-obligations/fifo-progress/stranded-join.vive", "--entries")["exports"]
    stranded = next(row for row in rows if row["procedure"] == "main")
    observed = stranded["proofs"]["serviceWorker"]
    assert observed["status"] == "proved" and 0 < observed["pendingProfiles"] < observed["launchProfiles"], observed
    blocked = stranded["proofs"]["workerService"]
    assert blocked["status"] == "refuted" and blocked["service"]["stockTurns"] == 9
    assert [w["procedure"] for w in blocked["service"]["blockedWorkers"]] == ["receive"]


def scoped_frames():
    closure, = query("coverage", "tests/integration/callable/private.vive", "capture")["exports"]
    assert closure["proofs"]["sourceFramed"]["status"] == "proved", closure
    for source, entry in (("place_values/values.vive", "nested_loan"), ("typed_modules/consumer.vive", "exercise")):
        scoped, = query("coverage", "tests/integration/" + source, entry)["exports"]
        assert all(scoped["proofs"][k]["status"] == "proved" for k in ("referenceFrame", "byteAuthority")), scoped
    table, = query("coverage", "tests/integration/typed_modules/frame.vive", "insert_or_default")["exports"]
    assert all(table["proofs"][k]["status"] == "proved" for k in ("referenceFrame", "scheduledBounds")), table
    # Rehash calls a generic placement function with a separate word-key override.
    reserve, = query("coverage", "std/owned_hash_map.vive", "map_reserve")["exports"]
    assert reserve["proofs"]["typing"]["status"] == "proved", reserve
    sliced, = query("coverage", "bench/owned-octets/joined-slice.vive")["exports"]
    assert sliced["proofs"]["scheduledReturn"]["status"] == "proved"

    compress, = query("coverage", "std/sha1_rounds.vive", "sha1_compress_words")["exports"]
    assert compress["proofs"]["referenceFrame"]["status"] == "proved", compress
    lock, = query("coverage", "std/tests/sync/lock.vive", "after_error")["exports"]
    assert lock["proofs"]["progress"]["status"] == "proved", lock
    lane, = query("coverage", "std/tasks.vive", "task_lane")["exports"]
    assert lane["proofs"]["destinationWorker"]["status"] == "proved", lane


def isolation():
    # The selected add worker has an unrelated method registration in its module.
    add, = query("coverage", "std/tests/sync/lock.vive", "add")["exports"]
    assert add["proofs"]["isolation"]["status"] == "proved"

    fork = "std/tests/sync/fallback.vive"
    independent, = query("coverage", fork, "plain")["exports"]
    mixed, = query("coverage", fork, "dispatch")["exports"]
    assert independent["proofs"]["isolation"]["status"] == "proved"
    assert mixed["proofs"]["workerSafety"]["status"] == "proved"
    isolation = mixed["proofs"]["isolation"]
    assert isolation["status"] == "refuted"
    issue = isolation["firstUnsupported"]
    assert issue["sourceName"] == "read_value"
    assert [(hop["sourceName"], hop["callee"]) for hop in issue["path"]] == [
        ("dispatch", "external"), ("external", "read_value")
    ]


def package_entries():
    # The server's private recursive worker has an internal package name.
    # Query it as a root, including the generic store clients it dispatches.
    def package_proofs(package, name):
        entry, = query("coverage", CORE.parent / "examples" / package, name)["exports"]
        return entry["proofs"]

    tasks, = query("coverage", "tests/integration/packages/scopes", "tasks.run")["exports"]
    for claim in ("sourceFramed", "sourceTaskObservations"):
        assert tasks["proofs"][claim]["status"] == "proved", tasks["proofs"][claim]

    data, = query("coverage", "tests/integration/packages/data", "fill")["exports"]
    link = data["proofs"]["selectedLink"]
    assert link["status"] == "unsupported" and "stride" in link["firstUnsupported"]["reason"], link
    sample, = query("coverage", "tests/integration/packages/data", "sample")["exports"]
    read = sample["proofs"]["sourceEvaluation"]
    assert read["status"] == "unsupported" and read["firstUnsupported"]["reason"] == link["firstUnsupported"]["reason"], read

    server = package_proofs("durable-kv/service", "main")
    for claim in ("libraryProtocols", "renderedAtomics", "renderedSharedCells"):
        assert server[claim]["status"] == "conditional", server[claim]["firstUnsupported"]
    workers = package_proofs("durable-kv/service", "workers")
    assert workers["typing"]["status"] == workers["sourceContract"]["status"] == "proved"
    assert workers["sourceOwnership"]["status"] == workers["providerABI"]["status"] == "conditional"
    for helper in ("acknowledge", "missing"):
        journal = package_proofs("durable-kv/journal", helper)
        assert journal["sourceEvaluation"]["status"] == "proved", journal["sourceEvaluation"]
    # A static declaration family in a source-list package has a signature too.
    game = package_proofs("benchmarks-game", "n_body_main")
    assert game["sourceContract"]["status"] == "proved", game["sourceContract"]
    assert game["providerABI"]["status"] == "conditional", game["providerABI"]


def library_declarations():
    for source, entry, method in (("vector", "iter", "vector.iter"), ("deque", "pop_front", "deque.pop_front"),
                                  ("vector", "push_slice", "vector.push_slice"),
                                  ("vector", "drain_close", "vector.drain_close"),
                                  ("vector_splice", "vector_splice", "vector.splice"),
                                  ("vector_splice", "vector_splice_close", "vector.splice_close"),
                                  ("deque", "append", "deque.append"), ("deque", "split_off", "deque.split_off"),
                                  ("slice", "slice_sub", "slice.sub"), ("map", "iter_len", "map_iter_len"),
                                  ("set", "filter_take", "set_filter_take"),
                                  ("btree", "btree_init", "btree_init"),
                                  ("btree", "btree_release_empty", "btree_release_empty"),
                                  ("binary_heap", "heap_retain_item", "heap_retain_item"),
                                  ("linked_list", "list_iter_mut_next_back", "list_iter_mut_next_back"),
                                  ("linked_list", "list_append", "list_append"),
                                  ("byte_pool", "byte_pool_replace", "byte_pool_replace")):
        row = query("coverage", f"std/{source}.vive", entry)["exports"][0]
        assert row["graph"] == "declaration" and row["proofs"]["librarySemantics"]["operation"] == method

    with tempfile.TemporaryDirectory() as tmp:
        caller = Path(tmp) / "lists.vive"
        caller.write_text("import std.linked_list (LinkedList, list_init)\n"
                          "pub fn values(n:word) -> xs:LinkedList<word> => list_init(n)\n"
                          "pub fn changed(n:word) -> xs:LinkedList<word> => list_init(n +% 1)\n")
        rows = {r["sourceName"]: r["proofs"] for r in query("coverage", caller)["exports"]}
        assert rows["values"]["librarySemantics"]["operation"] == "list_init"
        assert "librarySemantics" not in rows["changed"]


def vector_callers():
    rows = query("coverage", "tests/integration/tooling/vector.vive")["exports"]
    pair = next(row["proofs"] for row in rows if row["sourceName"] == "filled_pair")
    allocation_paths(pair, 3)
    seeded = next(row["proofs"] for row in rows if row["sourceName"] == "seeded")
    for key in ("renderedDestruction", "renderedRelease"):
        assert seeded[key]["status"] == "proved", seeded[key]
    proofs = {row["sourceName"]: row["proofs"].get("librarySemantics") for row in rows}
    for name, method in (("create", "init"), ("offer", "insert"), ("collapse", "dedup"), ("collapsed", "dedup"),
                         ("leftover", "release_empty"), ("maybe_size", "len"), ("packed_size", "len"),
                         ("first_match", "find"), ("has_word", "contains"),
                         ("live_owners", "len"), ("room_owners", "capacity"), ("empty_reply", "is_empty"),
                         ("extend_bytes", "extend_bytes"), ("reserved", "extend_bytes_reserved"),
                         ("put_bytes", "write_bytes_reserved"),
                         ("join_owners", "append"), ("cut_owners", "split_off"),
                         ("make_owners", "init"), ("reserve_owners", "reserve"),
                         ("join_tag", "append"), ("cut_reply", "split_off"), ("fit_tag", "resize_exact"),
                         ("put_tag", "insert"), ("add_room", "reserve_exact"),
                         ("pop_owner", "pop"), ("generic_last", "pop"), ("swap_out", "swap_remove"), ("swap_owners", "swap"),
                         ("replace_tag", "replace"), ("displaced", "replace"), ("seeded", "resize"),
                         ("trade", "exchange"),
                         ("put_owner", "insert"), ("offer_pair", "push"), ("rejected", "push"), ("try_owner", "push_reserved"),
                         ("inspect_owner", "get"), ("copied_word", "copy_at"), ("exchange_owner", "exchange"),
                         ("checked_word", "remove"), ("previous_word", "replace"),
                         ("take_tag", "remove"), ("take_owner", "remove"), ("choose_owner", "remove"), ("choose_tail", "split_off"), ("limit_owners", "truncate"),
                         ("tail", "split_off"), ("split", "drain"), ("restore", "drain_finish_empty"),
                         ("stage", "splice"), ("into_view", "into_slice"), ("drain_view", "drain_slice"),
                         ("into_last", "into_next_back"), ("drain_last", "drain_next_back"),
                         ("copies", "from_slice"), ("once", "from_slice"),
                         ("filled", "filled"), ("order", "compare_at")):
        assert proofs[name]["status"] == "proved" and proofs[name]["operation"] == "vector." + method, name
    assert proofs["choose_pair"]["operation"] == "slice.get" and proofs["choose_pair"]["status"] == "proved"
    for name in ("misplaced_size", "inverted_size", "vector_len", "ignore_bytes", "total_room", "wrong_donor", "skip_output",
                 "hide_tag", "hide_word", "next_word", "wrong_index", "skips_one",
                 "wrong_status", "false_clear", "wrong_match", "first_check", "first_only", "ignore", "extra", "reversed", "overwrite", "backward"):
        assert proofs[name] is None, name


def integer_order():
    for file, name, operation in (("tests/stdlib/order/client.vive", "run_min", "min"),
                                  ("tests/stdlib/order/client.vive", "run_private", "same"),
                                  ("tests/numeric/signed/source.vive", "less", "less"),
                                  ("spec/examples/value-record.vive", "between", "within")):
        row, = query("coverage", "../surface/" + file, name)["exports"]
        proof = row["proofs"]["librarySemantics"]
        assert proof["status"] == "proved" and proof["operation"] == "order." + operation


def slice_callers():
    rows = query("coverage", "tests/integration/tooling/slices.vive")["exports"]
    reads = {row["sourceName"]: row["proofs"].get("librarySemantics") for row in rows}
    for name, method in (("read_owner", "slice.get"), ("read_word", "slice.copy_at"),
                         ("read_nested", "vector.get"), ("picked", "slice.get"),
                         ("pieces", "slice.split_at"), ("skip", "slice.iter_nth_back")):
        assert reads[name]["status"] == "proved" and reads[name]["operation"] == method, name
    assert reads["changed"] is None and reads["ignore_skip"] is None


def word_spans():
    rows = {r["sourceName"]: r["proofs"] for r in
            query("coverage", "tests/integration/tooling/intervals.vive")["exports"]}
    for entry, operation in (("locate", "find"), ("bounds", "bounds"), ("window", "windowed bounds")):
        claim = rows[entry]["librarySemantics"]
        assert claim["status"] == "proved" and claim["operation"] == operation
    assert "librarySemantics" not in rows["swapped"]

    for file in ("std/words.vive", "../surface/tests/stdlib/words/policy.vive"):
        rows = {r["sourceName"]: r for r in query("coverage", file)["exports"]}
        for name in ("total", "count", "find"):
            claim = rows[name]["proofs"]["librarySemantics"]
            assert claim["status"] == "proved" and claim["operation"] == "words." + name

    with tempfile.TemporaryDirectory() as tmp:
        worker = Path(tmp) / "lookup.vive"
        source = (CORE / "std/words.vive").read_text()
        source = source.replace("for value in input", "for ix in ..input.len", 1).replace("sum += value", "sum = input[ix] + sum")
        worker.write_text(source.replace("Some(index)", "Some(key)"))
        rows = {r["sourceName"]: r["proofs"] for r in query("coverage", worker)["exports"]}
        assert rows["total"]["librarySemantics"]["status"] == "proved"
        assert "librarySemantics" not in rows["find"]

        # The nominal total has one checked scalar add with a refusal edge.
        typed = """pub domain Amount = word
pub fn total(input:span):Amount
  sum:Amount := 0
  for value in input
    sum += Amount(value)
  return sum
"""
        for update, proved in [("sum += Amount(value)", True), ("sum = sum +% Amount(value)", False)]:
            worker.write_text(typed.replace("sum += Amount(value)", update))
            row, = query("coverage", worker, "total")["exports"]
            assert (row["proofs"].get("librarySemantics", {}).get("status") == "proved") == proved


def byte_readers():
    expected = {
        "std/byte_width.vive": {"read_be": "be.read", "read_le": "le.read",
                                "write_be": "be.write", "write_le": "le.write"},
        "../surface/tests/stdlib/wire.vive": {"read_big": "be.read", "read_little": "le.read",
                                              "write_big": "be.write", "write_little": "le.write"},
        "tests/integration/tooling/byte_readers.vive": {
            "field": "be.read", "wrong_error": None, "scan": "utf8.validate", "lost_step": None,
            "matches": "equal", "order": "compare", "swapped": None,
            "fill": "fill", "fill_word": "fill", "hidden_overflow": None, "reverse": "reverse",
            "flip": "reverse", "restored": None,
            "paint": "fill", "swapped_range": None, "ignored_fill": None,
        },
    }
    for source, roles in expected.items():
        proofs = {row["sourceName"]: row["proofs"].get("librarySemantics")
                  for row in query("coverage", source)["exports"]}
        for name, role in roles.items():
            proof = proofs[name]
            if role is None:
                assert proof is None, (name, proof)
            else:
                assert proof["status"] == "proved" and proof["operation"] == role, (name, proof)


def byte_ordinals():
    rows = query("coverage", "tests/integration/tooling/ordinals.vive")["exports"]
    proofs = {row["sourceName"]: row["proofs"] for row in rows}
    for caller, worker in (
        ("allocate", "byte_pool_index"),
        ("finish", "byte_table_finish"),
        ("row", "byte_pool_at"),
        ("lookup", "byte_table_get"),
        ("cached", "byte_table_get_hashed"),
        ("find", "byte_index_get"),
        ("find_local", "byte_index_get"),
        ("find_cached", "byte_index_get_hashed"),
        ("prepare", "byte_pool_reserve"),
        ("replace", "byte_pool_replace"),
        ("offer", "byte_index_intern"),
        ("offer_cached", "byte_index_intern_hashed"),
        ("remember", "byte_pool_intern"),
        ("revise", "byte_table_edit"),
        ("counted", "map_edit"),
        ("replace_existing", "map_edit"),
        ("number", "map_intern"),
        ("number_row", "map_intern_row"),
        ("preset", "map_intern_empty_row"),
        ("add", "byte_table_intern_hashed"),
        ("put", "byte_table_put"),
    ):
        grant = proofs[caller]["librarySemantics"]
        assert grant["status"] == "proved" and grant["operation"] == worker, (caller, grant)
    for caller in ("first", "find_nonzero", "replace_first", "put_nonempty", "one_based", "custom_start"):
        assert "librarySemantics" not in proofs[caller], caller
    assert "librarySemantics" not in proofs["revise_wrapping"]
    assert proofs["revise_wrapping"]["sourceResidentEdit"]["status"] == "proved"
    assert proofs["revise"]["sourceResidentEdit"]["status"] == "proved"


def owned_collections():
    rows = {r["sourceName"]: r["proofs"] for r in
            query("coverage", "tests/integration/tooling/wrapped.vive")["exports"]}
    for name, op in (("window", "deque.range"), ("join", "vector.append"), ("empty", "vector.is_empty"),
                     ("index_of", "vector.find"), ("member", "vector.contains"), ("quote", "hashmap.get")):
        claim = rows[name]["librarySemantics"]
        assert claim["status"] == "proved" and claim["operation"] == op
    assert rows["insert_first"]["nativeWordDecisions"]["status"] == "proved"
    assert "nativeWordDecisions" not in rows["insert_at"]
    for name in ("reversed", "zero", "discard_price", "backwards"):
        assert "librarySemantics" not in rows[name], name

    store = query("coverage", "std/tests/sync/store.vive", "run")["exports"][0]
    assert store["proofs"]["retainedLocators"]["status"] in ("conditional", "proved")
    rows = query("coverage", "tests/integration/tooling/hash.vive")["exports"]
    proofs = {row["sourceName"]: row["proofs"].get("librarySemantics") for row in rows}
    for caller, worker in (("new_map", "map_init"), ("new_set", "set_init"),
                           ("ordinal_hash", "byte_key_digest"),
                           ("make_key", "packed_from"), ("zero_key", "packed_zeroed"),
                           ("key_size", "packed_len"), ("key_byte", "packed_get"),
                           ("borrow_exact", "map_get_key_value_by"),
                           ("take_exact", "map_remove_entry_by"),
                           ("resident_view", "map_get_key_value_bytes"),
                           ("read_view", "map_get_bytes"),
                           ("copy_view", "map_copy_bytes"),
                           ("take_view", "map_remove_entry_bytes"),
                           ("remove_view", "map_remove_bytes"),
                           ("borrow_member_view", "set_get_bytes"),
                           ("take_member_view", "set_take_bytes"),
                           ("erase_member_view", "set_erase_bytes"),
                           ("store_text", "put_text"), ("read_text", "get_text"),
                           ("store_view", "map_put_bytes"),
                           ("starts_key", "packed_starts_with"), ("key_ascii", "packed_ascii_end"),
                           ("write_key", "packed_write"), ("write_part", "packed_write_prefix"),
                           ("copy_region", "packed_copy_range"),
                           ("key_prefix", "packed_prefix_word"), ("grow_key", "packed_grow"),
                           ("change_byte", "packed_set"), ("change_prefix", "packed_store_prefix"),
                           ("hash_view", "packed_bytes_hash"), ("matches_view", "packed_eq_bytes"),
                           ("find_packed", "map_get_key_value"), ("put_packed", "map_put"),
                           ("save_packet", "map_put"), ("take_packet", "set_take"),
                           ("has_code", "set_contains"), ("read_code", "map_copy"),
                           ("read_stamp", "map_copy"), ("stamp_view", "map_copy_bytes"),
                           ("obtain_stamp", "map_copy_or_insert"), ("remove_code", "map_remove_bytes"),
                           ("take_packed", "set_take"), ("has_label", "map_contains"),
                           ("offer_key", "map_entry"), ("install_value", "map_vacant_insert"),
                           ("offer_owner", "map_entry"), ("open_owner", "map_open"),
                           ("withdraw_owner", "map_occupied_remove"),
                           ("resident_key", "map_occupied_key"), ("cancel_entry", "map_vacant_close"),
                           ("restore_entry", "map_close"),
                           ("obtain", "map_copy_or_insert"), ("add", "set_try_insert"),
                           ("kept_capacity", "map_capacity"),
                           ("count_for", "map_copy"), ("take_named", "set_take"),
                           ("copy_word", "map_copy"), ("take_words", "map_into_next"),
                           ("find", "map_get"), ("held", "map_get"), ("pop", "map_remove"),
                           ("insert_key", "map_try_insert"), ("offer_pair", "map_insert_if_absent"),
                           ("install_owner", "map_vacant_insert"),
                           ("quote", "map_merge"), ("put_key", "map_put"), ("obtain_count", "map_copy_or_insert"),
                           ("grow_keys", "map_reserve"), ("trim_keys", "map_shrink_to"),
                           ("fit_keys", "map_shrink_to_fit"),
                           ("remove_pair", "map_remove_entry"), ("remove_count", "map_remove"),
                           ("find_resident", "map_get_key_value"), ("read_count", "map_copy"),
                           ("pop_pair", "map_remove_entry"), ("reserve_values", "map_reserve"),
                           ("replace_value", "map_put"), ("replace", "set_replace"),
                           ("close", "map_drain_close"), ("finish", "map_release_empty"),
                           ("shrink", "set_shrink_to"), ("fit", "set_shrink_to_fit"),
                           ("subset", "set_is_subset"), ("present", "set_contains"),
                           ("remove_member", "set_take"), ("erase_member", "set_erase"),
                           ("subset_members", "set_is_subset"), ("superset_members", "set_is_superset"),
                           ("disjoint_members", "set_is_disjoint"),
                           ("union_members", "set_union"), ("intersection_members", "set_intersection"),
                           ("difference_members", "set_difference"), ("symmetric_difference_members", "set_symmetric_difference"),
                           ("visit_member", "set_algebra_next"), ("visit_number", "set_algebra_next"),
                           ("end_visit", "set_algebra_visit_close"), ("end_algebra", "set_algebra_close"),
                           ("open_slots", "set_cursor"), ("close_slots", "set_cursor_close"),
                           ("visit_slot", "set_cursor_next"), ("return_slot", "set_visit_close"),
                           ("filter_members", "set_filter"), ("next_probe", "set_filter_next"),
                           ("probe_key", "set_filter_item"), ("keep_key", "set_filter_keep"),
                           ("extract_key", "set_filter_take"), ("extract_tag", "set_filter_take"),
                           ("stop_filter", "set_filter_close"),
                           ("grow_members", "set_reserve"), ("add_member", "set_try_insert"),
                           ("offer_member", "set_insert_if_absent"), ("replace_member", "set_replace"),
                           ("trim_members", "set_shrink_to"), ("fit_members", "set_shrink_to_fit"),
                           ("member", "set_get"), ("walk", "set_iter"), ("remaining", "set_iter_len"),
                           ("advance", "set_iter_next"), ("seek", "set_scan_next"),
                           ("transfer", "set_into_next"), ("recover", "set_drain_finish_empty"),
                           ("discard_rest", "set_drain_close"),
                           ("discard_set", "set_drain_discard"), ("discard_map", "map_drain_discard"),
                           ("clear_owned", "map_clear"), ("clear_set", "set_clear"), ("new_owned", "set_init"),
                           ("usable", "map_capacity"), ("take_pair", "map_into_next"), ("take_key", "map_into_keys_next"),
                           ("recover_map", "map_drain_finish_empty"), ("clear_drain", "map_drain_close"),
                           ("edit_pairs", "map_iter_mut"), ("edit_values", "map_values_mut"),
                           ("pairs_left", "map_iter_mut_len"), ("visit_pair", "map_iter_mut_next"),
                           ("visit_value", "map_iter_mut_next"), ("pair_key", "map_iter_mut_key"),
                           ("put_pair", "map_iter_mut_put"), ("end_edit", "map_iter_mut_close"),
                           ("filter_pairs", "map_filter"), ("filter_key", "map_filter_key"),
                           ("next_match", "map_filter_next"), ("next_count", "map_filter_next"),
                           ("restore_pairs", "map_disjoint_close"), ("restore_words", "map_disjoint_close"),
                           ("split_pairs", "map_get_disjoint_mut"), ("split_words", "map_get_disjoint_mut"),
                           ("extract_pair", "map_filter_take"), ("extract_id", "map_filter_take"),
                           ("keep_pair", "map_filter_keep"), ("end_filter", "map_filter_close"),
                           ("pairs", "map_iter"), ("next_pair", "map_iter_next"), ("bucket", "map_scan_next")):
        assert proofs[caller]["status"] == "proved" and proofs[caller]["operation"] == worker
    for name in ("absent", "rewind", "split_nonempty", "restore_nonempty", "skip", "swapped", "swapped_pair",
                 "reserve_color", "neighbor_count", "coded_stamp", "has_nonzero_label", "matches_nonempty", "ordinal_nonempty",
                 "nonempty_key", "change_one", "ascii_nonempty", "write_front", "copy_front",
                 "require_text_key", "require_text_table", "store_nonempty", "take_member_nonempty", "remove_nonempty",
                 "reversed_resident", "exchange_pair", "swap_offer", "echo_query", "omit_member",
                 "discounted", "changed_value", "changed_id", "changed_count", "reversed_members", "skip_probe",
                 "skip_slot", "skip_member", "reverse_inputs"):
        assert proofs[name] is None, name
    # update starts with map_init but has a larger argument frame.
    update, = query("coverage", "tests/integration/objects/storage.vive", "update")["exports"]
    assert "librarySemantics" not in update["proofs"]
    # The interpreted hash calls follow their key setup in newly allocated PCs.
    collection, = query("coverage", "examples/owned-collections.vive", "main")["exports"]
    service = collection["proofs"]["serviceExecution"]
    assert service["status"] == "proved" and service["serviceInput"] == "interpreted", service
    picked, = query("coverage", "bench/owned-collections/deque.vive", "deque_run")["exports"]
    branch = picked["proofs"]["sourceFramed"]
    assert branch["status"] == "proved", branch["firstUnsupported"]
    library = {row["sourceName"]: row for row in query("coverage", "std/owned_deque.vive")["exports"]}
    front = library["deque_front"]
    assert front["proofs"]["referenceFrame"]["status"] == "proved"
    assert front["proofs"]["dequeRead"]["status"] == "proved"
    assert front["proofs"]["scheduler"]["status"] == "unsupported"
    assert library["deque_pop_front"]["proofs"]["referenceFrame"]["status"] == "proved"
    assert library["deque_push_front"]["proofs"]["referenceFrame"]["status"] == "proved"

    # The generic read and a word caller have separate resident proofs.
    with tempfile.TemporaryDirectory() as tmp:
        storage, caller = Path(tmp) / "storage.vive", Path(tmp) / "pick.vive"
        source = (CORE / "std/deque_storage.vive").read_text()
        caller.write_text("""import storage (Deque, deque_get)
pub fn pick(deq:&Deque<word>, index:word) -> item:&word@deq
  return deque_get(deq, index)
""")
        for operator, proved in [("+", True), ("-%", False)]:
            storage.write_text(source.replace("bucket += index", f"bucket = index {operator} bucket"))
            for file, name, claim in [(storage, "deque_get", "dequeRead"), (caller, "pick", "librarySemantics")]:
                row, = query("coverage", file, name)["exports"]
                assert (row["proofs"].get(claim, {}).get("status") == "proved") == proved


def foreign_trust():
    scalar, = query("coverage", "tests/integration/ambient_f32/rows.vive",
                    "row_cells", "--without", "loop-lowering")["exports"]
    assert scalar["proofs"]["renderedViews"]["status"] == "unsupported"
    granted = scalar["proofs"]["grantedViews"]
    assert granted["status"] == "conditional", granted
    assert granted["requiredGrants"] == [str(CORE / "std/ambient_f32.vive")]

    window, = query("coverage", "bench/foreign/readonly-view/views.vive", "window")["exports"]
    gap = window["proofs"]["referenceFrame"]["firstUnsupported"]
    assert gap["procedure"] == "read" and gap["pc"] is None
    leaf, = window["nativeTrust"]["leaves"]
    assert leaf["symbol"] == "ff_read_bytes" and not window["nativeTrust"]["proved"]
    # An executable destructor belongs to the module that declared the owner.
    file = CORE / "bench/buffer-shrink/host.vive"
    unbound, = query("coverage", file, "push")["exports"]
    assert unbound["proofs"]["nativeTransfers"]["status"] == "unsupported"
    with tempfile.TemporaryDirectory() as tmp:
        grant = Path(tmp) / "host.meta"
        args = ("coverage", file, "push", "--host-types", grant)
        grant.write_text(f"HostValue {file} shrink_provider::Value 64 64 vive_drop_shrink_value")
        item, = query(*args)["exports"]
        assert item["proofs"]["nativeBounds"]["status"] == item["proofs"]["nativeTransfers"]["status"] == "proved"
        assert item["nativeTrust"]["hostTypes"][0]["destructor"] == "vive_drop_shrink_value"
        grant.write_text(f"HostValue {grant} shrink_provider::Value 64 64 vive_drop_shrink_value")
        bad = subprocess.run([VIVE, *args], cwd=CORE, capture_output=True, text=True)
        assert bad.returncode == 1 and "declaring module" in bad.stderr, bad


def reexported_coverage():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "leaf.vive").write_text("pub fn visible():word => 1\nfn secret():word => 2\n"
                                         "pub fn omitted():word => 4\n")
        (root / "body.vive").write_text("pub fn internal():word => 3\n")
        (root / "api.vive").write_text("pub import leaf (visible)\nimport body (internal)\n")
        facade = root / "root.vive"
        facade.write_text("pub import api (visible as score)\n")
        row, = query("coverage", facade)["exports"]
        assert row["sourceName"] == "visible"
        assert query("coverage", facade, "score")["exports"] == [row]
        assert query("inspect", facade, "score", "0")["procedure"] == row["procedure"]
        assert query("coverage", facade, "score", "--waits") == query("coverage", root / "leaf.vive", "visible", "--waits")
        for hidden in ("secret", "internal", "omitted", "visible"):
            for tool, *flags in (("coverage",), ("coverage", "--waits"), ("inspect", "0")):
                result = subprocess.run([VIVE, tool, facade, hidden, *flags], capture_output=True)
                assert result.returncode == 1 and hidden.encode() in result.stderr, result


if __name__ == "__main__":
    check()
