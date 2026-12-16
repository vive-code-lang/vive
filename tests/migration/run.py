"""Replay independent draft outcomes through migration, Reference and native code."""
from contextlib import chdir, redirect_stderr, redirect_stdout
import ctypes
from io import StringIO
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from scripts.migrate491.build import REVISION
from scripts.migrate491.driver import check_files, check_project, main, observer, propose
import scopes


OUTCOMES = {
    "catalog_places": 249212,
    "catalog_widths": 30,
    "column_names": 27233,
    "bindings": 524,
    "bit_writes": 35,
    "borrowed_views": 446,
    "row_family": 255,
    "panel_transfer": 98,
    "window_order": 99197,
    "indexed_packed": 4420,
    "braced": 83,
    "byte_copy": 0x41416243,
    "byte_policy": 1,
    "byte_roles": 1,
    "byte_group": 3,
    "byte_queries": 11,
    "text_aliases": 872,
    "text_search": 145,
    "iterator_steps": 37,
    "trim_workers": 87,
    "branch_selection": 122,
    "call_order": 11,
    "call_loop": 1309,
    "scalar_places": 10724,
    "staged_words": 47,
    "storage_inputs": 35,
    "storage_selectors": 52,
    "storage_verbs": 910,
    "family_siblings": 2251,
    "namespace_targets": 7071275,
    "case_calls": 2353,
    "checked_slots": 3,
    "generated_workers": 9,
    "worker_labels": 2126,
    "worker_capture": 30704,
    "supplied_binders": 183,
    "fragment_blocks": 675,
    "inner_column": 1818565624312424,
    "row_prices": 57418,
    "forward_price": 505,
    "qualified_price": 445,
    "qualified_column": 114,
    "qualified_default": 34,
    "qualified_fee": 2,
    "qualified_length": 2,
    "operand_prices": 1306314249902546,
    "indexed_pair": 66687072,
    "joined_byte": 65667172,
    "rotating_charge": 6792,
    "caller_charge": 67,
    "caller_bill": 6566,
    "generated_fees": 31352933,
    "price_columns": 572,
    "index_prices": 13132614,
    "joined_prices": 444343436365,
    "mixed_charges": 375,
    "rebound_price": 543,
    "indexed_views": 136133075,
    "shadow_prices": 13147978,
    "selected_mask": 229,
    "price_guards": 5455,
    "dormant_count": 3,
    "initial_column": 1413,
    "crossed_column": 442,
    "adjacent_columns": 1311150390,
    "joined_selector": 42,
    "crossed_defaults": 276126618,
    "default_prefix": 3323332332223338,
    "selected_places": 753,
    "selected_workers": 23,
    "grouped_workers": 38,
    "group_captures": 194,
    "captures": 1561,
    "private_forwarded": 57,
    "private_operand": 42,
    "rebound_places": 1031,
    "workers": 63202,
    "code_blocks": 16,
    "column_defaults": 1292,
    "collections": 65,
    "compact_inputs": 5,
    "columns": 2644,
    "conditions": 30,
    "continued_names": 37,
    "range_header": 137,
    "paired_loop": 10,
    "paired_braces": 10,
    "delayed_names": 1212,
    "type_words": 3,
    "delegation": 42,
    "domains": 28,
    "embedded": 56,
    "empty_frames": 17,
    "family_captures": 308,
    "parameter_capture": 309,
    "field_binders": 35,
    "reflected_rows": 1747,
    "field_reads": 411,
    "fixed_rows": 47,
    "fragment_bindings": 64,
    "disjoint_callbacks": 79,
    "callback_defaults": 71068,
    "fragment_choice": 5,
    "field_capture": 12,
    "opened_fields": 86,
    "ascii_limits": 127,
    "selected_index": 17,
    "member_slot": 30,
    "keyword_index": 132,
    "record_range": 648,
    "deferred_range": 10,
    "deferred_column": 855,
    "escaped_assignment": 764,
    "forwarded_selection": 7751,
    "shadowed_range": 291,
    "window_limits": 21,
    "nested_operands": 887,
    "select_helper": 85,
    "braced_catalog": 7237,
    "joined_catalog": 23111,
    "braced_price": 275,
    "braced_roles": 97,
    "lanes": 5,
    "lengths": 1212,
    "loans": 10,
    "maps": 258,
    "named_frame": 42,
    "method_place": 63,
    "direct_operand": 42,
    "worker_operand": 42,
    "worker_assignment": 475,
    "worker_shadow": 102216,
    "fork_operand": 42,
    "float_alias": 257,
    "frame_operand": 42,
    "frame_stages": 42,
    "skipped_launch": 42,
    "spare_frame": 42,
    "inherited_frame": 42,
    "names": 272,
    "nested_residents": 16770,
    "integer_operands": 256,
    "integer_peers": 512,
    "numeric_conversions": 8,
    "integer_rows": 1002,
    "numbers": 260,
    "numeric_inputs": 128,
    "numeric_tables": 403,
    "ordered": 1791,
    "packed": 3082,
    "patterns": 18,
    "physical_exits": 42,
    "policies": 256,
    "private_words": 47,
    "receivers": 45,
    "residents": 10212020,
    "row_order": 21302,
    "schemas": 5,
    "importer_types": 12,
    "selected_inputs": 1089782,
    "scoped_codes": 139,
    "member_defaults": 5681,
    "scopes": 19,
    "sdk_fragments": 354,
    "indexed_select": 32,
    "sdk_lookups": 1223,
    "sdk_pairs": 32,
    "sdk_predicates": 8,
    "sdk_sequence": 21193,
    "search_reads": 311131,
    "sequence_copy": 21,
    "sequence_growth": 17,
    "sequence_reads": 114,
    "sha_stream": 0xba7816bf,
    "shared_exits": 42,
    "refusal_types": 870,
    "shared_roles": 66050,
    "shared_variables": 6,
    "captured_roles": 262144,
    "fragment_issuers": 2145,
    "signature_names": 212,
    "slice_types": 61,
    "openings": 227,
    "slice_chunks": 3245,
    "slice_groups": 139,
    "slice_iterator": 4423,
    "slice_order": 7123,
    "namespace_slice": 2,
    "wildcard_calls": 3,
    "slice_transfer": 431,
    "slice_separators": 7915,
    "projected_bindings": 49,
    "static_binders": 31,
    "static_operands": 67319,
    "static_type_columns": 131325,
    "static_cast_columns": 214,
    "static_type_rows": 644,
    "varying_offset": 782,
    "value_operations": 203,
    "selected_calls": 679,
    "selected_catalogs": 8644314,
    "selected_cells": 3031103,
    "selected_aliases": 484,
    "default_places": 26018,
    "instruction_names": 84,
    "instruction_workers": 56,
    "instruction_exports": 250,
    "byte_writer": 107,
    "packed_receiver": 9110,
    "structural_reads": 285,
    "templates": 307,
    "tuple_choices": 537214,
    "tuples": 48,
    "vacant_slots": 756,
    "mixed_tuples": 132,
    "values": 46,
}


def run(*args):
    p = subprocess.run(args, capture_output=True, text=True)
    if p.returncode:
        errors = [s for s in p.stderr.splitlines() if not s.startswith("VIVE491 ")]
        raise RuntimeError(p.stdout + "\n".join(errors))
    return json.loads(p.stdout)


def expect_trap(vive, path, entry, *args):
    p = subprocess.run([vive, "run", path, "--entry", entry, "--inputs", *args], capture_output=True)
    assert p.returncode == 1 and json.loads(p.stdout) == {"status": "trap"}, p


def packages(work, draft, vive):
    helper, app = work / "helper", work / "app"
    helper.mkdir()
    app.mkdir()
    limits = work / "limits"
    limits.mkdir()
    (limits / "range.toml").write_text('[package]\nname = "limits"\nversion = "1"\nsources = []\ntemplates = ["step.vive"]\n'
                                       '[features.small]\nsources = ["ceiling.vive"]\n')
    (limits / "ceiling.vive").write_text("fn Counter():word => 99\n")
    (limits / "step.vive").write_text("fragment AddOne dst x\n  dst = word(x +% 1.bits)\n")
    (helper / "vive.toml").write_text('[package]\nname = "helper"\nversion = "1"\ntemplates = ["lib.vive"]\n'
                                      '[[module]]\nname = "meter"\ncore = ["meter.vive"]\n'
                                      '[dependencies]\nlimits = { path = "../limits/range.toml", features = ["small"] }\n')
    (app / "vive.toml").write_text('[package]\nname = "app"\nversion = "1"\n'
                                   'sources = ["lib.vive", "typed.vive"]\n'
                                   '[exports]\nread = "vive_read"\n'
                                   '[dependencies]\nhelper = { path = "../helper" }\n'
                                   'std = { modules = "option format sequence owned_vector" }\n')
    (helper / "lib.vive").write_text("import raw.vive\nfragment Twice item\n  item +%= item\n  seen += 1\n"
                                      "record Head a b:word derive copy forget\n"
                                      "family CountRows shape\n  struct Report ..Labels:word\n  fn count<Head>():word\n"
                                      "    n:word := 0\n    static for f in shape\n      n = n +% 1\n    return n\n"
                                      "fn idle()\n  return\nstatic table Samples\n  sample\n"
                                      "family SelectSample(name, rows=Samples)\n"
                                      "  static for worker in rows\n    fn name():word\n      let out:word\n"
                                      "      parallel worker(0,out) | idle()?\n      return out\n"
                                      "fragment Increment dst\n  static for high in Edges\n"
                                      "    guard word(high +% 1) == 256\n    value:Cell := high\n    expand AddOne dst value\n")
    (helper / "meter.vive").write_text("frame Counter n:word\nstate ready n\nend\n")
    (app / "typed.vive").write_text("fn keep(edit x:Vector<word>)\n  return\n"
                                    "fn read(edit some:Option<u8>):word => word(option_take(edit some)?)?\n")
    (helper / "schema.vive").write_text("bytefields Header 7 tag:u16be@1\n")
    (helper / "raw.vive").write_text("import schema.vive\n"
                                     "proc bump in x:word y?:word ok = y err =\n"
                                     "  add y x 1\n  return ok\nend\n")
    (app / "lib.vive").write_text("type Cell = u16\nstatic table Edges\n  u8.max\n"
                                  "fn Vector(n:word):word => n + 1\n"
                                  "frame Spare cell:word\nend\nfamily Hold\n"
                                  "  static for name Layout in [hold Vector, second Spare]\n"
                                  "    fn name(%Counter.ready, %{Layout})\n      return\ninstantiate Hold\n"
                                  "fn incremented():word\n  let n:word\n  Increment n\n  return n\n"
                                  "fn sample(n:word):word => 4 + n\ninstantiate SelectSample(read_sample)\n"
                                  "codes Labels = first last\ninstantiate CountRows Head\n"
                                  "fn size():word\n  report := Report(0, count<word>()?)\n  return report.last\n"
                                  "proc tag in src:bytes v?:word ok = v err =\n"
                                  "  bytes.read v src Header.tag ?\n  add v v Header.extent\n  return ok\nend\n"
                                  "codes Option = None=7 Some\n"
                                  "fn main():word\n"
                                  "  guard Option::Some == 8\n"
                                  "  guard read_sample()? == 4\n"
                                  '  n := Vector(ascii_decimal("35", Counter()?)?)?\n'
                                  "  invoke bump n y ?\n"
                                  "  seen := 0\n  Twice y\n  guard seen == 1\n"
                                  "  let value:Option<u8> = Some(u8(y)?)\n"
                                  "  return read(edit value)?\n")
    lib = app / "lib.vive"
    files, candidate = propose([app], draft)
    worker = candidate[lib]
    for changed in (worker.replace("%Counter.ready", "%Counter"),
                    worker.replace("import helper.meter (Counter)", "pub frame Counter n:word\n  state ready n")):
        files[lib].issues.clear()
        check_project(vive, app, files, candidate | {lib: changed}, [])
        assert any("hold changed frame" in issue for issue in files[lib].issues)
    if main(["--write", str(app)], draft=draft, vive=vive):
        raise RuntimeError("sibling dependency needs migration review")
    assert run(vive, "run", app, "--entry", "main") == {"status": "ok", "result": 74}
    assert run(vive, "run", app, "--entry", "size")["result"] == 2
    assert run(vive, "run", app, "--entry", "incremented")["result"] == 256
    assert run(vive, "run", app, "--entry", "tag", "--inputs", "hex:ff0102")["result"] == 265


def package_conflict(work, draft, vive):
    """A rejected preview locates the public worker after expansion and its sibling type."""
    work.mkdir()
    manifest = work / "vive.toml"
    manifest.symlink_to("manifest")
    manifest.write_text('[package]\nname="queue"\nversion="1"\nsources=["types.vive","workers.vive"]\n')
    types, workers = work / "types.vive", work / "workers.vive"
    types.write_text("type Editor = u8\n")
    workers.write_text("family Marker(name)\n  fn name():word => 7\ninstantiate Marker(extra)\n"
                       "pub fn Editor(x:word):word => x\n")
    with redirect_stderr(StringIO()) as error:
        assert main(["--write", str(work)], draft=draft, vive=vive) == 1
    message = error.getvalue()
    assert f" {workers.resolve()}:4:" in message and f" {types.resolve()}" in message, message
    assert "language" not in manifest.read_text()

    # One caller uses the name for both a type and an interface.
    workers.write_text("family Declare Trait\n  interface {Trait}\n    apply(self:&Self, x:word) -> :word\n"
                       "instantiate Declare Editor\nstruct Counter n:word\n"
                       "private fn offset(c:&Counter, x:word) -> :word = c.n +% x\n"
                       "impl Editor for Counter\n  apply = offset\n")
    client = work / "client"
    client.mkdir()
    (client / "vive.toml").write_text('[package]\nname="client"\nversion="1"\nsources=["lib.vive","step.vive"]\n'
                                      '[dependencies]\nqueue={path=".."}\n')
    shared = client / "apply.vive"
    shared.write_text("interface Plus\n  apply(self:&Self, x:word) -> :word\n"
                      "fragment Check enabled obj\n  u16 := fn(x:word):word => x +% 40\n"
                      "  static if enabled == 1\n    static for op in [apply]\n"
                      "      static for arg in [0]\n        guard obj.{op}({arg})? == u16({arg})?\n"
                      "fragment Use Trait method obj input\n"
                      "  static for target op item enabled in [Trait method obj 1, Plus apply extra 0]\n"
                      "    static if enabled == 1\n      return {target}.{op}(item,input.bits)?\n")
    (client / "step.vive").write_text('import "apply.vive"\n'
                                      "type workers_Editor = word\n"
                                      "static for Trait in [Editor]\n  private interface {Trait}\n"
                                      "    step(self:&Self, x:word) -> :word\n"
                                      "fn Pass(x:word,n:word):word => x + n\n"
                                      "pub fn next(x:Editor):word\n  using bump:Editor := fn n => n +% 1\n"
                                      "  Score := 8\n  guard Score.Pass(1)? == 9\n"
                                      "  expected := fn(n:word):word => n + 7\n  guard expected(35)? == 42\n"
                                      "  c := Counter(40)\n  guard Editor.apply(c,0)? == 40\n"
                                      "  expand Check 1 c\n"
                                      "  using extra:Plus := fn n => n +% 2\n  expand Use Editor step bump x\n")
    caller = client / "lib.vive"
    caller.write_text('import "apply.vive"\n'
                      "static table Paint\n  apply\n"
                      "variant Grade<T> = Pass n:T | Fail derive copy forget\ntype Score = Grade<word>\n"
                      "type expected = u16\nprivate fn expected(queue:word):word => queue +% 40\n"
                      "pub fn count(x:Editor):word\n  queue := Counter(40)\n"
                      "  using extra:Plus := fn n => n +% 41\n"
                      "  guard extra.apply(0)? == expected(1)?\n  expand Check 0 queue\n"
                      "  static if 0\n    guard queue.apply(1)? == expected(1)?, u16(1)? == 41\n    static for op in Paint\n"
                      "      guard queue.{op}(0)? == 40\n"
                      "      guard Editor.{op}(queue,1)? == 41\n"
                      "  static for Trait in [Editor]\n    expand Use {Trait} apply queue x\n")
    assert main(["--write", str(client)], draft=draft, vive=vive) == 0
    for delta in (0, 1):
        if delta:
            shared.write_text(shared.read_text().replace("enabled == 1", "enabled == 0"))
            caller.write_text(caller.read_text().replace("static if false", "static if true"))
        assert run(vive, "run", client, "--entry", "count", "--inputs", "2")["result"] == 42 + delta
        assert run(vive, "run", client, "--entry", "next", "--inputs", "2")["result"] == 3 + delta


def versioned_dependencies(work, draft, vive):
    """Different codecs provide the workers, types and templates used by this client."""
    work.mkdir()
    for version, body in (("1", "type Small = u8\ntype wide = Small\ntype Size = word\n"
                                "pub fn small():Small => 7\npub fn Wide(x:word):word => x + 17\n"
                                "pub fn Convert(x:word):word => x + 1\n"),
                          ("2", "type Wide = u16\npub fn wide():Wide => 256\n")):
        library = work / version
        library.mkdir()
        (library / "vive.toml").write_text(f'[package]\nname="codec"\nversion="{version}"\n')
        (library / "lib.vive").write_text(body)
    bridge, app = work / "bridge", work / "client"
    bridge.mkdir()
    app.mkdir()
    (bridge / "vive.toml").write_text('[package]\nname="bridge"\nversion="1"\ntemplates=["lib.vive"]\n'
                                      f'[dependencies]\ncodec={json.dumps(str(work / "2"), ensure_ascii=False)}\n')
    (bridge / "lib.vive").write_text('codes Wide = Seed=9\nfamily Convert(name, Key)\n'
                                     '  pub fn name(x:Key):word => word(Key(word(x))?)\n'
                                     'pub fn relay():word => word(wide()?)\n')
    (app / "vive.toml").write_text('dependencies={bridge={path="../bridge"},codec={path="../1"}}\n'
                                   '[package]\nname="client"\nversion="1"\nsources=["lib.vive"]\n'
                                   '[[module]]\nname="bridge"\ncore=["other.vive"]\n'
                                   '[[exports]]\nprocedures="Commands::*"\n[native]\nlocal=["vive_Commands::*"]\n')
    (app / "other.vive").write_text("pub fn relay():word => 42\n")
    lib = app / "lib.vive"
    lib.write_text("private type codec = Size\ntype small = u16\ncodes Commands = Wide small wide\ninstantiate Convert(convert, Wide)\n"
                   "pub fn sum(a:wide,b:Wide):codec => word(Wide(word(a))?) + convert(b)?\n"
                   "family wide(name)\n  pub fn name():word => Convert(sum(small()?,wide()?)?)? + relay()? + Wide::Seed\n"
                   "instantiate wide(main)\n")
    files, candidate = propose([app], draft)
    candidate[lib] = candidate[lib].replace("b:Wide_type", "b:u16")
    check_project(vive, app, files, candidate, [])
    assert any("sum changed parameters" in issue for issue in files[lib].issues)
    assert main(["--write", str(app)], draft=draft, vive=vive) == 0
    assert run(vive, "run", app, "--entry", "main")["result"] == 563
    assert run(vive, "run", app, "--entry", "Wide", "--inputs", "3")["result"] == 20
    library = work / "client.so"
    run(vive, "package", "build", app, "--kind", "shared", "-o", library, "--cache", work / "cache")
    exports = ctypes.CDLL(str(library))
    for fn, result, expected in ((exports.vive_small, ctypes.c_uint8(), 7),
                                 (exports.vive_wide, ctypes.c_uint16(), 256)):
        fn.restype = ctypes.c_bool
        assert fn(ctypes.byref(result)) and result.value == expected


def feature_exports(work, draft, vive):
    """Two features supply the same worker without exporting it by default."""
    dep, app = work / "math", work / "calc"
    dep.mkdir()
    app.mkdir()
    (dep / "vive.toml").write_text('[package]\nname="math"\nversion="1"\n'
                                   '[features]\nwide={sources="extra"}\ndirect={sources="worker"}\n')
    (dep / "lib.vive").write_text("pub fn base():word => 0\n")
    (dep / "extra.vive").write_text("import worker.vive\n")
    worker = dep / "worker.vive"
    worker.write_text("private fn same<T:key>(field:T):T => field\n"
                      "pub fn plus(n:word):word => same<word>(n)? + 3\n")
    (app / "vive.toml").write_text('[package]\nname="calc"\nversion="1"\nsources=[]\n'
                                   '[features.eval]\nsources=["main.vive"]\n'
                                   '[dependencies]\nmath={path="../math",features=["wide","direct"]}\n')
    (app / "main.vive").write_text("pub fn main():word => plus(5)?\n")
    files, candidate = propose([app], draft, ["eval"])
    candidate[worker] = candidate[worker].replace("field:T):T", "field:word):word")
    check_project(vive, app, files, candidate, ["eval"])
    assert any("same no longer uses its type parameter" in issue for issue in files[worker].issues)
    assert main(["--write", str(app), "--feature", "eval"], draft=draft, vive=vive) == 0
    assert run(vive, "run", app, "--feature", "eval", "--entry", "main")["result"] == 8
    assert "plus" not in {s["name"] for s in run(vive, "signature", dep)["signatures"]}
    assert run(vive, "signature", dep, "--feature", "wide", "--entry", "plus")["signatures"]


def linked_package(app, draft, vive):
    """The entry module supplies a family argument and two types used locally."""
    name = "𠮷/worker.vive"
    worker = app / name
    worker.parent.mkdir(parents=True)
    (app / "vive.toml").write_text('module=[{name="reader",core=["lib.vive"]}]\n'
                                   '[package]\nname="app"\nversion="1"\n')
    (app / "lib.vive").write_text(f'pub import "{name}"\ntype Unit = u16\ntype ByteKey = u8\n'
                                  "type WideKey = u32\n"
                                  "instantiate Build(width)\npub fn main():word\n"
                                  "  value := u8(7)\n  invoke keep(value)?\n"
                                  "  return word(value) + width()? + wide()?\n")
    worker.write_text("proc keep in n:ByteKey ok n err n\n  return ok\nend\n"
                      "static for start in [Wide]\n  type Counter = {start}Key\n"
                      "fn wide():word => sizeof<Counter>()\n"
                      "family Build(name)\n  type {name}Item = Unit\n  fn name():word => sizeof<{name}Item>()\n")
    files, candidate = propose([app], draft)
    candidate[worker] = candidate[worker].replace("err n", "err -")
    check_project(vive, app, files, candidate, [])
    assert any("keep changed frame" in issue for issue in files[worker].issues)
    assert main(["--write", str(app)], draft=draft, vive=vive) == 0
    assert run(vive, "run", app, "--entry", "reader.main")["result"] == 13
    names = {s["name"] for s in run(vive, "signature", app)["signatures"] if s["public"]}
    assert "wide" in names and "reader.wide" not in names


def sibling_frame(work, draft, vive):
    work.mkdir()
    (work / "vive.toml").write_text('[package]\nname="counter"\nversion="1"\nsources=["peer.vive"]\n'
                                    '[[module]]\nname="sample"\nsurface=["lib.vive"]\n'
                                    '[[module]]\nname="meter"\ncore=["frame.vive","step.vive"]\n')
    (work / "peer.vive").write_text("record Counter value:word\n"
                                    "proc bump in n:word ok = err =\n  add n n 1\n  return ok\nend\n"
                                    "fragment Bump\n  static for layout in [Counter Spare]\n"
                                    "    if try invoke bump(%{layout}.ready) then invoke bump(%{layout})?\n"
                                    "pub fn residue(Counter:word):word\n"
                                    "  n := 0\n  if try invoke bump(n: %Counter.ready) then n = n + 17 % Counter\n"
                                    "  expand Bump\n  return n\n")
    (work / "step.vive").write_text("pub fn step():word\n  Scale := fn(n:word):word => n + 1\n  return Scale(255)?\n")
    (work / "frame.vive").write_text("type Scale = u8\nframe Counter n:word\nexpose n\nstate ready n\nend\n"
                                     "frame Spare n:word\nexpose n\nstate ready n\nend\n")
    (work / "lib.vive").write_text("frame module sample;\nfn keep(%Counter.ready) { return; }\n"
                                   "pub fn hold(\n  %Counter.ready) { invoke keep(%Counter.ready)?; return; }\n")
    assert main(["--write", str(work)], draft=draft, vive=vive) == 0
    assert run(vive, "run", work, "--entry", "residue", "--inputs", "5")["result"] == 7
    assert run(vive, "run", work, "--entry", "meter.step")["result"] == 256
    row, = run(vive, "signature", work, "--entry", "sample.hold")["signatures"]
    assert row["frame"]["entry"] == ["%meter.Counter.ready"]


def selected_package(work, draft, vive, library="selections", client="selected_inputs"):
    provider, app = work / "selections", work / "selected"
    provider.mkdir(parents=True)
    app.mkdir()
    (provider / "vive.toml").write_text('package = {name="selections", version="1", templates=["lib.vive"]}\n')
    (app / "vive.toml").write_text('package.name="selected"\npackage.version="1"\npackage.sources="lib"\n'
                                  '[[module]]\nname = "units"\nsurface = ["units.vive"]\n'
                                  '[dependencies]\nselections = { path = "../selections" }\n')
    source = (HERE / f"{library}.vive491").read_text()
    rows = "[Order clz ctz u8.max]"
    source = source.replace("in Mixed", "in " + rows).replace("rows=Mixed", "rows=" + rows)
    (provider / "lib.vive").write_text(source)
    shutil.copyfile(HERE / "units.vive491", app / "units.vive")
    # The dependency supplies the file imported on the first line.
    source = (HERE / f"{client}.vive491").read_text().partition("\n")[2]
    (app / "lib.vive").write_text(source)
    assert main(["--write", str(app)], draft=draft, vive=vive) == 0
    assert run(vive, "run", app, "--entry", "main")["result"] == OUTCOMES[client]


def type_only_dependency(work, draft, vive):
    events, app = work / "events", work / "monitor"
    events.mkdir()
    app.mkdir()
    (events / "vive.toml").write_text('[package]\nname="events"\nversion="1"\n')
    (events / "lib.vive").write_text("variant DoorEvent<T> = Closed | Open value:T derive copy forget\n")
    (app / "vive.toml").write_text('[package]\nname="monitor"\nversion="1"\nsources=["lib.vive","door.vive"]\n'
                                   '[dependencies]\nevents="../events"\n')
    (app / "door.vive").write_text("types Door: Event\nfn opened():Event<word>\n"
                                   "  let e:Event<word> = Open(9)\n  return move e\n")
    (app / "lib.vive").write_text("import door.vive\ntypes Door: Event\ncodes Event = Closed=3 Open\n"
                                  "fn main():word\n  let e:Event<word> = opened()?\n  match e\n"
                                  "    Closed => return Event::Closed\n    Open(n) => return Event::Open + n\n")
    assert main(["--write", str(app)], draft=draft, vive=vive) == 0
    assert run(vive, "run", app, "--entry", "main")["result"] == 13


def catalog_package(work, draft, vive, profile):
    ports, client = work / "ports", work / "client"
    ports.mkdir(parents=True)
    client.mkdir()
    roots = {
        "flat": "",
        "named": '[[module]]\nname="names"\ncore=["codes.vive"]\n[features.lookup]\nsources="lib"\n',
        "optional": 'sources = "types"\n[features]\nlookup={sources="lib"}\nnames={sources="codes"}\n',
    }[profile]
    (ports / "vive.toml").write_text('[package]\nname = "ports"\nversion = "1"\n' + roots)
    (ports / "lib.vive").write_text("pub import types.vive\npub import codes.vive\ntypes Port: *\n"
                                     "pub fn local(p:&A<word>):word\n  codes: PortB::*\n"
                                     "  return PortA::Ready + A::Idle + 10 * Idle\n")
    kind = "sealed" if profile == "optional" else "private"
    (ports / "types.vive").write_text(f"static for lane in [A, B]\n  {kind} variant Port{{lane}}<T> = Ready value:T | Idle\n"
                                       "pub fn open():PortA<word>\n  let port:PortA<word> = Ready(4)\n  return move port\n"
                                       "codes Fee columns cost:f32\n  Paid 2.0\n")
    role = "p:&PortA<word>" if profile == "flat" else ""
    (ports / "codes.vive").write_text("codes PortA = Ready=3 Idle\nprivate variant Fee = Due | Paid\n"
                                      f"pub fn ready({role}):word => PortA::Ready\n")
    features = {"flat": "", "named": ', features = ["lookup"]',
                "optional": ', features = ["lookup", "names"]'}[profile]
    manifest = client / "vive.toml"
    manifest.write_text('[package]\nname = "client"\nversion = "1"\n'
                        f'[dependencies]\nports = {{ path = "../ports"{features} }}\n')
    catalog = "ready(&port)?" if role else "PortA::Ready"
    (client / "lib.vive").write_text("types Port: *\ncodes A = Ready=5 Idle\n"
                                    "pub fn read(p:&A<word>):word => A::Ready\n"
                                    "pub fn main():word\n  using port := open()?\n"
                                    f"  n := {catalog} + read(&port)? + 10 * local(&port)?\n"
                                    "  static for k cost in Fee\n    n += cost\n  return n\n")
    assert main(["--write", str(client)], draft=draft, vive=vive) == 0
    # The static tuple carries the IEEE binary32 bits of 2.0.
    assert run(vive, "run", client, "--entry", "main")["result"] == 0x40000000 + 118
    if features:
        manifest.write_text(manifest.read_text().replace(features, ""))
    if profile == "named":
        api = run(vive, "signature", ports, "--feature", "lookup")["signatures"]
        names = {s["name"] for s in api if s["public"]}
        assert "names.ready" in names and "ready" not in names
        (client / "lib.vive").write_text("import ports (PortA)\npub fn main():word => PortA::Ready\n")
        assert run(vive, "run", client, "--entry", "main")["result"] == 3
    elif profile == "optional":
        (client / "lib.vive").write_text("import ports (PortA, open)\n"
                                         "pub fn read(p:&PortA<word>):word => 2\n"
                                         "pub fn main():word\n  using p := open()?\n  return read(&p)?\n")
        assert run(vive, "run", client, "--entry", "main")["result"] == 2


def archived(source, directory, files):
    directory.mkdir()
    for name in files:
        original = subprocess.check_output(["git", "show", f"{REVISION}:{source}/{name}"], cwd=ROOT)
        (directory / name).write_bytes(original)


def native_exports(work, draft, vive):
    project = work / "native_services"
    archived("core/tests/integration/packages/native_services", project, ("client.vive", "client.c", "vive.toml"))
    # An empty package exports these services and a worker named like the
    # mutex type. The original C client still needs vv_owned_Mutex.
    worker = work / "worker"
    worker.mkdir()
    (worker / "vive.toml").write_text('[package]\nname="worker"\nversion="1"\n')
    (worker / "lib.vive").write_text("pub fn Mutex(x:word):word => x + 17\nstruct Inner key:word\n"
                                      "struct Outer item:Inner\npub fn nested(x:&Outer):word => x.item.key\n")
    facade = work / "facade"
    facade.mkdir()
    headers = (project / "vive.toml").read_text().split("[native.headers]", 1)[1]
    (facade / "vive.toml").write_text('[package]\nname="facade"\nversion="1"\nsources=[]\n'
                                       '[dependencies]\nhost="../native_services"\nworker="../worker"\n'
                                       '[native.headers]' + headers + '\n[[exports]]\n'
                                       'aliases={Mutex="vive_extra",nested="vive_nested"}\n')
    assert main(["--write", str(facade)], draft=draft, vive=vive) == 0
    assert run(vive, "run", facade, "--entry", "Mutex", "--inputs", "3")["result"] == 20
    library, client = project / "host.a", project / "host"
    (project / "nested.c").write_text('#include "native_services.h"\nint main(void) {\n'
                                      '  vv_obj_Inner i = {23}; vv_obj_Outer x = {i}; uint64_t n;\n'
                                      '  return !vive_nested(&x, &n) || n != 23;\n}\n')
    for package, clients in ((project, ["client.c"]), (facade, ["client.c", "nested.c"])):
        run(vive, "package", "build", package, "--kind", "static", "--header",
            project / "native_services.h", "-o", library, "--cache", work / "cache")
        for name in clients:
            subprocess.run(["cc", "-std=c11", "-I", ROOT / "core/runtime", project / name,
                            library, "-lm", "-pthread", "-o", client], check=True)
            subprocess.run([client], cwd=project, check=True)


def native_values(work, draft, vive):
    """Replay independent boundary cases through the original C word interface."""
    app = work / "packets"
    archived("surface/tests/public-outcomes", app, ("contracts.vive", "entry.vive", "cases.json"))
    corpus = json.loads((app / "cases.json").read_text())
    with (app / "entry.vive").open("a") as source:
        source.write("pub domain Delta = -3..3;\npub record Box { delta:Delta; signal:c.Signal; }\n"
                     "pub mirror(box:Box)->Box => box;\n")
    (app / "api.vive").write_text("module branch; pub sum Choice { Hit(word,word), Miss }\n"
                                  "pub choose(x:word)->Choice exits ok(a,b)=Hit(b,a), err()=Miss;\n")
    (app / "body.vive").write_text("module branch; implements choose(x) {\n"
                                   "  if x==0 { return Miss(); } return Hit(x,21); }\n")
    aliases = [f'"entry.{n}"="vive_{n}"' for n in [*corpus["dimensions"], "mirror"]]
    flat = work / "flat"
    flat.mkdir()
    (flat / "vive.toml").write_text('[package]\nname="flat"\nversion="1"\nsources=["lib.vive","types.vive"]\n')
    (flat / "types.vive").write_text("type Mode = u8\n")
    (flat / "lib.vive").write_text("module flat; import flags; pub extent()->word => 2;\n"
                                   "pub interface Mode { read(self:&Self) -> result:word; }\n")
    (flat / "flags.vive").write_text("module flags; pub type Key = word; pub bit(x:bool)->bool => x;\n"
                                     "pub narrow(x:i8)->i8 => x;\n")
    (app / "vive.toml").write_text('[package]\nname="packets"\nversion="1"\n'
        'description="""\n"branch.choose"="vive_choose"\n"""\n'
        '[dependencies]\nflat={path="../flat"}\n'
        '[[module]]\nname="contracts"\nsurface=["contracts.vive"]\n'
        '[[module]]\nname="entry"\nsurface=["entry.vive"]\n'
        '[[module]]\nname="branch"\ninterface="api.vive"\nsurface=["body.vive"]\n'
        '[[exports]]\nprefix="vive_test_"\nprocedures=["module_5_flags_bit","module_5_flags_narrow"]\n'
        'aliases={"branch.ch\\u006fose"="vive_choose", ' + ", ".join(aliases) + '}\n')
    assert main(["--write", str(app)], draft=draft, vive=vive) == 0
    assert run(vive, "run", app, "--entry", "branch.choose", "--inputs", "9")["result"] == {
        "tag": "Hit", "payload": [9, 21]}

    source = ['#include "exports.h"', '#include <assert.h>', 'int main(void) { uint64_t a, b;',
              '  assert(vive_test_module_5_flags_bit(1, &a) && a == 1);',
              '  assert(!vive_test_module_5_flags_bit(2, &a) && a == 1);',
              '  assert(vive_test_module_5_flags_narrow(UINT64_MAX, &a) && a == UINT64_MAX);',
              '  assert(!vive_test_module_5_flags_narrow(128, &a) && a == UINT64_MAX);',
              '  assert(vive_choose(9, &a, &b) && a == 21 && b == 9);',
              '  assert(!vive_choose(0, &a, &b) && a == 21 && b == 9);',
              '  assert(vive_mirror(UINT64_MAX, 1, &a, &b) && a == UINT64_MAX && b == 1);',
              '  assert(!vive_mirror(4, 0, &a, &b) && a == UINT64_MAX && b == 1);']
    for case in corpus["cases"]:
        entry, expect = case["entry"], case["expected"]
        count = corpus["dimensions"][entry][1]
        success = expect["status"] == "returned"
        args = [f"{x}ULL" for x in case["inputs"]] + [f"&v[{i}]" for i in range(count)]
        source.append("  { uint64_t v[] = {" + ", ".join(["99"] * count) + "};")
        source.append(f"    assert(vive_{entry}({', '.join(args)}) == {int(success)});")
        words = expect["words"] if success else [99] * count
        source.extend(f"    assert(v[{i}] == {value}ULL);" for i, value in enumerate(words))
        source.append("  }")
    (app / "client.c").write_text("\n".join([*source, "}\n"]))
    library, client = app / "host.a", app / "host"
    run(vive, "package", "build", app, "--kind", "static", "--header", app / "exports.h",
        "-o", library, "--cache", work / "cache")
    subprocess.run(["cc", "-std=c11", "-I", ROOT / "core/runtime", app / "client.c",
                    library, "-lm", "-pthread", "-o", client], check=True)
    subprocess.run([client], cwd=app, check=True)


def composed_owners(work, draft, vive):
    directory = work / "composition"
    archived("surface/tests/modules/composition", directory,
             ("entry.vive", "capture.vive", "boxes.vive", "provider.vive", "host-provider.vive"))
    entry, capture = directory / "entry.vive", directory / "capture.vive"
    assert main(["--write", str(entry), str(capture), "--core-library", str(directory / "host-provider.vive")],
                draft=draft, vive=vive) == 0
    assert run(vive, "run", entry, "--entry", "compute", "--inputs", "hex:0003", "2")["result"] == {
        "tag": "Ok", "payload": [-3]}
    for proc in ("throughPair", "throughBatch"):
        assert run(vive, "run", entry, "--entry", proc, "--inputs", "-7")["result"] == -7
        assert run(vive, "run", entry, "--entry", proc, "--inputs", "127")["status"] == "err"
    tree = '{"groups":[{"members":[{"value":3},{"value":11}]}]}'
    assert run(vive, "run", capture, "--entry", "run", "--inputs", tree, "0")["result"] == 11


def stored_delivery(work, draft, vive):
    directory = work / "origin"
    archived("surface/tests/context/owner-origin", directory, ("source.vive", "provider.vive"))
    source = directory / "source.vive"
    assert main(["--write", str(source), "--core-library", str(directory / "provider.vive")],
                draft=draft, vive=vive) == 0
    # Provider and caller declare the two owner-bearing tags in opposite orders.
    for mode, expected in ((0, 7), (1, 254), (2, None)):
        reply = run(vive, "run", source, "--entry", "run", "--inputs", "3", "7", str(mode))
        if expected is None:
            assert reply["status"] == "err" and reply["result"] is None, reply
        else:
            assert reply["result"] == {"tag": "Ok", "payload": [expected]}, reply

    origin = "surface/tests/libraries/variant-results"
    tree = work / "tree" / origin
    tree.parent.mkdir(parents=True)
    (work / "tree/core").symlink_to(draft / "core", target_is_directory=True)
    archived(origin, tree, ("client.vive", "provider.vive"))
    provider, client = tree / "provider.vive", tree / "client.vive"
    # The package manifest selects the library on the first line of this file.
    store = provider.read_text().split("\n", 1)[1]
    assert main(["--write", str(client), "--core-library", str(provider)], draft=draft, vive=vive) == 0
    for offered, expected in ((42, 43), (41, 0)):
        assert run(vive, "run", client, "--entry", "score", "--inputs", "42", str(offered))["result"] == expected

    producer, scale, reader = tree / "store", tree / "scale", tree / "reader"
    for pkg, name in ((producer, "dépôt"), (scale, "barème")):
        pkg.mkdir()
        (pkg / "vive.toml").write_text(f'[package]\nname="{name}"\nversion="1"\n[dependencies]\nstd={{modules="btree_set"}}\n')
    reader.mkdir()
    (producer / "lib.vive").write_text(store)
    (scale / "lib.vive").write_text("types BTreeSet: Replace\nfn tally(take item:Replace<word>, added moved:word):word\n"
                                    "  match item\n    Inserted => return added\n"
                                    "    Displaced(key) => return moved + key\n    Refused(key) => return 256 + key\n")
    (reader / "vive.toml").write_text('[package]\nname="reader"\nversion="1"\n[dependencies]\n'
                                      '"dépôt"={path="../store"}\n"barème"={path="../scale"}\n')
    (reader / "lib.vive").write_text("types BTreeSet: Replace\ncodes Replace = Added=7 Moved\n"
                                     "fn score(resident candidate:word):word\n"
                                     "  let item:Replace<word> = replace_key(resident,candidate)?\n"
                                     "  return tally(move item, Replace::Added, Replace::Moved)?\n")
    assert main(["--write", str(reader)], draft=draft, vive=vive) == 0
    for offered, expected in ((42, 50), (41, 7)):
        assert run(vive, "run", reader, "--entry", "score", "--inputs", "42", str(offered))["result"] == expected


def window_arguments(work, draft, vive):
    directory = work / "windows"
    archived("surface/tests/libraries/word-spans/windows", directory, ("source.vive", "provider.vive"))
    path = directory / "source.vive"
    selected = ["--core-library", str(directory / "provider.vive")]
    assert main(["--write", str(path), *selected], draft=draft, vive=vive) == 0
    for entry, args in (("endpoint_order", []), ("ordered", ["0", "2", "0"])):
        reply = run(vive, "run", path, "--entry", entry, "--inputs", "span:10,20", *args)
        assert reply["result"] == {"tag": "Err", "payload": [0]}
    # A reversed window refuses before the same later error can propagate.
    reply = run(vive, "run", path, "--entry", "ordered", "--inputs", "span:10,20", "2", "1", "0")
    assert reply["status"] == "err" and reply["result"] is None, reply

    mutable = work / "mutable"
    source = "surface/tests/libraries/mutable-bytes"
    archived(source, mutable, ("provider.vive",))
    archived(source + "/windows", mutable / "windows", ("candidate.vive",))
    path = mutable / "windows/candidate.vive"
    assert main(["--write", str(path), "--core-library", str(mutable / "provider.vive")], draft=draft, vive=vive) == 0
    # Both bounds and the later value edit the parent of the requested window.
    args = (vive, "run", path, "--entry", "ordered", "--inputs", "hex:0a141e28")
    reply = run(*args, "2", "4", "104")
    assert reply["result"] == {"tag": "Ok", "payload": [104]} and reply["mutableBytes"] == [[103, 102, 104, 40]]
    reply = run(*args, "4", "2", "104")
    assert reply["status"] == "err" and reply["mutableBytes"] == [[101, 102, 30, 40]]


def linked_sdk(work, draft, vive):
    sdk = work / "reader"
    sdk.mkdir(parents=True)
    for layer in ("core", "surface"):
        (sdk / layer).symlink_to(draft / layer, target_is_directory=True)

    single = work / "single"
    std = single / "core/std"
    std.mkdir(parents=True)
    (std.parent / ".lake").symlink_to(draft / "core/.lake", target_is_directory=True)
    (std / "swap.vive").symlink_to(draft / "core/std/swap.vive")
    swap = ("import std/swap.vive\npub fn main():word\n  left := 7\n  right := 9\n"
            "  swap(edit left, edit right)?\n  return left * 10 + right\n")
    order = (HERE / "slice_order.vive491").read_text()
    client = work / "sort.vive"
    for reader, text, expected in ((sdk, order, OUTCOMES["slice_order"]), (single, swap, 97)):
        client.write_text(text)
        _, edits = propose([client], reader, vive=vive)
        assert set(edits) == {client}
        client.write_text(edits[client])
        assert run(vive, "run", client)["result"] == expected

    app = work / "minima"
    app.mkdir()
    source, manifest = app / "lib.vive", app / "vive.toml"
    source.write_text("module minima; import std.order; pub lesser(a b:word) -> word => order.min(a,b);\n")
    manifest.write_text('[package]\nname="minima"\nversion="1"\n[dependencies]\nstd={modules=["std.order"]}\n'
                        '[[module]]\nname="minima"\nsurface=["lib.vive"]\n')
    _, edits = propose([app], sdk, vive=vive)
    assert set(edits) == {source, manifest}
    for path in (source, manifest):
        path.write_text(edits[path])
    assert run(vive, "run", app, "--entry", "minima.lesser", "--inputs", "7", "11")["result"] == 7

    packages = single / "core/packages"
    packages.mkdir()
    shutil.copytree(draft / "core/tools", single / "core/tools")
    for name in ("numpy", "cpython"):
        (packages / name).symlink_to(draft / "core/packages" / name, target_is_directory=True)
    source.write_text("pub fn count(args:word):word => py_args_count(args)?\n")
    manifest.write_text('[package]\nname="client"\nversion="1"\nsources=["lib.vive"]\n'
                        '[dependencies]\nnumpy={sdk=true}\n')
    _, edits = propose([app], single, vive=vive)
    assert set(edits) == {source, manifest}
    assert tomllib.loads(edits[manifest])["dependencies"]["cpython"] == {"sdk": True}


def collection_owners(work, draft, vive):
    direct, bag = work / "direct", work / "bag"
    archived("surface/tests/collections/direct", direct, ("identities.surface.vive", "deque.surface.vive"))
    archived("surface/tests/collections/opaque", bag, ("bag.vive", "probe.vive"))
    vector = work / "vector"
    archived("surface/tests/stdlib/vector", vector, ("application.vive",))
    archived("surface/tests/stdlib/vector/std", vector / "std", ("vector.vive",))
    edited = work / "edited"
    archived("surface/tests/stdlib/vector-views/control", edited, ("application.vive",))
    archived("surface/tests/stdlib/vector-views/control/std", edited / "std", ("vector.vive",))
    residents = work / "residents"
    archived("surface/tests/resources/resident-word-loans", residents, ("candidate.vive",))
    stored = work / "stored"
    archived("surface/tests/records/owned-wrappers/result-stored", stored, ("source.vive",))
    views = work / "views"
    archived("surface/tests/resources/nominal-views", views, ("candidate.vive",))
    old = draft / "core/.lake/build/bin/surfaceCompiler"
    identity = direct / "identities.surface.vive"
    # Insert an owner, replace it with an equal owner and drain the set.
    archived("core/bench/hash-set-replace", work / "replace", ("probe.vive",))
    replace = work / "replace/probe.vive"
    replace.write_text(replace.read_text().replace("../../std/", "std/"))
    deferred = replace.with_name("deferred.vive")
    deferred.write_text(replace.read_text().replace("call set_replace_result<owner>", "call recover") +
                        "\ncodes HashSetReturned = Inserted=1 Replaced Refused\n"
                        "fn status():word => HashSetReturned::Replaced\n"
                        "private proc recover in returned:HashSetReturned<owner> item?:owner ok item err item\n"
                        "  call set_replace_result<owner> returned item -> ok err\n"
                        "ok:\n  return ok\nerr:\n  return err\nend\n")
    entry = ["--entry", "set_replace_trace", "--inputs", "0", "0", "0", "5", "0", "2"]
    for path in (replace, deferred):
        assert run(old, "run", path, *entry)["result"] == 9085418138
        assert main(["--write", str(path)], draft=draft, vive=vive) == 0
        assert run(vive, "run", path, *entry)["result"] == 9085418138
    assert run(vive, "run", deferred, "--entry", "status")["result"] == 2
    for file, storage, inputs, result in (
        (identity, "owned_vector", ["7"], 7),
        (vector / "application.vive", "vector_transfer", ["3", "1", "3", "false"],
         {"tag": "Complete", "payload": [True, 258, 66822]}),
        (edited / "application.vive", "vector_transfer", ["2", "11", "22", "false"],
         {"tag": "Complete", "payload": [1, 2, 71714]}),
        (residents / "candidate.vive", "vector_transfer", ["1", "11", "0", "7"],
         {"tag": "Observed", "payload": [11, 7, 264]}),
        (stored / "source.vive", "owned_vector", ["3", "true", "0", "0"], {"tag": "Ok", "payload": [10]}),
        (bag / "probe.vive", "owned_vector", ["3", "1"], {"tag": "Observed", "payload": [3]}),
        (direct / "deque.surface.vive", "owned_deque", ["3", "7", "9", "false"], {"tag": "Ok", "payload": [583]}),
        (views / "candidate.vive", "owned_deque", ["7", "1", "11", "22"],
         {"tag": "Complete", "payload": [110, 2, 1122]}),
    ):
        provider = ["--core-library", str(draft / "core/std" / (storage + ".vive"))]
        entry = ["--entry", "run", "--inputs", *inputs]
        assert run(old, "run", file, *provider, *entry)["value"] == result
        assert main(["--write", str(file), *provider], draft=draft, vive=vive) == 0
        assert run(vive, "run", file, *entry)["result"] == result

    # A conversion fails while holding the record or either stored alternative.
    for policy, flow in ((0, 1), (0, 3), (1, 3)):
        reply = run(vive, "run", stored / "source.vive", "--entry", "run", "--inputs",
                    "3", "true", str(policy), str(flow))
        assert reply["status"] == "err" and reply["result"] is None, reply

    # len_zero refuses the conversion with the caller's vector still live.
    reply = run(vive, "run", edited / "application.vive", "--entry", "run", "--inputs", "2", "11", "22", "true")
    assert reply["status"] == "err" and reply["result"] is None, reply

    named = work / "named"
    archived("surface/tests/libraries/borrowed-bytes/admission", named,
             ("resource-identity.vive", "resource-identity-provider.vive"))
    client = named / "resource-identity.vive"
    selected = ["--core-library", str(named / "resource-identity-provider.vive")]
    assert run(old, "run", client, "--entry", "run", *selected)["value"] == 7
    assert main(["--write", str(client), *selected], draft=draft, vive=vive) == 0
    assert run(vive, "run", client, "--entry", "run")["result"] == 7

    source = identity.read_text()
    identity.write_text(source.replace("finish_right(move right)", "finish_left(move right)"))
    wrong = subprocess.run([vive, "check", identity], capture_output=True, text=True)
    assert wrong.returncode and "Right" in wrong.stderr and "Left" in wrong.stderr, wrong


def bundled_values(work, draft, vive):
    fields, collections = work / "fields", work / "collections"
    archived("surface/tests/stdlib/le", fields, ("client.vive",))
    archived("examples/stdlib", collections, ("vector.vive",))
    archived("surface/tests/modules/composition", collections / "loans", ("deque_helpers.vive",))
    caller, vector = fields / "client.vive", collections / "vector.vive"
    queue = collections / "loans/deque_helpers.vive"
    assert main(["--write", str(caller), str(vector), str(queue)], draft=draft, vive=vive) == 0
    reply = run(vive, "run", caller, "--entry", "read_be", "--inputs", "hex:1234", "2")
    assert reply["result"] == {"tag": "Ok", "payload": [0x1234]}
    reply = run(vive, "run", caller, "--entry", "write", "--inputs", "hex:fe", "1", "256")
    assert reply["result"] == {"tag": "Err", "payload": [1]} and reply["mutableBytes"] == [[254]]
    assert run(vive, "run", vector, "--entry", "run")["result"] == {"tag": "Ok", "payload": [1, 5]}
    for x, expected in ((3, 126), (5, 0)):
        assert run(vive, "run", queue, "--entry", "run", "--inputs", str(x))["result"] == expected

    # A native caller can borrow the imported vector and edit bound vectors.
    reader = work / "reader/focus-prefix-while.vive"
    archived("surface/tests/iteration/readonly-count-helpers", reader.parent, (reader.name,))
    assert main(["--write", str(reader)], draft=draft, vive=vive) == 0
    assert run(vive, "run", reader, "--entry", "run", "--inputs", "1", "11")["result"] == {
        "tag": "Found", "payload": [0]}
    subprocess.run([vive, "export-many", reader, work / "host", "prefix", "vive_prefix"], check=True)
    bound = work / "sdk/vector.vive"
    archived("surface/std", bound.parent, (bound.name,))
    provider = draft / "core/std/vector_transfer.vive"
    assert main(["--write", str(bound), "--core-library", str(provider)], draft=draft, vive=vive) == 0
    subprocess.run([vive, "export-many", bound, work / "host", "append", "vive_append"], check=True)

    package = work / "stdlib"
    archived("examples/stdlib", package, ("vive.toml", "bytes.vive", "deque.vive", "hashmap.vive",
                                          "hashset.vive", "search.vive", "vector.vive"))
    assert main(["--write", str(package)], draft=draft, vive=vive) == 0
    for module, fields in (("deque", [1, 5]), ("hashmap", [17, 15, 1])):
        result = run(vive, "run", package, "--entry", f"stdlib_{module}.run")["result"]
        assert result == {"tag": "Ok", "payload": fields}, result


def value_library(work, draft, vive):
    app = work / "text"
    archived("core/tests/integration/packages/value_imports", app, ("vive.toml", "lib.vive"))
    typed = work / "typed"
    shutil.copytree(app, typed)
    source = typed / "lib.vive"
    source.write_text(source.read_text() + "pub inspect(view src:Bytes)->utf8.Validation => utf8.validate(src);\n"
                      "pub min(a b:Limit)->Limit => b;\n")
    # These two packages must keep one nominal Validation type.
    peer = work / "validator"
    peer.mkdir()
    (peer / "vive.toml").write_text('[package]\nname="validator"\nversion="1"\n'
                                    '[dependencies]\n"std".modules=["std.utf8"]\ntext="../typed"\n'
                                    '[[module]]\nname="peer"\nsurface=["lib.vive"]\n')
    (peer / "lib.vive").write_text("module peer; import text.text as source; import std.utf8 as u;\n"
                                   "pub check(view input:Bytes)->u.Validation => source.inspect(input);\n")
    assert main(["--write", str(peer)], draft=draft, vive=vive) == 0
    assert run(vive, "run", peer, "--entry", "peer.check", "--inputs", "hex:ff")["result"] == {
        "tag": "Err", "payload": [0, 1]}
    assert run(vive, "run", typed, "--entry", "text.length", "--inputs", "hex:41", "3")["result"] == 1
    assert run(vive, "run", typed, "--entry", "text.min", "--inputs", "1", "3")["result"] == 3

    assert main(["--write", str(app)], draft=draft, vive=vive) == 0
    for data, expected in (("hex:41e282ac", 3), ("hex:ff", 0)):
        result = run(vive, "run", app, "--entry", "text.length", "--inputs", data, "3")
        assert result["result"] == expected, result

    archived("core/tests/integration/typed_modules", app / "query", ("selected.vive",))
    archived("surface/tests/libraries/utf8/controls", app / "custom", ("error-zero.vive",))
    target = app / "query/selected.vive"
    options = ["--core-library", str(app / "custom/error-zero.vive")]
    old = draft / "core/.lake/build/bin/surfaceCompiler"
    assert run(old, "run", target, "--entry", "valid", "--inputs", "hex:41", *options)["value"] is False
    assert main(["--write", str(target), *options], draft=draft, vive=vive) == 0
    assert run(vive, "run", target, "--entry", "valid", "--inputs", "hex:41")["result"] is False

    # A local provider with the same spelling must keep its own meaning.
    work = work / "shadow"
    (work / "std").mkdir(parents=True)
    (work / "std/utf8.vive").write_text("module std.utf8; pub domain Limit = 0..77; "
                                       "pub valid(x:Limit)->Limit => x;\n")
    source = work / "client.vive"
    source.write_text("module client; import std.utf8 as text; pub main()->text.Limit => text.valid(26);\n")
    assert main(["--write", str(source)], draft=draft, vive=vive) == 0
    assert run(vive, "run", source, "--entry", "main") == {"status": "ok", "result": 26}


def rounding(work, draft, vive):
    """Portable and native flushed_f32 workers need distinct qualifiers."""
    app = work / "rounding"
    archived("core/tests/integration/packages/ambient", app, ("client.vive", "formulas.vive", "vive.toml"))
    assert main(["--write", str(app)], draft=draft, vive=vive) == 0
    values = run(vive, "run", app, "--entry", "constants")["result"]
    assert list(map(int, values)) == [0, 0x3ff0000000000000, 0x8000000000000000, 0x7ff8000000000000]


def record_fields(work, draft, vive):
    root = work / "records"
    archived("surface/tests/records/bindings", root, ("public.vive", "shapes.vive", "discards.vive"))
    for name in ("public.vive", "discards.vive"):
        source = root / name
        assert main(["--write", str(source)], draft=draft, vive=vive) == 0
        assert run(vive, "run", source, "--entry", "run", "--inputs", "7", "true")["result"] == 8

    # The library receives fields. The enclosing fragment still constructs a Pair.
    copy = root / "copy"
    copy.mkdir()
    (copy / "vive.toml").write_text('[package]\nname="copy"\nversion="1"\n[dependencies]\n'
                                   'std = { modules = ["record_fields"] }\n')
    (copy / "lib.vive").write_text("record Pair a b:word derive copy forget\n"
                                  "fragment Copy(q,p,Shape=Pair)\n  tmp := Shape(5,6)\n"
                                  "  expand CopyFields(q,p,Shape)\n  q.a = tmp.a\n"
                                  "fn main():word\n  p := Pair(1,2)\n  q := Pair(3,4)\n"
                                  "  expand Copy(q,p)\n  return q.a *% 10 +% q.b\n")
    assert main(["--write", str(copy)], draft=draft, vive=vive) == 0
    assert run(vive, "run", copy, "--entry", "main")["result"] == 52

    # The generated product and imported catalog have the same spelling.
    provider = """codes Color = silver=7 gold=11
codes Weight = grain=7
codes Cost columns value:u8
  grain 25
type KeyCost = u8
family Make(Name, Stock=Weight, Items=Stock)
  struct Name a b c:word
  static table Weight
    grain 19
  static for group in [Items]
    static for key in [group]
      static for (label,n) in key
        fn sample():word => n
  private asm fn weight -> value:word
    target x86_64
    instructions
      static for group in [Weight Cost]
        static for (label,n) in group
          static if n < 19
            movq ${n}, %[value]
  end
asm fragment ToneRow
  static if true
    static for book in [Tone]
      static n := book::bronze
      movq ${n}, %[value]
fragment Add dst Source
  static for group in [Source Grade]
    static for (label,n) in group
      dst = dst +% n
"""
    client = """type KeyWeight = u8
types Key: Weight Cost
instantiate Make(Color)
struct Grade low high:word
codes Tone = bronze=13
private asm fn tone -> value:word
  target x86_64
  instructions
    expand ToneRow
end
static table Shades =
  static for group in [Color Tone]
    static for (label, n) in group
      (label,n)
fn total():word
  sum:word := 0
  static for (label,n) in Shades
    sum = sum +% n
  expand Add sum Color
  static for rank in [Cost::grain]
    sum = sum +% word(Cost.value[rank])
  return sum +% sample()? +% sizeof<Cost>()
"""
    source = root / "shades.vive"
    (root / "metal.vive").write_text(provider)
    source.write_text("imports metal\n" + client)
    dep, app = root / "metal", root / "shades"
    dep.mkdir()
    app.mkdir()
    (dep / "vive.toml").write_text('[package]\nname="metal"\nversion="1"\ntemplates=["lib.vive"]\n')
    (app / "vive.toml").write_text('[package]\nname="shades"\nversion="1"\nsources="lib"\n[dependencies]\nmetal="../metal"\n')
    (dep / "lib.vive").write_text(provider)
    (app / "lib.vive").write_text(client)
    assert run(draft / "core/.lake/build/bin/surfaceCompiler", "run", source, "--entry", "total")["value"] == 83
    for entry in (source, app):
        assert main(["--write", str(entry)], draft=draft, vive=vive) == 0
        assert run(vive, "run", entry, "--entry", "total")["result"] == 83

    # The shared draft export list includes both clients' providers.
    (root / "maker.vive").write_text("""family Emit Out
  static table Weight
    mass 19
  static for group in [Weight Size]
    static for (label,n) in group
      fn {Out}_{group}_{label}():word => n + sizeof<Size>()
""")
    (root / "basis.vive").write_text("record Size span:u8 derive copy forget\n")
    for name, n in [("box", 7), ("tube", 11)]:
        size = f"codes Size = span={n+1}\n" if name == "box" else f"static table Size\n  span {n+1}\n"
        (root / f"{name}_data.vive").write_text(f"static table Weight\n  mass {n}\n" + size)
        (root / f"{name}_route.vive").write_text(f"imports {name}_data\n")
        (root / f"{name}.vive").write_text(f"imports {name}_route maker basis\ninstantiate Emit {name}\n")
    source = root / "both.vive"
    source.write_text("imports box tube\nfn main():word => "
                      "box_Weight_mass()? + box_Size_span()? + tube_Weight_mass()? + tube_Size_span()?\n")
    assert run(draft / "core/.lake/build/bin/surfaceCompiler", "run", source, "--entry", "main")["value"] == 42
    assert main(["--write", str(source)], draft=draft, vive=vive) == 0
    assert run(vive, "run", source, "--entry", "main")["result"] == 42

    # Each caller selects the provider's fields, then its own product or code family.
    (root / "count.vive").write_text("record Header x y:word derive copy forget\n"
                                     "fragment Count(dst, suffix)\n  static for name in [Header P{suffix}]\n"
                                     "    static for (field, value) in name\n      dst +%= value +% 1\n")
    for owner, definition in [("pair", "record Pair x y:word derive copy forget"),
                              ("tags", "codes Pair = A=2 B=5 C=8")]:
        (root / f"{owner}.vive").write_text(f"imports count\n{definition}\nfn {owner}():word\n"
                                           "  n := 0\n  Count(n, air)\n  return n\n")
    source.write_text("imports pair tags\nfn main():word => pair()? *% 100 +% tags()?\n")
    assert run(draft / "core/.lake/build/bin/surfaceCompiler", "run", source, "--entry", "main")["value"] == 621
    assert main(["--write", str(source)], draft=draft, vive=vive) == 0
    assert run(vive, "run", source, "--entry", "main")["result"] == 621


def code_columns(work, draft, vive):
    shutil.copyfile(HERE / "palette.vive491", work / "palette.vive")
    (work / "check_price.vive").write_text("fragment CheckPrice(rate)\n  guard rate == 8\n")
    (work / "glyphs.vive").write_text("""codes Glyph columns text:bytes
  A "a"
  B "bc"
codes Tint = Red=8
table Ink
  columns units:u8
  6
end
table Price_A u8 offsets Ends u8
  7 9
  4
end
""")
    src = work / "colors.vive"
    src.write_text("""import check_price.vive
import palette.vive
import glyphs.vive
codes Order = A B
codes Ink = Red=5
instantiate Palette Colors
instantiate Layer Swatch
static codes Tags
  expand Labels()
end
static codes Marks columns color:u8 text:bytes
  expand Shade Warm
fn main():word
  guard sizeof<Swatch>() == 1
  guard Tags::Red_0 == 5 && Tags::Red_1 == 18
  guard Ink_units[0] == Ink::Red + 1
  return 100 * Colors::First.rank + 10 * Colors::First.color + Marks::Warm.color
fn spelling():word => Marks::Warm.text.len + Marks::Warm.text[3]
table Band u8
  7 3
end
table Fee u8
  4
end
fn prices()-> cost:word
  expand Prices(cost, A)
""")
    # Draft native rejects this byte cell and emits Colors_rank twice.
    old = draft / "core/.lake/build/bin/surfaceCompiler"
    entries = {"main": 155, "spelling": 103, "prices": 31}
    for entry, word in entries.items():
        assert run(old, "run", src, "--entry", entry)["value"] == word
    assert main(["--write", str(src)], draft=draft, vive=vive) == 0
    binary = work / "colors"
    for entry, word in entries.items():
        assert run(vive, "run", src, "--entry", entry)["result"] == word
        run(vive, "build", src, "-o", binary, "--entry", entry)
        assert run(binary)["rows"][0]["word"] == word


def imported_frames(work, draft, vive):
    root = work / "frames"
    caller = root / "tests/integration/callable"
    caller.parent.mkdir(parents=True)
    archived("core/std", root / "std", ("transform.vive", "bitmap.vive", "block_steps.vive"))
    archived("core/tests/integration/callable", caller, ("implement.vive",))
    target = caller / "implement.vive"
    assert main(["--write", str(target), str(root / "std/bitmap.vive")], draft=draft, vive=vive) == 0
    result = run(vive, "run", target, "--entry", "mask", "--inputs", "hex:0102", "17")
    assert result == {"status": "ok", "result": 2, "mutableBytes": [[19, 17]]}

    # Hoisting a slot introduces the type Row from member_fields.
    archived("core/tests/integration/checked_optimizer", root / "fields", ("member_fields.vive", "members.vive"))
    assert main(["--write", str(root / "fields/members.vive")], draft=draft, vive=vive) == 0

    # The slot entry calls a value body whose domain lives in a third file.
    tooling = root / "tooling"
    archived("core/tests/integration/tooling", tooling, ("arithmetic.vive", "middle.vive", "entry.vive"))
    entry, binary = tooling / "entry.vive", tooling / "compute"
    args = ("--entry", "compute", "--inputs", str(2**64 - 1))
    for compiler in (draft / "core/.lake/build/bin/surfaceCompiler", vive):
        if compiler == vive:
            assert main(["--write", str(entry)], draft=draft, vive=vive) == 0
        assert run(compiler, "run", entry, *args)["result"] == 6
        run(compiler, "build", entry, *args, "-o", binary)
        assert run(binary)["rows"][0]["word"] == 6


def lexical_modules(work, draft, vive):
    client, work = work / "app", work / "local"
    work.mkdir(parents=True)
    client.mkdir()
    (work / "vive.toml").write_text('[package]\nname="local"\nversion="1"\n'
                                    'sources=["left/main.vive","right/main.vive","left/local/inc.vive"]\n')
    (client / "vive.toml").write_text('[package]\nname="caller"\nversion="1"\n[dependencies]\nlocal={path="../local"}\n')
    worker = "module_12_local_2e_inc_add"
    (client / "lib.vive").write_text("calls module_12_local_2e_inc: add\nfn bump(n:word):word\n"
                                     "  if try invoke add(n, out) return out\n  return 99\n"
                                     "fn main():word\n  let n:module_14_local_2e_units_Digit<word> = 7\n"
                                     "  guard bump(63)? == 99\n  return bump(n)?\n")
    for delta, name in enumerate(("left", "right"), 1):
        root = work / name
        lib = root / "local"
        lib.mkdir(parents=True)
        get = "pub get(x:n.Row)->word => x.n;\n" if name == "left" else ""
        (root / "main.vive").write_text(f"module {name}; import local.units as n; import local.inc as c;\n"
                                        f"pub {name}(x:n.Byte)->n.Byte => c.add(x);\n{get}")
        (lib / "inc.vive").write_text("module local.inc; import local.units as n;\n"
                                      f"pub add(x:n.Byte)->n.Byte => x + {delta};\n")
        # The alias also made the draft publish the left import's slot worker.
        extra = "private type Digit<T> = T; pub record Row { n:word; }\n" if name == "left" else ""
        (lib / "units.vive").write_text(f"module local.units; pub domain Byte = 0..{64 * delta - 1};\n{extra}")
    assert main(["--write", str(client)], draft=draft, vive=vive) == 0
    assert run(vive, "run", client, "--entry", "main")["result"] == 8
    assert run(vive, "run", work, "--entry", "left", "--inputs", "9")["result"] == 10
    assert run(vive, "run", work, "--entry", "left", "--inputs", "63")["status"] == "err"
    assert run(vive, "run", work, "--entry", "right", "--inputs", "70")["result"] == 72
    names = {s["name"] for s in run(vive, "signature", work)["signatures"] if s["public"]}
    assert names == {"get", "left", "right", worker, worker + "_words"}
    assert run(vive, "run", work, "--entry", worker, "--inputs", "9")["result"] == 10


def imported_values(work, draft, vive):
    caller, provider = work / "buyer", work / "producer"
    for path, module in ((caller, "buyer"), (provider, "cap")):
        path.mkdir()
        manifest = f'[package]\nname="{path.name}"\nversion="1"\n[[module]]\nname="{module}"\nsurface=["lib.vive"]\n'
        if path == caller:
            manifest += '[dependencies]\nproducer = { path = "../producer" }\n'
        (path / "vive.toml").write_text(manifest)
    (provider / "lib.vive").write_text("module cap; pub domain Size = 0..63; pub limit()->Size => 22;\n"
                                       "pub encode(left mid right:Size)->Size => left*4 + mid*2 + right;\n"
                                       "pub put(edit dst:Bytes,x:Size)->Size { dst[0] = x; return x; }\n")
    (caller / "lib.vive").write_text("module buyer; import cap as a; import cap as b;\n"
                                     "pub fixed = a.encode(right:0,left:1);\n"
                                     "pub main(edit dst:Bytes)->b.Size => a.put(dst,b.limit());\n")
    assert main(["--write", str(caller)], draft=draft, vive=vive) == 0
    result = run(vive, "run", caller, "--entry", "buyer.main", "--inputs", "hex:ff")
    assert result == {"status": "ok", "result": 22, "mutableBytes": [[22]]}
    assert run(vive, "run", caller, "--entry", "buyer.fixed", "--inputs", "1")["result"] == 6


def aliased_values(work, draft, vive):
    root = work / "modules"
    archived("surface/tests/modules/fixtures", root,
             ("entry.vive", "left.vive", "right.vive", "other.vive", "units.vive"))
    entry = root / "entry.vive"
    assert main(["--arithmetic", "trap", "--write", str(entry)], draft=draft, vive=vive) == 0
    for name in ("run", "alias"):
        actual = run(vive, "run", entry, "--entry", name, "--inputs", "[2]")
        assert actual == {"status": "ok", "result": {"tag": "Ok", "payload": [3]}}, actual
    expect_trap(vive, entry, "narrowed", "[4]")
    entry.write_text("import units (Small)\npub fn expose(x:Small):Small => x\n")
    denied = subprocess.run([vive, "check", entry], capture_output=True)
    assert denied.returncode and b"Small" in denied.stderr, denied

    native = work / "record_types"
    archived("surface/tests/records/native", native, ("source.vive", "shapes.vive"))
    caller = native / "source.vive"
    assert main(["--write", str(caller)], draft=draft, vive=vive) == 0
    pair = {"left": 2, "ready": False}
    actual = run(vive, "run", caller, "--entry", "expand", "--inputs", json.dumps(pair), "17", "255")
    assert actual["result"] == {"left": pair, "right": {"left": 17, "ready": True}, "stamp": 255}, actual


def mixed_packet(work, draft, vive):
    for body in ("policy.vive", "policy-core.vive"):
        app = work / Path(body).stem
        archived("core/tests/integration/packages/mixed", app,
                 ("interface.vive", "reader.vive", "client.vive", "vive.toml", body))
        manifest = app / "vive.toml"
        if body == "policy-core.vive":
            manifest.rename(app / "package")
            manifest.symlink_to("package")
            manifest.write_text(manifest.read_text().replace('core = [', 'core = ["policy-core.vive", ')
                                .replace('surface = ["policy.vive"]', '')
                                .replace('"interface.vive"', json.dumps(str(app / "interface.vive"), ensure_ascii=False)))
        with manifest.open("a") as out:
            out.write('"packet.valid" = "vive_valid"\n')
        reader = app / "reader.vive"
        reader.write_text(reader.read_text().replace("value", "slot"))
        assert main(["--write", str(manifest)], draft=draft, vive=vive) == 0
        for index, expected in (("0", True), ("1", False)):
            args = ["--inputs", "hex:01000000", index]
            typed = run(vive, "run", app, "--entry", "packet.valid", *args)
            frame = run(vive, "run", app, "--entry", "packet.accept", *args)
            assert typed["result"] is expected
            assert frame == {"status": "ok", "result": int(expected)}


def value_results(work, draft, vive):
    folder = work / "values"
    archived("surface/tests/propagation", folder, ("program.vive",))
    path = folder / "program.vive"
    assert main(["--write", str(path)], draft=draft, vive=vive) == 0

    def call(name, *args):
        return run(vive, "run", path, "--entry", name, "--inputs", *args)

    assert call("snapshot", "true", "2", "3")["result"] == {"tag": "Ok", "payload": [2]}
    assert call("conjunction", "false", "0", "7")["result"] == {"tag": "Ok", "payload": [False]}
    assert call("disjunction", "false", "1", "7")["result"] == {"tag": "Ok", "payload": [True]}
    assert call("error_first", "false", "1", "0")["result"] == {"tag": "Err", "payload": [0]}
    assert call("trap_first", "false", "1", "0") == {"status": "err", "result": None}

    archived("surface/tests/match-return-arms", work / "arms", ("candidate.vive",))
    path = work / "arms/candidate.vive"
    assert main(["--write", str(path)], draft=draft, vive=vive) == 0
    assert call("run", "0", "0") == {"status": "ok", "result": 20}
    assert call("run", "0", "1") == {"status": "err", "result": None}
    assert call("run", "0", "2") == {"status": "err", "result": None}

    # A separately migrated provider must still return refusal to both callers.
    caller, provider = folder / "caller.vive", folder / "step.vive"
    source = "module step; pub lower(x:word) -> word => x - 1;\n"
    for text in (
        "module caller; import step as s; pub pass(x:word) -> word => s.lower(x);\n"
        "pub fn main() -> n:word { if try invoke pass(0, bad) { fail; } invoke pass(8, n)?; }\n",
        'import "step.vive"\nprivate fn pass(x:word):word => lower(x)?\n'
        'private fn work():word\n  if try pass(0, bad) fail\n  return pass(8)?\n'
        'fn main():word\n  parallel work(left) | work(right) ?\n  return left\n',
    ):
        provider.write_text(source)
        caller.write_text(text)
        assert run(draft / "core/.lake/build/bin/surfaceCompiler", "run", caller, "--entry", "main")["value"] == 7
        assert main(["--write", str(caller)], draft=draft, vive=vive) == 0
        assert run(vive, "run", caller, "--entry", "main")["result"] == 7
        provider.write_text(source)
        assert main(["--write", str(provider)], draft=draft, vive=vive) == 0
        assert run(vive, "run", caller, "--entry", "main")["result"] == 7


def projected_task(work, draft, vive):
    """Each worker must see Other(0) as a value after the exit map is removed."""
    app = work / "projection"
    archived("surface/tests/package-interop/task-projection", app,
             ("api.vive", "policy.vive", "vive.toml", "CASES.json"))
    # A named output also checks, but changes the caller's result role.
    files, candidate = propose([app], draft)
    header = app / "api.vive"
    candidate[header] = candidate[header].replace("):Choice", ") -> value:Choice")
    check_project(vive, app, files, candidate, [])
    assert any("task_projection.choose changed success" in issue for issue in files[header].issues)
    if main(["--write", str(app)], draft=draft, vive=vive):
        raise RuntimeError("scoped variant package needs migration review")
    for case in json.loads((app / "CASES.json").read_text())["cases"]:
        actual = run(vive, "run", app, "--entry", "task_projection.run", "--inputs", *map(str, case["inputs"]))
        tag, *payload = case["expected"]["words"]
        assert actual == {"status": "ok", "result": {"tag": ("Ok", "Err")[tag], "payload": payload}}, actual


def prefixes(work, draft, vive):
    owner, reader = work / "owner.vive", work / "reader.vive"
    owner.write_text("namespace types Lane\nrecord Box x:word derive copy forget\n"
                     "fn lane_measure(row:Box) -> n:word = row.x\n")
    reader.write_text("pub imports owner\ntypes Lane: Box\ncalls lane: *\n"
                      "fn main():word => measure(Box(19))?\n")
    assert main(["--write", str(reader)], draft=draft, vive=vive) == 0
    with owner.open("a") as f:
        f.write("pub fn measure(row:LaneBox):word => 5\n")
    client = work / "client.vive"
    client.write_text("import reader (LaneBox, lane_measure)\n"
                      "pub fn total():word => lane_measure(LaneBox(reader.main()?))?\n")
    assert run(vive, "run", client, "--entry", "total")["result"] == 19

    # In a package the checked closure has a file-qualified name. Keep
    # a later closure distinct even when the earlier import shares its alias.
    pkg = work / "prefixes"
    pkg.mkdir()
    workers, body = (HERE / "selected_aliases.vive491").read_text().split("calls Route:")
    (pkg / "route.vive").write_text(workers)
    (pkg / "lib.vive").write_text('import "route.vive"\nplaces: word\ncalls Route:' + body)
    (pkg / "vive.toml").write_text('[package]\nname="prefixes"\nversion="1"\n')
    assert main(["--write", str(pkg)], draft=draft, vive=vive) == 0
    assert run(vive, "run", pkg, "--entry", "main")["result"] == OUTCOMES["selected_aliases"]


def packed_family(path, draft, vive):
    family = ("family Read name\n"
              "  fn name(src:bytes, i:word):word => src.u16le[i] + src.u16(1)[i]\n")
    args = ["--write", str(path)]
    path.write_text(family)
    assert main(args, draft=draft, vive=vive) == 1
    assert path.read_text() == family
    path.write_text(family + "instantiate Read both\nfn main():word\n"
                    "  data:u8[4] := [1 2 3 4]\n  return both(data[..], 1)?\n")
    assert main(args, draft=draft, vive=vive) == 0
    assert run(vive, "run", path, "--entry", "main")["result"] == 0x0302 + 0x0203

    mixed = """type Half = bytes<u16le>
fragment Grab total dest
  total += dest
fragment Put total dest
  dest = total
fragment Dispatch op total data layout idx
  expand op total data.layout[idx]

pub fn edit_both(edit data:mutbytes,i:word):word
  sum := 0
  expand Dispatch Grab sum data u16le i
  expand Dispatch Put sum data Half i
  return sum
"""
    path.write_text(mixed)
    assert main(args, draft=draft, vive=vive) == 1
    assert path.read_text() == mixed
    path.write_text(mixed.replace("Dispatch Grab sum data u16le i", "Grab sum data.u16le[i]"))
    assert main(args, draft=draft, vive=vive) == 0
    result = run(vive, "run", path, "--entry", "edit_both", "--inputs", "hex:01234567", "1")
    assert result["result"] == 0x4523 and result["mutableBytes"] == [[1, 0x23, 0x23, 0x45]]


def captured_type(path, draft, vive):
    fields = """type T = u16
type Flag = u8
fn sample_flag():Flag => 37
pub signature Leaf(take x:T, true:Flag, buf:slice.u8)
"""
    provider = """import "fields.vive"
pub signature Input(..part:Leaf)
"""
    nominal = """import "types.vive"
fn Input():u8 => 37
private fn narrow(..data:Input) -> data.part.x ! data.part.x
  return data.part.x
private fn echo<T:key>(..data:Input) -> data.part.x ! data.part.x
  guard data.part.true +% 1 == 0 && data.part.buf[0] == Input()?
  return data.part.x
pub fn main():word
  buf:u8[2] := [37 1]
  low := narrow(65535, 255, buf[..])?
  result := echo<word>(65535, 255, buf[..])?
  return word(low +% 1) + word(result +% 1)
"""
    pkg = path.parent / "capture"
    pkg.mkdir()
    manifest, lib = pkg / "vive.toml", pkg / "lib.vive"
    # The same types reach the caller in two groups. Only Part abbreviates
    # their names, and both groups use the provider's private import.
    aliases = "type TagCode = u8\ntype TagSame<X> = X\n"
    select = "types Tag: Code Same\n"
    (pkg / "fields.vive").write_text(aliases + select + "pub signature Part(x:Same<Code>)\n")
    (pkg / "types.vive").write_text('import "fields.vive"\npub signature Args(..Part)\n'
                                    'pub signature More(y:TagSame<TagCode>)\n')
    lib.write_text('import "types.vive"\npub signature Join(..Args, ..More)\n'
                   'fn bump(..Join):word => word(x +% y)\n'
                   'pub fn main():word => bump(255,1)?\n')
    assert run(draft / "core/.lake/build/bin/surfaceCompiler", "run", lib, "--entry", "main")["value"] == 0
    assert main(["--write", str(lib)], draft=draft, vive=vive) == 0
    assert run(vive, "run", lib, "--entry", "main")["result"] == 0

    # A dependency with no procedures supplied the caller's types,
    # even through a private import. The draft catalog can be empty.
    dep = pkg / "data"
    dep.mkdir()
    (dep / "vive.toml").write_text('[package]\nname="data"\nversion="1"\n')
    (dep / "lib.vive").write_text('import "fields.vive"\n')
    (dep / "fields.vive").write_text(aliases)
    manifest.write_text('[package]\nname="capture"\nversion="1"\n'
                        '[dependencies]\ndata = {path="data", version="1"}\n')
    lib.write_text('type LocalByte = u8\ntypes Local: Byte\n' + select +
                   'fn bump(x:Same<Code>, y:Byte):word => word(x +% y)\n'
                   'pub fn main():word => bump(255,1)?\n')
    assert main(["--write", str(manifest)], draft=draft, vive=vive) == 0
    assert run(vive, "run", manifest, "--entry", "main")["result"] == 0

    for visibility in ("private", "pub"):
        named = visibility == "pub"
        manifest.write_text('[package]\nname="capture"\nversion="1"\n' +
                            ('[[module]]\nname="reader"\ncore=["lib.vive"]\n' if named else ""))
        (pkg / "fields.vive").write_text(fields)
        (pkg / "types.vive").write_text(provider)
        lib.write_text(nominal.replace("private fn", visibility + " fn"))
        assert run(draft / "core/.lake/build/bin/surfaceCompiler", "run", lib, "--entry", "main")["value"] == 65536
        assert main(["--write", str(manifest)], draft=draft, vive=vive) == 0
        assert run(vive, "run", manifest, "--entry", "reader.main" if named else "main")["result"] == 65536
        assert run(vive, "run", manifest, "--entry", "sample_flag")["result"] == 37


def implicit_result(path, draft, vive):
    family = "places: word\nfamily Bump op\n  fn op x =>\n    x + 1\n"
    args = ["--write", str(path)]
    path.write_text(family)
    assert main(args, draft=draft, vive=vive) == 1
    assert path.read_text() == family
    path.write_text(family + "instantiate Bump inc\nfn main():word => inc(41)?\n")
    assert main(args, draft=draft, vive=vive) == 0
    assert run(vive, "run", path, "--entry", "main")["result"] == 42

    # Independent callers supply the worker widths and the size of Tags.
    shutil.copyfile(HERE / "caller_widths.vive491", path.with_name("advance.vive"))
    a, b = path.with_name("small.vive"), path.with_name("wide.vive")
    a.write_text("import advance.vive\ncodes Tags = A B\ninstantiate Offset offset\n"
                 "type Local = u8\nplaces: Local\nplaces carry:word\ninstantiate Advance step x\n"
                 "record Shelf len:word derive copy forget\nfn main():word\n"
                 "  Tags := Shelf(9)\n  expand Total(12)\n  guard offset()? == 1\n  return word(step(255, 255)?)\n")
    b.write_text("import advance.vive\ncodes Tags = A B C\ninstantiate Offset offset\n"
                 "type Local = word\nplaces: Local\n"
                 "namespace high\ninstantiate Advance step x\n"
                 "namespace low\nplaces carry:u8\ninstantiate Advance step x\nnamespace\n"
                 "fn main():word\n  expand Total(7)\n  guard offset()? == 2\n"
                 "  return low_step(255, 255)? * 1000 + high_step(255, 255)?\n")
    for compiler in (draft / "core/.lake/build/bin/surfaceCompiler", vive):
        if compiler == vive:
            assert main(["--write", str(a), str(b)], draft=draft, vive=vive) == 0
        for caller, value in ((a, 0), (b, 255256)):
            assert run(compiler, "run", caller, "--entry", "main")["result"] == value
            binary = path.with_suffix(".bin")
            run(compiler, "build", caller, "--entry", "main", "-o", binary)
            assert run(binary)["rows"][0]["word"] == value


def generic_application(work, draft, vive):
    """One application casts a scalar in one caller and calls a worker in the other."""
    (work / "bits.vive").write_text("fn Step<T>(x:word):word => x + sizeof<T>()\n")
    (work / "width.vive").write_text("type Step<T> = u16\n")
    (work / "box.vive").write_text("struct Box<T> value:T\ntype Width = word\n")
    (work / "template.vive").write_text(
        "family Read(name, Key)\n  fn name():word => Key<word>(3)? + word(Key<word>(3)?) + sizeof<Key<word>>()\n")
    scalar, record = work / "scalar.vive", work / "record.vive"
    body = "import template.vive\ninstantiate Read(main, Step)\n"
    scalar.write_text("import bits.vive\npub import width.vive\n" + body)
    record.write_text("pub import bits.vive\nimport box.vive\nfamily Select(name)\n  private type name = Box\n"
                      "family Alias(name, T)\n"
                      "  private type name = T\nstatic for short full in [Step Box, Count Width]\n"
                      "  instantiate Alias(short, full)\nfn part(x:&Step<word>):Count => x.value\n" + body)
    # Selecting the type first must not silently remove a public worker.
    both = work / "both.vive"
    both.write_text("pub import width.vive\npub import bits.vive\nfn main():word => sizeof<Step<word>>()\n")
    assert run(draft / "core/.lake/build/bin/surfaceCompiler", "run", both, "--entry", "main")["value"] == 2
    assert main(["--write", str(both)], draft=draft, vive=vive) != 0
    expected = {scalar: 16, record: 30}
    for path, value in expected.items():
        assert run(draft / "core/.lake/build/bin/surfaceCompiler", "run", path, "--entry", "main")["value"] == value
    assert main(["--write", str(scalar), str(record)], draft=draft, vive=vive) == 0
    for path, value in expected.items():
        assert run(vive, "run", path, "--entry", "main")["result"] == value
    # The two files publish different original declarations under Step.
    client = work / "client.vive"
    client.write_text('import "record.vive" (Step, Select)\nimport "scalar.vive" (Step as Count)\n'
                      'instantiate Select(Sized)\n'
                      'pub fn main():word => Step<word>(1)? + sizeof<Count<word>>() + sizeof<Sized<word>>()\n')
    assert run(vive, "run", client, "--entry", "main")["result"] == 19


def imported_worker(work, draft, vive):
    scopes = work / "worker_scopes"
    archived("surface/tests/interfaces", scopes, ("client.vive", "provider.vive", "other.vive"))
    client, provider = scopes / "client.vive", scopes / "provider.vive"
    assert main(["--write", str(client), "--core-library", str(provider)], draft=draft, vive=vive) == 0
    assert run(vive, "run", client, "--entry", "client", "--inputs", "9")["status"] == "ok"
    assert run(vive, "run", scopes / "other.vive", "--entry", "other_probe", "--inputs", "9")["status"] == "err"

    lib, app = work / "bits.vive", work / "client.vive"
    # A positional caller still checks when a dependency changes its input name.
    (work / "index.vive").write_text("type Index = u16\ncodes Index = Full=5\n")
    app.write_text("import bits.vive\nimport index.vive\nprivate type Step = Index\nstatic for suffix in [call]\n"
                   "  fn main():word => word(Step(1)?) + sizeof<Step>() + Step_{suffix}(5)?\n")
    lib.write_text("fn Step(x:word):word => x + 1\nfn Step_call(x:word):word => x + 5\n")
    assert run(draft / "core/.lake/build/bin/surfaceCompiler", "run", app, "--entry", "main")["value"] == 14
    files, candidate = propose([app], draft)
    candidate[lib] = candidate[lib].replace("Step(x:word):word => x", "Step(y:word):word => y")
    check_files(vive, [app], files, candidate)
    assert any("Step changed parameters" in issue for issue in files[lib].issues)
    # Reexporting Step keeps the worker's spelling. Two generated private
    # aliases can select different codes and keep both marker names.
    (work / "codes.vive").write_text("codes Step = Full=11\n")
    markers = work / "markers.vive"
    markers.write_text("pub import bits.vive\nimport codes.vive\nimport index.vive\nstatic for name in [Step Other]\n"
                       "  private type name = Index\n  fn marker_{name}():word => sizeof<name>() + name::Full\n"
                       "fn main():word => word(Step(1)?) + marker_Step()? + marker_Other()? + Step::Full\n")
    assert run(draft / "core/.lake/build/bin/surfaceCompiler", "run", markers, "--entry", "main")["value"] == 33
    assert main(["--write", str(app), str(markers)], draft=draft, vive=vive) == 0
    assert run(vive, "run", markers, "--entry", "main")["result"] == 33
    assert run(vive, "run", app, "--entry", "main")["result"] == 14

    # The caller publishes both workers. The private family and its
    # default still select the original functions.
    (work / "width.vive").write_text("type Step = u16\n")
    (work / "defaults.vive").write_text("import bits.vive\nimport width.vive\n"
                                        "fn size():word => sizeof<Step>()\nfamily Step_call(name, Op=Step)\n"
                                        "  fn name():word => word(Op(1)?) + word(Step(1)?) + Step_call(0)?\n")
    app.write_text("pub import bits.vive\nimport defaults.vive\ninstantiate Step_call(main)\n")
    # The same written type can be a generic parameter in one expansion
    # and a privately imported alias in the other.
    shadow = work / "shadow.vive"
    shadow.write_text("pub import bits.vive\nimport width.vive\nfamily Layout(name, extent, Param)\n"
                      "  struct name<Param> value:Step\n  fn extent<Param>():word => sizeof<Step>()\n"
                      "instantiate Layout(One, first, Step)\ninstantiate Layout(Two, second, Other)\n"
                      "fn main():word => first<word>()? + second<word>()? + sizeof<One<word>>() + sizeof<Two<word>>()\n")
    expected = {app: 9, shadow: 20}
    for path, value in expected.items():
        assert run(draft / "core/.lake/build/bin/surfaceCompiler", "run", path, "--entry", "main")["value"] == value
    assert main(["--write", str(app), str(shadow)], draft=draft, vive=vive) == 0
    for path, value in expected.items():
        assert run(vive, "run", path, "--entry", "main")["result"] == value

    lib.write_text("places: word\ntype Byte = u8\nprivate type Limit = Byte\nprivate type Step = Byte\n"
                   "fragment Count dst\n  dst = clz(1)\n"
                   "family CountWorker(name, {clz})\n  static for worker in [clz]\n"
                   "    fn name():word => worker(1)? + {clz}\n"
                   "fragment Endpoint dst\n  next := Step(255) +% 1\n  dst = Limit.max + word(next)\n"
                   "fragment Last dst\n  expand Endpoint dst\n")
    app.write_text('places: word\nimport "bits.vive"\ntype Limit = u16\ntype Step = u16\n'
                   "fn clz(n:word):word => n + 99\n"
                   "instantiate CountWorker(recorded, 2)\n"
                   "fn main():word\n  let score:word\n  expand Count score\n  return score\n"
                   "fn high():word\n  let limit:word\n  expand Last limit\n  return limit\n")
    outcomes = {"main": 100, "recorded": 102, "high": 65535 + 256}
    for entry, value in outcomes.items():
        assert run(draft / "core/.lake/build/bin/surfaceCompiler", "run", app, "--entry", entry)["value"] == value
    assert main(["--write", str(app)], draft=draft, vive=vive) == 0
    for entry, value in outcomes.items():
        assert run(vive, "run", app, "--entry", entry)["result"] == value

    # Both the complete name and its composed spelling belong to this caller.
    for private, public, expr in (
        ("fn sample():word => 8", "fn sample():word => 1", "sample()? + sam{tail}()?"),
        ("variant Sample = B | A", "codes Sample = A B", "Sample::B + Sam{tail}::B"),
    ):
        lib.write_text(f"private {private}\nfamily Pair(name, tail=ple)\n  fn name():word => {expr}\n")
        app.write_text(f'import "bits.vive"\n{public}\ninstantiate Pair(main)\n')
        assert run(draft / "core/.lake/build/bin/surfaceCompiler", "run", app, "--entry", "main")["value"] == 2
        assert main(["--write", str(app)], draft=draft, vive=vive) == 0
        assert run(vive, "run", app, "--entry", "main")["result"] == 2

    # The second caller passes a fragment back to the first caller.
    for entry, selection in (("reader.main", '[[module]]\nname = "reader"\ncore = ["family_captures.vive"]\n'),
                             ("main", 'sources = ["family_captures.vive"]\n')):
        module = work / ("worker_" + entry)
        module.mkdir()
        (module / "vive.toml").write_text('[package]\nname = "app"\nversion = "1"\n' + selection)
        for name in ("catalog", "fallback", "family_captures"):
            shutil.copyfile(HERE / f"{name}.vive491", module / f"{name}.vive")
        assert main(["--write", str(module)], draft=draft, vive=vive) == 0
        assert run(vive, "run", module, "--entry", entry)["result"] == OUTCOMES["family_captures"]

    # In a flat package the peer uses the provider's private member. Its
    # import must leave the public Order in the sibling root unambiguous.
    flat = work / "flat_catalog"
    flat.mkdir()
    (flat / "vive.toml").write_text('[package]\nname = "flat"\nversion = "1"\n')
    (flat / "catalog.vive").write_text("private variant Order = B | A\n"
                                      "family Score(name, k=Order::A)\n  pub fn name():word => k\n")
    (flat / "peer.vive").write_text("import catalog.vive\ninstantiate Score(other)\n")
    (flat / "lib.vive").write_text("import catalog.vive\nimport peer.vive\ncodes Order = A B\n"
                                  "instantiate Score(first)\npub fn main():word => first()? + 10 * other()?\n")
    assert main(["--write", str(flat)], draft=draft, vive=vive) == 0
    assert run(vive, "run", flat, "--entry", "main")["result"] == 10


def word_constructor(path, draft, vive):
    text = "places: word\ntype clz = u8\nfn main():word => clz(1)\n"
    path.write_text(text)
    args = ["--write", str(path)]
    assert run(draft / "core/.lake/build/bin/surfaceCompiler", "run", path, "--entry", "main")["value"] == 63
    assert main(args, draft=draft, vive=vive) == 0
    assert run(vive, "run", path, "--entry", "main")["result"] == 63


def fragment_range(path, draft, vive):
    # Both spellings edit the caller's n, even when the fragment received
    # a different argument for n.
    src = (HERE / "captures.vive491").read_text()
    src = src.replace("Advance destination", "Advance n destination")
    src = src.replace("expand Advance total", "expand Advance step total")
    old = draft / "core/.lake/build/bin/surfaceCompiler"
    args = ["--write", str(path)]
    path.write_text(src)
    assert run(old, "run", path, "--entry", "main")["value"] == 1561
    assert main(args, draft=draft, vive=vive) == 0
    assert run(vive, "run", path, "--entry", "main")["result"] == 1561
    src = src.replace("destination\n  destination = next(..)?", "destination term\n  destination = term")
    src = src.replace("expand Advance step total", "expand Advance step total (next(..)?)")
    path.write_text(src)
    assert main(args, draft=draft, vive=vive) == 0
    assert run(vive, "run", path, "--entry", "main")["result"] == 1561


def sdk_capture(path, draft, vive):
    src = (HERE / "sdk_fragments.vive491").read_text()
    rebound = src.replace("fragment Align\n", "fragment Align fraction\n").replace("expand Align\n", "expand Align 3\n")
    rebound = rebound.replace("precision headroom\n", "precision headroom\n  value += fraction\n", 1)
    old = draft / "core/.lake/build/bin/surfaceCompiler"
    args = ["--write", str(path)]
    path.write_text(rebound)
    assert run(old, "run", path, "--entry", "main")["value"] == 357
    assert main(args, draft=draft, vive=vive) == 0
    assert run(vive, "run", path, "--entry", "main")["result"] == 357
    worker = src.replace("fn main():word\n", "fn main():word\n  clz := fn(x:word) => 61\n")
    alias = src.replace("fragment Align\n", "calls Short: min\nfn Short_min(x y:word):word => x\nfragment Align\n")
    path.write_text("""import std/base64.vive
fn example edit dst:mutbytes alphabet:bytes
  base64_write_quad(edit dst, 0, alphabet, 17)?
""")
    for roots in ([path], [path, draft / "core/std/base64.vive"], [draft / "core/std/native/crc32.vive"]):
        files, edits = propose(roots, draft, vive=vive)
        check_files(vive, roots, files, edits)
        assert not any(s.issues for s in files.values())
    private_tail = """import std/native/crc32.vive
private asm fn trial data:bytes seed:word -> used value:word
  target aarch64 __ARM_FEATURE_CRC32.HWCAP_CRC32.crc __AARCH64EL__
  clobber x[9..12]
  | mov %w[value], %w[seed]
  | mov x9, %[data]
  | lsr x10, %[data_len], #4
  expand Crc32Tail()
end
fn main():word => 7
"""
    for source, expected in ((worker, 434), (alias, 322), (private_tail, 7)):
        path.write_text(source)
        assert run(old, "run", path, "--entry", "main")["value"] == expected
        assert main(args, draft=draft, vive=vive) == 1
        assert path.read_text() == source

    # The implicit SDK expansion in a package calls a private closure.
    pkg = path.parent / "sdk_capture"
    pkg.mkdir()
    manifest = '[package]\nname="client"\nversion="1"\n[dependencies]\nstd = { modules = "compact_float_bits" }\n'
    (pkg / "vive.toml").write_text(manifest)
    source = worker.partition("\n")[2].partition("  src:u8[1]")[0] + "  return first + value\n"
    lib = pkg / "lib.vive"
    lib.write_text(source)
    assert main(["--write", str(pkg)], draft=draft, vive=vive) == 1
    assert lib.read_text() == source and (pkg / "vive.toml").read_text() == manifest


def later_catalog(work, draft, vive):
    provider = work / "book.vive"
    client = work / "quote.vive"
    provider.write_text((HERE / "catalog_provider.vive491").read_text())
    client.write_text("""import "book.vive"
instantiate Probe price
fn quoted() -> n:word
  expand Read(n)
fn totals():word
  n := 0
  expand Sum(n, Fee)
  return n
fn main():word => 100 *% quoted()? +% price()?
""")
    old = draft / "core/.lake/build/bin/surfaceCompiler"
    assert run(old, "run", client, "--entry", "main")["value"] == 705
    assert run(old, "run", client, "--entry", "totals")["value"] == 163
    _, edits = propose([client], draft, vive=vive)
    assert main(["--write", str(provider)], draft=draft, vive=vive) == 0
    client.write_text(edits[client])
    for source in (provider.read_text(), edits[provider]):
        provider.write_text(source)
        assert run(vive, "run", client, "--entry", "main")["result"] == 705
        assert run(vive, "run", client, "--entry", "totals")["result"] == 163


def shadowed_window(path, draft, vive):
    source = (HERE / "window_shadow.vive491").read_text()
    path.write_text(source)
    old = draft / "core/.lake/build/bin/surfaceCompiler"
    assert run(old, "run", path, "--entry", "main")["value"] == 420
    assert run(vive, "run", path, "--entry", "main")["result"] == 43
    with redirect_stderr(StringIO()) as err:
        assert main(["--write", str(path)], draft=draft, vive=vive) == 1
    assert "saved window coordinate" in err.getvalue() and "1-byte units" in err.getvalue()
    assert path.read_text() == source
    path.write_text(source.replace("data[pos,1]", "data[i,1]")
                          .replace("cells[0,1]", "cells.bytes[0,1].u16be"))
    assert main(["--write", str(path)], draft=draft, vive=vive) == 0
    assert run(vive, "run", path, "--entry", "main")["result"] == 420


def review_indexed_windows(path, draft, vive):
    source = (HERE / "indexed_fault.vive491").read_text()
    path.write_text(source)
    with redirect_stderr(StringIO()) as err:
        assert main(["--write", str(path)], draft=draft, vive=vive) == 1
    assert "writeback on fault" in err.getvalue() and path.read_text() == source
    corrected = source.replace("mark(edit rows[i].data[0,1], stop)", "head(edit rows[i].data, stop)")
    path.write_text(corrected + "\nfn head(edit all:mutbytes, stop:word):word => mark(edit all[0,1], stop)?\n")
    assert main(["--write", str(path)], draft=draft, vive=vive) == 0
    assert run(vive, "run", path, "--entry", "main")["result"] == 43

    # The draft's first read sees the later edit through the original array.
    live = (HERE / "indexed_packed.vive491").read_text()
    live = live.replace("advance(edit i)?", "poke(edit i, edit rows[0].bytes)?", 1)
    live = live.replace("raw == 42", "raw == 81")
    live += "\nfn poke(edit i:word, edit src:mutbytes):word\n  src[1] = 81\n  return advance(edit i)?\n"
    path.write_text(live)
    old = draft / "core/.lake/build/bin/surfaceCompiler"
    assert run(old, "run", path, "--entry", "main")["value"] == 8320
    with redirect_stderr(StringIO()) as err:
        assert main(["--write", str(path)], draft=draft, vive=vive) == 1
    assert "original array" in err.getvalue() and path.read_text() == live


def reviewed_utf8(path, draft, vive):
    path.write_text("""namespace Data
fn count():word => "α\u2028β".len
namespace
family Size text
  fn extra():word
    static marker := text
    return marker.len
instantiate Size("α\u2028β")
fn main():word => Data_count()? +% extra()?""")
    old = draft / "core/.lake/build/bin/surfaceCompiler"
    assert run(old, "run", path, "--entry", "main")["value"] == 14
    with chdir(path.parent), redirect_stdout(StringIO()) as patch:
        assert main([path.name], draft=draft, vive=vive) == 0
    subprocess.run(["git", "apply"], input=patch.getvalue().encode(), cwd=path.parent, check=True)
    assert run(vive, "run", path, "--entry", "main")["result"] == 14


def check(draft, vive):
    with tempfile.TemporaryDirectory() as tmp:
        packages(Path(tmp), draft, vive)
        sibling_frame(Path(tmp) / "sibling", draft, vive)
        selected_package(Path(tmp), draft, vive)
        linked_package(Path(tmp) / "linked_types", draft, vive)
        feature_exports(Path(tmp), draft, vive)
        package_conflict(Path(tmp) / "conflict", draft, vive)
        versioned_dependencies(Path(tmp) / "versions", draft, vive)
        type_only_dependency(Path(tmp), draft, vive)
        for profile in ("flat", "named", "optional"):
            catalog_package(Path(tmp) / (profile + "_ports"), draft, vive, profile)
        selected_package(Path(tmp) / "calls", draft, vive, "worker_rows", "selected_calls")
        selected_package(Path(tmp) / "nested", draft, vive, "nested_range", "nested_operands")
        projected_task(Path(tmp), draft, vive)
        value_results(Path(tmp), draft, vive)
        rounding(Path(tmp), draft, vive)
        native_exports(Path(tmp), draft, vive)
        native_values(Path(tmp), draft, vive)
        mixed_packet(Path(tmp), draft, vive)
        composed_owners(Path(tmp), draft, vive)
        stored_delivery(Path(tmp), draft, vive)
        window_arguments(Path(tmp), draft, vive)
        linked_sdk(Path(tmp) / "linked_sdk", draft, vive)
        collection_owners(Path(tmp), draft, vive)
        bundled_values(Path(tmp), draft, vive)
        value_library(Path(tmp), draft, vive)
        scopes.replay(Path(tmp), draft, vive)
        later_catalog(Path(tmp), draft, vive)
        prefixes(Path(tmp), draft, vive)
        aliased_values(Path(tmp), draft, vive)
        record_fields(Path(tmp), draft, vive)
        code_columns(Path(tmp), draft, vive)
        imported_frames(Path(tmp), draft, vive)
        lexical_modules(Path(tmp) / "lexical", draft, vive)
        imported_values(Path(tmp), draft, vive)
        path = Path(tmp) / "input.vive"
        shadowed_window(path, draft, vive)
        review_indexed_windows(path, draft, vive)
        reviewed_utf8(path, draft, vive)
        packed_family(path, draft, vive)
        captured_type(path, draft, vive)
        implicit_result(path, draft, vive)
        fragment_range(path, draft, vive)
        sdk_capture(path, draft, vive)
        generic_application(Path(tmp), draft, vive)
        imported_worker(Path(tmp), draft, vive)
        word_constructor(path, draft, vive)
        binary = Path(tmp) / "main"
        for name, word in [*OUTCOMES.items(), ("permit", 763), ("buffer", 8)]:
            shutil.copyfile(HERE / (name + ".vive491"), path)
            options = []
            for aux in {"scopes": ("units",), "family_captures": ("catalog", "fallback"),
                        "selected_inputs": ("selections", "units"),
                        "row_prices": ("price_rules",),
                        "qualified_length": ("qualified_rates",),
                        "caller_bill": ("billing", "bill_store"),
                        "caller_charge": ("local_fees", "charge_rows"),
                        "price_guards": ("guard_rates",),
                        "skipped_launch": ("skipped_workers",),
                        "importer_types": ("width_workers",),
                        "integer_rows": ("peer_types",),
                        "deferred_range": ("deferred_provider",),
                        "call_order": ("call_order_provider",),
                        "inherited_frame": ("inherited_worker",),
                        "family_siblings": ("worker_family",),
                        "namespace_targets": ("namespace_edges",),
                        "wildcard_calls": ("wildcard_workers",),
                        "byte_writer": ("output",), "instruction_exports": ("ops",),
                        "instruction_workers": ("typed_workers",),
                        "delegation": ("interface_call",),
                        "slice_types": ("slice_schema",),
                        "iterator_steps": ("iterator_read",),
                        "selected_calls": ("worker_rows",),
                        "nested_operands": ("nested_range",),
                        "callback_defaults": ("callback_steps",),
                        "case_calls": ("case_worker",),
                        "selected_catalogs": ("catalog_rows", "east", "west", "fees"),
                        "fragment_issuers": ("fragment_codec", "fragment_private", "fragment_public", "fragment_client"),
                        "selected_cells": ("fees", "fee_columns"),
                        "shared_variables": ("shared_contract",),
                        "signature_names": ("signature_provider", "signature_values")}.get(name, ()):
                shutil.copyfile(HERE / f"{aux}.vive491", Path(tmp) / f"{aux}.vive")
            if name in ("permit", "buffer"):
                path.rename(path.with_name("client.vive"))
                shutil.copyfile(HERE / f"{name}-relay.vive491", path)
                library = Path(tmp) / "library.vive"
                library.write_text('import "storage.vive"\n')
                shutil.copyfile(HERE / f"{name}-provider.vive491", Path(tmp) / "storage.vive")
                options = ["--core-library", str(library)]
            old = draft / "core/.lake/build/bin/surfaceCompiler"
            if name in {"spare_frame", "numeric_tables"}:
                # An ambiguous marker must stay intact, as must the following raw end.
                unused = path.with_name("unused.vive")
                if name == "spare_frame":
                    family = path.read_text().split("instantiate")[0].replace("{kind}", "frame")
                else:
                    family = "family Pack finish\n  static for end in [2]\n    table limits u8\n      end\n    {finish}\n"
                source = family + "  proc keep in n:word ok = err =\n    return ok\n  end\nfn main():word => 42\n"
                unused.write_text(source)
                assert run(old, "run", unused, "--entry", "main")["value"] == 42
                assert main(["--write", str(unused)], draft=draft, vive=vive)
                assert unused.read_text() == source
            if name == "fragment_blocks":
                # One continuation belongs to the inner branch, the other to the outer.
                mixed = path.with_name("mixed.vive")
                text = path.read_text().replace("  expand Visit(x)\n", "  expand Visit(x)\n      x +%= 1\n")
                mixed.write_text(text)
                assert run(old, "run", mixed, "--entry", "main")["value"] == 775
                assert main(["--write", str(mixed)], draft=draft, vive=vive)
                assert mixed.read_text() == text
            if name == "worker_operand":
                source = path.read_text()
                family = source.replace("Launch(Place, Selected)", "Launch(Place, Selected, Worker)")
                family = family.replace("Launch(with, 1)", "Launch(with, 0, bump)")
                for call in ("invoke stop {Place}?", "permit[] invoke stop with?",
                             "n := 11\n      let out:word\n      Worker(n,out)?"):
                    skipped = family.replace("invoke stop with?", call)
                    path.write_text(skipped)
                    assert run(old, "run", path, "--entry", "main")["value"] == 42
                    assert main(["--write", str(path)], draft=draft, vive=vive)
                    assert path.read_text() == skipped
                path.write_text(source)
            if name == "skipped_launch":
                workers = path.with_name("skipped_workers.vive")
                entry, source = path.read_text(), workers.read_text()
                ambiguous = source.replace("call {Worker} with", "call {Worker} {Cut}")
                workers.write_text(ambiguous)
                assert main(["--write", str(path)], draft=draft, vive=vive)
                assert path.read_text() == entry and workers.read_text() == ambiguous
                workers.write_text(source)
            if name == "importer_types":
                wide = path.with_name("wide.vive")
                wide.write_text(path.read_text().replace("u8", "u32"))
                assert run(old, "run", wide, "--entry", "main")["value"] == 42
                assert main(["--write", str(path), str(wide)], draft=draft, vive=vive)
            for compiler in (old, vive):
                if compiler == vive:
                    if main(["--write", str(path), *options], draft=draft, vive=vive):
                        raise RuntimeError(f"{name} needs migration review")
                    options = []
                result = run(compiler, "run", path, "--entry", "main", *options)
                assert result["status"] == "ok" and result["value" if compiler == old else "result"] == word, (name, result)
                run(compiler, "build", path, "-o", binary, "--entry", "main", *options)
                native = run(binary)
                assert native["status"] == "ok" and native["rows"][0]["word"] == word, (name, native)
                if name == "checked_slots":
                    if compiler == old:
                        expect_trap(compiler, path, "next", "4")
                    else:
                        result = run(vive, "run", path, "--entry", "next", "--inputs", "4")
                        assert result == {"status": "err", "result": None}
                if name == "permit":
                    client = path.with_name("client.vive")
                    for entry, bad in (("score", "3"), ("bit", "2")):
                        run(compiler, "build", client, "-o", binary, "--entry", entry, *options, "--inputs", bad)
                        denied = run(binary)
                        assert denied["status"] == "err" and denied["rows"][0]["word"] is None, denied
            if name == "numeric_tables":
                other = path.with_name("other.vive")
                other.write_text(path.read_text().replace("[1 table columns end]", "[0 table columns end]"))
                assert run(vive, "run", other, "--entry", "main")["result"] == 404
                # Hidden's u8 is a vacant frame field in one call and a table width in another.
                source = ("family Data mode\n  static if mode\n"
                          "    static for (i, kind, value) in [(1, frame, expose), (2, table, 7)]\n"
                          "      static if mode == i\n        {kind} Hidden u8\n          value\n        end\n"
                          "instantiate Data 0\nfn main():word => 42\n")
                other.write_text(source)
                assert run(old, "run", other, "--entry", "main")["value"] == 42
                assert main(["--write", str(other)], draft=draft, vive=vive)
                assert other.read_text() == source
                other.write_text(source.replace("Data 0", "Data 2").replace("=> 42", "=> word(Hidden[0])"))
                assert not main(["--write", str(other)], draft=draft, vive=vive)
                assert run(vive, "run", other, "--entry", "main")["result"] == 7
            if name == "selected_cells":
                fresh = path.with_name("extra.vive")
                fresh.write_text('import "fee_columns.vive" (Quotes)\n'
                                 'import "fees.vive" (FeeB, FeeXA, FeeXB)\n'
                                 'instantiate Quotes FeeB FeeX\n'
                                 'pub fn main():word => quoteA()? + 100 * baseA()?\n')
                assert run(vive, "run", fresh, "--entry", "main")["result"] == 1123
            if name in {"frame_operand", "frame_stages", "skipped_launch"}:
                alternate = path.with_name("alternate.vive")
                switch = ("enabled == 1", "enabled == 0") if name == "frame_stages" else ("[1]", "[0]")
                alternate.write_text(path.read_text().replace(*switch))
                assert run(vive, "run", alternate, "--entry", "main")["result"] == 43
            if name == "selected_catalogs":
                fresh = path.with_name("extra.vive")
                fresh.write_text('import "catalog_rows.vive" (Status)\n'
                                 'instantiate Status(extra, [B 3, A 4])\n'
                                 'pub fn main():word => extraA()? + 100 * extraB()?\n')
                assert run(vive, "run", fresh, "--entry", "main")["result"] == 414
            if name == "buffer":
                from core.tests.integration.reference_cases import Call, check_calls
                check_calls(path, [Call("run", (7,), 0, deny=0, attempts=1),
                                   Call("run", (8,), None, attempts=1),
                                   Call("run", (9,), None, attempts=1)], ROOT / "core")
                check_calls(path.with_name("client.vive"), [
                    Call("advance", (0,), 5, attempts=1),
                    Call("advance", (7,), 7, attempts=1),
                    Call("advance", (8,), None, attempts=1),
                ], ROOT / "core")
                path.write_text("import client as p\nfn abandon(take value:p.Ticket)\n  drop value\n")
                failed = subprocess.run([vive, "check", path], capture_output=True, text=True)
                assert failed.returncode and "no implicit disposer" in failed.stderr, failed
            print(f"{name} returned {word} on both compilers and both targets.")


if __name__ == "__main__":
    check(observer(), ROOT / "vive")
