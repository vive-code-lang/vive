"""Local bindings, signatures and visible procedure names."""
import ctypes as c
import json
import subprocess
import unittest

from caller import BYTE, CORE, Caller, NATIVE, OUT, SURFACE, VIVE, WORD, observe


class Declarations(Caller):
    def signature(self, entry):
        result = subprocess.check_output([SURFACE, "signature", self.source, "--entry", entry])
        signature, = json.loads(result)["signatures"]
        return signature

    def test_wide_fragment_with_a_trailing_default(self):
        n = 65536
        fields = ",".join(f"syntax p{i}" for i in range(n))
        self.source.write_text(f"""fragment Fill(place dst,{fields},syntax tail=u8)
  dst = sizeof<{{p{n-1}}}>() -% sizeof<{{tail}}>()
pub fn caller() -> v:word
  expand Fill(v,{"u8," * (n - 1)}u32)
""")
        result = json.loads(subprocess.check_output([SURFACE, "run", self.source, "--entry", "caller"]))
        self.assertEqual(result["result"], 3)

    def test_long_fixed_count(self):
        prefix = "codes K = A B\npub fn caller() -> n:word\n  type.size(n,u8["
        self.source.write_text(prefix + "1-1+" * 65536 + "K::*.len*3])\n")
        reply = json.loads(subprocess.check_output([VIVE, "run", self.source, "caller"]))
        self.assertEqual(reply["result"], 6)
        self.source.write_text(prefix + "1/0+First::*.len+Second::*.len])\n")
        self.assert_rejected([VIVE, "check", self.source], "unknown code family 'First'")

    def test_long_dotted_paths(self):
        path = "q." * 131072 + "K"
        for body, issue in [
            (f"pub fn caller(xs:&u8[{path}::A+1]):word => 0", f":2:22: S_SYNTAX: unknown code '{path}::A'"),
            (f"record Row len:word\npub fn caller(rows:bytes[]):word => rows[0].{path}.len + K::A", "unknown record 'bytes'"),
        ]:
            self.source.write_text("codes K = A B\n" + body + "\n")
            self.assert_rejected([VIVE, "check", self.source], issue)

    def test_qualified_frame_state_suggests_a_complete_operand(self):
        # The complete imported name can itself end in ".empty".
        (self.work / "counter.vive").write_text("pub frame empty n:word\n  state live n\n"
                                                "pub proc bump(%empty.live)\n  n +%= 1\n")
        source = "import counter as Counter\npub proc caller(%Counter.empty.live)\n  invoke Counter.bump(..)?\n"
        self.source.write_text(source)
        info = self.signature("Counter.bump")
        call = next(c["text"] for c in info["calls"] if c["form"] == "explicit")
        self.assertIn("%Counter.empty", call)
        self.source.write_text(source + f"  {call}\n  return\n  refused:\n  fail\n")
        subprocess.run([VIVE, "check", self.source], check=True, capture_output=True)

    def test_declaration_after_physical_block(self):
        self.source.write_text("""  # Indented comments leave the next header at top level.
pub proc answer in result?:word ok = result err =
  set result 42
  return ok
end
  private record Stray field:word
""")
        self.assert_rejected([VIVE, "check", self.source], "caller.vive:6", "column 1")

    def test_defaults_before_required_places(self):
        rates = """signature Rate(base:word, fee:u8=3)
fn add(..cost:Rate, edit total:word, factor:u8=2)
  total +%= (cost.base +% word(cost.fee)) *% word(factor)
"""
        self.source.write_text(rates)
        call = self.signature("add")["calls"][0]["text"]
        source = rates + f"""fn client(..cost:Rate, edit total:word)
  {call}
pub fn caller(seed:word) -> a b c:word
  a = 0
  `add`(seed, total: edit a)
  b = 1
  `add`(seed, 0, edit b)
  c = 2
  client(seed, 9, edit c)
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 5) == (16, 11, 18)
        self.check_framed()
        self.source.write_text(source.replace("`add`(seed, 0, edit b)", "`add`(seed, 0)"))
        self.assert_rejected([VIVE, "check", self.source], "missing required input 'total'")

    def test_private_expression_widths_in_each_scope(self):
        (self.work / "helpers.vive").write_text("""fn step<T>(n:T) => n
pub family Helper(T)
  fn generated(n:T) => step(n)
""")
        fn = self.export("""import helpers (Helper)
fn step(n:u8):word => 999
instantiate Helper(u8)
fn relay(n:u8) => generated(n) +% 3
fn next(n:u8) => widen(n) +% 1
namespace
  places: word
  fn widen(n:u8) => n
pub fn caller(n:u8) -> a b c:word
  twice := fn(x:u8) => x +% n
  return word(relay(n)), next(n), word(twice(n))
""", [c.c_uint8])
        assert observe(fn, 255) == (2, 256, 254)
        self.check_framed()
        self.source.write_text("""fn first(n:u8) => second(n)
fn second(n:u8) => first(n)
""")
        self.assert_rejected([VIVE, "check", self.source], "S_INFERENCE")

    def test_captured_worker_releases_grouped_input(self):
        fn = self.export("""signature Row take data:owner
fn readAt(src:&owner, i:word):word => src[i]
pub fn caller(i:word):word
  readRow := fn(..item:Row):word
    if i == 2
      drop item.data
      return i
    using item.data
    return readAt(item.data,i)
  data := owner.from(7)
  return readRow(move data)
""", [WORD], outputs=1)
        self.check_framed()
        assert observe(fn, 0) == (7,)
        assert observe(fn, 2) == (2,)
        assert not fn(1, c.byref(WORD()))

    def test_private_results_retain_both_shared_scalar_inputs(self):
        source = """fn lend(n:&u8) => n
fn choose(a b:&u8, on:bool) => if on then a else lend(b)
fn relay(x y:&u8, on:bool) => choose(y,x,on)
fn read(n:&u8):u8 => n
pub fn caller(on:bool, n:i16) -> old left right copied:word
  x:u8 := 7
  y:u8 := 42
  selected := relay(x,y,on)
  saved := read(selected)
  mixed := if on then .(n) +% 1 else lend(x)
  x += 1
  y += 2
  return saved, x, y, mixed
"""
        fn = self.export(source, [c.c_bool, c.c_int16], outputs=4)
        assert observe(fn, True, 255) == (42, 8, 44, 0)
        assert observe(fn, False, 256) == (7, 8, 44, 7)
        assert not fn(True, 256, *(c.byref(WORD()) for _ in range(4)))
        assert self.signature("relay")["success"][0]["type"] == "&u8@y|x"
        self.check_framed("sourceProgram", "sourceEvaluation")

        for lender in ("x", "y"):
            self.source.write_text(source.replace("  saved :=", f"  {lender} += 1\n  saved :="))
            self.assert_rejected([VIVE, "check", self.source], "live read")

    def test_private_loan_origins_follow_grouped_inputs(self):
        fn = self.export("""signature Pair l r:bytes
type Span = bytes
proc tail(dst?:bytes@src, view src:bytes) ok(=,dst:Span) err(=)
  dst = src[1..]
fn view(src:bytes):bytes => src
fn pick(..items:Pair, choose:bool) => if choose then tail(items.l) else items.r[0..]
fn swap(left right:bytes, choose:bool) => view(pick(right, left, choose))
pub fn caller(left right:bytes, side:word) -> a b c:word
  window := swap(left, right, side != 0)
  return window[0], window[1], window.len
""", [BYTE, c.c_size_t, BYTE, c.c_size_t, WORD])
        left, right = (c.c_uint8 * 3)(11, 12, 13), (c.c_uint8 * 3)(21, 22, 23)
        assert observe(fn, left, 3, right, 3, 1) == (22, 23, 2)
        assert observe(fn, left, 3, right, 3, 0) == (11, 12, 3)
        tail = self.signature("tail")
        assert tail["success"][0]["type"] == "Span@src"
        assert "dst:Span@src" in tail["frame"]["ok"]
        assert self.signature("swap")["success"][0]["type"] == "bytes@right|left"
        self.check_framed("sourceContract")
        self.source.write_text("""fn tail<T>(a:T[], b:u8[]):bytes => b[1..]
fn relay(x y:u8[]) => tail<u8>(x, y)
""")
        assert self.signature("relay")["success"][0]["type"] == "bytes@y"

    def test_local_function_selects_whole_grouped_slices(self):
        fn = self.export("""signature Parts a b:word[]
pub fn caller(first:bool):word
  pick := fn(..rows:Parts):word
    part := if first then rows.a[..] else rows.b[..]
    return part[0]
  left:word[2] := [11,13]
  right:word[2] := [29,31]
  return pick(left[..], right[..])
""", [c.c_bool], outputs=1)
        self.check_framed()
        assert observe(fn, True) == (11,)
        assert observe(fn, False) == (29,)

    def test_splice_after_wide_input_group(self):
        names = [f"x{i}" for i in range(32768)]
        self.source.write_text(f"signature Tail item:word\npub fn caller({' '.join(names)}:word, ..tail:Tail):word => tail.item\n")
        assert [p["name"] for p in self.signature("caller")["parameters"]] == [*names, "tail.item"]

    def test_long_index_edit_keeps_the_earlier_value(self):
        index = "0 +% " * 65536 + "reset(edit p, edit row)"
        self.source.write_text(f"""record Item n:word derive copy forget
fn reset(edit p:Item, edit row:u8[2]):word
  p.n = 1
  row[0] = 22
  return 0
fn combine(val value:Item, n:word):word => value.n +% n
pub fn caller():word
  p := Item(7)
  row:u8[2] := [7 8]
  n := combine(p, row.u16be[{index}])
  return n +% p.n +% word(row[0])
""")
        result = subprocess.check_output([VIVE, "run", self.source, "caller", "--fuel", "131072"])
        assert json.loads(result) == {"status": "ok", "result": 7 + 0x0708 + 1 + 22}

    def test_long_infix_operands(self):
        condition = "n == 0 || " * 65536 + "1 / n == 0"
        self.source.write_text(f"pub fn caller(n:word):word\n  guard {condition}\n  return 7\n")
        result = subprocess.check_output([VIVE, "run", self.source, "caller", "0"])
        assert json.loads(result) == {"status": "ok", "result": 7}
        cast = "n" + " +% word(1)" * 131072
        self.source.write_text(f"pub fn caller(n:word,b:bool):word\n  value := ({cast}) ^ b\n  return value\n")
        value = subprocess.check_output([VIVE, "run", self.source, "caller", "0", "true", "--fuel", "524288"])
        self.assertEqual(json.loads(value)["result"], 131073)
        amount = "id(.(n))" + " +% 1" * 32768
        self.source.write_text(f"fn id<T>(x:T):T => x\npub fn caller(n:word):bool => ({amount}) in u8(1)..=u8(1)\n")
        result = subprocess.check_output([VIVE, "run", self.source, "caller", "1", "--fuel", "131072"])
        assert json.loads(result) == {"status": "ok", "result": 1}
        value = "x" + " -% 1" * 131072
        self.source.write_text(f"""type Label<I> = I
fn factor<P:float,I:integer>(ratio:P,n:Label<I>):P => if n == 0 then ratio else 0.0
pub fn caller(x:Label<word>) -> result:word
  y := factor(f32(2.0), {value}) + 1.0
  return y.bits
""")
        result = subprocess.check_output([VIVE, "run", self.source, "caller", "131072", "--fuel", "262144"])
        assert json.loads(result) == {"status": "ok", "result": 0x40400000}
        self.source.write_text("pub fn caller(b:bool):bool => (b" + " ^ b" * 8191 + ") != 0\n")
        result = subprocess.check_output([VIVE, "run", self.source, "caller", "true"])
        assert json.loads(result) == {"status": "ok", "result": 0}

    def test_long_framed_infix(self):
        self.source.write_text("pub fn caller(x:word):word => x" + " +% 1" * 6144 + "\n")
        self.check_framed()

    def test_static_infix_sequence(self):
        terms = "u8(4)" + " -% 1" * 131073
        self.source.write_text(f"""pub fn caller() -> result:u8
  static n := if true then {terms} else u8(1) / 0
  return n
""")
        result = subprocess.check_output([VIVE, "run", self.source, "caller"])
        assert json.loads(result) == {"status": "ok", "result": 3}

        self.source.write_text("pub fn caller() -> result:bool\n  static n := !1 && !2\n  return n\n")
        self.assert_rejected([VIVE, "check", self.source], ":2:16: S_SYNTAX: Expected a bool condition")

    def test_long_word_edit(self):
        body = "".join(f"  set x {i}\n" for i in range(65536))
        self.source.write_text("pub proc caller ( edit x:word ) ok = err =\n" + body + "  return ok\nend\n")
        self.check_proofs("renderedWorker", "renderedViews")

    def test_wide_logical_call(self):
        names = [f"x{i}" for i in range(8192)]
        frame = f"({' '.join(names)}:word):word"
        self.source.write_text(f"fn worker{frame} => {names[-1]}\n"
                               f"pub fn caller{frame} => worker({','.join(names)})\n")
        self.check_framed("referenceFrame", "renderedWorker")

    def test_wide_explicit_exit(self):
        names = " ".join(f"x{i}" for i in range(131072))
        self.source.write_text(f"""proc worker ({names}:word) ok {names} err =
  return ok
end
pub proc caller ({names}:word) ok = err =
  call worker {names} ?
  return ok
end
""")
        reply = subprocess.check_output([VIVE, "coverage", self.source, "--typing"])
        self.assertEqual(json.loads(reply)["typing"]["status"], "proved")

    def test_missing_destination_after_wide_call(self):
        inputs = "x " * 131072
        self.source.write_text(f"pub proc caller in x:word ok = err =\n  call caller {inputs}=> ?\n  return ok\nend\n")
        self.assert_rejected([VIVE, "check", self.source], "expected a word on each side of '=>'")

    def test_wide_staged_invocation(self):
        inputs = "x," * 131072
        self.source.write_text(f"pub fn caller(x:word, edit y:word)\n  invoke caller({inputs} x => y)?\n")
        self.assert_rejected([VIVE, "check", self.source], "'caller' expects 2 arguments")

    def test_wide_core_slot_groups(self):
        slots = ",".join(f"x{i}:word" for i in range(131072))
        self.source.write_text(f"pub proc caller ( edit first {slots} ) ok = err =\n  return ok\nend\n")
        self.check_proofs("referenceFrame", "renderedWorker")
        args = self.signature("caller")["parameters"]
        assert [(p["name"], p["mode"]) for p in args[:3]] == [("first", "edit"), ("x0", "edit"), ("x1", "frame")]
        assert args[-1]["name"] == "x131071"

    def test_wide_record_projection(self):
        fields = " ".join(f"x{i}:word" for i in range(131072))
        self.source.write_text(f"""places: word
pub record Child repr C value derive copy forget
pub record Row repr C left right:word=7 {fields} child(*):Child done derive copy forget
pub fn caller(edit raw:mutbytes):word
  let rows:view<Row>
  view.open rows raw 0 1 ?
  return rows[0].value +% rows[0].done
pub fn read_row(src:&Row):word => src.value +% src.done
""")
        self.check_proofs("workerSafety", "renderedObjects", "renderedDestruction")
        self.check_proofs("renderedWorker", "renderedExport", worker="read_row")

    def test_wide_variant_destruction(self):
        fields = " ".join(f"x{i}:buffer<word>" for i in range(131072))
        arms = "\n".join(f"  Empty{i}\n  Item{i} value:buffer<word>" for i in range(131072))
        self.source.write_text(f"""pub variant Batch
  Many {fields}
{arms}
pub fn caller(src:&Batch):word => src.tag
""")
        self.check_proofs("workerSafety", "renderedDestruction")

    def test_wide_recursive_destruction(self):
        arms = "\n".join(f"  Item{i} data:buffer<word>" for i in range(32768))
        self.source.write_text(f"""pub opaque variant Tree
  End
  Link child:cell<Tree>
{arms}
pub fn main():word
  using tree:Tree := End()
  return tree.tag
""")
        self.check_proofs("renderedDestruction", worker="main")

    def test_wide_callback_edited_slot(self):
        slots = "x:word " * 262144
        self.source.write_text(f"pub record T vtable run {slots}edit out?:word\n")
        self.assert_rejected([VIVE, "check", self.source], "edited interface slot must be live")

    def test_inline_arrow_after_typed_results(self):
        source = """fn next(n:word):word => n +% 1
pub fn caller x:word -> a b c:word => x, next(x), x +% 2
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 2**64 - 1) == (2**64 - 1, 0, 1)

    def test_import_emitted_roles(self):
        self.source.write_text("""signature Pair take left right:word
signature Job(..pair:Pair, go:bool)
pub proc exchange(total?:word, ..job:Job, fee:word=7) -> job.pair.right total job.pair.left ! job.pair.left job.pair.right
  if job.go return job.pair.right, job.pair.left +% fee, job.pair.left
  fail job.pair.left, job.pair.right

signature Step value:word amount:word=1
fn bumped(..step:Step):word => step.value +% step.amount
pub fn increment(result:word):word => bumped(result)
""")
        target = self.work / "saved.vive"
        subprocess.run([SURFACE, "emit-core-export", self.source, "--entry", "exchange",
                        "--export-name", "restored", "-o", target], check=True)
        fn = self.export("""import saved (restored, increment)
pub fn caller(go:word) -> a b c:word
  x := 11
  y := 17
  match try restored(job.pair.left: move x, job.pair.right: move y, job.go: go != 0)
    ok(u,v,w) => return u, v, w
    err(u,v) => return u, v, increment(v)
""", [WORD])
        assert observe(fn, 1) == (17, 18, 11)
        assert observe(fn, 0) == (11, 17, 18)
        assert self.signature("increment")["success"] == [{"name": "", "type": "word"}]

    def test_emit_typed_frame_and_grant(self):
        sample = CORE / "spec/examples/typed-grants.vive"
        proofs = json.loads(subprocess.check_output([VIVE, "coverage", sample, "main"]))["exports"][0]["proofs"]
        for family in ("sourceSchedule", "sourceContract"):
            assert proofs[family]["status"] == "proved", proofs[family]["firstUnsupported"]
        subprocess.run([SURFACE, "emit-core-export", sample, "--entry", "main", "-o", self.source], check=True)
        for args, status, messages in [([], "ok", [73]), (["--channel-io-error"], "err", [])]:
            run = json.loads(subprocess.check_output([VIVE, "run", self.source, *args]))
            assert run["status"] == status
            assert [row["word"] for row in run["rows"]] == [73, 73]
            assert run["channel"]["sent"] == run["channel"]["received"] == messages

    def test_grouped_keyword_field_round_trip(self):
        self.source.write_text("""record Cell `else`:word derive copy forget
signature Source value:&Cell
fn sum(..src:Source):word
  using x := &src.value.`else`
  return src.value.`else` +% x
pub fn caller(n:word):word
  c := Cell(n)
  return sum(&c)
""")
        self.check_framed()
        target = self.work / "saved.vive"
        subprocess.run([SURFACE, "emit-core-export", self.source, "--entry", "caller", "-o", target], check=True)
        for source in (self.source, target):
            run = subprocess.check_output([VIVE, "run", source, "caller", "21"])
            assert json.loads(run) == {"status": "ok", "result": 42}

    def test_import_emitted_provider(self):
        self.source.write_text("pub extern c noescape fn magnitude(n:i8=-7):u8 = abs(_) value effect pure\n")
        target = self.work / "numbers.vive"
        subprocess.run([SURFACE, "emit-core-export", self.source, "--entry", "magnitude",
                        "--export-name", "saved", "-o", target], check=True)
        fn = self.export("""import numbers (saved)
pub fn caller(n:i8) -> a b c:word
  return word(saved()), word(saved(n)), word(saved(n: -13))
""", [c.c_int8], "--trust-foreign-module", target)
        assert observe(fn, -128) == (7, 128, 13)
        assert self.signature("saved")["success"] == [{"name": "", "type": "u8"}]

    def test_grouped_provider_address_and_end(self):
        sample = CORE / "spec/examples/grouped-provider.vive"
        target = self.work / "reader.vive"
        subprocess.run([SURFACE, "emit-core-export", sample, "--entry", "exact", "-o", target], check=True)
        fn = self.export("""import reader (exact)
pub fn caller(fp:word, src:bytes) -> first last n:word
  exact(reader.fp: fp, reader.src: src)
  return src[0], src[src.len - 1], src.len
""", [WORD, BYTE, c.c_size_t], "--trust-foreign-module", target)
        advance = c.CFUNCTYPE(c.c_void_p, c.c_void_p)(lambda addr: addr + 2)
        fp = c.cast(advance, c.c_void_p).value
        data = (c.c_uint8 * 2)(42, 81)
        assert observe(fn, fp, data, 2) == (42, 81, 2)
        assert not fn(fp, data, 1, *(c.byref(WORD()) for _ in range(3)))

    def test_grouped_provider_wait_operands(self):
        self.source.write_text("""signature Send(wait id:word)
extern c threadsafe fn open() -> id:word = create effect channel.open@id
extern c threadsafe fn send(..task:Send) = publish effect channel.send@task.id:task.wait
pub fn caller()
  id := open()
  send(0, id)
""")
        proof = json.loads(subprocess.check_output([VIVE, "coverage", self.source, "caller", "--waits"]))
        assert proof["status"] == "proved", proof["firstUnsupported"]

    def test_import_emitted_product_defaults(self):
        self.source.write_text("""pub record Stats repr C x y:word=2 derive copy forget
pub opaque record Counter read n:word derive forget zero(n: 7)
pub fn __vive_empty_Counter():word => 40
pub fn sample(n:word):word
  t := Stats(n)
  c:Counter := ..0
  return t.x + t.y + c.n
""")
        target = self.work / "roundtrip.vive"
        subprocess.run([SURFACE, "emit-core-export", self.source, "--entry", "sample", "-o", target],
                       check=True)
        fn = self.export("""import "roundtrip.vive" (Stats, Counter, __vive_empty_Counter)
pub fn caller(n:word) -> a b c:word
  t := Stats(n)
  z:Counter := ..0
  let bias:word
  invoke __vive_empty_Counter(bias)?
  return t.x, t.y, z.n + bias
""", [WORD])
        assert observe(fn, 41) == (41, 2, 47)
        self.source.write_text(self.source.read_text().replace(
            "z:Counter := ..0", "let z:Counter\n  invoke __vive_empty_Counter_(z)?"))
        self.assert_rejected([VIVE, "check", self.source], "unknown procedure")

    def test_type_limits_fill_omitted_inputs_and_fields(self):
        source = """record Meter repr C initial:word=u16.max derive copy forget
fn step(n:word=u8.max):word => n
pub fn caller() -> a b c:word
  meter := Meter()
  return step(), step(3), meter.initial
"""
        assert observe(self.export(source, [])) == (255, 3, 65535)

    def test_named_inline_result_defaults(self):
        source = """signature Stats n:word -> first:word, second:word=8, limit:word=u8.max
pub fn caller:Stats => n, n +% 1
"""
        assert observe(self.export(source, [WORD]), 2**64 - 1) == (2**64 - 1, 0, 255)
        self.check_framed()
        assert observe(self.export(source.replace("=> n, n +% 1", "=> n"), [WORD]), 3) == (3, 8, 255)

    def test_view_name_and_mode_in_inherited_signatures(self):
        self.source.write_text("""signature edit: text view pattern needle:u32
signature Pair text `view` pattern needle
fn four ..Pair -> result:u32 => text +% view +% pattern +% needle
fn three text, view pattern needle -> result:u32 => text +% pattern +% needle
fn typed(text:u32 view pattern needle):u32 => text +% pattern +% needle
""")

        def inputs(entry):
            return [(p["name"], p["mode"], p["type"]) for p in self.signature(entry)["parameters"]]

        self.assertEqual(inputs("four"), [(n, "edit", "u32") for n in ("text", "view", "pattern", "needle")])
        tail = [("pattern", "read", "u32"), ("needle", "read", "u32")]
        self.assertEqual(inputs("three"), [("text", "edit", "u32"), *tail])
        self.assertEqual(inputs("typed"), [("text", "read", "u32"), *tail])

    def test_ambiguous_input_modes(self):
        for header in (
            "signature Pair text view pattern needle\nfn use ..Pair -> n => text",
            "signature Pair(text view pattern needle:word)\nfn use ..Pair -> n => text",
            "fn bad text view pattern needle -> n => text",
            "fn bad(text view `pattern`:word):word => text",
            "fn bad text view row(..):Row -> n => text",
            "proc bad(text view pattern:word) ok(=) err(=)\n  return",
        ):
            with self.subTest(header=header):
                self.source.write_text(f"places: word\nrecord Row value:word derive copy forget\n{header}\n")
                self.assert_rejected([VIVE, "check", self.source],
                                     f":3:{header.index('view') + 1}: S_SYNTAX: ambiguous 'view' in input group",
                                     "Write `view` to name the input", "comma before 'view' for the mode")

        for mode in ("edit", "val", "take"):
            self.source.write_text(f"fn bad(a {mode} b:word):word => a\n")
            self.assert_rejected([VIVE, "check", self.source], f"ambiguous '{mode}'", f"Write `{mode}`")
        self.source.write_text("fn bad a read b:word -> n:word => a\n")
        self.assert_rejected([VIVE, "check", self.source], "use 'view' for read-only access", "`read` to name")

    def test_contextual_view_names(self):
        source = """places: word
record Row x:word view:word y:word derive copy forget
fn selected n view(x y):Row -> result => n +% x +% y
fn fields(row(x view y):Row):word => x +% view +% y
fn pair(a view:word):word => a +% view
fn single(view:word):word => view
fn split() -> first view last:word => 3, 5, 7
pub fn caller() -> a b c
  row := Row(10, 20, 30)
  first view last := split()
  return selected(first, row), fields(row), pair(single(view), last)
"""
        self.assertEqual(observe(self.export(source, [])), (43, 60, 12))

    def test_edit_defaults(self):
        source = """places: word
record Counter repr C count derive copy forget
signature edit: state:Counter step:word
signature Seed(value:word) -> step
signature: edit other:u32

fn initial: Seed => value
fn byte(edit):word => word(edit)

pub fn advance state(..) step
  count += step
  step += 1
fn read_count(state:Counter):word => state.count
fn advance_from(val step):word => step
fn consume(take state):word
  using state
  return state.count

pub fn caller n -> a b c
  state := Counter(n)
  step := initial(byte(3))
  advance(edit state, edit step)
  current := read_count(state)
  last := advance_from(step)
  return consume(move state), current, last
"""
        fn = self.export(source, [WORD])
        self.check_framed()
        assert observe(fn, 14) == (17, 17, 4)
        signature = self.signature("advance")
        assert signature["public"] and signature["calls"][0]["text"] == "advance(edit state, edit step)"
        for old, new, diagnostic in (
            ("advance(edit state", "advance(state", "declares 'edit state:Counter'"),
            ("advance state(..) step", "advance state(..) step:word", "requires an edit parameter"),
        ):
            file = self.work / "bad.vive"
            file.write_text(source.replace(old, new))
            self.assert_rejected([VIVE, "check", file], diagnostic)

    def test_qualified_inputs(self):
        source = """places: word
signature Region src:view<word> i, edit dst:mutview<word>

fn bump(edit dst:mutview<word>, i, src:view<word>):word
  dst[i] += src[0]
  return dst[i]

fn current(dst:mutview<word>, i):word => dst[i]

fn pair(..a:Region, ..b:Region):word
  update := fn() -> n
    return bump(..a, i: 0)
  before := update()
  after := bump(..b)
  return before + after

pub fn caller ..left:Region ..right:Region -> total first second
  x := pair(..left, ..right)
  y := current(..left, i: 0)
  return x y, right.dst[right.i]
"""
        region = [OUT, c.c_size_t, WORD, OUT, c.c_size_t]
        fn = self.export(source, region * 2)
        self.check_framed()
        src = (WORD * 1)(4)
        left, right = (WORD * 1)(1), (WORD * 2)(2, 3)
        a = (src, 1, 9, left, 1)
        assert observe(fn, *a, src, 1, 1, right, 2) == (12, 5, 7)
        results = [WORD(99) for _ in range(3)]
        assert not fn(*a, src, 1, 2, right, 2, *(c.byref(v) for v in results))
        assert (left[0], list(right)) == (9, [2, 7])
        assert [v.value for v in results] == [99] * 3

        caller = self.export("""places: word
signature One c
signature Two b_c
signature Pair ..a_b:One ..a:Two
record Names repr C a_b a derive copy forget
pub fn caller ..Pair a_b_c -> x y z
  row := Names(..0, a_b: a_b.c, a: a.b_c)
  return row.a_b row.a a_b_c
""", [WORD] * 3)
        self.check_framed()
        assert observe(caller, 7, 8, 9) == (7, 8, 9)

        anchored = """places: word
opaque record Position anchored bytes read index:word
opaque record Pair paired `x` y x:Position `y`:Position
signature Row data:bytes spot:Position@data
fn place_at data:bytes i -> spot:Position@data
  at := i
  pack spot at
fn compare ..a:Row ..b:Row -> choice:Position@a.data
  pick := fn(..a:Row) -> selected:Position@a.data
    index := if a.data[a.spot.index] < b.data[b.spot.index] then a.spot.index else 0
    pack selected index
  return pick(..a)
fn pair ..a:Row ..b:Row -> both:Pair@a.data&b.data
  merge := fn(..a:Row) -> selected:Pair@a.data&b.data
    using on fail pa := place_at(a.data a.spot.index)
    pb := place_at(b.data b.spot.index)
    pack selected pa pb
  return merge(..a)
pub fn caller src:bytes peer:bytes -> x y z
  using here := place_at(src 1)
  using there := place_at(peer 0)
  using p := compare(src here peer there)
  using both := pair(src here peer there)
  return src[p.index], peer[both.y.index], both.x.index
"""
        run = self.export(anchored, [BYTE, c.c_size_t] * 2)
        lhs, rhs = (c.c_uint8 * 2)(0, 3), (c.c_uint8 * 1)(7)
        assert observe(run, lhs, 2, rhs, 1) == (3, 7, 1)
        self.check_framed()
        info = self.signature("compare")
        assert info["parameters"][-1] == {"name": "b.spot", "mode": "read", "type": "Position@b.data"}
        assert info["success"][0]["type"] == "Position@a.data"
        assert info["calls"][0]["text"] == "choice := compare(..a, ..b)"

        borrowed = """type View = bytes
signature Input data:View
fn partial ..row:Input -> left right:View
  left = row.data[0,1]
  using on fail left
  right = row.data[1,2]
pub fn caller src:bytes -> x y z:word
  a, b := partial(src)
  return a[0], b[0], b[1]
"""
        fn = self.export(borrowed, [BYTE, c.c_size_t])
        self.check_framed()
        assert observe(fn, (c.c_uint8 * 3)(4, 5, 6), 3) == (4, 5, 6)
        loan = self.signature("partial")
        assert [r["type"] for r in loan["success"]] == ["View@row.data"] * 2

        bad = self.work / "bad.vive"
        for text, why in [
            (source.replace("pair(..left, ..right)", "pair(..left, ..left)"), "duplicate slot in call"),
            (source.replace("  x := pair", "  left = 0\n  x := pair"), "select or forward"),
            (source.replace("caller ..left:Region", "caller left ..left:Region"), "duplicate input name"),
            (source.replace("caller ..left:Region", "caller ..left:Region left"), "duplicate input name"),
            (borrowed.replace("data:View", "data other:View").replace("partial(src)", "partial(src, src)"),
             "needs an explicit origin"),
            (anchored.replace("src here peer there", "src there peer here"), "different view"),
            (anchored.replace("selected:Position@a.data", "selected:Position@b.data"), "different view"),
        ]:
            bad.write_text(text)
            self.assert_rejected([NATIVE, "export", bad, "caller", "vive_bad"], why)

    def test_typed_result(self):
        source = """places: word
record Plan count:word derive copy forget
signature Make(Plan):Plan ! reason:word
fn make:Make
  if Plan > 100 fail 27
  return .(Plan)
fn named(value) -> Plan => value
fn size(n) -> bytes => n
pub fn caller n -> count echoed err
  let plan:Plan
  let reason:word
  invoke make(n, plan, reason) else invalid
  return plan.count, named(n), size(n)
  invalid:
  return 0, named(n), reason
"""
        fn = self.export(source, [WORD])
        self.check_framed()
        assert observe(fn, 100) == (100, 100, 100)
        assert observe(fn, 256) == (0, 256, 27)

    def test_modes_in_shared_frame_states(self):
        source = """frame Stage count:word
  expose count

signature Numbers(view `read` n:word)
signature Add(..Numbers, %Stage)
proc add:Add
  count = count +% read +% n

pub fn caller(read:word) -> a b c:word
  n := 17
  count := 3
  invoke add(.., count)?
  return count, read, n
"""
        assert observe(self.export(source, [WORD]), 22) == (42, 22, 17)
        for old, new, why in [
            ("count =", "n =", "is read-only"),
            ("view", "take", "determine custody"),
            ("..Numbers", "take `read` n:word", "determine custody"),
            ("..Numbers", "read `read` n:word", "use 'view'"),
        ]:
            self.source.write_text(source.replace(old, new))
            self.assert_rejected([VIVE, "check", self.source], why)

    def test_commas_end_physical_slot_groups(self):
        fn = self.export("""proc choose(low, val, n:u8, edit spare:word, err:word) ok(low, val, n, spare, err) err(=, low:u8)
  if n == 0
    low = 1
    fail
  low, val = n, spare
  spare +%= err

pub fn caller(seed:word) -> a b flag:word
  n := u8(seed)
  spare := 2
  marker := 1
  if try invoke choose(byte, b, n, spare, marker)
    return word(byte), b, spare
  return word(byte), 0, spare
""", [WORD])
        sig = self.signature("choose")
        assert sig["success"][0] == sig["failure"][0] == {"name": "low", "type": "u8"}
        assert "low:u8" in sig["frame"]["ok"]
        assert observe(fn, 0) == (1, 0, 2)
        assert observe(fn, 39) == (39, 2, 3)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_shared_masks_stage_writes_and_close_resources(self):
        source = """signature Exchange(a:u8, b:u8, val n:word) ok(=) err(=)
proc exchange:Exchange
  using scratch:slots<word> := ..0
  if n == 0
    a = 7
    fail
  a, b = b, u8(n)

pub fn caller(n:word) -> x y flag:word
  a:u8 := 11
  b:u8 := 12
  if try invoke exchange(a, b, n)
    return word(a), word(b), 1
  return word(a), word(b), 0
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 5) == (12, 5, 1)
        assert observe(fn, 0) == (7, 12, 0)
        assert observe(fn, 256) == (11, 12, 0)

    def test_vacant_places_select_their_own_worker_types(self):
        fn = self.export("""places small:u8
fn fee<T>():T
  fail
fn narrow():u8 => 1
fn wide():word => 3
bind fee<u8> narrow
bind fee<word> wide
pub fn caller():word
  let count
  let small
  invoke fee(count)?
  invoke fee(small)?
  return word(count)*10 + word(small)
""", [], outputs=1)
        self.check_framed()
        assert observe(fn) == (31,)

    def test_shared_scratch_keeps_its_declared_width(self):
        fn = self.export("""places: u16
signature Advance(scratch?, n:u16):word
namespace counter
  places: word
  proc advance:Advance
    scratch = n
    scratch = scratch +% 1
    next := word(scratch)
    drop scratch
    return next
pub fn caller(n:u16):word => counter_advance(n)
""", [WORD])
        assert observe(fn, 65535)[0] == 0
        assert observe(fn, 5)[0] == 6

    def test_interleaved_result_and_returned_take(self):
        source = """signature Exchange(take old:word, out? add:word) -> out old ! old
proc exchange:Exchange
  if add == 0 fail old
  return old +% add, old

pub fn caller(seed:word) -> old incremented ok:word
  old = 9
  invoke exchange(old, incremented, seed) else refused
  return old, incremented, 1
  refused:
  return old, 0, 0
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 5) == (9, 14, 1)
        assert observe(fn, 0) == (9, 0, 0)

    def test_forwarding_an_owner_returned_on_both_exits(self):
        source = """fn grant take ticket:owner -> item:owner ! item
  move ticket item
  guard item[0] != 0
fn open(n:word):owner
  guard n < 8
  return grant(owner.from(n))
pub fn caller n:word -> accepted size tag:word
  on fail return 0, 0, n
  using ticket := open(n)
  return 1, ticket.len, ticket[0]
"""
        fn = self.export(source, [WORD])
        self.check_framed("sourceOwnership")
        assert observe(fn, 0) == (0, 0, 0)
        assert observe(fn, 7) == (1, 1, 7)
        assert observe(fn, 8) == (0, 0, 8)

    def test_anonymous_results(self):
        source = """places: u32
signature Input result
signature Classify(..Input):word ! code:word
fn keep(..Input):u32 => result
fn echo(result):u32
  return keep(..)
fn classify: Classify
  if result == 0 fail 27
  return word(result)
pub fn caller n -> a b c:word
  result := echo(n)
  if try invoke classify(.., answer, reason)
    return word(result), answer, 1
  return word(result), reason, 0
"""
        fn = self.export(source, [c.c_uint32])
        self.check_framed()
        assert observe(fn, 0) == (0, 27, 0)
        assert observe(fn, 0xffffffff) == (0xffffffff, 0xffffffff, 1)
        example = self.signature("keep")["calls"][0]["text"]
        assert example == "result_ := keep(result)", example
        bad = self.work / "bad.vive"
        for old, new, diagnostic in (
            (".., answer, reason", ".., reason", "anonymous result positionally"),
            (".., answer, reason", ".., answer: answer, reason", "anonymous result positionally"),
            ("signature Input result", "signature Input result => result", "signature cannot have a body"),
            ("keep(..Input):u32", "keep: Input", "expected 0 return values"),
        ):
            bad.write_text(source.replace(old, new))
            self.assert_rejected([VIVE, "check", bad], diagnostic)

    def test_result_origins(self):
        self.source.write_text("pub fn count(n:word):bytes => n\n")
        self.assert_rejected([VIVE, "check", self.source], "borrowed result of type bytes needs an explicit origin")
        self.source.write_text("pub fn get(src:bytes, peer:bytes):bytes@src => peer\n")
        self.assert_rejected([VIVE, "check", self.source], "reference result of type bytes must derive from 'src'")

    def test_jump_label_ends_the_line(self):
        src = """pub fn caller(n:word):word
  u8 := 11
  x:word := 300
  goto x
  x:
  u8 = n
  return x +% u8
"""
        fn = self.export(src, [WORD])
        assert observe(fn, 512)[0] == 812
        self.check_framed()
        self.source.write_text(src.replace("x:\n  u8 =", "x:u8 ="))
        self.assert_rejected([VIVE, "check", self.source], "jump label", "typed local")

    def test_forwarded_scope(self):
        # A nested function can need a hidden capture when its argument shadows the root.
        source = """places: word
fn change(edit _frame0)
  _frame0 = 5
pub fn caller(val x) -> v
  place original = x
  read := fn(x) -> n
    change(..)
    return original + x
  return read(2)
"""
        path = self.work / "scope.vive"
        for call in ["change(..)", "invoke change(..)?", "invoke change(_frame 0)?"]:
            path.write_text(source.replace("change(..)", call))
            diagnostic = "no visible place" if ".." in call else "unknown place '_frame'"
            self.assert_rejected([VIVE, "check", path], diagnostic)
        vacant = source.replace("change(edit _frame0)", "change() -> _frame0")
        path.write_text(vacant.replace("change(..)", "invoke change(..)?"))
        result = subprocess.check_output([VIVE, "run", path, "caller", "3"])
        assert json.loads(result) == {"status": "ok", "result": 5}

        # Opening an implicit field must leave a previously allocated local alone.
        path = self.source
        path.write_text("""places: word
record Item _frame0 __vive_0:word derive copy forget
fn claim(n) -> _frame0 __vive_0 => n, n
fn read_value(val item:Item) -> k
  using fixed:word := 3
    with edit item as ..
      k = fixed
pub fn caller(n) -> result
  let item:Item
  let ..item
  invoke claim(..)?
  pack(item,..)
  result = read_value(item) + n
""")
        result = subprocess.check_output([VIVE, "run", path, "caller", "9"])
        assert json.loads(result) == {"status": "ok", "result": 12}
        self.check_framed()

        # Both branches share a private place. A lexical shadow ends before
        # the tuple reads that place and a field of another private value.
        fn = self.export("""places: word
record Field repr C width derive copy forget
fn successor(x):word => x + 1
fragment Measure(x, place a, place b) local width row extra
  row := Field(0)
  clz row.width x
  ctz width x
  let extra:word
  if x != 0 then invoke successor width extra ?
  else width = extra = 0
  if x != 0
    extra := 2
    guard extra == 2
  a b = successor(each [row.width extra])
pub fn caller extra -> first second original
  expand Measure extra first second
  return first, second, extra
""", [WORD])
        assert observe(fn, 0) == (65, 1, 0)
        assert observe(fn, 8) == (61, 5, 8)
        self.check_framed()

        # Restricted calls must select the lexical swap and its captures.
        # Inside it, the two private functions use different saved places.
        path.write_text("""places: word
fn swap()
  return
fragment Read(src, place dst)
  dst = src
fragment Exchange(place x, place y) local saved spare restore
  static expand i src in [0 x, 1 y]
    {saved}{i} := src
  spare := fn => {saved}1
  restore := fn()
    guard {saved}0 != 0
    expand Read {saved}0 y
    x = spare()
  if !try restore()
    x y = 7 11
pub fn caller value -> result
  first spare := value 7
  swap := fn()
    expand Exchange first spare
  isolated invoke swap()?
  guard first == 7
  permit[] invoke swap()?
  return first
""")
        for seed, expected in [(0, 11), (3, 3)]:
            result = subprocess.check_output([VIVE, "run", path, "caller", str(seed)])
            assert json.loads(result) == {"status": "ok", "result": expected}
        self.check_framed()
        path.write_text("""fn risky(val x:word)
  fault()
fn swap()
  return
pub fn caller x:word
  swap := fn()
    invoke risky(x)?
  isolated invoke swap()?
""")
        self.assert_rejected([VIVE, "check", path], "reachable fault")

        # The generated fragment slot can share a spelling with a parameter.
        path.write_text("""fragment Bump(place slot, n) local value
  value := 7
  slot = n +% value
pub fn caller(vvlocal_5_3_0:word) -> y:word
  expand Bump(y, vvlocal_5_3_0)
""")
        result = subprocess.check_output([VIVE, "run", path, "caller", "3"])
        assert json.loads(result) == {"status": "ok", "result": 10}
        self.check_framed()

    def test_worker_permission_follows_storage_not_a_dispatch_key(self):
        source = """opaque record Marker dispose via cleanup item:word
fn cleanup(x:word)
  return
{worker}
fn apply<P>():word
  {guard} invoke pair<P>(x)?
  return x
pub fn caller():word => apply<Marker>()
{extra}"""
        exact = """method pair<P>(out?:word) ok = out err =
fn target():word => 9
bind pair<Marker> target"""
        stored = """fn inner<Q>():word
  using cells := slots.init<Q>(1)
  return 5
fn pair<P>():word => inner<P>()"""
        override = """fn unrelated<P>():word => 1
fn idle():word => 4
bind unrelated<word> idle
"""
        for extra in ("", override):
            for guard in ("isolated", "permit[]"):
                for worker, expected in (("fn pair<P>():word => 7", 7), (exact, 9)):
                    self.source.write_text(source.format(worker=worker, guard=guard, extra=extra))
                    result = subprocess.check_output([VIVE, "run", self.source, "caller"])
                    self.assertEqual(json.loads(result), {"status": "ok", "result": expected})
                self.source.write_text(source.format(worker=stored, guard=guard, extra=extra))
                self.assert_rejected([VIVE, "check", self.source], "storage with an implicit native provider")

    def test_worker_permission_for_partly_fixed_calls(self):
        main = """opaque record Marker dispose via cleanup item:word
fn cleanup(x:word)
  return
fn pair<P,Q>():word
{body}
  return 7
fn relay<T>():word => pair<Marker,T>()
fn apply<T>():word
  {guard} invoke {call}(x)?
  return x
pub fn caller():word => apply<word>()
"""
        for guard in ("isolated", "permit[]"):
            for call in ("pair<Marker,T>", "relay<T>"):
                for param in ("Q", "P"):
                    with self.subTest(guard=guard, call=call, param=param):
                        self.source.write_text(main.format(guard=guard, call=call,
                                                           body=f"  using cells := slots.init<{param}>(1)"))
                        if param == "P":
                            self.assert_rejected([VIVE, "check", self.source], "storage with an implicit native provider")
                        else:
                            result = subprocess.check_output([VIVE, "run", self.source, "caller"])
                            self.assertEqual(json.loads(result), {"status": "ok", "result": 7})

    def check_inspected_worker(self, body, target, allowed):
        self.source.write_text(body + f"pub fn caller():word => {target}()\n")
        line = body.count("\n") + 1
        point = json.loads(subprocess.check_output([VIVE, "inspect", self.source, "caller", f"line:{line}"]))
        call, = [site["call"] for site in point["sites"] if site["call"]]
        for result in (point, call):
            for field in ("isolated", "workerSafe"):
                self.assertEqual(result["effects"][field], allowed)

    def test_worker_permission_selects_nested_storage_for_inspection_and_dormant_calls(self):
        source = """opaque record Marker dispose via cleanup item:word
fn cleanup(x:word)
  return
fn inner<Q>():word
  using cells := slots.init<Q>(1)
  return 5
fn idle():word => 9
bind inner<{choice}> idle
fn pair<P>():word => inner<P>()
"""
        for choice, allowed in (("word", False), ("Marker", True)):
            body = source.format(choice=choice)
            self.check_inspected_worker(body, "pair<Marker>", allowed)
            self.source.write_text(body + """pub proc caller in out?:word ok out err -
  set out 1
  return ok
dormant:
  call.isolated pair<Marker> out ?
  return ok
end
""")
            if allowed:
                result = subprocess.check_output([VIVE, "run", self.source, "caller"])
                self.assertEqual(json.loads(result), {"status": "ok", "result": 1})
            else:
                self.assert_rejected([VIVE, "check", self.source], "storage with an implicit native provider")

    def test_worker_permission_tracks_constants_behind_a_receiver(self):
        body = """record Policy derive copy forget
record Plain derive copy forget
opaque record Marker dispose via cleanup item:word
fn cleanup(x:word)
  return
fn inner<Q>():word
  using cells := slots.init<Q>(1)
  return 5
fn idle<Q>():word => 9
method pick<R,Q>(out?:word) ok = out err =
bind pick<Policy,_> inner
bind pick<Plain,_> idle
fn relay<R>():word => pick<R,Marker>()
"""
        for receiver, allowed in (("Policy", False), ("Plain", True)):
            target = f"relay<{receiver}>"
            self.check_inspected_worker(body, target, allowed)
            self.source.write_text(body + f"""pub fn caller():word
  isolated invoke {target}(out)?
  return out
""")
            if allowed:
                result = subprocess.check_output([VIVE, "run", self.source, "caller"])
                self.assertEqual(json.loads(result), {"status": "ok", "result": 9})
            else:
                self.assert_rejected([VIVE, "check", self.source], "storage with an implicit native provider")

            for guard in ("isolated", "permit[]"):
                for keep in ("", f"pub fn keep():word => {target}()\n"):
                    self.source.write_text(body + f"""pub proc caller in out?:word ok out err -
  set out 1
  return ok
dormant:
  call.{guard} {target} out ?
  return ok
end
""" + keep)
                    if allowed:
                        result = subprocess.check_output([VIVE, "run", self.source, "caller"])
                        self.assertEqual(json.loads(result), {"status": "ok", "result": 1})
                    else:
                        self.assert_rejected([VIVE, "check", self.source], "storage with an implicit native provider")

    def test_worker_permission_skips_dormant_dispatch_without_storage(self):
        self.source.write_text("""opaque record Marker dispose via close item:word
fn close(x:word)
  return
fn query<X,Y>():word
  using cells := slots.init<Y>(1)
  return 7
fn exact():word => 2
bind query<word,u8> exact
bind query<word,Marker> exact
fn closed<T,U>():word => query<T,Marker>()
fn step<P,A,B,C,D,E,F,G,H,I,J,K,L>(n:word):word
  if n == 0 return query<A,u8>() +% closed<word,A>() +% closed<P,B>()
  return step<P,B,C,D,E,F,G,H,I,J,K,L,A>(n - 1) +% step<P,B,A,C,D,E,F,G,H,I,J,K,L>(n - 1)
pub proc caller in n:word answer?:word ok answer err -
  set answer 1
  drop n
  return ok
dormant:
  call.isolated step<word,Marker,word,i8,u8,i16,u16,i32,u32,i64,f32,f64,bool> n answer ?
  return ok
end
""")
        result = subprocess.check_output([VIVE, "run", self.source, "caller", "5"], timeout=5)
        self.assertEqual(json.loads(result), {"status": "ok", "result": 1})
        # Only the invariant key changes. The same frame is now native.
        self.source.write_text(self.source.read_text().replace("step<word,Marker", "step<u8,Marker"))
        self.assert_rejected([VIVE, "check", self.source], "storage with an implicit native provider")

    def test_recursive_method_retains_the_binding_after_a_swap(self):
        program = """record Plain derive copy forget
method pick<R,A,B>(out?:word) ok = out err =
fn exact():word => 7
bind pick<Plain,word,u8> exact
pub fn rotate<R,A,B>(n:word):word
  if n == 0 return pick<R,A,B>()
  return rotate<R,B,A>(n - 1)
"""
        self.source.write_text(program)
        subprocess.run([VIVE, "check", self.source], check=True)
        client = "pub fn caller(n:word):word => rotate<Plain,word,u8>(n)\n"
        self.source.write_text(program + client)
        self.assert_rejected([VIVE, "check", self.source], "no implementation for 'pick<Plain,u8,word>'")
        self.source.write_text(program + "fn swapped():word => 11\nbind pick<Plain,u8,word> swapped\n" + client)
        for depth, expected in ((0, 7), (1, 11), (2, 7)):
            result = subprocess.check_output([VIVE, "run", self.source, "caller", str(depth)])
            self.assertEqual(json.loads(result), {"status": "ok", "result": expected})

    def test_worker_permission_projects_invariant_and_equal_dispatch_keys(self):
        program = """record Plain derive copy forget
opaque record Marker dispose via close item:word
fn close(x:word)
  return
fn query<X,Y>():word
  using cells := slots.init<Y>(1)
  return 7
fn exact():word => 2
bind query<word,Marker> exact
method pick<R,A,B,C,D,E,F,G,H,I,J,K,L>(out?:word) ok = out err =
fn idle<A,B,C,D,E,F,G,H,I,J,K,L>():word => 1
bind pick<Plain,_,_,_,_,_,_,_,_,_,_,_,_> idle
fn wide<T,A,B,C,D,E,F,G,H,I,J,K,L>():word => query<T,Marker>()
bind wide<word,word,word,word,word,word,word,word,word,word,word,word,word> exact
fn step<R,T,A,B,C,D,E,F,G,H,I,J,K,L>(n:word):word
  if n == 0 return pick<R,A,B,C,D,E,F,G,H,I,J,K,L>() +% wide<T,A,B,C,D,E,F,G,H,I,J,K,L>()
  return step<R,T,B,C,D,E,F,G,H,I,J,K,L,A>(n - 1) +% step<R,T,B,A,C,D,E,F,G,H,I,J,K,L>(n - 1)
pub proc caller in n:word answer?:word ok answer err -
  set answer 1
  drop n
  return ok
dormant:
  call.isolated step<Plain,word,{types}> n answer ?
  return ok
end
"""
        for types in (",".join(["word"] * 12), "Marker,word,i8,u8,i16,u16,i32,u32,i64,f32,f64,bool"):
            self.source.write_text(program.format(types=types))
            subprocess.run([VIVE, "check", self.source], check=True, timeout=5)
            rejected = program.replace("step<Plain,word,", "step<Plain,u8,")
            self.source.write_text(rejected.format(types=types))
            self.assert_rejected([VIVE, "check", self.source], "storage with an implicit native provider")
        # The first tuple is exempt. A rotation must still check the default.
        self.source.write_text((rejected + "bind wide<u8,{types}> exact\n").format(types=types))
        self.assert_rejected([VIVE, "check", self.source], "storage with an implicit native provider")

        # Twelve actual tuples, not twelve factorial permutations of the
        # formals. All overrides bypass storage. Missing even the last
        # override exposes the ordinary default on a non-initial call.
        args = ["Marker"] + ["word"] * 11
        keys = [",".join(args[i:] + args[:i]) for i in range(len(args))]
        overrides = [f"bind wide<u8,{key}> exact\n" for key in keys]
        for code in (rejected, rejected.replace("return step<R,T,", "return bridge<R,T,") +
                     "fn bridge<R,T,A,B,C,D,E,F,G,H,I,J,K,L>(n:word):word"
                     " => step<R,T,A,B,C,D,E,F,G,H,I,J,K,L>(n)\n"):
            for bindings, allowed in ((overrides, True), (overrides[:-1], False)):
                self.source.write_text(code.format(types=keys[0]) + "".join(bindings))
                result = subprocess.run([VIVE, "check", self.source], text=True, capture_output=True, timeout=5)
                self.assertEqual(result.returncode, 0 if allowed else 1, result.stderr)
                if not allowed:
                    self.assertIn("storage with an implicit native provider", result.stderr)
            # Coverage by exact keys alone is not necessary: the default
            # can itself dispatch to a safe worker on all remaining keys.
            mixed = code.replace("query<T,Marker>()", "query<A,Marker>()")
            self.source.write_text(mixed.format(types=keys[1]) + overrides[0])
            subprocess.run([VIVE, "check", self.source], check=True, timeout=5)

            # All twelve distinct types can reach A. The outer override
            # protects just the initial order, not every order with the
            # same A. Both the initial and last type can expose storage.
            exact = f"bind wide<u8,{types}> exact\n"
            # All adjacent swaps are reachable. Collectively these
            # keys distinguish almost every position, but none covers
            # all continuations with any given first argument.
            adjacent = []
            for i in range(11):
                swapped = types.split(",")
                swapped[i], swapped[i+1] = swapped[i+1], swapped[i]
                adjacent.append(f"bind wide<u8,{','.join(swapped)}> exact\n")
            for missing in (None, "Marker", "bool"):
                safe = "".join(f"bind query<{t},Marker> exact\n" for t in types.split(",")
                               if t not in ("word", missing))
                # Neither a pure sibling nor an ordinary helper forwarding
                # only A into the selection makes every argument relevant.
                params = "A,B,C,D,E,F,G,H,I,J,K,L"
                observed = f"query<A,Marker>() +% idle<{params}>()"
                sibling = mixed.replace("query<A,Marker>()", observed)
                for body in (sibling, sibling + f"bind idle<{types}> exact\n",
                             mixed.replace("query<A,Marker>()", f"query<A,Marker>() +% pick<Plain,{params}>()"),
                             mixed.replace("query<A,Marker>()", f"forward<{params}>()") +
                             f"fn forward<{params}>():word => {observed}\n"):
                    self.source.write_text(body.format(types=types) + exact + safe)
                    result = subprocess.run([VIVE, "check", self.source], text=True, capture_output=True, timeout=5)
                    self.assertEqual(result.returncode, int(missing is not None), result.stderr)
                    if missing:
                        self.assertIn("storage with an implicit native provider", result.stderr)
                # The selected receiver is fixed at the outer call,
                # not written literally in the default or the helper.
                fixed = mixed.replace(f"+% wide<T,{params}>()", f"+% wide<R,{params}>()")
                dispatch = f"query<A,Marker>() +% pick<T,{params}>()"
                for body in (fixed.replace("query<A,Marker>()", dispatch),
                             fixed.replace("query<A,Marker>()", f"forward<T,{params}>()") +
                             f"fn forward<T,{params}>():word => {dispatch}\n"):
                    self.source.write_text(body.format(types=types) + exact.replace("wide<u8,", "wide<Plain,") + safe)
                    result = subprocess.run([VIVE, "check", self.source], text=True, capture_output=True, timeout=5)
                    self.assertEqual(result.returncode, int(missing is not None), result.stderr)
                    if missing:
                        self.assertIn("storage with an implicit native provider", result.stderr)
                # A second default can exclude an additional tuple.
                # Swap the first two arguments on entry to the helper
                # as well as in its registration to exercise both orders.
                flip = params.replace("A,B", "B,A")
                inner_key = types.replace("Marker,word", "word,Marker")
                for order, operand in ((params, "A"), (flip, "B")):
                    body = mixed.replace("query<A,Marker>()", f"forward<{order}>()") + (
                        f"fn forward<{params}>():word => query<{operand},Marker>()\n"
                        f"bind forward<{inner_key}> exact\n")
                    self.source.write_text(body.format(types=types) + exact + safe)
                    result = subprocess.run([VIVE, "check", self.source], text=True, capture_output=True, timeout=5)
                    self.assertEqual(result.returncode, int(missing is not None), result.stderr)
                    if missing:
                        self.assertIn("storage with an implicit native provider", result.stderr)
                # Twelve independent calls are not one twelve-argument
                # key. The same demands can arrive through a cycle.
                separate = " +% ".join(f"query<{p},Marker>()" for p in params.split(","))
                rotate = params[2:] + ",A"
                for body in (mixed.replace("query<A,Marker>()", separate),
                             mixed.replace("query<A,Marker>()", f"forward<{params}>(1)") +
                             f"fn forward<{params}>(n:word):word\n"
                             "  if n == 0 return query<A,Marker>()\n"
                             f"  return forward<{rotate}>(n - 1)\n"):
                    self.source.write_text(body.format(types=types) + exact + safe)
                    result = subprocess.run([VIVE, "check", self.source], text=True, capture_output=True, timeout=5)
                    self.assertEqual(result.returncode, int(missing is not None), result.stderr)
                    if missing:
                        self.assertIn("storage with an implicit native provider", result.stderr)
                # The repeated-input keys are useful to other callers.
                # None can match the multiset of this invocation.
                for others in ("", "".join(overrides), "".join(adjacent)):
                    self.source.write_text(mixed.format(types=types) + exact + safe + others)
                    result = subprocess.run([VIVE, "check", self.source], text=True, capture_output=True, timeout=5)
                    self.assertEqual(result.returncode, int(missing is not None), result.stderr)
                    if missing:
                        self.assertIn("storage with an implicit native provider", result.stderr)

            # With one Marker, only the inner binding protects the
            # order that puts it first. The outer one masks a safe order.
            inner_only = mixed.replace("query<A,Marker>()", "forward<A>()") + (
                "fn forward<X>():word => query<X,Marker>()\n")
            for binding in ("bind forward<Marker> exact\n", ""):
                self.source.write_text(inner_only.format(types=keys[0]) + overrides[1] + binding)
                result = subprocess.run([VIVE, "check", self.source], text=True, capture_output=True, timeout=5)
                self.assertEqual(result.returncode, 0 if binding else 1, result.stderr)
                if not binding:
                    self.assertIn("storage with an implicit native provider", result.stderr)

            # A is constant. Swapping BC and DE independently reaches
            # four tuples. Two diagonal keys cover each column alone,
            # but neither of the other two tuples as a whole.
            independent = mixed.replace("B,C,D,E,F,G,H,I,J,K,L,A", "A,C,B,D,E,F,G,H,I,J,K,L").replace(
                "B,A,C,D,E,F,G,H,I,J,K,L", "A,B,C,E,D,F,G,H,I,J,K,L")
            swaps = (types, types.replace("word,i8,u8,i16", "i8,word,i16,u8"),
                     types.replace("word,i8", "i8,word"), types.replace("u8,i16", "i16,u8"))
            for count in (2, 4):
                bindings = "".join(f"bind wide<u8,{key}> exact\n" for key in swaps[:count])
                self.source.write_text(independent.format(types=types) + bindings)
                result = subprocess.run([VIVE, "check", self.source], text=True, capture_output=True, timeout=5)
                self.assertEqual(result.returncode, int(count != 4), result.stderr)
                if count != 4:
                    self.assertIn("storage with an implicit native provider", result.stderr)

    def test_worker_permission_checks_exact_overrides_as_one_tuple(self):
        program = """extern c fn tick() -> value:word = tick_word effect pure
fn wide<A,B,C,D,E,F,G,H,I,J,K,L>():word => 1
fn external():word => tick()
bind wide<{key}> external
fn step<A,B,C,D,E,F,G,H,I,J,K,L>(n:word):word
  if n == 0 return wide<A,B,C,D,E,F,G,H,I,J,K,L>()
  return step<B,C,D,E,F,G,H,I,J,K,L,A>(n - 1) +% step<B,A,C,D,E,F,G,H,I,J,K,L>(n - 1)
fn relay<A,B,C,D,E,F,G,H,I,J,K,L>():word => step<A,B,C,D,E,F,G,H,I,J,K,L>(1)
pub proc caller in out?:word ok out err -
  set out 1
  return ok
dormant:
  call relay<{args}> out ?
  return ok
end
"""
        key = ",".join(["word"] * 12)
        distinct = ["word", "i8", "u8", "i16", "u16", "i32", "u32", "i64", "f32", "f64", "bool", "range<0,9>"]
        args = ",".join(distinct)
        # Every position can receive word, but not all at the same time.
        words = ",".join(["word"] * 11)
        for actual, override, safe in (
                (args, key, True), (key, key, False),
                ("u8," + words, words + ",u8", False),
                (args, args.replace("i8", "word"), True),
                (args, ",".join(reversed(distinct)), False)):
            code = program.format(args=actual, key=override)
            self.source.write_text(code)
            line = code.splitlines().index(f"  call relay<{actual}> out ?") + 1
            point = json.loads(subprocess.check_output(
                [VIVE, "inspect", self.source, "caller", f"line:{line}"], timeout=5))
            site, = [s for s in point["sites"] if s["call"]]
            self.assertFalse(site["reachable"])
            for field in ("workerSafe", "isolated"):
                self.assertIs(site["call"]["effects"][field], safe)
            self.source.write_text(code.replace("call relay", "call.isolated relay"))
            if safe:
                subprocess.run([VIVE, "check", self.source], check=True, timeout=5)
            else:
                self.assert_rejected([VIVE, "check", self.source], "isolated call")

        # Exercise written effects independently of native storage.
        # The outer override covers the initial order only. The default
        # calls the non-threadsafe provider unless query<A> is displaced.
        params = "A,B,C,D,E,F,G,H,I,J,K,L"
        repeated = "u8," + words
        for sibling, actual, idle_key in (("quiet", args, args), ("external", repeated, repeated),
                                          ("external", args, args), ("external", args, ",".join(reversed(distinct)))):
            mixed = program.replace(f"fn wide<{params}>():word => 1", f"""fn quiet():word => 1
fn query<X>():word => tick()
fn idle<{params}>():word => 1
bind idle<{idle_key}> {sibling}
fn wide<{params}>():word => query<A>() +% idle<{params}>()""").replace(
                "bind wide<{key}> external", "bind wide<{key}> quiet")
            for missing in (None, "u8"):
                inner = "".join(f"bind query<{t}> quiet\n" for t in distinct if t != missing)
                code = mixed.format(args=actual, key=actual) + inner
                self.source.write_text(code)
                line = code.splitlines().index(f"  call relay<{actual}> out ?") + 1
                point = json.loads(subprocess.check_output(
                    [VIVE, "inspect", self.source, "caller", f"line:{line}"], timeout=5))
                site, = [s for s in point["sites"] if s["call"]]
                self.assertFalse(site["reachable"])
                # On repeated inputs only the displaced order can put
                # u8 first. On distinct inputs other such orders exist.
                expected = idle_key == actual and (actual == repeated or missing is None)
                for field in ("workerSafe", "isolated"):
                    self.assertIs(site["call"]["effects"][field], expected)
                self.source.write_text(code.replace("call relay", "call.isolated relay"))
                checked = subprocess.run([VIVE, "check", self.source], text=True, capture_output=True, timeout=5)
                self.assertEqual(checked.returncode, 0 if expected else 1, checked.stderr)
                if not expected:
                    self.assertIn("isolated call", checked.stderr)

        # The selected inner method can be safe, unavailable, or
        # faulting even though the outer call is entirely dormant.
        conditional = program.replace(f"fn wide<{params}>():word => 1", f"""fn quiet():word => 1
proc trip in out?:word ok out err -
  fault
end
fn bad():word => trip()
method required<X>(out?:word) ok = out err =
fn forward<{params}>():word => required<A>()
fn wide<{params}>():word => forward<{params}>()""").replace(
            "bind wide<{key}> external", "bind wide<{key}> quiet")
        for worker, expected in (("quiet", True), (None, None), ("bad", False)):
            inner = "".join(f"bind required<{t}> quiet\n" for t in distinct if t != "u8")
            if worker:
                inner += f"bind required<u8> {worker}\n"
            code = conditional.format(args=args, key=args) + inner
            self.source.write_text(code)
            line = code.splitlines().index(f"  call relay<{args}> out ?") + 1
            point = json.loads(subprocess.check_output(
                [VIVE, "inspect", self.source, "caller", f"line:{line}"], timeout=5))
            call, = [s["call"] for s in point["sites"] if s["call"]]
            for field in ("workerSafe", "isolated"):
                self.assertIs(call["effects"][field], expected)
            self.assertIs(call["effects"]["mayFault"], None if expected is None else not expected)

        # A forwarding helper need not be the owner of the recursion.
        indirect = program.replace("return wide", "return bridge").replace(
            "fn step", f"fn bridge<{params}>():word => wide<{params}>()\nfn step")
        indirect = indirect.replace("caller in out?", "caller in n:word out?").replace("set out 1", "set out 1\n  drop n")
        indirect = indirect.replace("call relay<{args}> out ?", "call.isolated step<{args}> n out ?")
        impossible = args.replace("i8", "word")
        for extra in ("", f"bind wide<{args}> external\n"):
            code = indirect.format(args=args, key=impossible) + extra
            self.source.write_text(code)
            result = subprocess.run([VIVE, "check", self.source], text=True, capture_output=True, timeout=5)
            if extra:
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn("isolated call", result.stderr)
            else:
                self.assertEqual(result.returncode, 0, result.stderr)

        # Missing selections do not hide a reachable unsafe worker,
        # and enumerating more missing tuples cannot prove a refusal.
        abstract = """method wide<{params}>(out?:word) ok = out err =
proc trip in out?:word ok out err -
  fault
end
fn external():word => trip()
fn quiet():word => 1
{bindings}fn step<{params}>():word
  if wide<{chosen}>() == 0 return 1
  return {via}<B,C,D,E,F,G,H,I,J,K,L,A>() +% {via}<B,A,C,D,E,F,G,H,I,J,K,L>()
fn bridge<{params}>():word => step<{params}>()
pub proc caller in out?:word ok out err -
  set out 1
  return ok
dormant:
  call step<{args}> out ?
  return ok
end
"""

        def observe(targets, expected, *, actual=args, chosen=params, via="step", worker="external"):
            bindings = "".join(f"bind wide<{target}> {worker}\n" for target in targets)
            code = abstract.format(params=params, chosen=chosen, via=via, args=actual, bindings=bindings)
            self.source.write_text(code)
            line = code.splitlines().index(f"  call step<{actual}> out ?") + 1
            point = json.loads(subprocess.check_output(
                [VIVE, "inspect", self.source, "caller", f"line:{line}"], timeout=5))
            call, = [s["call"] for s in point["sites"] if s["call"]]
            for field in ("workerSafe", "isolated"):
                self.assertIs(call["effects"][field], expected)
            self.assertIs(call["effects"]["mayFault"], None if expected is None else not expected)
            if expected is True:
                self.source.write_text(code.replace("call step", "call.isolated step"))
                subprocess.run([VIVE, "check", self.source], check=True, timeout=5)

        observe([], None)
        observe([args], None, worker="quiet")
        observe([key], True, actual=key, worker="quiet")
        for via in ("step", "bridge"):
            reverse = ",".join(reversed(distinct))
            for chosen, denied, unreachable in (
                    (params, reverse, impossible),
                    (params.replace("A,B", "A,A"), impossible, impossible.replace("u8", "word"))):
                observe([unreachable], None, via=via, chosen=chosen)
                observe([unreachable, denied], False, via=via, chosen=chosen)
                observe([denied, unreachable], False, via=via, chosen=chosen)

            # The same two generators have twelve concrete assignments
            # here, but twelve factorial permutations of the formal names.
            inputs = ["u8"] + ["word"] * 11
            for projection in (params, params.replace("A,B", "A,A")):
                rotations = [inputs[i:] + inputs[:i] for i in range(len(inputs))]
                keys = [",".join(row[ord(n) - ord("A")] for n in projection.split(",")) for row in rotations]
                observe(keys, True, actual=",".join(inputs), via=via, chosen=projection, worker="quiet")
                observe(keys[:-1], None, actual=",".join(inputs), via=via, chosen=projection, worker="quiet")
            # Conversely, all concrete inputs differ but the key only
            # observes one position. Do not enumerate the other eleven.
            observe([",".join([ty] * 12) for ty in distinct], True,
                    via=via, chosen=",".join(["A"] * 12), worker="quiet")

    def test_permit_reuses_plain_transfers_but_keeps_dispatch_and_resource_identity(self):
        program = """extern c threadsafe fn tick(id:word) -> value:word = tick_word effect sync@id
method pick<P>(out?:word) ok = out err =
fn fixed():word => 2
bind pick<word> fixed
fn step<A,B,C,D,E,F,G,H,I,J,K,L>(n:word):word
  if n == 0 return 1
  using cells := slots.init<A>(1)
  return step<B,C,D,E,F,G,H,I,J,K,L,A>(n - 1) +% step<B,A,C,D,E,F,G,H,I,J,K,L>(n - 1)
fn keep<T>(n:word):word => n
fn relay<P,A,B,C,D,E,F,G,H,I,J,K,L>(n other:word):word
  return tick(keep<A>(n)) +% pick<P>() +% step<A,B,C,D,E,F,G,H,I,J,K,L>(keep<B>(other))
pub proc caller in n:word other:word answer?:word ok answer err -
  set answer 1
  drop n
  drop other
  return ok
dormant:
  call.permit[sync@n] relay<word,word,i8,u8,i16,u16,i32,u32,i64,bool,f32,f64,range<0,9>> n other answer ?
  return ok
end
"""
        self.source.write_text(program)
        subprocess.run([VIVE, "check", self.source], check=True, timeout=5)
        self.source.write_text(program.replace("sync@n", "sync@other"))
        self.assert_rejected([VIVE, "check", self.source], "outside the permitted resources")

    def test_permit_tracks_recursive_result_origins_after_permuting_types(self):
        program = """extern c threadsafe fn tick(id:word) -> value:word = tick_word effect sync@id
fn step<A,B>(n d:word) -> a b:word
  if d == 0 return n,n
  x y := step<B,A>(n,d -% 1)
  return n,x
fn relay<A,B>(n other:word):word
  first second := step<A,B>(n,other)
  return tick(second)
pub proc caller in n:word other:word answer?:word ok answer err -
  set answer 1
  drop n
  drop other
  return ok
dormant:
  call.permit[sync@n] relay<word,u8> n other answer ?
  return ok
end
"""
        reverse = program.replace("return n,x", "return y,n").replace("tick(second)", "tick(first)")
        # Concrete admission can give the recursive instance its own
        # zero-parameter name. That cannot change a dormant permit.
        named = program.replace("relay<word,u8>", "relay<word,word>") + """fn quiet(n other:word):word => 0
bind relay<u8,u8> quiet
"""
        client = "pub fn keep(n other:word):word => relay<word,word>(n,other)\n"
        selected = named.replace("fn quiet(n other:word):word => 0\nbind relay",
                                 "fn quiet(n d:word) -> a b:word => n,n\nbind step")
        for source in (program, reverse, named, named + client, selected, selected + client):
            self.source.write_text(source)
            subprocess.run([VIVE, "check", self.source], check=True, timeout=5)
            for bad in (source.replace("sync@n", "sync@other"), source.replace("n,d -% 1", "d,d -% 1")):
                self.source.write_text(bad)
                self.assert_rejected([VIVE, "check", self.source], "outside the permitted resources")

        # Do not erase the actuals when the recursive edge selects a
        # nontrivial override. Its first result now follows the counter.
        rebound = selected.replace("relay<word,word>", "relay<word,u8>").replace("step<u8,u8>", "step<u8,word>")
        self.source.write_text(rebound)
        subprocess.run([VIVE, "check", self.source], check=True, timeout=5)
        self.source.write_text(rebound.replace("=> n,n", "=> d,n"))
        self.assert_rejected([VIVE, "check", self.source], "outside the permitted resources")

    def test_worker_permission_does_not_expand_unrelated_requests(self):
        # Two transfers generate every permutation, but never reach a native slot.
        self.source.write_text("""opaque record Marker dispose via cleanup item:word
fn cleanup(x:word)
  return
fn step<A,B,C,D,E,F,G,H,I,J,K,L>(n:word):word
  if n == 0 return 1
  a := step<B,C,D,E,F,G,H,I,J,K,L,A>(n - 1)
  b := step<B,A,C,D,E,F,G,H,I,J,K,L>(n - 1)
  return a +% b
pub fn main(n:word):word => step<word,i8,u8,i16,u16,i32,u32,i64,bool,f32,f64,range<0,9>>(n)
fn phantom<T>():word => 1
fn safe():word => 2
pub fn guarded():word
  isolated invoke safe(x)?
  return x +% phantom<Marker>()
""")
        subprocess.run([VIVE, "check", self.source], check=True, timeout=5)

    def test_typed_exits(self):
        fn = self.export("""fn byte_limits n:word -> first last:u8 count:word ! count code:u8 limit:word
  if n > 255 fail n, 2, 255
  return 0, 255, n

pub fn caller(n:word) -> tag:word size value:word
  if try invoke byte_limits(.., code: status)
    return word(first), count, word(last)
  return word(status), count, limit
""", [WORD])
        self.check_framed()
        assert observe(fn, 8) == (0, 8, 255)
        assert observe(fn, 300) == (2, 300, 255)

    def test_branch_binding_and_shared_place(self):
        source = """pub fn caller(n:word) -> prior selected current:word
  count := 7
  let joined:word
  if n == 1
    count := count +% 2
    joined = count
  else
    joined = n
  prior count = count joined
  return prior, joined, count
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 1) == (7, 9, 9)
        assert observe(fn, 2) == (7, 2, 2)
        self.check_framed()
        self.source.write_text(source.replace("prior count =", "prior cout ="))
        self.assert_rejected([VIVE, "check", self.source], "unknown place 'cout'")

    def test_loop_heads_precede_call_lookup(self):
        fn = self.export("""fn while(flag:bool):word => 19
fn repeat(n:word):word => n
fn break(edit count:word)
  count +%= 1
pub fn caller(n:word) -> a b c:word
  count := 0
  while (count < n)
    break(edit count)
    if count == 2
      break
  total := count
  repeat (n)
    total +%= count
  return total, count, n
""", [WORD])
        assert observe(fn, 0) == (0, 0, 0)
        assert observe(fn, 5) == (12, 2, 5)
        self.check_framed()

    def test_bracketed_statement_keywords(self):
        fn = self.export("""fn bump(edit x:word)
  x +%= 2
fn pair(n:word) -> row:array<word,2> ! row
  return := 11
  fail := 13
  if n == 0
    fail [fail, 17]
  return [return, n]
pub fn caller(edit permit:mutbytes, n:word) -> a b c:word
  permit[0] = 3
  seed := permit[0]
  permit[] invoke bump(seed)?
  if try invoke pair(n, row)
    return seed, row[0], row[1]
  return seed, row[1], row[0]
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 1)()
        assert observe(fn, data, 1, 0) == (5, 17, 13)
        assert observe(fn, data, 1, 9) == (5, 11, 9)
        self.check_framed()

    def test_quoted_group_markers_and_selected_fields(self):
        (self.work / "model.vive").write_text("""pub opaque record Row read `read` `derive` hi:word hidden:word derive copy forget
pub fn make(n:word):Row => Row(n,7,19,93)
""")
        fn = self.export("""import model (Row,make)
record Page bounds(`read` `derive`):Row derive copy forget
variant Choice = Skip | Pick `derive` bonus:word=19 derive copy forget
pub fn caller(n:word) -> delta bonus:word
  bounds := make(n)
  page := Page(bounds)
  choice := Choice.Pick(page.`read`)
  match choice
    Skip => fail
    Pick(a,b) => return a - page.`derive`, b
""", [WORD])
        self.assertEqual(observe(fn, 13)[:2], (6, 19))
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_grouped_initializer(self):
        fn = self.export("""fn bump(edit n:word) -> value:u8
  n +%= 1
  return u8(n)

pub fn caller(val n:word) -> a b c:word
  left right:u8 := bump(edit n)
  left -%= 1
  on fail return word(left), word(right), n
  left = right = bump(edit n)
  return word(left), word(right), n
""", [WORD])
        assert observe(fn, 3) == (5, 5, 5)
        assert observe(fn, 254) == (254, 255, 256)
        self.check_framed()

        path = self.work / "invalid.vive"
        for text, diagnostic in [
            ("resource Key serial:word\npub fn caller()\n  one two:Key := Key(1)\n  drop one,two\n",
             "does not permit copying"),
            ("places: word\npub fn caller(x)\n  left right:word := x, unused\n", "one initializer"),
        ]:
            path.write_text(text)
            self.assert_rejected([NATIVE, "export", path, "caller", "vive_caller"], diagnostic)

    def test_typed_call_conversion(self):
        source = """fn read(n:word):word => n
fn small():u8 => 7
pub fn caller(n:word) -> a b c:word
  width:word := small()
  x y:u32 := u32(read(n))
  return width x y
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 42) == (7, 42, 42)
        assert not fn(1 << 32, *(c.byref(WORD()) for _ in range(3)))
        self.check_framed()
        self.source.write_text(source.replace("u32(read(n))", "read(n)"))
        self.assert_rejected([VIVE, "check", self.source],
                             "'x' expects u32", "'read' returns word", "u32(value)")
        self.source.write_text("""fn read(n:word):word => n
pub fn caller(n:word) -> a b:u32
  return read(n), 0
""")
        self.assert_rejected([VIVE, "check", self.source], "The result expects u32", "'read' returns word")

    def test_local_types(self):
        (self.work / "lane.vive").write_text("""type Packet = LanePacket
type Header = LaneHeader
pub record LanePacket payload:word derive copy forget
record LaneBox<Packet> field:Packet derive copy forget
pub opaque record LaneHeader packet:Packet derive copy forget
fn LanePacket_offset(packet:&Packet, n:word) -> y:word => packet.payload +% n
fn LanePacket_next(edit packet:Packet) -> y:word
  packet.payload +%= 1
  return packet.payload
pub fn lane(x:word) -> result:Header
  box:LaneBox<word> := LaneBox(x)
  packet := Packet(box.field)
  result = Header(packet)
  result.packet.next()
pub fn unwrap(x:ref<Header>) -> y:word => x.packet.offset(0)
""")
        (self.work / "ring.vive").write_text("""type Packet<T> = RingPacket<T>
pub record RingPacket<T> first second:T derive copy forget
pub fn ring(x:word) -> result:Packet<word> => Packet(x, x +% 1)
""")
        imports = "import lane (LaneHeader as Header, LanePacket, unwrap)\nimport ring (RingPacket)\n"
        fn = self.export(imports + """pub fn caller(x:word) -> a b c:word
  left:Header := lane.lane(x)
  right:RingPacket<word> := ring.ring(x)
  return unwrap(&left), right.first, right.second
""", [WORD])
        assert observe(fn, 19) == (20, 19, 20)
        self.check_framed()

        path = self.work / "bad.vive"
        lane = (self.work / "lane.vive").read_text()
        for place in ["packet", "result.packet"]:
            path.write_text(lane.replace("result.packet.next()", f"{place}.offset({place}.next())"))
            self.assert_rejected([VIVE, "check", path], "live read span or reference")
        for source, message in [
            ("fn f(x:Packet) -> y:Packet => x\n", "unknown"),
            ("import lane (LanePacket as Packet, LanePacket as Packet)\n", "duplicate import selection"),
            ("import ring (RingAbsent as Absent)\n", "does not export 'RingAbsent'"),
            ("type LanePacket<T> = RingPacket<T>\n", "conflicts with a local declaration"),
            ("import lane (LanePacket as Packet)\nrecord Packet value:word\n", "conflicts with a local declaration"),
            ("import lane (*)\n", "expected an import member name, found '*'"),
        ]:
            path.write_text(imports + source)
            self.assert_rejected([VIVE, "check", path], message)

    def test_selected_generic_types(self):
        (self.work / "scope.vive").write_text("""type Hidden = LaneHidden
pub record LaneKey repr C value:word derive copy forget
pub record SignalKey repr C count:word derive copy forget
pub opaque record LaneHidden field:word derive copy forget zero(field: word.max)
pub record LaneBox<Key> value:Key derive copy forget
pub fn hide(x:word) -> value:Hidden => Hidden(x)
pub fn reveal(value:Hidden) -> x:word => value.field
""")
        imports = "import scope (LaneBox as Box, LaneHidden as Hidden, LaneKey as Key, SignalKey, hide, reveal)\n"
        fn = self.export(imports + """record Item repr C exact:word derive copy forget
pub fn caller(Key:word) -> a b c:word
  empty:Hidden := ..0
  guard reveal(empty) == word.max
  hidden:Hidden := hide(Key)
  signal := SignalKey(Key +% 1)
  local := Key(signal.count)
  item := Item(local.value +% 1)
  box := Box<Item>(item)
  return reveal(hidden), local.value, box.value.exact
""", [WORD])
        assert observe(fn, 7) == (7, 8, 9)
        self.check_framed()

    def test_method_group_shadows_shorter_outer_path(self):
        source = """signature Base box:word
signature Loan data:ref<word>
signature Inner ..box:Loan
signature Pair ..left:Inner ..right:Loan
interface Pick
  fn get(self:ref<Self>, ..Pair) -> view:ref<word>@left.box.data
fragment Init(syntax target)
  static expand left in [right]
    using target:Pick := fn => &left.box.data
pub fn caller(..left:Base) -> observed original other:word
  using pick:Pick := fn
    return &left.box.data
  fn:word := 3
  m := fn +% left.box
  using borrowed := pick.get(&left.box, &m)
  expand Init(second)
  using alternate := second.get(&m, &left.box)
  return word(borrowed), left.box, word(alternate)
"""
        for header in ("fn", "fn(..Pair):&word@left.box.data"):
            variant = source.replace("fn =>", header + " =>")
            fn = self.export(variant, [WORD])
            assert observe(fn, 7) == (7, 7, 10)
            self.check_framed("sourceProgram", "sourceOwnership")
            self.source.write_text(variant.replace("=> &left.box.data", "=> &right.data"))
            self.assert_rejected([VIVE, "check", self.source], "must derive")

    def test_cleanup_keeps_the_method_input_and_the_outer_column(self):
        fn = self.export("""interface Reader
  fn read(self:&Self, item:word):word
fragment Build(syntax target, place alt)
  static expand item in [alt]
    using on fail target:Reader := fn => item *% 10 +% {item}
pub fn caller(n:word):word
  expand Build(ask,n)
  total := ask.read(3)
  drop(ask)
  return total
""", [WORD], outputs=1)
        assert observe(fn, 7) == (37,)
        self.check_framed("sourceProgram", "sourceOwnership")

    def test_lexical_loans_use_the_captured_storage(self):
        source = """pub fn caller(n:word) -> saved current spare:word
  amount := n
  other := n
  read := fn():&word@amount|other => &amount
  frozen := move fn => &amount
  using first := frozen()
  amount = 100
  using second := read()
  return first, second, other
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 7) == (7, 100, 7)
        self.check_framed()
        self.source.write_text(source.replace("  return first", "  other = 0\n  return first"))
        self.assert_rejected([VIVE, "check", self.source], "'other' has a live read span or reference")

    def test_forwarded_loan_keeps_its_original_lender_under_shadowing(self):
        fn = self.export("""pub fn caller(n:word):word
  `else` := n
  read := fn => &`else`
  relay := fn => read()
  if true
    `else` := 7
    final := fn => relay()
    using value := final()
    return value +% `else`
  fail
""", [WORD])
        assert observe(fn, 42)[0] == 49
        self.check_framed()

    def test_nested_stored_functions_read_the_enclosing_place(self):
        fn = self.export("""record Row amount:word derive copy forget
interface Read
  fn get(self:&Self):word
pub fn caller(n:word) -> saved current again:word
  row := Row(n)
  using early:Read := fn
    relay := fn():word
      using inner:Read := fn => row.amount
      return inner.get()
    return relay()
  late := fn():word
    using inner:Read := fn => row.amount
    return inner.get()
  row.amount = 100
  return early.get(), late(), early.get()
""", [WORD])
        assert observe(fn, 7) == (7, 100, 7)
        self.check_framed()

    def test_contextual_loan_source(self):
        source = """interface Pick
  fn get(self:ref<Self>, first second:ref<word>) -> view:ref<word>@first
pub fn caller(n:word) -> observed original other:word
  using pick:Pick := fn(x, y) => &x
  m := n +% 3
  borrowed := pick.get(&n, &m)
  ref.word(observed, borrowed)
  drop(borrowed)
  return observed n m
"""
        groups = "signature Loan data:ref<word>\nsignature Pair ..left:Loan ..right:Loan\n"
        block = source.replace("fn(x, y) => &x", "fn(..Pair) -> view:ref<word>@left.data\n    return &left.data")
        method = groups + source.replace("first second:ref<word>", "..Pair").replace("@first", "@left.data")
        inline = method.replace("fn(x, y) => &x", "fn(..Pair) => &left.data")
        inherited = method.replace("fn(x, y) => &x", "fn\n    return &left.data")
        receiver = source.replace("@first", "@self|first").replace("fn(x, y) => &x", "fn(self, y) => &n")
        for variant in (source, groups + block, inline, inherited, receiver):
            fn = self.export(variant, [WORD])
            assert observe(fn, 7) == (7, 7, 10)
            self.check_framed()
        self.source.write_text(source.replace("=> &x", "=> &y"))
        self.assert_rejected([VIVE, "check", self.source], "must derive from 'x'")

    def test_namespace_bindings(self):
        (self.work / "tools.vive").write_text("pub fn tip(n:word):word => n *% 2\n")
        source = """import tools (tip)
fn plain(n:word):word => n
interface Read
  fn get(self:&Self):word
namespace lane
  fn Read_get(n:word):word => 51
  fn tip(n:word):word
    Read_get := fn():word => 1
    using f:Read := fn => n
    return Read.get(&f) +% Read_get()
  fn bare(n:word):word => plain(n)
  fn read(n:word):word => tip(n)
fn lane_plain(n:word):word => 51
pub fn caller(n:word) -> a b c:word
  return lane_bare(n), lane_read(n), lane_tip(n)
"""
        assert observe(self.export(source, [WORD]), 5) == (5, 10, 6)
        self.check_framed()
        self.source.write_text(source.replace("fn lane_plain", "namespace lane\n  fn plain"))
        self.assert_rejected([VIVE, "check", self.source], "ambiguous call 'plain'", "'lane_plain'")

    def test_local_calls(self):
        (self.work / "lane.vive").write_text("""pub record LanePacket repr C value:word derive copy forget
namespace lane
  fn `step-by`(x:word) -> n:word => x +% 2
  pub fn `advance`(x:word) -> n:word => `step-by`(x)
pub fn lane_echo<T>(x:T) -> value:T => x
pub fn lane_apply(x:word) -> n:word => 17
pub fn lane_pack(x:word) -> n:word => 42
pub fn other_advance(x:word) -> n:word => 50
""")
        imports = "import lane (LanePacket as Packet, lane_advance as advance, lane_echo as echo)\n"
        fn = self.export(imports + """namespace other
  fn lane_advance(x:word) -> n:word => 100
  fn apply(x:word) -> n:word => advance(x)
  fn choose(x:word) -> n:word => apply(x)
pub fn caller(x:word) -> a b c:word
  first := other_choose(x)
  let second:word
  invoke advance first second ?
  let packet:Packet
  pack packet second
  copy := echo<Packet>(packet)
  return first, copy.value, lane.lane_advance(first)
""", [WORD])
        assert observe(fn, 19) == (21, 23, 23)
        self.check_framed()

        path = self.work / "invalid.vive"
        for source, message in [
            ("pub fn caller(x:word) -> n:word => `step-by`(x)\n", "unknown"),
            ("import lane (lane_advance as advance)\n", "duplicate import selection"),
            ("import lane (`lane_step-by` as adjust)\n", "does not export 'lane_step-by'"),
            ("namespace app\n  fn `2bad`(x:word):word => x\n", "invalid name"),
            ("import lane (lane_missing)\n", "does not export 'lane_missing'"),
            ("fn advance(x:word) -> n:word => x\n", "conflicts with a local declaration"),
        ]:
            path.write_text(imports + source)
            self.assert_rejected([NATIVE, "export", path, "caller", "vive_caller"], message)

    def test_private_calls(self):
        (self.work / "provider.vive").write_text("""places: word
fn pair(x) -> a b => x, x
extern c fn field x -> value = test_field
fn update(edit x)
  x +%= 1
fn clear(x) -> y => x
namespace scope
  pub fn read(x) -> y => clear(x)
""")
        src = self.work / "client.vive"
        header = "import provider\nplaces: word\npub fn client(val x) -> a b\n"
        cmd = [VIVE, "check", src]
        for name, statement, line, remedy in [
            ("pair", "a, b = pair(x)", 2, "public wrapper"),
            ("field", "a = field(x)", 3, "pub extern c"),
            ("update", "update(edit x)", 4, "public wrapper"),
        ]:
            src.write_text(header + f"  {statement}\n  return 0, 0\n")
            expected = ["client.vive:4", f"'{name}' is private", f"provider.vive:{line}", remedy]
            self.assert_rejected(cmd, *expected)
        # The imported private `clear` cannot shadow the Core instruction.
        # The importer’s new public name cannot change what clear(x) means inside the provider.
        src.write_text(header + "  clear(x)\n  return 0, 0\npub fn scope_clear(x, y) -> z => x\n")
        subprocess.run(cmd, stdout=subprocess.DEVNULL, check=True)

    def test_extraction(self):
        helper = """pub fn choose(x:word) -> value:word ! value
  value = 99
  guard x != 0
  value = x +% 1
"""
        body = """pub fn caller(x:word) -> value accepted input:word
  accepted, input = 0, x
  invoke choose x value else done
  accepted = 1
  done:
"""
        for form in ("local", "imported", "bound"):
            (self.work / "provider.vive").write_text(helper)
            if form == "local":
                text = helper + body
            elif form == "imported":
                text = "import provider (choose)\n" + body
            else:
                text = """import reader
import provider (choose)
pub fn caller(x:word) -> a b c:word => reader.caller(x)
"""
                reader = self.work / "reader.vive"
                reader.write_text(body)
                entry = self.work / "entry.vive"
                entry.write_text(text)
                self.assert_rejected([VIVE, "check", entry], "unknown procedure 'choose'")
                reader.write_text("import\tprovider\t(choose)\n" + body)
            fn = self.export(text, [WORD])
            assert observe(fn, 0) == (99, 0, 0)
            assert observe(fn, 4) == (5, 1, 4)
            self.check_framed()

    def test_imported_pair(self):
        provider = self.work / "pair.vive"
        provider.write_text("pub mobile record Pair<K,V> key:K value:V\npub type PairOf<V> = Pair<word,V>\n")
        caller = """import pair (PairOf)
places: word
pub fn caller(val x) -> first second accepted
  let pair:PairOf<word>
  key := x
  value := x ^ 255
  pack(pair, ..)
  on fail goto refused
  with edit pair as other ..
    value = value +% 1
    guard x != 255
  unpack(pair, first, second)
  accepted = 1
  return
  refused:
  unpack(pair, first, second)
  accepted = 0
"""
        fn = self.export(caller, [WORD])
        for x in (0, 255, 2**64-1):
            assert observe(fn, x) == (x, ((x ^ 255)+1) % 2**64, x != 255)
        # A public alias to a private representation does not expose its fields.
        provider.write_text(provider.read_text().replace("pub mobile", "pub opaque mobile"))
        self.assert_rejected([VIVE, "check", self.source], "unknown record", "PairOf")


if __name__ == "__main__":
    unittest.main()
