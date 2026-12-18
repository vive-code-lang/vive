"""Selected declarations, fields and members."""
import ctypes as c
import json
import subprocess
import unittest

from caller import Caller, NATIVE, SOURCE, SURFACE, VIVE, WORD, observe


class Members(Caller):
    def test_inferred_method_types_preserve_native_providers(self):
        supplier = """opaque record Point privateAmount:word derive copy forget
opaque record Mark privateAmount:word derive copy forget
record Measures point:Point mark:Mark derive copy forget
{declaration}
pub method make<T>(i:word result?:T) ok = result err =
fn create(i:word):Measures => .(Point(i), Mark(i))
bind make<Measures> create
pub method cost<T>(item:T result?:word) ok = result err =
extern c noescape fn one(x:word) -> y:word = {first} value
extern c noescape fn two(x:word) -> y:word = {second} value
fn score(x:Point):word => one(x.privateAmount)
fn rating(x:Mark):word => two(x.privateAmount)
bind cost<Point> score
bind cost<Mark> rating
pub fn explicit(i:word):word
  p := create(i)
  return cost<Point>(p.point) + 2 * cost<Mark>(p.mark)
"""
        read = """
  return make(i)
pub fn inferred(i:word):word
  p := get(i)
  return cost(p.point) + 2 * cost(p.mark)
"""
        fragment = """pub fragment Pair(place dst, p:Measures)
  dst = cost(p.point) + 2 * cost(p.mark)"""
        expand = """pub fn inferred(i:word):word
  n := 0
  expand Pair(n, (make(i)))
  return n
"""
        named = "pub type Named = Measures\n" + fragment.replace(
            "p:Measures", "syntax A, p:T, syntax T=A")
        escaped = named.replace("p:T, syntax T=", "p:`word`, syntax `word`=")
        supplied = 'import "supplier.vive" (Named)\n' + expand.replace("Pair(n,", "Pair(n, Named,")
        opened = "type Wrap<T> = T\n" + fragment.replace(
            "p:Measures", "syntax Rate, p:Wrap<Rate<Measures>>, static Measures=2")
        for declaration, caller in (("pub type Pair = Measures", "fn get(i:word):Pair" + read),
                                    ("pub signature Pair(i:word):Measures", "fn get:Pair" + read),
                                    (fragment, expand), (named, supplied), (escaped, supplied),
                                    (fragment.replace("p:Measures", "seed:Measures, p=seed"), expand),
                                    (opened, "type Identity<T> = T\n" + expand.replace("Pair(n,", "Pair(n, Identity,"))):
            self.source.write_text('import "supplier.vive" (cost, make, Pair)\n'
                                   'pub import "supplier.vive" (explicit)\n' + caller)
            approvals = []
            for first, second in (("fee_one", "fee_two"), ("fee_two", "fee_one")):
                body = supplier.format(declaration=declaration, first=first, second=second)
                (self.work / "supplier.vive").write_text(body)
                rows = json.loads(subprocess.check_output([SURFACE, "api", self.source]))["functions"]
                explicit, inferred = (row["providers"] for row in rows)
                self.assertEqual(explicit, inferred)
                self.assertNotIn("privateAmount", json.dumps(inferred))
                approvals.append(inferred)
            self.assertNotEqual(*approvals)

    def test_reexport_one_method_of_a_renamed_interface(self):
        (self.work / "provider.vive").write_text("""pub type Count = u16
pub bytefields Header 2 tag:u8@0
pub table Fee u8
  2
pub interface Probe
  fn key(self:Self):word
fn add(x:word):word => x +% 37
impl Probe for word
  key = add
""")
        (self.work / "keys.vive").write_text('pub import "bridge.vive" (Reader_key as lookup)\n')
        for name, read in [("Header", "lookup.extent"), ("Fee", "word(lookup[0])")]:
            (self.work / "bridge.vive").write_text(
                f'pub import "provider.vive" (Probe as Reader, {name} as Reader_key)\n')
            api = json.loads(subprocess.check_output([SURFACE, "api", self.work / "keys.vive"]))
            assert [f["name"] for f in api["functions"]] == ["lookup"]
            source = f"""import "keys.vive" (lookup)
pub fn caller(x:word):word => lookup(x) +% {read}
"""
            fn = self.export(self.saved(source), [WORD], outputs=1)
            assert observe(fn, 5) == (44,)
        self.source.write_text("""pub import "provider.vive" (Probe as Reader, Count as Reader_key)
pub fn caller(x:word):word => word(Reader_key(x))
""")
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "procedure 'Reader_key' conflicts with a type")

    def test_two_opaque_method_bindings_share_a_signature_group(self):
        supplier = """pub opaque record Score read value:word derive copy forget
pub method first<T>(x y:word[2] result?:T) ok = result err =
pub method second<T>(x y:word[2] result?:T) ok = result err =
codes Fee = Width=2
family Inputs(name)
  pub signature name(priced:word[Fee::Width])
instantiate Inputs(In)
pub family Readers(one, two, Args)
  fn one(..Args, other:word[2]):Score => .(priced[0])
  fn two(..Args, other:word[2]):Score => .(priced[0])
instantiate Readers(read_one, read_two, In)
bind first<Score> read_one
bind second<Score> read_two
"""
        source = """import "supplier.vive" (Score, first, second)
pub fn caller(i j:word):word
  x := [i, i]
  y := [j, j]
  a := first<Score>(x, y)
  b := second<Score>(x, y)
  return 10 * a.value + b.value
"""
        moved = supplier.replace("one(..Args, other:word[2])", "one(other:word[2], ..Args)")
        for body, result in ((supplier, 22), (moved, 32)):
            (self.work / "supplier.vive").write_text(body)
            fn = self.export(source, [WORD, WORD], outputs=1)
            self.assertEqual(observe(fn, 2, 3), (result,))
            row, = json.loads(subprocess.check_output([SURFACE, "api", self.source]))["functions"]
            self.assertNotIn("read_one", json.dumps(row))

    def test_method_receivers_supply_the_same_evidence_as_written_inputs(self):
        fn = self.export("""record Mark<T> value:u8 derive copy forget
type Other<T> = Mark<T>
record Box<T> item:T derive copy forget
fn Box_read<T>(self:&Box<T>):T => self.item
fn pick<T>(tag:Mark<T>, y:T):T => y
fn sum<F:float>(a b:F):F => a + b
methods pick
pub fn caller(n:u8) -> bits wide narrow:word
  tag := Mark<f32>(n)
  rows := [Box(tag)]
  full := Mark<word>(n)
  small := Other<u8>(n)
  a := sum(1.0, pick(rows[0].read(), 16777216.0))
  b := sum(1.0, pick(Mark<f32>(n), 16777216.0))
  return if a.bits == b.bits then a.bits else 0, full.pick(y:255) +% n, small.pick(y:255) +% n
""", [c.c_uint8])
        assert observe(fn, 7) == (0x4B800000, 262, 6)
        assert observe(fn, 255) == (0x4B800000, 510, 254)
        self.check_framed("sourceProgram")

    def test_whole_family_at_integer_limits(self):
        fn = self.export("""codes Tail = High=word.max Low=18446744073709551613 Middle
codes Ends = Zero Last=word.max
codes Only = Last=i8.max
pub fn caller(n:word) -> range ends last:word
  small := i8(n & 127)
  return word(n in Tail::*), word(n in Ends::*), word(small in Only::*)
""", [WORD])
        last = 2**64 - 1
        for n in (0, 1, 126, 127, last - 3, last - 2, last - 1, last):
            assert observe(fn, n) == (n >= last - 2, n in (0, last), n % 128 == 127)
        self.check_framed("sourceProgram")

    def test_qualified_operations_survive_new_exports(self):
        exports = {"lane": "avg(a b bits:word):word => a",
                   "f32": "from_bits(n:word):word => 91",
                   "u8": "from_bits(n:word):word => 93",
                   "T": "from_bits(n:word):word => 92"}
        source = """import "lane.vive", "f32.vive", "u8.vive", "T.vive"
fn cast<T:float>(n:word):T => T.from_bits(n)
pub fn caller(n:word) -> packed bits generic:word
  a := f32.from_bits(n)
  b := cast<f32>(n)
  static high := u8.from_bits(-1)
  return lane.avg(n, 3, 8), a.bits, b.bits +% word(high)
"""
        for new in (False, True):
            for module, declaration in exports.items():
                extra = f"pub fn {declaration}\n" if new else ""
                (self.work / f"{module}.vive").write_text("pub fn marker(n:word):word => n\n" + extra)
            assert observe(self.export(source, [WORD]), 17) == (10, 17, 272)
        self.check_framed("sourceEvaluation")

        def binding(target):
            report = subprocess.check_output([SURFACE, "signature", self.source, "--entry", target])
            return json.loads(report)["signatures"][0]["calls"][0]["text"]

        quoted = source.replace("a := f32.from_bits(n)", binding("f32.from_bits")).replace("a.bits", "result")
        cast = f"\n  {binding('T.from_bits')}\n  return T.from_bits(result)"
        quoted = quoted.replace(" => T.from_bits(n)", cast)
        assert observe(self.export(quoted.replace("lane.avg", "lane.`avg`"), [WORD]), 17) == (17, 91, 347)
        self.check_framed("sourceEvaluation")

    def test_packed_call_leaves_moved_namesake_uncaptured(self):
        fn = self.export("""pub fn caller(n:word):word
  lane := owner.from(n)
  average := fn(x:word):word => lane.avg(x, 3, 8)
  using data := move lane
  return average(data[0])
""", [WORD])
        assert observe(fn, 17)[0] == 10
        self.check_framed("sourceEvaluation")

    def test_static_fragment_roots_keep_their_operation(self):
        (self.work / "lane.vive").write_text("pub fn add(a b w:word):word => 101\n")
        fn = self.export("""import lane
fragment Sum(place dst, a, syntax roots)
  static for pick in roots
    dst +%= pick.add(a, 3, 8)
pub fn caller(n:word):word
  total := 0
  expand Sum(total, n, [lane, `lane`])
  return total
""", [WORD])
        assert observe(fn, 7)[0] == 111
        self.check_framed("sourceEvaluation")

    def test_static_paths_keep_quoted_components(self):
        (self.work / "word-table.vive").write_text("pub fn `read-tag`(x:word):word => x +% 1\n")
        fn = self.export("""import "word-table.vive"
record Key repr C id:word derive copy forget
record Row repr C first:Key derive copy forget
fragment Collect(place total, n)
  row := Row(Key(n))
  static for op in [`word-table`.`read-tag`]
    static for field in [row.`first`.id, row.first.`id`]
      total +%= op(field)
pub fn caller(n:word):word
  total := 0
  expand Collect(total,n)
  return total
""", [WORD])
        assert observe(fn, 17)[0] == 36
        self.check_framed("sourceEvaluation")

    def test_fragment_types_and_supplied_receiver_share_spellings(self):
        (self.work / "recipe.vive").write_text("""type Unit = f32
variant Choice = Empty | Some n:word derive copy forget
pub fragment Fill(place value, item, n)
  a := Unit.from_bits(n)
  b := Choice.Some(n)
  lane := n
  packed := lane.avg(n, 3, 8)
  value = a.bits +% b.tag +% item.from_bits(n) +% packed
""")
        fn = self.export("""import "recipe.vive" (Fill)
type Unit = f32
record Row n:word derive copy forget
fn Row_from_bits(x:Row, n:word):word => x.n +% n
pub fn caller(n:word) -> value:word
  Unit := Row(9)
  Choice := 1
  expand Fill(value, Unit, n)
  return value +% Choice
""", [WORD])
        assert observe(fn, 17)[0] == 55
        self.check_framed("sourceEvaluation")

    def test_receivers_named_like_instruction_prefixes(self):
        fn = self.export("""record Row n:word derive copy forget
fn Row_avg(row:Row, a b bits:word):word => row.n
fn Row_nz(edit x:Row, by:word)
  x.n +%= by
pub fn caller(n:word) -> direct nested changed:word
  select := Row(n)
  select.`nz`(2)
  lane := Row(91)
  a := lane.avg(n, 3, 8)
  b := lane.avg(n, 3, 8) +% lane.`avg`(n, 3, 8)
  return a, b, select.n
""", [WORD])
        assert observe(fn, 17) == (10, 101, 19)
        self.check_framed("sourceEvaluation")

    def test_physical_file_entries(self):
        self.source.write_text("""pub proc answer in out?:word ok out err -
  call hidden out ?
  return ok
end
proc hidden in out?:word ok out err -
  set out 11
  return ok
end
""")
        interface = self.work / "api.json"
        subprocess.run([NATIVE, "export-many", "--interface", interface, self.source, self.work / "out",
                        "--public-prefix", "vive_"], check=True)
        assert [r["procedure"] for r in json.loads(interface.read_text())["exports"]] == ["answer"]
        rows = json.loads(subprocess.check_output([VIVE, "coverage", self.source]))["exports"]
        assert [r["sourceName"] for r in rows] == ["answer"]

    def test_standalone_reexport_aliases(self):
        (self.work / "leaf.vive").write_text("""pub fn step(x:word) -> a b c:word
  return x, x + 1, x + 2
pub fn sibling(x:word):word => x
""")
        (self.work / "api.vive").write_text('pub import "leaf.vive" (step as next, sibling)\n')
        fn = self.export("""pub import "api.vive" (next as next_step, next as caller)
pub fn step(x:word):word => x + 7
""", [WORD])
        assert observe(fn, 3) == (3, 4, 5)
        call = subprocess.check_output([NATIVE, "reference", self.source, "--fuel", "30", "next_step", "3"])
        assert json.loads(call) == {"status": "ok", "result": [3, 4, 5]}
        assert b"add" in subprocess.check_output([VIVE, "ssa", self.source, "caller"])
        self.check_framed()
        interface = self.work / "api.json"
        subprocess.run([NATIVE, "export-many", "--interface", interface, self.source, self.work / "out",
                        "--public-prefix", "vive_"], check=True)
        exports = json.loads(interface.read_text())["exports"]
        assert [(row["procedure"], row["symbol"]) for row in exports] == [
            ("step", "vive_step"), ("caller", "vive_caller"), ("next_step", "vive_next_step")]
        rows = json.loads(subprocess.check_output([VIVE, "coverage", self.source]))["exports"]
        assert [row["sourceName"] for row in rows] == ["step", "step"]
        self.assert_rejected([VIVE, "coverage", self.source, "sibling", "--waits"], "unknown procedure")

    def test_bounded_worker_alias(self):
        body = """fn swap(edit left right:mutslice<word>)
  first := left[0]
  left[0] = right[0]
  right[0] = first
"""
        (self.work / "leaf.vive").write_text("pub " + body)
        self.source.write_text('pub import "leaf.vive" (swap as exchange)\n' + body)
        for name, file in [("exchange", "leaf.vive"), ("swap", self.source.name)]:
            row, = json.loads(subprocess.check_output([VIVE, "coverage", self.source, name]))["exports"]
            assert row["sourceName"] == "swap" and file in row["location"]
            assert row["proofs"]["sourceProgram"]["status"] == "proved"
            assert row["proofs"]["sourceFramed"]["status"] == "proved"
            ssa = subprocess.check_output([VIVE, "ssa", self.source, name], text=True)
            assert ssa.splitlines()[0] == f"proc {row['procedure']}"

    def test_opaque_payload_of_sealed_reply(self):
        (self.work / "provider.vive").write_text("""pub fn query(x:word) -> reply:Reply => Reply.Found(Alias<word>(x))
type Alias<T> = Hidden<T>
type Hidden<T> = Meter<T>
pub sealed variant Reply = Missing | Found meter:Meter<word> derive forget
pub opaque record Meter<T> read stamp:T secret:word=7 derive forget
""")
        source = """import "provider.vive" (query)
pub fn caller(x:word) -> a b c:word
  state := query(x)
  match state
    Missing => return 0, 0, 0
    Found(m) => return 1, m.stamp, 0
"""
        assert observe(self.export(source, [WORD]), 19) == (1, 19, 0)
        self.check_framed()
        self.source.write_text(source.replace("m.stamp", "m.secret"))
        self.assert_rejected([VIVE, "check", self.source], "private to its module")

    def test_relocated_nominal_grant(self):
        data = self.work / "state-data.vive"
        data.write_text("""pub opaque record Count<T> read n:word derive copy forget zero(n: 7)
pub fn offset(n:word):word => n + 2
""")
        self.source.write_text("""pub import "state-data.vive" as `my-state` (Count as Bucket, offset as delta)
pub fn score(n:word):word
  row:Bucket<word> := ..0
  return `my-state`.offset(row.n) + n
""")
        target = self.work / "out" / "moved.vive"
        target.parent.mkdir()
        subprocess.run([SURFACE, "emit-core-export", self.source, "--entry", "score", "-o", target],
                       check=True)
        fn = self.export("""import "out/moved.vive" (Bucket, score, delta)
pub fn caller(n:word) -> a b c:word
  z:Bucket<word> := ..0
  let total:word
  invoke score(n, total)?
  return z.n, total, delta(z.n)
""", [WORD])
        assert observe(fn, 5) == (7, 14, 9)
        data.write_text(data.read_text().replace(" zero(n: 7)", ""))
        self.assert_rejected([VIVE, "check", target], "does not grant derive zero")

    def test_indented_case_ordinals(self):
        fn = self.export("""pub variant State
  Down
  Up low high:word
  derive copy forget
static codes Tags
  static for key in State
    {key}
pub fn caller(n:word) -> tag a b:word
  choices:word[State::*.len] := [3 5]
  s := State.Up(n, 9)
  match s
    Down => return Tags::Down, choices[0], 0
    Up(x,y) => return Tags::Up, choices[State::Up] + x, y
""", [WORD])
        assert observe(fn, 23) == (1, 28, 9)

    def test_collection_errors_identify_the_imported_or_expanded_row(self):
        provider = self.source.with_name("catalog.vive")
        self.source.write_text("import catalog (Rows)\npub fn caller():word => 1\n")
        projection = """pub static codes Rows columns rank:word
  static for key in [First Last]
    row_{missing} 7
"""
        for source, line, reason in [
            (projection, 3, "row_{missing}"),
            ("pub codes Rows columns rank:u8\n  Key 300\n", 2, "does not fit u8"),
            ("pub record Rows ..Missing:word derive copy forget\n", 1, "unknown table or code family"),
        ]:
            with self.subTest(reason=reason):
                provider.write_text(source)
                report = subprocess.run([SURFACE, "check", self.source], capture_output=True, text=True)
                self.assertEqual(report.returncode, 2, report.stderr)
                issue = json.loads(report.stderr)["diagnostic"]
                self.assertEqual((issue["code"], issue["source"], issue["line"]),
                                 ("S_SYNTAX", str(provider), line))
                self.assertIn(reason, issue["message"])

    def test_variant_and_wire_codes_cannot_publish_the_same_family(self):
        rates = self.work / "rates.vive"
        cases = "pub variant Rate = Free | Paid n:word\n"
        wire = "codes Rate = Free=7 Hidden=31\n"
        self.source.write_text("import rates (Rate)\npub fn caller(row:&u8[Rate::Hidden]):word => Rate::Hidden\n")
        for decls in (cases + wire, wire + cases):
            rates.write_text(decls)
            report = subprocess.run([SURFACE, "signature", self.source], capture_output=True, text=True)
            self.assertEqual(report.returncode, 2, report.stderr)
            self.assertIn("duplicate code family", json.loads(report.stderr)["diagnostic"]["message"])
            self.assert_rejected([VIVE, "check", self.source], "duplicate code family")
        rates.write_text(cases + wire.replace("codes Rate", "codes Wire") +
                         "pub fn read():word => Wire::Free\n")
        fn = self.export("""import rates (Rate, read)
pub fn caller() -> ordinal wire total:word => Rate::Free, read(), Rate::*.len
""", [])
        assert observe(fn) == (0, 7, 2)

    def test_protected_case_ordinals(self):
        (self.work / "prices.vive").write_text(
            "pub variant `price-code` = Free | `unit-cost` n:word | Empty derive forget\n")
        fn = self.export("""import prices (`price-code` as Rate)
pub fn caller(n:word) -> tag paid length:word
  item := Rate.`unit-cost`(n)
  guard item.tag == Rate::`unit-cost`
  guard item.tag in Rate::[Free `unit-cost`]
  text := nameof(Rate, item.tag)
  guard text[4] in "-"
  match item
    Free => return 0, 0, 0
    `unit-cost`(v) => return Rate::Empty, v +% Rate::`unit-cost`.mask, text.len
    Empty => return 0, 0, 0
""", [WORD])
        assert observe(fn, 23) == (2, 25, 9)

    def test_stored_worker_borrows_a_protected_input(self):
        source = """interface Pick
  fn get(self:&Self, `else` `false`:&owner):&owner@`else`
pub fn caller():word
  using f:Pick := fn => &`else`
  using a := owner.from(11)
  using b := owner.from(19)
  using loan := f.get(`else`: &a, `false`: &b)
  return loan[0]
"""
        self.assertEqual(observe(self.export(source, [], outputs=1)), (11,))
        self.check_framed("sourceProgram", "sourceOwnership")
        self.assertEqual(observe(self.export(self.saved(source), [], outputs=1)), (11,))
        self.source.write_text(source.replace("fn => &`else`", "fn => &`false`"))
        self.assert_rejected([VIVE, "check", self.source], "must derive")

    def test_protected_signature_hints_keep_defaults(self):
        (self.work / "layout.vive").write_text("""pub signature `input-pair`(n:word, bias:word=3)
pub signature `sum-words`(..`input-pair`):word
""")
        imports = "import layout (`sum-words` as `local-sum`)\n"
        self.source.write_text(imports)

        def hint(name):
            report = subprocess.check_output([SURFACE, "signature", self.source, "--entry", name])
            return json.loads(report)["templates"][0]["calls"][0]["text"]

        fn = self.export(imports + f"""{hint("local-sum")} => n +% bias
fn grouped_sum({hint("layout.input-pair")}):word => n +% bias
pub fn caller(i:word) -> automatic explicit grouped:word
  a := worker(i)
  b := worker(i, 5)
  c := grouped_sum(i)
  return a, b, c
""", [WORD])
        assert observe(fn, 17) == (20, 22, 20)

    def test_template_names_and_private_place_arguments(self):
        (self.work / "layout.vive").write_text("""pub family `add-one`(next)
  fn {next}(i:word):word => i +% 1
pub fragment `read-pair`(left, right)
  return {left}, {right}, {left} +% {right}
""")
        imports = "import layout (`read-pair` as choose)\n"
        self.source.write_text(imports)
        report = subprocess.check_output([SURFACE, "signature", self.source, "--entry", "layout.add-one"])
        template, = json.loads(report)["templates"]
        fn = self.export(imports + template["calls"][0]["text"] + """
fragment read(input) local choose
  choose := next({input})
  expand choose(choose, {input})
pub fn caller(i:word) -> successor original total:word
  expand read(i)
""", [WORD])
        assert observe(fn, 17) == (18, 17, 35)

    def test_literal_rows_keep_qualified_members_and_indices(self):
        (self.work / "price.vive").write_text(
            "pub variant `price-kind` = Free | `unit-cost` n:word | Empty\n")
        fn = self.export("""import price (`price-kind` as Rate)
static table Reads
  (price.`price-kind`::`unit-cost`, Rate::`unit-cost`.mask, values[Rate::`unit-cost`])
pub fn caller(i:word) -> tag bit item:word
  values:word[3] := [0, i, 2]
  static for (code, mask, slot) in Reads
    return {code}, {mask}, {slot}
""", [WORD])
        assert observe(fn, 17) == (1, 2, 17)

    def test_static_catalog_and_match_share_imported_labels(self):
        (self.work / "price.vive").write_text(
            "pub variant `rate-kind` = Free | `unit-cost` value:word | Empty\n")
        fn = self.export("""import price (`rate-kind` as Rate)
fragment choose(arg) local Rate Free n
  Rate := {arg}
  Free := 0
  static for key in price.`rate-kind`
    Free |= Rate::{key}.mask
  n := price.`rate-kind`::`unit-cost`
  match Rate as price.`rate-kind`
    Free | `unit-cost` => return n, Free, 1
    _ => return n, Free, 0
pub fn caller(i:word) -> code mask picked:word
  expand choose(i)
""", [WORD])
        assert observe(fn, 0) == (1, 7, 1)
        assert observe(fn, 1) == (1, 7, 1)
        assert observe(fn, 7) == (1, 7, 0)

    def test_case_defaults_follow_the_tag(self):
        data = self.work / "data.vive"
        data.write_text("""places: u16
pub static table Names
  a, b
pub codes Bit = Clear Set
pub variant Setting
  Low a b = 9
  High ..Names:u16=13
  derive copy forget zero(a: 5)
pub fn value(take s:Setting):word
  match s
    Low(..) => return word(a) + word(b)
    High(..) => return word(a) + word(b)
""")
        target = self.work / "emitted.vive"
        subprocess.run([SURFACE, "emit-core-export", data, "--entry", "value", "-o", target], check=True)
        for provider in (data, target):
            fn = self.export(f"""import "data.vive" as cfg
import "{provider.name}" (value)
record Pair ..cfg.Names:u16 derive forget
pub fn caller() -> low high zero:word
  pair := Pair(0, cfg.Bit::Set)
  x := cfg.Setting.Low(pair.b)
  y := cfg.Setting.High()
  z:cfg.Setting := ..0
  return value(move x), value(move y), value(move z)
""", [])
            assert observe(fn) == (10, 26, 5)
        data.write_text(data.read_text().replace("=13", "=65536"))
        self.assert_rejected([VIVE, "check", data], "for 'High.a' requires an integer field in range")

    def test_field_of_a_conditional_record(self):
        fn = self.export("""record Row repr C tag value:word derive copy forget
pub fn caller(n m:word):word
  lo := Row(n,17)
  hi := Row(m,29)
  return (if n < m then lo else hi).value
""", [WORD, WORD])
        assert observe(fn, 3, 9)[0] == 17
        assert observe(fn, 9, 3)[0] == 29
        self.check_framed("sourceEvaluation")

    def test_generated_product_fields(self):
        fn = self.export("""places: word
static table Channels
  red 5, green 2, blue 0
resource Pulse ..Channels:u8 n=7
record Meter
  ..Channels:u8
  count
  derive forget
pub fn caller(x:word) -> a b c:word
  meter := Meter(4, 3, 2, x)
  pulse := Pulse(1, 2, 3)
  unpack pulse r g blue n
  return word(meter.blue), meter.count, n + word(r)
""", [WORD])
        assert observe(fn, 9) == (2, 9, 8)

    def test_move_opened_field(self):
        source = SOURCE.with_name("opened_moves.vive").read_text()
        fn = self.export(source, [WORD, WORD])
        assert observe(fn, 41, 2) == (41, 4, 1)
        assert observe(fn, 41, 0) == (41, 8, 0)
        self.check_framed()
        self.source.write_text(source.replace("  with move box\n    return", "  return"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "use explicit destructuring")

    def test_indexed_method_statement(self):
        fn = self.export("""record Cell value:word derive copy forget
fn Cell_bump(edit cell:Cell, n:word) -> before after:word
  before = cell.value
  cell.value +%= n
  return before, cell.value
pub fn caller(i:word) -> first last marker:word
  rows:Cell[2] := [Cell(2),Cell(7)]
  n := 3
  before := 91
  on fail return rows[0].value, rows[1].value, 0
  rows[i].bump(..)
  return rows[0].value, rows[1].value, before
""", [WORD])
        assert observe(fn, 1) == (2, 10, 91)
        assert observe(fn, 2) == (2, 7, 0)
        self.check_framed()

    def test_opened_inputs(self):
        source = """places: word
record Span repr C low high:word derive copy forget
signature Steps(n)
fn width span(..):&Span -> size => high - low
fn Span_trim(edit span(..):Span, ..Steps) -> left
  size := fn(src:ref<Span>) -> count
    return width(&src)
  start := fn(span:word)
    low = span
  start(n)
  return size(&span)
pub fn caller(n) -> first last accepted
  span := Span(0, 7)
  on fail return span.low, span.high, 0
  left := span.trim(n)
  return span.low, left, 1
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 3) == (3, 4, 1)
        assert observe(fn, 8) == (8, 7, 0)
        self.check_framed()
        fn = self.export("""places: word
record Entry repr C value count step total tag:word derive copy forget
type Snapshot = Entry
fn advance(edit lhs.value:Entry, edit source(..):Snapshot, edit rhs(count):Entry, step) -> total
  value += step
  count += tag
  tag += 1
  total = source.total + tag
pub fn caller(n) -> first second summary
  lhs := Entry(..0)
  rhs := Entry(..0)
  source := Entry(11 22 33 44 55)
  result := advance(edit lhs, edit source, edit rhs, n)
  return lhs.value, rhs.count, result
""", [WORD])
        assert observe(fn, 6) == (6, 55, 100)
        self.check_framed()
        bad = self.work / "bad.vive"
        # Capturing an edit of the same record conflicts with the closure's shared input.
        bad.write_text(source.replace("    return width", "    low = 1\n    return width"))
        self.assert_rejected([VIVE, "check", bad], "live read span or reference")
        for parameters, body, diagnostic in [
            ("s(low):Span, low:word", "return high", "duplicate local 'low'"),
            ("s(absent):Span", "return 0", "unknown field 's.absent'"),
            ("s(low):&Span", "low = 1\n  return 0", "read-only"),
            ("s[0](low):&slots<Span>", "low = 1\n  return 0", "exclusive slice parameter"),
            ("s(..)?:Span", "return 0", "vacant parameter"),
            ("s(low)", "return low", "missing type for 's'"),
            ("s(..):Span, other(..):Span", "return high", "use 's.low' or 'other.low'"),
            ("s(..):ref<Span>", "low = 1\n  return high", "read-only"),
            ("take s(..):Span", "drop(s)\n  return high", "not definitely live"),
        ]:
            bad.write_text(f"record Span low high:word\nfn f({parameters}) -> n:word\n  {body}\n")
            self.assert_rejected([VIVE, "check", bad], diagnostic)

    def test_opened_locals(self):
        source = """places: word
record Span repr C low high derive copy forget
record Result repr C value derive copy forget
fn make n -> out:Span
  guard n != 0
  return Span(n, n + 2)
pub fn caller n -> first last marker
  on fail return 0, 0, 7
  span(low) := make(n)
  low += 1
  tail(high) := &span
  result(..) := Result(high)
  return span.low, value, result.value
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 3) == (4, 5, 5)
        assert observe(fn, 0) == (0, 0, 7)
        self.check_framed()
        for before, after, diagnostic in [
            ("tail(high)", "tail(..)", "duplicate local 'low'"),
            ("tail(high)", "tail(missing)", "unknown field 'tail.missing'"),
            ("  result(..)", "  high += 1\n  result(..)", "read-only"),
            ("  result(..)", "  span.low += 1\n  result(..)", "overlaps a live loan"),
        ]:
            bad = self.work / "bad.vive"
            bad.write_text(source.replace(before, after))
            self.assert_rejected([VIVE, "check", bad], diagnostic)

    def test_selected_inputs(self):
        source = """places: word
record Range<T,U> repr C low high:T bias:U derive copy forget
type Span = Range<word,word>
record Box repr C span:Span derive copy forget
signature: source:&Range<word,word> span Bounds:Span
places low take:word edit high:word
signature Bounds(span(low high):&Span)
fn width ..Bounds bias -> size => high - low + bias
fn adjustment(source(..)) -> amount => bias
fn trim edit span(low bias) high -> left
  start := fn(span:word)
    low = span
    bias += 1
  start(high)
  return width(&span, adjustment(&span))
pub fn caller(n) -> first last adjustment
  box := Box(Span(0, 7, 1))
  on fail return box.span.low, box.span.high, box.span.bias
  size := trim(edit box.span, n)
  return box.span.low, size, box.span.bias
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 3) == (3, 6, 2)
        assert observe(fn, 8) == (8, 7, 2)
        self.check_framed()

    def test_wildcard_alias_keeps_the_childs_grant(self):
        (self.work / "provider.vive").write_text("""pub opaque record Child<T> open in caller.vive read key:T hidden:T derive copy forget
pub record Row<T> child(*):Child<T> derive copy forget
pub type View<U> = Row<U>
pub fn make(n:word):View<word>
  return Row<word>(Child<word>(n, n +% 1))
""")
        source = """import "provider.vive" (make)
pub fn caller(n:word) -> first second:word
  row := make(n)
  return row.key, row.hidden
"""
        assert observe(self.export(source, [WORD]), 7)[:2] == (7, 8)
        self.check_framed()
        other = self.source.with_name("other.vive")
        other.write_text(source)
        self.assert_rejected([VIVE, "check", other], "private to its module")

    def test_declared_empty_value_keeps_quoted_constructor_names(self):
        provider = """places: word
pub variant `Price-item`<`Unit-type`>
  `In-stock` `unit-cost`=7
  Stored item:`Unit-type`
  derive copy forget zero(`unit-cost`:19)
"""
        caller = """import price (`Price-item` as Price)
pub fn caller() -> initial empty:word
  original:Price<word> := .`In-stock`()
  vacant:Price<word> := ..0
  case(original, `In-stock`, a)?
  case(vacant, `In-stock`, b)?
  return a, b
"""
        for text in (provider, self.saved(provider + "pub fn caller():word => 0\n")):
            (self.work / "price.vive").write_text(text)
            assert observe(self.export(caller, [], outputs=2)) == (7, 19)

    def test_quoted_fields_keep_subtraction_distinct(self):
        source = """places: word
record Leaf
  cost `cost-2`=19
  derive copy forget
record Row
  child(cost `cost-2`):Leaf
  derive copy forget
pub fn caller() -> difference actual:word
  row := Row(Leaf(13))
  return row.cost-2, row.`cost-2`
"""
        assert observe(self.export(source, [], outputs=2)) == (11, 19)
        for end, raw, line in (("=", ":word=", 3), ("=", "=", 3), (")", ")", 6)):
            self.source.write_text(source.replace("`cost-2`" + end, "cost-2" + raw))
            self.assert_rejected([VIVE, "check", self.source], f":{line}:1: S_SYNTAX", "cost-2")

    def test_selected_members(self):
        (self.work / "window.vive").write_text("""places: word
pub record Cell repr C payload derive copy forget
pub record Window repr C
  span(*):Bounds<Cell>
  marker
  derive copy forget
pub record Bounds<T> repr C first:T limit:word derive copy forget
pub type Span = Bounds<Cell>
pub fn lend(row:&Window) -> cell:&Cell@row => &row.first
""")
        source = """import "window.vive" (Window, Cell, Bounds, lend)
places: word
record Target repr C limit:word derive copy forget
fn score limit marker n => limit + marker * n
fn from_row(row(limit):&Window, n) => score(..row, n)
fn adjust(edit row(limit):Window, n)
  limit += n
methods bump
fn bump(edit cell:Cell)
  cell.payload++
pub fn caller(n) -> value bound result
  row := Window(Bounds<Cell>(Cell(3), 7), 11)
  adjust(edit row, n)
  let rows:Window[2]
  array.fill rows row
  rows[1].first.payload += n
  place active = rows[n & 1]
  active.first.bump()
  row = rows[1]
  copy := Window(..row)
  target := Target(..copy)
  cell := lend(&copy)
  limit := n
  both := from_row(&copy, n) + score(..copy, limit: limit, n)
  return cell.payload, target.limit, both
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 4) == (7, 11, 103)
        assert observe(fn, 3) == (7, 10, 79)
        self.check_framed()

        bad = self.work / "bad.vive"
        for program, diagnostic in [
            ("record Bad span(first):Span first:word", "duplicate record field"),
            ("record Bad a(first):Span b(first):Span", "duplicate record field"),
            ("record Bad span(*):Span limit:word", "duplicate record field"),
            ("record Bad a(*):Span b(limit):Span", "duplicate record field"),
            ("record Other num:word\nrecord Bad a(first):Span b(limit):Other", "no field 'limit'"),
            ("record Bad span(missing):Span", "no field 'missing'"),
            ("record Target payload:word\nfn ranges(row:&Window) -> x:Target => Target(..row)",
             "has no field 'payload'"),
            ("fn conflict(edit row:Window) -> x:word\n"
         "  cell := lend(&row)\n  row.span.first.payload = 0\n  return cell.payload",
             "overlaps a live loan"),
        ]:
            bad.write_text('import "window.vive" (Window, Span, lend)\n' + program + "\n")
            self.assert_rejected([VIVE, "check", bad], diagnostic)

    def test_match_tags_and_labels_ignore_local_shadows(self):
        fn = self.export("""variant Choice = Done n:word | Missing
pub fn caller(x:word) -> a b c:word
  if x != 0
    Done := x
    selected := x +% 1
    choice := Choice.Done(x)
    let n:word
    match(choice, Done, n, ->, selected, |, Missing, ->, absent)
    selected:
    return n, Done, selected
    absent:
    return 0, Done, selected
  return 0, 0, 0
""", [WORD])
        assert observe(fn, 7) == (7, 7, 8)
        self.check_framed()

    def test_scalar_bound_before_place_shadow(self):
        fn = self.export("""record Row<U> max:U derive copy forget
fn pick<T:integer>(x:T) -> bound member:T
  goto init
  done:
  bound = T.max
  return
  init:
  T := Row<T>(x)
  member = T.max
  goto done
pub fn caller() -> a b c:word
  bound member := pick(i32(1))
  return bound.bits, member.bits, 0
""", [])
        assert observe(fn) == (2**31 - 1, 1, 0)
        self.check_framed()

    def test_discarded_fields_and_results_have_separate_storage(self):
        fn = self.export("""record Triple left:bool middle:word right:u8 derive copy forget
fn triple(x:word) -> left:bool middle:word right:u8
  return true, x, 7
pub fn caller(x:word) -> a b c:word
  _ y _ := triple(x)
  row := Triple(false, y +% 1, 5)
  unpack row _ middle _
  return y, middle, 0
""", [WORD])
        assert observe(fn, 17) == (17, 18, 0)
        self.check_framed()

    def test_explicit_members(self):
        source = """places: word
codes Light = go=3 wait=4
codes Signal = off=8
record Row repr C x go:word derive copy forget
fn go(n) -> value => n + 1
pub fn caller(x) -> early local fixed
  row := Row(.., go: Light::wait)
  set row(go: Light::go)
  first := go(row.go)
  band := maskof(Light, go)
  text := nameof(Light, Light::wait)
  guard text.len == 4
  second := x
  if x != 0
    go:word := Light::go + x
    second = go
  return first, second, Light::go + band + Signal::off
"""
        # New tags can share names with procedures, places and other families.
        extended = source.replace("wait=4", "wait=4 x=5 row=6 Light=8 Row=9")
        extended = extended.replace("off=8", "off=8 go=2 wait=1")
        for text in (source, extended):
            assert observe(self.export(text, [WORD]), 11) == (4, 14, 19)

        members = """places: word
codes Light = go=3 wait=4
codes Signal = off=8
pub fn caller(x) -> mixed qualified explicit
  return x in [Light::go, Signal::off, 9], x in Light::[go wait], x in [Light::wait, Signal::off]
"""
        numeric = """places: word
pub fn caller(x) -> mixed qualified explicit
  return x in [3 0x8 9], x in [3 4], x in [4 8]
"""
        expanded = """places: word
codes Task = first_stage=3 wait=4 off=8
pub fn caller(x) -> mixed qualified explicit
  static expand k n in [first_stage 9]
    mixed = x in [Task::{k}, Task::off, n]
  return mixed, x in Task::[first_stage wait], x in Task::[wait off]
"""
        alternatives = members.replace("  return x in [Light::go, Signal::off, 9],", """  match x
    Light::go | Signal::off | 9 => mixed = 1
    _ => mixed = 0
  return mixed,""")
        (self.work / "lights.vive").write_text("pub codes Light = go=3 wait=4\n")
        imported = "import lights as road\n" + members.replace("codes Light = go=3 wait=4\n", "")
        for body in (members, numeric, expanded, alternatives, imported.replace("Light::", "road.Light::")):
            fn = self.export(body, [WORD])
            for x in range(11):
                assert observe(fn, x) == (x in (3, 8, 9), x in (3, 4), x in (4, 8))
            self.check_framed()

        file = self.source
        for text, diagnostic in [
            (source.replace("go: Light::wait", "go: wait"), "'wait'"),
            (alternatives.replace("Light::go |", "go |"), "invalid numeric literal"),
            (members.replace("[Light::go,", "[x,"), "expected a literal set member"),
            (numeric.replace("3 0x8 9", "1 - 2"), "outside word"),
            (numeric.replace("3 0x8 9", "3off"), "expected ,"),
            (numeric.replace("3 0x8 9", "3, 0x8 9"), "expected ,"),
        ]:
            file.write_text(text)
            self.assert_rejected([NATIVE, "export", file, "caller", "vive_caller"], diagnostic)

    def test_wildcards_can_skip_empty_children(self):
        fields = " ".join(f"x{i}(*):Empty" for i in range(262144))
        self.source.write_text(f"""pub record Empty derive copy forget
pub record Footer suffix:word derive copy forget
pub record Row {fields} footer(*):Footer derive copy forget
pub fn caller(src:&Row):word
  return src.suffix
""")
        subprocess.run([VIVE, "check", self.source], check=True, capture_output=True)

    def test_imported_pair_selectors(self):
        (self.work / "selectors.vive").write_text("""pub mobile record Pair a:word b:word
type PairSource = &Pair
pub fn Pair_lower(pair:ref<Pair>) -> field:ref<word>@pair, tag:word
  return &pair.a, 1
pub fn lower(source:PairSource) -> first:&word@source, side:word => source.lower()
pub fn upper(pair:PairSource) -> field:ref<word>@pair, tag:word
  return &pair.b, 2
""")
        fn = self.export("""import "selectors.vive" (Pair, lower, upper)
places: word
pub fn caller(val x) -> selected side original
  a := x +% 1
  b := x +% 9
  let pair:Pair
  pack(pair, a, b)
  view := &pair
  let field:&word
  let tag:word
  on fail goto cleanup
  if x == 0
    field, tag = lower(view)
  else
    field, tag = upper(view)
  ref.word(selected, field)
  drop field, view, pair
  return selected, tag, x
  cleanup:
  drop view, pair
  fail
""", [WORD])
        assert observe(fn, 0) == (1, 1, 0)
        assert observe(fn, 4) == (13, 2, 4)
        self.check_framed()


if __name__ == "__main__":
    unittest.main()
