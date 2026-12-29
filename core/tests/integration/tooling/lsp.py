"""Drive a real stdio LSP session, including UTF-16 edits and unsaved imports."""
from io import BytesIO
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SERVER = HERE.parents[2] / ".lake/build/bin/viveLsp"


def message(method, params=None, id=None, *, ensure_ascii=False):
    data = {"jsonrpc": "2.0", "method": method}
    if params is not None:
        data["params"] = params
    if id is not None:
        data["id"] = id
    body = json.dumps(data, ensure_ascii=ensure_ascii).encode()
    return f"Content-Length: {len(body)}\r\n\r\n".encode() + body


def replies(stream):
    while header := stream.readline():
        size = int(header.removeprefix(b"Content-Length: "))
        assert stream.readline() == b"\r\n"
        yield json.loads(stream.read(size))


def at(line, character):
    return dict(line=line, character=character)


def utf16(text):
    return len(text.encode("utf-16-le")) // 2


def session(work):
    for f in HERE.glob("*.vive"):
        shutil.copy(f, work)
    calls = [message("initialize", {"capabilities": {}}, 1), message("initialized", {})]

    def doc(name):
        return dict(uri=(work / (name + ".vive")).as_uri())

    def open_file(name, text=None):
        if text is None:
            text = (work / (name + ".vive")).read_text()
        calls.append(message("textDocument/didOpen", dict(textDocument=dict(
            **doc(name), text=text, languageId="vive", version=1))))

    def change(name, version, text, **kw):
        calls.append(message("textDocument/didChange", dict(
            textDocument=dict(**doc(name), version=version),
            contentChanges=[dict(text=text, **kw)])))

    def ask(id, feature, name, line=0, col=0, **kw):
        calls.append(message("textDocument/" + feature, {
            "textDocument": doc(name), "position": at(line, col), **kw
        }, id))

    middle = (work / "middle.vive").read_text().replace("module middle", "module middle /* α 🌿 */")
    middle = middle.replace("return ", "/* 🍋 */ return ")
    col = utf16("  /* 🍋 */ return a.")
    open_file("middle", middle)
    open_file("entry")
    ask(2, "definition", "middle", 3, col)
    ask(3, "hover", "middle", 3, col + len("increment("))
    ask(4, "definition", "entry", 3, 10)
    ask(5, "definition", "entry", 3, 23)
    ask(6, "documentSymbol", "entry")
    ask(12, "signatureHelp", "middle", 3, col + len("increment("))
    edit = {"textDocument": {**doc("middle"), "version": 1}, "entry": "calculate"}
    calls += [message("vive/checkBodyEdit", {**edit, "text": "  return x"}, 13),
              message("vive/checkBodyEdit", {**edit, "text": "  return missing"}, 14)]
    ask(7, "references", "middle", 2, 8, context={"includeDeclaration": False})
    change("middle", 2, "i", range={"start": at(3, col), "end": at(3, col + len("increment"))})
    ask(8, "completion", "middle", 3, col + 1)
    change("middle", 3, middle)
    open_file("arithmetic", (work / "arithmetic.vive").read_text().replace("increment", "plus"))
    ask(9, "definition", "middle", 3, col)
    calls.append(message("textDocument/didClose", {"textDocument": doc("arithmetic")}))
    ask(10, "definition", "middle", 3, col)
    open_file("arithmetic")
    open_file("another", "module another\nimport arithmetic as math\n"
              "pub fn again(x:math.Word):math.Word => math.increment(x)")
    ask(40, "references", "arithmetic", 0, 7, context={"includeDeclaration": False})
    ask(41, "definition", "middle", 1, 7)
    fee_source = "pub frame Fee n:word\n  expose n\npub fn inspect(x:&word):word => word(x)\n"
    (work / "fees.vive").write_text(fee_source)
    client = "borrow:2: α"
    arg = "  /* \U00010400 */ out = inspect(&"
    open_file(client, "import fees (Fee, inspect)\npub proc relay(%Fee, out?:word) ok(=,out) err(=)\n" + arg + "n)\n")
    physical = "raw:7: α"
    raw_row = "  return ok"
    open_file(physical, f"proc f in output?:word ok output err -\n{raw_row}\nend\n")
    change(physical, 2, "proc f in output?:word ok output err -\n  set output 17\n  return ok\nend\n")
    calls.append(message("vive/inspect", {"textDocument": {**doc(physical), "version": 2},
                                         "entry": "f", "pc": 0, "trials": ["return ok"]}, 15))
    # Position the imported frame header over the caller's use of xs.
    (work / "shift.vive").write_text(
        "module shift\n" + "\n" * 4 +
        "pub proc shiftval(\n  val input:word, output?:word) ok(=,output) err(=)\n"
        "  output = input\n"
    )
    open_file("caller",
              "module caller\n"
              "import shift as s\n"
              "pub type Word = word\n"
              "pub fn f(xs:Word):Word\n"
              "  # Caller row overlaps the provider declaration.\n"
              "  invoke s.shiftval(input: xs, output: y)?\n"
              "  return y\n")
    ask(100, "definition", "caller", 5, len("  invoke s.shiftval("))
    ask(16, "definition", "caller", 5, len("  invoke s.shiftval(input: "))
    ask(17, "hover", "caller", 5, len("  invoke s.shiftval(input: "))
    open_file("inline", "module inline\ndomain N=0..=9\npub fn run(x:N):N => x # 😀\npub fn next():N => 2\n")
    comment = "=> 1 # selected 🌱"
    calls.append(message("vive/checkBodyEdit", {"textDocument": {**doc("inline"), "version": 1},
                                               "entry": "run", "text": comment}, "edit🌱", ensure_ascii=True))
    open_file("wire", "pub packed Packet samples:u24be marker:u16le[3]\npub packed Page\n  samples:f32le\n"
              "pub type samples = bytes<u24be>\npub type View = bytes<Page>\n")
    header = "import wire (Packet, Page)\nfn read(page:bytes<Page>, raw:mutbytes) -> sample:f32\n"
    check = "  guard raw.Packet."
    open_file("read", header + check + "marker == 5\n  return page.samples[0]\n")
    ask(19, "definition", "read", 3, 14)
    ask(20, "hover", "read", 3, 14)
    ask(21, "hover", "read", 2, len(check))
    change("read", 2, header + check)
    ask(22, "completion", "read", 2, len(check))
    provider = "fn borrow(row:bytes<Page>) -> same:bytes<Page>@row\n  return row[..]\n"
    check = "  guard raw[1..6].Packet.marker == 5\n"
    select = "  return borrow(page)."
    change("read", 3, header + check + select + "samples[0]\n" + provider)
    ask(23, "definition", "read", 3, len(select))
    ask(24, "hover", "read", 2, check.index("marker"))
    change("read", 4, header + check + select)
    ask(25, "completion", "read", 3, len(select))
    index = "  return page[0]."
    change("read", 5, header + check + index)
    ask(26, "completion", "read", 3, len(index))
    view = "fn read(raw:bytes):f32 => raw.ColumnView.samples[0]"
    change("read", 6, "import wire as w (View as ColumnView)\n" + view)
    ask(109, "definition", "read", 1, view.index("ColumnView"))
    ask(110, "definition", "read", 1, view.index("samples"))
    counter = ("signature edit: acc:word\n"
               "fn count(acc, step limit:word) -> n:word\n"
               "  acc += step\n  n = acc +% limit\n"
               "fn probe(edit acc:word, step x:word) -> n:word\n"
               "  y := count(.. limit: x)\n  z := count(edit acc, step y)\n  invoke count(.. limit: z)?\n")
    open_file("counter", counter)
    ask(27, "signatureHelp", "counter", 5, len("  y := count(.. limit: "))
    ask(28, "signatureHelp", "counter", 6, len("  z := count(edit acc, step "))
    ask(29, "signatureHelp", "counter", 7, len("  invoke count(.. limit: "))
    ask(30, "hover", "counter", 1, 3)
    rate = "fn probe(x) => rate(x, fee: 5)"
    open_file("rates", "places: word\nfn rate(x, base=2, fee=2) => x +% base +% fee\n" + rate)
    ask(36, "signatureHelp", "rates", 2, rate.index("5"))
    qualified = "fn probe(..left:Pair, ..right:Pair) => score(.., right.y: 5)"
    frame = "  invoke score(seed 2 3, right.y: 4, value: result, code: why)?"
    bundle = "fn bundle(..a:Pair, ..b:Pair) => score(..a, ..b, y: 6, 5)"
    method = "  if try invoke Box_n(task.item, value: v, code: why)"
    indexed = "  fn get{k}(boxes:Box[1],step{k}:word):word => step{k} +% step{k} +% boxes[0].n(3)"
    open_file("groups", "places: word\nsignature Pair x y\n"
              "fn score(..left:Pair, ..right:Pair, fee=3) -> value ! code\n"
              "  if left.x == 0 fail 9\n  return left.x +% right.y +% fee\n"
              f"{qualified}\nfn propagate seed -> result\n{frame}\n{bundle}\n"
              "record Box n:word derive copy forget\nsignature Work item:Box\nfn peek(..task:Work) => task.item.n\n"
              "fn Box_n(box:Box, fee=2) -> value ! code\n"
              "  if box.n == 0 fail 8\n  return box.n +% fee\n"
              f"fn fetch(..task:Work):word\n{method}\n"
              "    boxes:Box[1] := [task.item]\n    return boxes[0].n(3)\n  return why\n"
              f"static for k in [1 2]\n{indexed}\n")
    ask(86, "signatureHelp", "groups", 5, qualified.index("5"))
    ask(87, "signatureHelp", "groups", 7, frame.index("why"))
    ask(88, "signatureHelp", "groups", 8, bundle.index("6"))
    ask(89, "signatureHelp", "groups", 8, bundle.index("5"))
    ask(90, "signatureHelp", "groups", 7, frame.index("3"))
    ask(91, "completion", "groups", 4, len("  return left."))
    ask(92, "hover", "groups", 4, len("  return left."))
    ask(93, "definition", "groups", 11, len("fn peek(..task:Work) => task.item."))
    ask(94, "definition", "groups", 16, method.index("n("))
    ask(95, "signatureHelp", "groups", 16, method.index("why"))
    ask(96, "signatureHelp", "groups", 18, len("    return boxes[0].n("))
    ask(97, "references", "groups", 12, len("fn "), context={"includeDeclaration": False})
    ask(116, "signatureHelp", "groups", 21, indexed.index("3"))
    row = "  return id.read_id() +% x.read()"
    open_file("tally", """frame Counter count:word
signature Tally(edit total:word, %Counter)
pub proc sum: Tally
  if true
    count := 9
    total += count
  total += count
""")
    ask("counter-input", "definition", "tally", 6, 11)
    ask("counter-local", "definition", "tally", 5, 13)
    open_file("ids", "places: word\ndomain ID = word\n"
              "fn ID_read(x:ID):word => word(x) +% 3\nfn word_read(x:word) => x +% 7\n"
              f"methods ID_read as read_id, word_read as read\nfn result(x):word\n  id := ID(x)\n{row}\n")
    ask(98, "definition", "ids", 7, row.index("read"))
    ask(99, "definition", "ids", 7, row.rindex("read"))
    open_file("owner", "pub opaque record State open in sibling.vive read count:word held:word\n")
    for n, file in [(31, "sibling"), (32, "reader")]:
        open_file(file, "import owner (State)\nfn size(item:&State) -> n:word\n  return item.count\n")
        ask(n, "completion", file, 2, len("  return item."))
    shutil.copy(HERE.parents[2] / "std/byte_layouts.vive", work)
    result = "  return octets.LE32.u16le.LE32[0] ^ raw.Packet.LE32[0] ^ raw.Packet.samples.bytes.LE32[0]"
    grouped = "  return row.raw[0..].LE32[0] ^ row.wire[0..].samples[0]"
    open_file("cells", "import wire (samples, Packet)\nimport byte_layouts (LE32)\n"
              "fn read(raw:mutbytes, octets:view<u8>) -> x:word\n"
              "  guard raw.samples[0] == 5\n" + result + "\n"
              "signature Inputs(raw:bytes, wire:bytes<Packet>)\n"
              "fn grouped(..row:Inputs):word\n" + grouped + "\n")
    ask(33, "hover", "cells", 3, len("  guard raw."))
    ask(34, "definition", "cells", 4, len("  return octets."))
    ask(35, "completion", "cells", 4, len("  return octets.LE"))
    ask("layout-chain", "completion", "cells", 4, len("  return octets.LE32.u16le.LE"))
    ask("packet-layout", "definition", "cells", 4, result.index("LE32", result.index("Packet")))
    ask("packet-stream", "definition", "cells", 4, result.index("samples"))
    ask("layout-payload", "definition", "cells", 4, result.rindex("LE32"))
    ask("group-layout", "definition", "cells", 7, grouped.index("LE32"))
    ask("group-stream", "definition", "cells", 7, grouped.index("samples"))
    open_file("formats", "pub fn u16le(n:word):word => n\npub fn u24(n:word):word => n\n"
              "pub fn BE(n:word):word => n\n")
    selections = ">):word => src.u16le[0] ^ data.u16le[0] ^ data.u24(1)[0] ^ data.u24(2)"
    inspect = "fn inspect(data:bytes<Packet>):word => data.BE.u16le.BE[0] ^ data.BE(2)"
    open_file("layout", "import formats as data\ntype u16le = bytes<u32be>\npacked Packet cell:u16le\n"
              "fn read(src:u16le, data:bytes<\n  u16le\n" + selections + "\ntype BE = bytes<u16be>\n" + inspect + "\n")
    ask("layout-uses", "references", "layout", 1, 5, context={"includeDeclaration": False})
    ask("order", "definition", "layout", 5, selections.index("u24"))
    ask("layout-call", "definition", "layout", 5, selections.rindex("u24"))
    ask("view-alias", "references", "layout", 6, 5, context={"includeDeclaration": False})
    ask("view-member", "completion", "layout", 7, inspect.index("u16le"))
    ask("alias-call", "definition", "layout", 7, inspect.rindex("BE"))
    payload = "  write raw[0] u16le(u16le)"
    open_file("sequence", "type u16le = bytes<u32be>\nbytefields Header 4 tag:u16le@1\n"
              "fn read(edit raw:mutbytes, u16le:word):word\n" + payload +
              "\n  read raw[0] u16le(v)\n  if try bytes.read x raw 0 u16le\n    return v +% x\n  return v\n")
    ask("formats", "references", "sequence", 0, 5, context={"includeDeclaration": False})
    ask("payload", "references", "sequence", 3, payload.rindex("u16le"), context={"includeDeclaration": False})
    open_file("wire_methods", "pub fn tag(n:word):word => n\npub bytefields row 8 kind:u8@0\n")
    wire_call = "  return Header.tag +% x +% Header.tag(0)\n"
    open_file("named_wire", "import wire_methods as Header\nbytefields Header 2 tag:u16le@0\n"
              "record Local tag:word extent:word derive copy forget\n"
              "pub fn read(edit raw:mutbytes, tag:word):word\n  set n Header.extent\n  Header:Local := ..0\n"
              "  Header.tag = n\n  bytes.write raw Header.tag tag ?\n  bytes.read(x, raw, Header.tag)?\n" + wire_call +
              "record Outer row:Local derive copy forget\n"
              "fn count(Header:Outer):word => Header.row.extent\n"
              "fn size(row:word):word => row +% Header.row.extent\n"
              "signature Length extent:word\n"
              "fn countFields(..Header:Length):word => Header.extent\n"
              "signature Parts row:Local\n"
              "fn fromGroup(..Header:Parts):word => Header.row.extent\n")
    ask("wire-name", "references", "named_wire", 1, 11, context={"includeDeclaration": False})
    ask("wire-tag", "references", "named_wire", 1, 20, context={"includeDeclaration": False})
    ask("record-tag", "references", "named_wire", 2, 13, context={"includeDeclaration": False})
    ask("wire-call", "definition", "named_wire", 9, wire_call.rindex("tag"))
    ask("nested-field", "definition", "named_wire", 11, 44)
    ask("imported-size", "definition", "named_wire", 12, 42)
    ask("group-extent", "definition", "named_wire", 14, 47)
    ask("group-name", "definition", "named_wire", 16, 37)
    open_file("boxes", "pub record `my-box`<T> data:T\n"
                       "fn peek(item:`my-box`<word>):word => item.data\n")
    ask("box-view", "hover", "boxes", 1, 10)
    props = ("import boxes (`my-box` as Box)\nvariant Flag = Idle | Active\n"
             "fn size(input:bytes, box:&Box<buffer<u8>>, state:&Flag): word\n")
    body = "  return box.data.capacity + input.len + state.tag"
    open_file("props", props + body)
    ask(106, "definition", "props", 2, props.splitlines()[2].index("Box"))
    ask(107, "definition", "props", 3, body.index("data"))
    ask(42, "completion", "props", 3, body.index("len"))
    ask(43, "completion", "props", 3, body.index("tag"))
    change("props", 2, props + "  return box.data.")
    ask(44, "completion", "props", 3, len("  return box.data."))
    open_file("helper", "module helper\n"
              "pub fn keep(x:bool):bool !{spawn} => x\n"
              "pub record Pair n:word derive copy forget\n"
              "pub fn first(item:&Pair) -> y:word => item.n\n"
              "pub fn `my-id`(`true`:word):word\n  guard true\n  return `true`\n")
    keep = "pub fn run(x:bool):bool !{spawn} => h.keep(x)"
    copy = "pub fn copy(item:&longer.Pair) -> y:word => h.first(item)"
    total = "fn sum(data:span):word => words.total(data)"
    callee = "h. /* 🍋 */ `my-id`"
    quoted = f"fn identity(x:word):word => {callee}(`true`:x)"
    open_file("mixed", "module mixed\nimport helper as h\nimport helper as longer\nimport std.words\n"
              f"{keep}\n{copy}\n{total}\n{quoted}\n")
    target = utf16(quoted[:quoted.index("my-id") + 3])
    ask(101, "definition", "mixed", 7, target)
    ask(102, "completion", "mixed", 7, target)
    ask(103, "references", "mixed", 7, utf16(quoted[:quoted.index("true")]), context={"includeDeclaration": False})
    ask(104, "signatureHelp", "mixed", 7, utf16(quoted[:quoted.index(":x")]))
    ask(64, "definition", "mixed", 6, total.index("total"))
    path = "import std. /* 🍋 */ words"
    open_file("validate", path + "\n" + total)
    ask(65, "definition", "validate", 0, utf16(path[:-1]))
    ask(108, "definition", "validate", 0, path.index("std"))
    call = keep.index("h.keep")
    ask(37, "signatureHelp", "mixed", 4, call + len("h.keep("))
    ask(38, "definition", "mixed", 4, call + 3)
    ask(39, "completion", "mixed", 4, call)
    ask(47, "signatureHelp", "mixed", 5, copy.index("first(") + 6)
    ask(50, "definition", "mixed", 5, copy.index("Pair"))
    provider = "module grants\npub fn apply(x:word):word => 1\n"
    (work / "grants.vive").write_text(provider)
    open_file("grants", provider.replace("apply(x", "apply(edit x"))
    head = "fn run(edit `return`:Item):word => /* 🍋 */ g.apply("
    field = "import grants as g\nrecord Item n:word derive copy forget\n" + head + "`return`.n)\n"
    cursor = at(2, utf16(head))
    point = dict(start=cursor, end=cursor)

    def fixes(id, span, kind="quickfix"):
        ask(id, "codeAction", "repair", range=span, context=dict(diagnostics=[], only=[kind]))

    open_file("repair", field)
    fixes("edit", point)
    fixes("refactor", point, "refactor")
    change("repair", 2, "edit ", range=point)
    fixes("fixed", point)
    change("grants", 2, provider.replace("apply(x", "apply(take x"))
    scalar = "import grants as g\nfn run(take x:word):word => g.apply(edit x)\n"
    start = scalar.splitlines()[1].index("edit x")
    marker = dict(start=at(1, start), end=at(1, start + len("edit")))
    change("repair", 3, scalar)
    fixes("move", marker)
    change("repair", 4, scalar.replace("take x", "edit x"))
    fixes("denied", marker)
    open_file("compact", "module compact\n"
              "pub fn prefer<T>(x:T,y:T):T => x\n"
              "pub fn present(data:bytes):bool => true\n")
    ask(48, "hover", "compact", 1, 7)
    ask(49, "hover", "compact", 2, 7)
    open_file("tasks", (HERE.parents[3] / "surface/spec/examples/tasks.vive").read_text())
    ask(66, "definition", "tasks", 7, 16)
    ask(67, "hover", "tasks", 7, 16)
    change("mixed", 2, "", range={"start": at(7, target), "end": at(7, utf16(quoted))})
    ask(105, "completion", "mixed", 7, target)
    row = "  return sizeof<array<Cell,1+2>>() +% Cell"
    open_file("counted", "type Cell = u16\nrecord Pair<A,B> repr C a:A b:B derive copy forget\n"
              "pub fn size(Cell:word):word\n  let cells:Pair<array<Cell,(1+\n    2)>,Cell>\n" + row + "\n")
    ask(111, "definition", "counted", 5, row.index("Cell,"))
    ask(112, "definition", "counted", 5, row.rindex("Cell"))
    ask(113, "definition", "counted", 4, len("    2)>,"))
    open_file("roles", """type prefix = word
type Cursor = array<array<prefix,2>,prefix>
pub fragment PopTwo(place dst)
  let cur:array<array<prefix,1+1>,prefix>, top:word
  xs:word[2] := [7,9]
  array.open cur xs
  using cur
  if try prefix.take(cur,
      top) then prefix.take cur dst ?
  else dst = 0
pub fn caller(prefix:word) -> n:word
  expand PopTwo(n)
  if try type.size(m,prefix[1+1]) then n = n +% prefix +% m
  else
    n = 0
""")
    ask(114, "references", "roles", 0, 5, context={"includeDeclaration": False})
    ask(115, "references", "roles", 10, 14, context={"includeDeclaration": False})
    open_file("capture", """record Row v3:word derive copy forget
fragment Sum(place out, place i3, syntax K=3)
  f := fn(i3:word, row(v3):Row):word
    g := fn(i3:word, row(v3):Row):word => {i3} +% i3 +% i{K} +% v{K}
    return g(i{K}:9,row:Row(1)) +% v{K}
  out = f(i{K}:2,row:Row(3))
pub fn main(i3:word,other:word):word
  out := 0
  expand Sum(out, other)
  expand Sum(out, i3)
  return out
""")
    ask("outer", "references", "capture", 5, 10, context={"includeDeclaration": False})
    ask("inner", "references", "capture", 4, 13, context={"includeDeclaration": False})
    ask("outerField", "references", "capture", 2, 23, context={"includeDeclaration": False})
    open_file("lenders", """opaque record Side anchored bytes size:word
opaque record Pair paired left right left right:Side
signature Data(blob:bytes)
fragment Bind(place loan, syntax g, syntax outer, syntax name=loan) local p a b x y
  g := fn(..{outer}:Data):word
    task := fn(..{name}:Data) -> current:Pair@{name}.blob&{outer}.blob
      return Pair(Side({name}.blob.len), Side({outer}.blob.len))
    invoke task(loan.blob: {loan}, current: p)?
    unpack p a b
    unpack a x
    unpack b y
    return x +% y
pub fn caller():word
  src := "ABC"
  loan := "D"
  expand Bind(src, saved, loan)
  return saved(loan)
""")
    ask("loanOrder", "signatureHelp", "lenders", 7, 17)
    ask("loanHover", "hover", "lenders", 7, 12)
    open_file("selected", """record Sample n:word derive copy forget
record Row n:word derive copy forget
fragment Pick(place out, place i, syntax key, syntax n=2)
  f := fn({key}(n):Row):word => {key}.n +% i.n +% {i}.n +% n +% {n}
  out = f({key}:Row(9))
pub fn main():word
  src := Sample(5)
  out := 0
  expand Pick(out, src, i)
  return out
""")
    ask("worker", "references", "selected", 4, 11, context={"includeDeclaration": False})
    ask("operand", "references", "selected", 3, 43, context={"includeDeclaration": False})
    ask("workerField", "definition", "selected", 3, 38)
    ask("operandField", "definition", "selected", 3, 54)
    ask("opened", "references", "selected", 3, 16, context={"includeDeclaration": False})
    defaulted = """record Row n:word derive copy forget
fragment Pick(place dst, place src, syntax item=item, syntax key=item)
  f := fn({item}:word):word
    g := fn({key}:word):word => src.n +% item +% {item}
    return g(9)
  dst = f(2)
pub fn main():word
  src := Row(5)
  dst := 0
  expand Pick(dst, src)
  return dst
"""
    open_file("defaulted", defaulted)
    ask("defaultInput", "references", "defaulted", 3, 13, context={"includeDeclaration": False})
    body = defaulted.splitlines()[3]
    ask("capturedField", "definition", "defaulted", 3, body.index("src.n") + 4)
    open_file("supplied", defaulted.replace("Pick(dst, src)", "Pick(dst, src, item, other)"))
    ask("outerInput", "references", "supplied", 2, 11, context={"includeDeclaration": False})
    source = "fn read(self:word):word => self.value()"
    open_file("keyword", "fn fn(x:word):word => x\nmethods fn as value\n" + source)
    ask("keyword", "definition", "keyword", 2, source.index("value"))
    # Unknown notifications consume their entire frame before the next request.
    nested = b'{"jsonrpc":"2.0","method":"unknown","params":' + b'[' * 65_536 + b'0' + b']' * 65_536 + b'}'
    calls.append(b'Content-Length: %d\r\n\r\n' % len(nested) + nested)
    calls += [message("shutdown", id=11), message("exit")]
    proc = subprocess.run([SERVER], input=b"".join(calls), capture_output=True,
                          env={**os.environ, "LEAN_ABORT_ON_PANIC": "1"})
    assert proc.returncode == 0, (proc.returncode, proc.stderr)
    messages = list(replies(BytesIO(proc.stdout)))
    errors = {m["id"]: m["error"]["message"] for m in messages if "error" in m}
    assert set(errors) == {14} and "missing" in errors[14], errors
    values = {m["id"]: m["result"] for m in messages if "result" in m}
    assert values["keyword"]["range"] == {"start": at(0, 3), "end": at(0, 5)}
    assert values[111] == values[113]
    assert values[111]["range"]["start"] == at(0, 5)
    assert values[112]["range"]["start"] == at(2, 12)
    assert [r["range"]["start"] for r in values[114]] == [at(1, 26), at(3, 22), at(12, 21)]
    assert [r["range"]["start"] for r in values[115]] == [at(12, 48)]
    assert [r["range"]["start"] for r in values["outer"]] == [at(5, 10)]
    assert [r["range"]["start"] for r in values["inner"]] == [at(3, 42), at(3, 50), at(3, 56), at(4, 13)]
    assert [r["range"]["start"] for r in values["outerField"]] == [at(4, 35)]
    sig = values["loanOrder"]["signatures"][0]
    assert "Pair@loan.blob&loan.blob" in sig["label"]
    note = sig["documentation"]
    assert "input 'loan.blob' and captured place 'loan.blob'" in note
    assert note in values["loanHover"]["contents"]["value"]
    assert [r["range"]["start"] for r in values["worker"]] == [at(3, 32), at(4, 10)]
    assert [r["range"]["start"] for r in values["operand"]] == [at(3, 43), at(3, 50)]
    assert values["workerField"]["range"]["start"] == at(1, 11)
    assert values["operandField"]["range"]["start"] == at(0, 14)
    assert [r["range"]["start"] for r in values["opened"]] == [at(3, 59)]
    for key in ("defaultInput", "outerInput"):
        assert [r["range"]["start"] for r in values[key]] == [at(3, body.index("item")), at(3, body.index("{item}"))]
    assert values["capturedField"]["range"]["start"] == at(0, 11)
    assert values[66]["range"]["start"] == at(4, 4), values[66]
    assert "await first" in values[67]["contents"]["value"], values[67]
    assert values[37]["signatures"][0]["label"] == "h.keep(x: bool) -> bool !{spawn}", values[37]
    start = len("pub fn ")
    assert values[38] == {**doc("helper"), "range": {"start": at(1, start), "end": at(1, start + 4)}}
    for id, version, span, text in [("edit", 1, point, "edit "), ("move", 3, marker, "move")]:
        action, = values[id]
        replacement, = action["edit"]["documentChanges"]
        assert replacement["textDocument"] == dict(**doc("repair"), version=version)
        assert replacement["edits"] == [dict(range=span, newText=text)]
    assert "edit `return`.n" in values["edit"][0]["diagnostics"][0]["message"]
    assert values["refactor"] == values["fixed"] == values["denied"] == []
    assert values[101] == {**doc("helper"), "range": {"start": at(4, 7), "end": at(4, 14)}}
    for key, end in [(102, target + 3), (105, target)]:
        item, = values[key]
        assert item["textEdit"] == {"newText": callee, "range": {
            "start": at(7, quoted.index(callee)), "end": at(7, end)}}
    assert {(r["uri"], r["range"]["start"]["line"]) for r in values[103]} == {
        (doc("helper")["uri"], 6), (doc("mixed")["uri"], 7)}
    assert values[104]["signatures"][0]["label"] == "h.`my-id`(`true`: word) -> word"
    assert values[64]["uri"] == (HERE.parents[2] / "std/words.vive").as_uri(), values[64]
    assert values[65]["uri"] == values[64]["uri"] and values[65]["range"]["start"] == at(0, 0)
    assert values[108] == values[65]
    helpers = [s["label"] for s in values[39] if "keep" in s["label"]]
    assert sorted(helpers) == ["h.keep", "longer.keep"], helpers
    assert values[50] == {**doc("helper"), "range": {"start": at(2, 11), "end": at(2, 15)}}
    assert values[47]["signatures"][0]["parameters"][0]["label"] == "item: &h.Pair", values[47]
    assert values[48]["contents"]["value"] == "prefer<T>(x: T, y: T) -> T"
    assert values[49]["contents"]["value"] == "present(data: bytes) -> bool"
    assert {v["label"] for v in values[31]} == {"item.count", "item.held"}, values[31]
    assert [v["label"] for v in values[32]] == ["item.count"], values[32]
    assert "a.increment" in values[12]["signatures"][0]["label"], values[12]
    inline, = values["edit🌱"]["documentChanges"][0]["edits"]
    assert inline == {"newText": comment, "range": {"start": at(2, 18), "end": at(2, 27)}}, inline
    proposal, = values[13]["documentChanges"]
    assert proposal["textDocument"]["version"] == 1 and proposal["edits"][0]["newText"] == "  return x"
    assert values[2]["uri"] == doc("arithmetic")["uri"] and values[2]["range"]["start"] == at(2, 7), values
    assert values[3]["contents"]["value"] == "x: word", values[3]
    assert values[4]["uri"] == doc("middle")["uri"] and values[4]["range"]["start"] == at(2, 7), values[4]
    assert values[5]["range"]["start"] == at(2, 19), values[5]
    assert [s["name"] for s in values[6]] == ["compute"], values[6]
    assert {(r["uri"], r["range"]["start"]["line"]) for r in values[7]} == {(doc("entry")["uri"], line) for line in (1, 3)}, values[7]
    item, = values[8]
    assert item["label"] == "a.increment" and item["textEdit"]["range"]["start"] == at(3, col - 2), item
    assert values[9] is None and values[10] == values[2], values
    assert values[41] == {**doc("arithmetic"), "range": {"start": at(0, 7), "end": at(0, 17)}}
    uses = {(r["uri"], r["range"]["start"]["line"]) for r in values[40]}
    assert (doc("middle")["uri"], 3) in uses and (doc("another")["uri"], 2) in uses, uses
    assert values[15]["source"].strip() == "set output 17"
    assert not values[15]["trials"][0]["admitted"] and "output" in values[15]["trials"][0]["reason"]
    assert values[100] == {**doc("shift"), "range": {"start": at(6, 6), "end": at(6, 11)}}, values[100]
    assert values[16] == {**doc("caller"), "range": {"start": at(3, 9), "end": at(3, 11)}}, values[16]
    assert values[17]["contents"]["value"] == "xs: word", values[17]
    assert values[19]["uri"] == doc("wire")["uri"] and values[19]["range"]["start"] == at(2, 2), values[19]
    assert "f32le at byte 4 * i" in values[20]["contents"]["value"], values[20]
    assert "u16le at byte 3" in values[21]["contents"]["value"], values[21]
    packet = ["Packet", "Page", "len", "marker", "samples", "stride"]
    assert [s["label"] for s in values[22]] == ["raw.Packet." + key for key in packet], values[22]
    assert values[23] == values[19] and values[24]["contents"] == values[21]["contents"]
    assert {".len", ".stride"} <= {item["label"] for item in values[25]}
    sample = next(item for item in values[25] if item["label"] == ".samples")
    assert sample["textEdit"] == dict(range=dict(start=at(3, len(select) - 1), end=at(3, len(select))),
                                      newText=".samples")
    assert not values[26], values[26]
    assert values[109] == {**doc("wire"), "range": {"start": at(4, 9), "end": at(4, 13)}}
    assert values[110] == values[19]
    assert "u24be at byte 3 * i" in values[33]["contents"]["value"], values[33]
    assert values[34]["uri"] == doc("byte_layouts")["uri"], values[34]
    start, end = (values[34]["range"][key] for key in ("start", "end"))
    row = (work / "byte_layouts.vive").read_text().splitlines()[start["line"]]
    assert row[start["character"]:end["character"]] == "LE{width}"
    assert "octets.LE32" in [s["label"] for s in values[35]], values[35]
    assert "octets.LE32.u16le.LE32" in [s["label"] for s in values["layout-chain"]]
    assert values["layout-payload"] == values["packet-layout"] == values[34]
    assert values["packet-stream"]["range"]["start"] == at(0, len("pub packed Packet "))
    assert values["group-layout"] == values[34]
    assert values["counter-input"]["range"]["start"] == at(2, 14)
    assert values["counter-local"]["range"]["start"] == at(4, 4)
    assert values["group-stream"] == values["packet-stream"]
    assert [r["range"]["start"] for r in values["layout-uses"]] == [at(3, len("fn read(src:"))]
    assert not values["order"], values["order"]
    assert values["layout-call"]["uri"] == doc("formats")["uri"]
    assert [r["range"]["end"] for r in values["view-alias"]] == [
        at(7, inspect.index("BE") + 2), at(7, inspect.index("BE[") + 2)]
    assert "data.BE.BE" in [s["label"] for s in values["view-member"]]
    assert values["alias-call"]["uri"] == doc("formats")["uri"]
    assert not values["formats"], values["formats"]
    assert [r["range"]["start"] for r in values["payload"]] == [at(3, payload.rindex("u16le"))]
    for key, lines in [("wire-name", [4, 7, 8]), ("wire-tag", [7, 8]), ("record-tag", [6, 9])]:
        assert [r["range"]["start"]["line"] for r in values[key]] == lines, (key, values[key])
    assert values["wire-call"]["uri"] == doc("wire_methods")["uri"]
    assert values["nested-field"]["range"]["start"] == at(2, 22)
    assert values["imported-size"]["uri"] == doc("wire_methods")["uri"]
    assert values["group-extent"]["range"]["start"] == at(14, 17)
    assert values["group-name"]["range"]["start"] == at(16, 15)
    assert {s["label"] for s in values[42]} == {"input.len", "input.stride"}, values[42]
    assert {s["label"] for s in values[43]} == {"state.tag"}, values[43]
    assert {s["label"] for s in values[44]} == {"box.data.len", "box.data.capacity"}, values[44]
    assert values["box-view"]["contents"]["value"] == "item: `my-box`<word>"
    assert values[106] == {**doc("boxes"), "range": {"start": at(0, 11), "end": at(0, 19)}}
    assert values[107] == {**doc("boxes"), "range": {"start": at(0, 23), "end": at(0, 27)}}
    for id in (27, 28):
        assert values[id]["activeParameter"] == 2, values[id]
        inputs = values[id]["signatures"][0]["parameters"]
        assert len(inputs) == 3 and inputs[0]["label"].startswith("edit acc"), inputs
    assert values[36]["activeParameter"] == 2, values[36]
    assert values[86]["activeParameter"] == 3, values[86]
    assert values[87]["activeParameter"] == 6, values[87]
    assert values[87]["signatures"][0]["label"].count("right.y") == 3, values[87]
    active = [values[n]["activeParameter"] for n in (88, 89, 90)]
    assert active == [3, 4, 2], active
    assert [s["label"] for s in values[91]] == ["left.x", "left.y"], values[91]
    assert values[92]["contents"]["value"] == "left.x: word", values[92]
    assert values[93]["range"]["start"] == at(9, len("record Box ")), values[93]
    assert values[94]["range"]["start"] == at(12, len("fn ")), values[94]
    assert values[95]["activeParameter"] == 3, values[95]
    assert values[96]["activeParameter"] == 1, values[96]
    assert len(values[96]["signatures"][0]["parameters"]) == 2, values[96]
    assert values[116] == values[96]
    assert {r["range"]["start"]["line"] for r in values[97]} == {16, 18, 21}, values[97]
    assert [values[n]["range"]["start"]["line"] for n in (98, 99)] == [2, 3]
    assert values[30]["contents"]["value"] == values[27]["signatures"][0]["label"]
    assert values[29]["activeParameter"] == 2 and len(values[29]["signatures"][0]["parameters"]) == 4
    reports = [m["params"] for m in messages if m.get("method") == "textDocument/publishDiagnostics"]
    middle_reports = [r for r in reports if r["uri"] == doc("middle")["uri"]]
    assert any(r["version"] == 2 and r["diagnostics"][0]["range"]["start"] == at(3, utf16("  /* 🍋 */ return "))
               for r in middle_reports if r["diagnostics"]), middle_reports
    assert any(r["version"] == 3 and r["diagnostics"] for r in middle_reports)
    assert not middle_reports[-1]["diagnostics"]
    raw = next(r for r in reports if r["uri"] == doc(physical)["uri"])
    assert raw["version"] == 1
    issue, = raw["diagnostics"]
    assert issue["code"] == "S_CORE_REJECTED", issue
    assert issue["range"] == {"start": at(1, 0), "end": at(1, utf16(raw_row))}, issue
    loan = next(r for r in reports if r["uri"] == doc(client)["uri"])
    issue, = loan["diagnostics"]
    assert issue["code"] == "S_FRAME_ORIGIN" and "Copy its value to a local" in issue["message"], issue
    assert (issue["data"]["rule"], issue["data"]["category"]) == ("S-FRAME-001", "semantic"), issue
    assert issue["range"] == {"start": at(2, utf16(arg)), "end": at(2, utf16(arg + "n"))}, issue
    callee, supplier = issue["relatedInformation"]
    for info, row in ((callee, 2), (supplier, 0)):
        assert info["location"] == dict(uri=doc("fees")["uri"], range={
            "start": at(row, 0), "end": at(row, utf16(fee_source.splitlines()[row]))}), info
    assert "parameter 'x'" in callee["message"] and "Fee" in supplier["message"], issue
    print("LSP navigation, completion, UTF-16 edits, dependency refresh and Core diagnostics passed")


def provider_session(work, explicit):
    library, leaf, client = [work / (name + ".vive") for name in ("library", "leaf", "client")]
    library.write_text("pub import leaf (read)\n")
    leaf.write_text("pub fn read(n:word):word\n  return n\n")
    body = "pub fn run(n:word):word\n  return read(n)\n"
    source = ("import proc read\n" if explicit else "import library (read)\n") + body
    changed = ("import proc read\nimport proc preview\n" if explicit else "import library (read, preview)\n") + body

    def opened(file, text):
        return message("textDocument/didOpen", dict(textDocument=dict(
            uri=file.as_uri(), text=text, languageId="vive", version=1)))

    calls = [message("initialize", {"capabilities": {}}, 1), message("initialized", {}),
             opened(client, source), opened(leaf, leaf.read_text().replace("read", "renamed")),
             message("textDocument/didChange", dict(textDocument=dict(uri=leaf.as_uri(), version=2),
                 contentChanges=[dict(text=leaf.read_text().replace("return n", "return bad"))])),
             message("textDocument/didClose", dict(textDocument=dict(uri=leaf.as_uri()))),
             opened(leaf, leaf.read_text() + leaf.read_text().replace("read", "preview")),
             opened(library, "pub import leaf (read, preview)\n"),
             message("textDocument/didChange", dict(textDocument=dict(uri=client.as_uri(), version=2),
                 contentChanges=[dict(text=changed)])),
             message("vive/inspect", dict(textDocument=dict(uri=client.as_uri(), version=2),
                 entry="run", position=at(3 if explicit else 2, 2),
                 trials=["return read(n)", "return preview(n)"]), 3),
             message("shutdown", id=2), message("exit")]
    options = ["--core-library", library] if explicit else []
    out = subprocess.run([SERVER, *options], input=b"".join(calls), capture_output=True, check=True)
    events = list(replies(BytesIO(out.stdout)))
    reports = [m["params"] for m in events if m.get("method") == "textDocument/publishDiagnostics"]
    missing, invalid = [(r["uri"], d) for r in reports for d in r["diagnostics"]]
    assert missing[0] == (library if explicit else client).as_uri()
    assert missing[1]["code"] == "S_IMPORT" and "read" in missing[1]["message"]
    assert invalid[0] == leaf.as_uri() and invalid[1]["range"]["start"]["line"] == 1
    for file in (client, leaf):
        assert not next(r for r in reversed(reports) if r["uri"] == file.as_uri())["diagnostics"]
    same, changed = next(m["result"] for m in events if m.get("id") == 3)["trials"]
    assert same["sameBody"] and changed["admitted"] and not changed["sameBody"], (same, changed)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="vive {editor} ") as tmp:
        session(Path(tmp).resolve())
        for explicit in (False, True):
            provider_session(Path(tmp).resolve(), explicit)
