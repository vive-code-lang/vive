"""Link a catalog through source imports and an archived provider."""
import json
import subprocess

from check import HERE, invoke, run
from scoped_imports import package


def package_codes(tmp):
    """A C enum and Vive dispatch share ordinals even without provider bodies."""
    tags, app, cache = tmp/'tags', tmp/'dispatch', tmp/'dispatch-cache'
    tags.mkdir()
    app.mkdir()
    (tags/'vive.toml').write_text('[package]\nlanguage="1"\nname="tags"\nversion="1"\n')
    # The two mutually importing readers both depend on an earlier projection.
    palette = tags/'palette.vive'
    colors = """pub static codes ColorDark c columns key:bytes
  static for (shade, key) in [(Blue, "sky"), (Black, "ink")]
    shade key
"""
    palette.write_text(colors)
    (tags/'codes.vive').write_text("""pub import palette (ColorDark)
import getter as reader
pub record EntrySize Large:u8 derive copy forget
pub record Sizes<T> Small:T Large:T derive copy forget
record Hidden Large:word derive copy forget
pub codes `io-ITEM-result` c = IoEnd=17
pub codes Limit c lookup read_limit columns id:u8 = 0 a:f32 b:f64
  (Low Floor) id: be"\\x07" -0.0 0.5
pub codes Kind c VIVE_CODES_KIND lookup kind_decode = Other ITEM Small=0x21 Large Sqall FirstTag MultiwordTestCase=65535 MultiwordTestCode
""")
    (tags/'getter.vive').write_text("""pub import codes (ColorDark, EntrySize, Sizes, Limit, Kind, `io-ITEM-result`, kind_decode, read_limit)
fn advance(
  edit n:word
) = core
columns:
  add n n 1
signature: return ok
end
pub codes Channel c VIVE_CODES_CHANNEL lookup channel by label columns kind = Large fallback:u8<Kind> label:bytes = one
  First Small Other
  Second Other label: (b"\\xff" "A\\0" "7")
pub codes ChannelKey lookup io_key by spelling columns spelling:bytes
  (input # )
output) ("io/" ..
"\\0")
pub table Calibration
  columns value:f32 offset group:u16
  -0.0 22 33
  1.000000059604644775390625000000000001 be"}\\x00" 65535
pub table adjustment f64
  -0.0 1/4
pub codes Sample c VIVE_CODES_SAMPLE columns gain:f32 delay:f64=0 note:bytes=""
  Zero -0.0 -5e-324 ""
  Near 1.00000005960464477539062500001 -1.00000000000000011102230246251565404236316680908203126 "x"
  Far 1e999 -0.0 note: "x"
  Whole 18014399583223809 -16 "x"
  TieDown 16_777_217/16_777_216 9007199254740993/9007199254740992 "x"
  TieUp -16777219/16777216 -9007199254740995/9007199254740992 "x"
  Third -0/7 1/3 "x"
codes BaseGroups = Light=17
pub static codes Groups
  static for group wire in BaseGroups
    (group =
wire)
  Dark=3
pub codes ColorLight columns key:bytes=bright
  Yellow
pub static codes Index c lookup index_key by label columns group:u8<Groups> id:u16 label:bytes
  order by name
  /* Hidden directives
  static for member in Unknown
    member 1 1 "hidden"
  */
  static for (kind,book) in [
    (Light, ColorLight),
    (Dark, ColorDark),
  ]
    static for (member,text) in {book}
      member kind {book}::{member} text
pub static codes Tokens lookup token_key columns row:u16
  order by name
  static for member in Index
    (alias_{member} member) Index::{member}
namespace
  arithmetic wrapping
  static for (member,n) in Tokens
    arithmetic checked
    fn token_{member}() -> value:word => n
  pub fn next_token(tag:word) -> value:word
    next := tag + 1
    static for member in Tokens
      if next == Tokens::{member}
        return token_{member}()
    fail
pub record Counts cells:array<word,Kind::*.len> marks:array<word,Limit::*.len> derive copy forget
pub fn mark(edit slot:word)
  slot = 1
type Size = EntrySize
signature: result:word
pub family Select(operation)
  pub fn operation() -> result
    tag:u8 := Kind::Small
    Kind := Size(tag)
    return word(Kind.Large)
""")
    (tags/'labels.vive').write_text("""pub codes Pieces columns value:bytes
  Initial b"\\xffA"
  Ending b"\\x007"
pub codes Labels columns label:bytes ordinal:u16<Labels> = First
  First "one" ordinal: First
pub sealed variant Readout<T> = Empty | Sampled value:T derive copy forget
pub fn readout(n:word):Readout<word> => Sampled(n)
pub codes Variant columns current = First kind:u8<Labels> = First
  (Start
Resume) kind: First
""")
    # Run identical column lookups in the source provider and its archive consumer.
    reporting = """static codes ReportedKey lookup key_reported by text columns text:bytes
  static for (part,tag) in [(Pieces,Ending)]
    (first second expand
fragment) (.. "/" ..Labels.label
..{part}.value {part}::{tag}.value)
static for (member,wire,_,_) in Channel
  fn reported_{member}() -> n:word => wire
fn reported_at_end(row: ref<array<word,Kind::Small>>) -> value:word => row[32]
fn reported_channel(row:ref<array<word,Channel::*.len>>) -> value:word => row[1]
fn reported_count(rows:ref<array<Counts,Index::*.len>>) -> n:word => rows[2].cells[7]
fn keys<T>(row:ref<Sizes<T>>) -> result:word
  n := 0
  static for f in [Large Small]
    label := nameof(row.{f})
    n = 100 * n + kind_decode(label)
  return n
pub fn reported() -> value:word
  gain := Calibration::value[1]
  loss := adjustment[0]
  guard gain.bits == 0x3f800001 && loss.bits == 0x8000000000000000
  guard Calibration::group[1] == 65535 && Calibration::offset[1] == 32000
  sizes := Sizes<word>(0,0)
  guard keys<word>(&sizes) == 3433
  low := Limit::a[Limit::Low]
  high := Limit::b[Limit::Floor]
  guard read_limit("Floor") == 1 && Limit::id[1] == 7
  observation := readout(7)
  guard observation.tag == Readout::Sampled && Readout::*.len == 2
  guard Variant::current[0] == Labels::First
  guard Variant::Resume == 1 && Variant::kind[1] == Labels::First
  guard Limit::id[0] == 7 && low.bits == 0x80000000 && high.bits == 0x3fe0000000000000
  guard Kind::*.len == 8 && Index::*.len == 3
  guard next_token(18446744073709551615) == 0
  guard next_token(1) == 2
  guard token_key("Black") == 0, token_key("alias_Blue") == 4, Tokens::row[4] == 1
  guard index_key("ink") == 0
  guard Index::group[0] == 3 && Index::id[0] == 1
  guard index_key(Index::label[2]) == 2
  guard io_key("io/input\\0") == 0, io_key("io/output\\0") == 1
  guard key_reported(b"second/one\\xffA\\x007\\x007") == 1
  guard key_reported(b"expand/one\\xffA\\x007\\x007") == 2
  guard Index::group[2] == 17 && Tokens::row[2] == 2
  static for (_,left) in Groups
    static for (_,right) in Groups
      if left < right
        guard left == Groups::Dark
  sum := 0
  static for (member,text,ordinal) in Labels
    guard Labels::{member} == ordinal
    guard channel(text) == Channel::{member}
  empty := Sample::Zero.note
  guard empty.len == 0
  guard index_key(ColorLight::Yellow.key) == 2
  static for (member,wire,fallback,text) in Channel
    guard fallback == Kind::Other
    guard kind_decode(nameof(Kind, wire)) == wire
    guard channel(text) == Channel::{member}
    guard channel(Channel::{member}.label) == Channel::{member}
    guard reported_{member}() == wire
    sum = sum * 100 + wire
  let counts:array<Counts,3>, cells:array<word,Kind::*.len>, marks:array<word,Limit::*.len>
  array.fill cells sum
  array.fill marks sum
  item := Counts(move cells, move marks)
  mark(edit item.marks[Limit::Floor])
  guard item.marks[1] == 1
  array.fill counts item
  guard reported_count(counts) == sum
  let row:array<word,33>
  array.fill row sum
  return reported_at_end(row)
"""
    catalogs = ("Calibration, adjustment, Channel, ChannelKey, ColorDark, ColorLight, Counts, Groups, "
                "Index, Kind, Limit, `io-ITEM-result`, Sample, Sizes, Tokens, mark, next_token, kind_decode, read_limit, channel, io_key, index_key, token_key")
    (tags/'lib.vive').write_text(f"""pub import getter ({catalogs}, Select)
pub import labels (Labels, Pieces, Readout, readout, Variant)
instantiate Select(selected)
""" + reporting)
    assert invoke(tags, cache, 'run', '--entry', 'reported') == {'status': 'ok', 'result': 3334}
    assert invoke(tags, cache, 'run', '--entry', 'selected') == {'status': 'ok', 'result': 33}
    (app/'vive.toml').write_text('[package]\nlanguage="1"\nname="dispatch"\nversion="1"\n'
        '[dependencies]\ntags={artifact="../tags.vpkg"}\n[exports]\nsize="vive_size"\n'
        'read_kind="vive_read"\nknown="vive_known"\nsubset="vive_subset"\nrank="vive_rank"\nspell="vive_spell"\nreplay="vive_replay"\nroute="vive_route"\ncolor_id="vive_color"\nsample="vive_sample"\n')
    (app/'lib.vive').write_text(f"import tags as book ({catalogs}, Labels, Pieces, Readout, readout, Variant)\n" + """family Choose(big)
  pub fn size(tag:word) -> value:word
    match tag
      Kind::ITEM | Kind::Small => return 4
      big => return 8
      _ => fail
instantiate Choose(Kind::Large)
pub fn read_kind(name:bytes) -> tag:word => kind_decode(name)
pub fn known(tag:word) -> yes:word => word(tag in Kind::*)
pub fn subset(tag:word) -> yes:word
  if tag in Kind::[] || tag in Kind::[Large, ITEM, Large]
    return 1
  return 0
pub fn spell(tag:word) -> value:word
  text := nameof(Kind, tag)
  return kind_decode(text)
pub fn rank(tag:word) -> position:word
  i := 0
  static for member in Kind
    if tag == Kind::{member}
      return i
    i = i +% 1
  fail
pub fn color_id(name:bytes) -> id:word => index_key(name)
pub fn route(name:bytes) -> kind:word
  id := channel(name)
  Channel := nameof(Channel, id)
  guard Channel.len == 5 + id
  guard channel(book.Channel::label[id]) == id
  return book.Channel::kind[id]
pub fn sample(id:word) -> gain:word, delay:word
  note := Sample::note[id]
  guard note.len == word(id != 0)
  x := Sample::gain[id]
  y := Sample::delay[id]
  return x.bits, y.bits
""" + reporting.replace('reported', 'replay').replace('ReportedKey','ReplayKey'))
    # The cached provider, derived labels and header-only consumer
    # all follow a change to the imported default and its undo.
    getter = tags/'getter.vive'
    original = getter.read_text()
    for default, name, absent in (('bright', 'bright', 'Yellow'), ('..', 'Yellow', 'bright'), ('bright', 'bright', 'Yellow')):
        getter.write_text(original.replace('key:bytes=bright', 'key:bytes=' + default))
        invoke(tags, cache, 'pack', '-o', tmp/'tags.vpkg')
        invoke(app, cache, 'build', '--kind', 'static', '--header', tmp/'tags.h', '-o', tmp/'libtags.a')
        for cc in ('cc', 'c++'):
            subprocess.run([cc, '-I', tmp, HERE / 'catalog-client.c', tmp / 'libtags.a',
                            '-o', tmp / 'use'], check=True)
            subprocess.run([tmp/'use', name, absent], check=True)

    source = app/'lib.vive'
    valid = source.read_text()
    source.write_text(valid + "\npub fn measured(i:word):word => word(Calibration::group[i])\n")
    invoke(app, cache, "run", "--entry", "measured", "--inputs", "1", error="--body 'Calibration.group'")
    invoke(tags, cache, "pack", "--body", "Calibration.group", "-o", tmp / "tags.vpkg")
    assert invoke(app, cache, "run", "--entry", "measured", "--inputs", "1")["result"] == 65535
    source.write_text(valid.replace('{part}::{tag}.value', 'Labels::First.ordinal'))
    invoke(app, cache, 'check', error="expected a bytes column 'Labels::First.ordinal'")
    source.write_text(valid.replace('{part}::{tag}.value', 'Pieces::Absent.value'))
    invoke(app, cache, 'check', error="unknown code 'Pieces::Absent'")
    source.write_text(valid.replace('..Labels.label', '..Labels.ordinal'))
    invoke(app, cache, 'check', error="expected a bytes column 'Labels.ordinal'")
    source.write_text(valid.replace('..Labels.label', '..ReplayKey.text'))
    invoke(app, cache, 'check', error="unknown code family 'ReplayKey'")
    for invalid, error in (('Kind::[Missing]', "unknown code 'Kind::Missing'"),
                           ('Missing::[]', "unknown code family 'Missing'")):
        source.write_text(valid.replace('Kind::[]', invalid))
        invoke(app, cache, 'check', error=error)
    source.write_text(valid.replace('nameof(row.{f})', 'nameof(row.Missing)'))
    invoke(app, cache, 'check', error="unknown field 'Missing'")
    source.write_text(valid + 'fn hidden(r:ref<Hidden>) -> n:word => kind_decode(nameof(r.Large))\n')
    invoke(app, cache, 'check', error="unknown record 'Hidden'")
    source.write_text(valid)

    codes = tags/'codes.vive'
    original = codes.read_text()
    palette.write_text("import codes as issue\n" + colors)
    invoke(tags, cache, 'check', error="unknown table or code family 'ColorDark'")
    palette.write_text(colors)
    codes.write_text(original.replace('pub import palette (ColorDark)', ''))
    invoke(tags, cache, 'check', error="unknown table or code family 'ColorDark'")
    row = next(n for n, text in enumerate(original.splitlines(), 1) if '(Low Floor)' in text)
    codes.write_text(original.replace('(Low Floor)', '(Low Low)'))
    invoke(tags, cache, 'check', error=f"{codes.name}:{row}:1: S_SYNTAX: duplicate code 'Limit::Low'")
    codes.write_text(original)
    getter = tags/'getter.vive'
    original = getter.read_text()
    getter.write_text(original.replace('offset group:u16', 'offset group:u16<Kind>'))
    invoke(tags, cache, 'check', error="unknown column type 'u16<Kind>'")
    getter.write_text(original.replace('Light=17', 'Light=17 Extra=3'))
    invoke(tags, cache, 'check', error="duplicate value 3 in 'Groups'")
    getter.write_text(original.replace('  Yellow\n', '  Black\n'))
    invoke(tags, cache, 'check', error="duplicate code 'Index::Black'")
    getter.write_text(original.replace('key:bytes=bright', 'key:bytes=bright kind'))
    invoke(tags, cache, 'check', error="missing type for code column 'kind'")
    getter.write_text(original.replace('= Large fallback', '= MultiwordTestCode fallback'))
    invoke(tags, cache, 'check', error="column 'kind': 'Kind::MultiwordTestCode' does not fit u8")
    for value, error in (('ky', "fragment 'ky': expected a text or byte literal"),
                         (r'b"\x4" "1"', 'expected two hex digits')):
        getter.write_text(original.replace('"io/" ..', '"io/" ' + value))
        invoke(tags, cache, 'check', error=error)
    for key, error in ((r'b"\xff\x41\07"', "duplicate"), ('""', "empty")):
        getter.write_text(original.replace('label:bytes = one', 'label:bytes = ' + key))
        invoke(tags, cache, 'check', error=error + " lookup key")
    for invalid in ('1e-', '0x80000000', '1/0', '-2/-3', '1.5/3'):
        getter.write_text(original.replace('Zero -0.0', 'Zero ' + invalid))
        invoke(tags, cache, 'check', error="column 'gain': expected a decimal f32 literal")
    for cells, label in (('missing: Small Other', 'missing'), ('fallback: Other', 'fallback'),
                         ('kind: Small kind: Large Other', 'kind'), ('Other label:', 'label'),
                         ('Other label: "one" kind: Small', 'kind')):
        getter.write_text(original.replace('First Small Other', 'First ' + cells))
        invoke(tags, cache, 'check', error=f"'{label}:'")
    row = original.splitlines().index('  First Small Other') + 1
    for value, error in (("MultiwordTestCode", f"{getter.name}:{row}:1: S_SYNTAX: column 'kind': 'Kind::MultiwordTestCode' does not fit u8"),
                         ("Absent", "unknown code 'Kind::Absent'"),
                         ("Channel::Second", "expected a member of 'Kind'")):
        getter.write_text(original.replace('First Small', 'First ' + value))
        invoke(tags, cache, 'check', error=error)


def named_column(tmp):
    rates = package(tmp, "rates", 'pub import "middle.vive" (Day as Rate)\n', module="prices")
    (rates / "middle.vive").write_text('pub import "book.vive" (Price as Day)\n')
    (rates / "book.vive").write_text("pub table Price\n  columns amount:u16\n  9\n")
    manifest = rates / "vive.toml"
    manifest.write_text(manifest.read_text().replace('["lib.vive"]', '["lib.vive","book.vive","middle.vive"]'))
    selector = "prices.Rate.amount"
    pack = (rates, tmp / "cache", "pack", "--body", selector, "-o", tmp / "rates.vpkg")
    book = rates / "book.vive"
    original = book.read_text()
    before = invoke(rates, tmp / "cache", "interface")
    book.write_text(original.replace("amount:u16", "amount:f32"))
    assert invoke(rates, tmp / "cache", "interface") != before
    book.write_text(original)
    invoke(*pack)
    with manifest.open("a") as f:
        f.write('[[module]]\nname="prices.Rate"\nsources=["other.vive"]\n')
    (rates / "other.vive").write_text("pub fn amount(i:word):u16 => 19\n")
    invoke(*pack, error="ambiguous --body " + selector)
    assert invoke(rates, tmp / "cache", "run", "--entry", selector, "--inputs", "0")["result"] == 19


def spelling_review(tmp):
    """Saved catalog members constrain the spelling of the provider’s tags."""
    source = """pub codes Tag = A=7 Z=9
codes Noise = Private=3
pub record Row x y:word derive copy forget
pub fragment Names(place out, i)
  first := word(nameof(Tag,7)[0])
  current := nameof(Tag,i)
  row := Row(2,8)
  field := nameof(row.x)
  out = first +% word(current[0]) +% word(field[0])
"""
    words = package(tmp, "words", source)
    app = package(tmp, "names", """import words (Names)
pub import words (Tag as Events)
codes Tag = Q=7 W=9
pub fn read(i:word) -> n:word
  expand Names(n,i)
""", "words")
    cache = tmp / "names-cache"
    manifest = app / "vive.toml"
    unpinned = manifest.read_text()
    pin = invoke(app, cache, "contract", "--entry", "Events")
    (app / "names.json").write_text(json.dumps(pin))
    for old, new, total in (("Private=3", "Other=4", 275), ("A=7", "B=7", 276),
                            ("Z=9", "Y=9", 274), ("row.x", "row.y", 276),
                            ("nameof(Tag,7)[0]", "Tag::A", 217)):
        (words / "lib.vive").write_text(source.replace(old, new))
        manifest.write_text(unpinned)
        assert invoke(app, cache, "run", "--entry", "read", "--inputs", "9")["result"] == total
        manifest.write_text(unpinned.replace("[package]", '[package]\ncontract="names.json"'))
        invoke(app, cache, "check", error="Events.codes changed" if old in ("A=7", "Z=9") else None)


def variant_spelling_review(tmp):
    source = """family Declare(name)
  pub variant name = A | Later
instantiate Declare(Choice)
"""
    cases = package(tmp, "cases", source)
    app = package(tmp, "buyer", """pub import cases (Choice)
pub fn head():word => word(nameof(Choice,0)[0])
""", "cases")
    cache = tmp / "cases-cache"
    manifest = app / "vive.toml"
    live = manifest.read_text()
    pin = invoke(app, cache, "contract", "--entry", "Choice")
    (app / "review.json").write_text(json.dumps(pin))
    for body, answer, changed in ((source, 65, False), (source.replace(" A |", " B |"), 66, True),
                                  (source.replace("Declare", "Issue"), 65, False)):
        (cases / "lib.vive").write_text(body)
        invoke(cases, cache, "pack", "-o", tmp / "cases.vpkg")
        for dep in (live, live.replace('"../cases"', '{artifact="../cases.vpkg"}')):
            manifest.write_text(dep)
            assert invoke(app, cache, "run", "--entry", "head")["result"] == answer
            manifest.write_text(dep.replace("[package]", '[package]\ncontract="review.json"'))
            invoke(app, cache, "check", error="Choice.type changed" if changed else None)


def qualified_count(tmp):
    colors = package(tmp, "colors", "import palette as p\n"
                     "pub fn caller(xs:ref<array<u8,p.Color::Blue+1>>) -> n:word => 0\n")
    (colors / "palette.vive").write_text("pub codes Color = Blue Blue\n")
    invoke(colors, tmp / "cache", "check", error="palette.vive:1:1: S_SYNTAX: duplicate code 'Color::Blue'")


if __name__ == "__main__":
    run(package_codes, named_column, qualified_count, spelling_review, variant_spelling_review)
