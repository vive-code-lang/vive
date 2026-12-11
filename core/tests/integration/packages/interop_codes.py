"""Link a catalog through source imports and an archived provider."""
import subprocess

from check import run
from mixed_check import command


def package_codes(tmp):
    """A C enum and Vive dispatch share ordinals even without provider bodies."""
    tags, app, cache = tmp/'tags', tmp/'dispatch', tmp/'dispatch-cache'
    tags.mkdir()
    app.mkdir()
    (tags/'vive.toml').write_text('[package]\nname="tags"\nversion="1"\n')
    # The two mutually importing readers both depend on an earlier projection.
    palette = tags/'palette.vive'
    colors = """static codes ColorDark c
  columns
    key:bytes
  static for (shade, key) in [(Blue, "sky"), (Black, "ink")]
    shade key
end
"""
    palette.write_text(colors)
    (tags/'codes.vive').write_text('imports palette getter\n'
                                  'record EntrySize Large:u8 derive copy forget\n'
                                  'record Sizes<T> Small:T Large:T derive copy forget\n'
                                  'private record Hidden Large:word derive copy forget\n'
                                  'codes Limit c lookup read_limit\n  columns id:u8 = 0 a:f32 b:f64\n  (Low Floor) id: 7 -0.0 0.5\nend\n'
                                  'namespace kind\ncodes Kind c VIVE_CODES_KIND lookup decode = '
                                  'Other ITEM Small=0x21 Large Sqall '
                                  'FirstTag MultiwordTestCase=65535 MultiwordTestCode\n')
    (tags/'getter.vive').write_text("""import codes.vive
columns: kind fallback:u8<Kind> label:bytes
private proc advance in n:word ok = err =
columns:
  add n n 1
signature: return ok
end
codes Channel c VIVE_CODES_CHANNEL lookup channel by label columns kind = Large fallback label = one
  First Small Other
  Second Other label: ("\\xff" "A\\0" "7")
codes ChannelKey lookup io_key by spelling
  columns spelling:bytes
  (input output) ("io/" .. "\\0")
end
table Calibration
  columns value:f32 offset group:u16
  -0.0 22 33
  1.000000059604644775390625000000000001 32000 65535
end
table adjustment f64
  -0.0 1/4
end
codes Sample c VIVE_CODES_SAMPLE
  columns gain:f32 delay:f64=0 note:bytes=""
  Zero -0.0 -5e-324 ""
  Near 1.00000005960464477539062500001 -1.00000000000000011102230246251565404236316680908203126 "x"
  Far 1e999 -0.0 note: "x"
  Whole 18014399583223809 -16 "x"
  TieDown 16_777_217/16_777_216 9007199254740993/9007199254740992 "x"
  TieUp -16777219/16777216 -9007199254740995/9007199254740992 "x"
  Third -0/7 1/3 "x"
end
codes BaseGroups = Light=17
static codes Groups =
  static for group wire in BaseGroups
    group=wire
  Dark=3
columns: key:bytes group:u8<Groups> id:u8 label:bytes
codes ColorLight
  columns key=bright
  Yellow
end
static codes Index c lookup index_key by label columns group id:u16 label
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
static codes Tokens lookup token_key
  columns row:u16
  order by name
  static for member in Index
    (alias_{member} member) Index::{member}
end
arithmetic wrapping
static for (member,n) in Tokens
  arithmetic checked
  private fn token_{member}() -> value:word = n
fn next_token tag:word -> value:word
  next = tag + 1
  static for member in Tokens
    if next == Tokens::{member}
      return token_{member}()?
  fail
arithmetic checked
record Counts cells:array<word,Kind.len> marks:array<word,Limit.len> derive copy forget
fn mark(edit slot:word)
  slot = 1
type Size = EntrySize
family Select operation
  fn operation() -> result:word
    let tag:u8
    tag = Kind::Small
    let Kind:Size
    pack Kind tag
    return Word(Kind.Large)
""")
    (tags/'labels.vive').write_text('''frame module labels;
codes(Pieces) {
  columns(value:bytes);
  Initial("\\xffA");
  Ending("\\x007");
}
codes(Labels) {
  columns(label:bytes,ordinal:u16<Labels> = First);
  First("one", ordinal: First);
}
codes(Variant) {
  columns(current = First,kind:u8<Labels> = First);
  (Start Resume)(kind: First);
}
''')
    # Both declaration syntaxes must also work from an archived header.
    reporting = """codes: Groups, Limit
static codes ReportedKey lookup key_reported by text columns text:bytes
  static for (part,tag) in [(Pieces,Ending)]
    (first second) (.. "/" ..Labels.label ..{part}.value {part}::tag.value)
static for (member,wire,_,_) in Channel
  private fn reported_{member}() -> n:word = wire
private fn reported_at_end(row: ref<array<word,Kind::Small>>) -> value:word = row[32]?
private fn reported_channel(row:ref<array<word,Channel.len>>) -> value:word = row[1]?
private fn reported_count(rows:ref<array<Counts,Index.len>>) -> n:word = rows[2].cells[7]?
private fn keys<T>(row:ref<Sizes<T>>) -> result:word
  n = 0
  static for f in [Large Small]
    label = nameof(row.f)
    n = 100 * n + kind_decode(label)?
  return n
fn reported() -> value:word
  gain := Calibration.value[1]
  loss := adjustment[0]
  guard gain.bits == 0x3f800001 && loss.bits == 0x8000000000000000
  guard Calibration_group[1] == 65535 && Calibration_offset[1] == 32000
  sizes = Sizes<word>(0,0)
  guard keys<word>(&sizes)? == 3433
  low = Limit_a[::Low]
  high = Limit_b[::Floor]
  guard read_limit("Floor")? == 1 && Limit_id[1] == 7
  guard Variant_current[0] == Labels::First
  guard Variant::Resume == 1 && Variant_kind[1] == Labels::First
  guard Limit_id[0] == 7 && low.bits == 0x80000000 && high.bits == 0x3fe0000000000000
  guard Kind.len == 8 && Index.len == 3
  guard next_token(18446744073709551615)? == 0
  guard next_token(1)? == 2
  guard token_key("Black")? == 0, token_key("alias_Blue")? == 4, Tokens_row[4] == 1
  guard index_key("ink")? == 0
  guard Index_group[0] == 3 && Index_id[0] == 1
  guard index_key(Index_label[2])? == 2
  guard io_key("io/input\\0")? == 0, io_key("io/output\\0")? == 1
  guard key_reported("second/one\\xffA\\x007\\x007")? == 1
  guard Index_group[2] == 17 && Tokens_row[2] == 2
  static for (_,left) in Groups
    static for (_,right) in Groups
      if left < right
        guard left == ::Dark
  sum = 0
  static for (member,text,ordinal) in Labels
    guard Labels::{member} == ordinal
    guard channel(text)? == Channel::{member}
  empty := Sample::Zero.note
  guard !empty.len
  guard index_key(ColorLight::Yellow.key)? == 2
  static for (member,wire,fallback,text) in Channel
    guard fallback == Kind::Other
    guard kind_decode(nameof(Kind, wire))? == wire
    guard channel(text)? == Channel::{member}
    guard channel(Channel::{member}.label)? == Channel::{member}
    guard reported_{member}()? == wire
    sum = sum * 100 + wire
  let counts:array<Counts,3>, cells:array<word,Kind.len>, marks:array<word,Limit.len>
  array.fill cells sum
  array.fill marks sum
  item = Counts(move cells, move marks)
  mark(edit item.marks[::Floor])?
  guard item.marks[1] == 1
  array.fill counts item
  guard reported_count(counts)? == sum
  let row:array<word,33>
  array.fill row sum
  return reported_at_end(row)?
"""
    (tags/'lib.vive').write_text("""imports getter palette
import labels.vive
instantiate Select selected
""" + reporting)
    assert command('run', tags, cache, '--entry', 'reported') == {'status': 'ok', 'result': 3334}
    assert command('run', tags, cache, '--entry', 'selected') == {'status': 'ok', 'result': 33}
    (app/'vive.toml').write_text('[package]\nname="dispatch"\nversion="1"\n'
        '[dependencies]\ntags={artifact="../tags.vpkg"}\n[exports]\nsize="vive_size"\n'
        'read_kind="vive_read"\nknown="vive_known"\nsubset="vive_subset"\nrank="vive_rank"\nspell="vive_spell"\nreplay="vive_replay"\nroute="vive_route"\ncolor_id="vive_color"\nsample="vive_sample"\n')
    (app/'lib.vive').write_text("""family Choose(big)
  fn size tag:word -> value:word
    match tag
      Kind::ITEM | Kind::Small => 4
      big => 8
      _ => fail
instantiate Choose(Kind::Large)
fn read_kind name:bytes -> tag:word = kind_decode(name)?
fn known tag:word -> yes:word = tag in Kind::*
fn subset tag:word -> yes:word
  codes: Kind
  if tag in Kind::[] || tag in ::[Large, ITEM, Large]
    return 1
  return 0
fn spell tag:word -> value:word
  text = nameof(Kind, tag)
  return kind_decode(text)?
fn rank tag:word -> position:word
  codes: Kind
  i = 0
  static for member in Kind
    if tag == ::{member}
      return i
    i = i +% 1
  fail
fn color_id name:bytes -> id:word = index_key(name)?
fn route name:bytes -> kind:word
  id = channel(name)?
  Channel = nameof(Channel, id)
  guard Channel.len == 5 + id
  guard channel(Channel_label[id])? == id
  return Channel_kind[id]
fn sample(id:word) -> gain:word, delay:word
  note = Sample.note[id]
  guard note.len == (id != 0)
  x = Sample.gain[id]
  y = Sample_delay[id]
  return x.bits, y.bits
""" + reporting.replace('reported', 'replay').replace('ReportedKey','ReplayKey'))
    (tmp/'use.c').write_text("""#define SPELL(name, ...) #name,
#define TABLE(name, macro, rows, columns) \\
    static const char *const names_##name[rows] = { macro(SPELL) }; \\
    enum { columns_##name = columns };
#define VIVE_CODE_TABLES(tables) tables(TABLE)
#include "tags.h"
#include <string.h>
#define SAMPLE(name, id, a, b, note) {a, b},
static const struct { float gain; double delay; } values[] = { VIVE_CODES_SAMPLE(SAMPLE) };
enum Kind { VIVE_MEMBERS(KIND) };
enum Limit { VIVE_MEMBERS(LIMIT) };
static const char *const names[] = { VIVE_NAMES(KIND) };
static const char *const dark[] = { VIVE_VALUES(COLOR_DARK) };
#define PAIR(name, index, group, id, label) {group,id},
static const int colors[][2] = { VIVE_CODES_INDEX(PAIR) };
#define COLOR_LABEL(name, index, group, id, label) label,
static const char *const labels[] = { VIVE_CODES_INDEX(COLOR_LABEL) };
#define ROW(name, id, kind, fallback, label) {kind, fallback, label},
static const struct { int kind, fallback; const char *label; } channels[] = { VIVE_CODES_CHANNEL(ROW) };
int main(int argc, char **argv) {
    uint64_t n;
    if (columns_Kind || columns_ColorDark != 1 || columns_Sample != 3) return 1;
    if (sizeof names_Sample / sizeof *names_Sample != 7 || strcmp(names_Kind[2], "Small")) return 1;
    if (argc != 3 || strcmp(labels[2], argv[1])) return 1;
    if (!vive_color((const uint8_t *)argv[1], strlen(argv[1]), &n) || n != 2) return 1;
    if (vive_color((const uint8_t *)argv[2], strlen(argv[2]), &n)) return 1;
    const uint32_t gains[] = {0x80000000, 0x3f800001, 0x7f800000, 0x5a800001,
                              0x3f800000, 0xbf800002, 0x80000000};
    const uint64_t delays[] = {0x8000000000000001, 0xbff0000000000001, 0x8000000000000000, 0xc030000000000000,
                               0x3ff0000000000000, 0xbff0000000000002, 0x3fd5555555555555};
    const unsigned size = sizeof gains / sizeof gains[0];
    for (unsigned i = 0; i < size; ++i) {
        uint32_t gain;
        uint64_t delay, a, b;
        memcpy(&gain, &values[i].gain, sizeof gain);
        memcpy(&delay, &values[i].delay, sizeof delay);
        if (gain != gains[i] || delay != delays[i]) return 1;
        if (!vive_sample(i, &a, &b) || a != gain || b != delay) return 1;
    }
    uint64_t a = 1, b = 2;
    if (vive_sample(size, &a, &b) || a != 1 || b != 2) return 1;
    if (!vive_replay(&n) || n != 3334) return 1;
    if (Large != 34 || MultiwordTestCode != 65536) return 1;
    if (Low != 0 || Floor != 1) return 1;
    if (strcmp(names[2], "Small") || strcmp(names[3], "Large")) return 1;
    if (strcmp(dark[0], "sky") || strcmp(dark[1], "ink")) return 1;
    if (!vive_known(Large, &n) || !n || !vive_known(32, &n) || n) return 1;
    if (!vive_subset(Large, &n) || !n || !vive_subset(ITEM, &n) || !n) return 1;
    if (!vive_subset(Small, &n) || n || !vive_subset(UINT64_MAX, &n) || n) return 1;
    const unsigned char *label = (const unsigned char *)channels[1].label;
    if (colors[0][0] != 3 || colors[0][1] != 1 || colors[2][0] != 17) return 1;
    if (channels[0].fallback != Other || channels[1].fallback != Other) return 1;
    if (!vive_route(label, 4, &n) || n != Large || n != channels[1].kind) return 1;
    if (vive_route((const uint8_t *)"Second", 6, &n) || n != Large) return 1;
    if (label[0] != 255 || label[1] != 'A' || label[2] || label[3] != '7') return 1;
    #define CHECK(name, id) if (!vive_read((const uint8_t *)#name, sizeof(#name)-1, &n) || n != id) return 1;
    VIVE_CODES_KIND(CHECK)
    #define ROUNDTRIP(name, id) if (!vive_spell(id, &n) || n != id) return 1;
    VIVE_CODES_KIND(ROUNDTRIP)
    n = 17;
    if (vive_spell(32, &n) || vive_spell(UINT64_MAX, &n) || n != 17) return 1;
    uint64_t index = 0;
    #define RANK(name, id) if (!vive_rank(id, &n) || n != index++) return 1;
    VIVE_CODES_KIND(RANK)
    const uint8_t *name = (const uint8_t *)" MultiwordTestCode" + 1;
    if (!vive_read(name, 17, &n) || n != MultiwordTestCode) return 1;
    n = 17;
    if (vive_read(name, 0, &n) || vive_read(name, 16, &n) || n != 17) return 1;
    if (vive_read((const uint8_t *)"MultiwordTestCade", 17, &n) || n != 17) return 1;
    if (vive_read((const uint8_t *)"S\\0all", 5, &n) || n != 17) return 1;
    return !(vive_size(Large, &n) && n == 8 && vive_size(ITEM, &n) && n == 4);
}
""")
    # The cached provider, derived labels and header-only consumer
    # all follow a change to the imported default and its undo.
    getter = tags/'getter.vive'
    original = getter.read_text()
    for default, name, absent in (('bright', 'bright', 'Yellow'), ('..', 'Yellow', 'bright'), ('bright', 'bright', 'Yellow')):
        getter.write_text(original.replace('key=bright', 'key=' + default))
        command('pack', tags, cache, '-o', tmp/'tags.vpkg')
        command('build', app, cache, '--kind', 'static', '--header', tmp/'tags.h', '-o', tmp/'libtags.a')
        for cc in ('cc', 'c++'):
            subprocess.run([cc, tmp/'use.c', tmp/'libtags.a', '-o', tmp/'use'], check=True)
            subprocess.run([tmp/'use', name, absent], check=True)

    source = app/'lib.vive'
    valid = source.read_text()
    source.write_text(valid.replace('{part}::tag.value', 'Labels::First.ordinal'))
    command('check', app, cache, error="expected a bytes column 'Labels::First.ordinal'")
    source.write_text(valid.replace('{part}::tag.value', 'Pieces::Absent.value'))
    command('check', app, cache, error="unknown code 'Pieces::Absent'")
    source.write_text(valid.replace('..Labels.label', '..Labels.ordinal'))
    command('check', app, cache, error="expected a bytes column 'Labels.ordinal'")
    source.write_text(valid.replace('..Labels.label', '..ReplayKey.text'))
    command('check', app, cache, error="unknown code family 'ReplayKey'")
    source.write_text(valid + 'codes: Channel, Labels\nfn ambiguous() -> tag:word\n  static for member in [First]\n    tag = ::member\n')
    command('check', app, cache, error="ambiguous code '::First'")
    for invalid, error in (('::[Missing]', "unknown code 'Kind::Missing'"),
                           ('Missing::[]', "unknown code family 'Missing'")):
        source.write_text(valid.replace('Kind::[]', invalid))
        command('check', app, cache, error=error)
    source.write_text(valid.replace('nameof(row.f)', 'nameof(row.Missing)'))
    command('check', app, cache, error="unknown field 'Missing'")
    source.write_text(valid + 'fn hidden(r:ref<Hidden>) -> n:word = kind_decode(nameof(r.Large))?\n')
    command('check', app, cache, error="unknown record 'Hidden'")
    source.write_text(valid)

    codes = tags/'codes.vive'
    original = codes.read_text()
    palette.write_text("import codes.vive\n" + colors)
    command('check', tags, cache, error="unknown code family or record 'ColorDark'")
    palette.write_text(colors)
    codes.write_text(original.replace('imports palette getter', 'import getter.vive'))
    command('check', tags, cache, error="unknown code family or record 'ColorDark'")
    row = next(n for n, text in enumerate(original.splitlines(), 1) if '(Low Floor)' in text)
    codes.write_text(original.replace('(Low Floor)', '(Low Low)'))
    command('check', tags, cache, error=f"line {row}: duplicate code 'Limit::Low'")
    codes.write_text(original)
    getter = tags/'getter.vive'
    original = getter.read_text()
    getter.write_text(original.replace('Light=17', 'Light=17 Extra=3'))
    command('check', tags, cache, error="duplicate value 3 in 'Groups'")
    getter.write_text(original.replace('  Yellow\n', '  Black\n'))
    command('check', tags, cache, error="duplicate code 'Index::Black'")
    getter.write_text(original.replace('columns key', 'columns kind'))
    command('check', tags, cache, error="missing type for code column 'kind'")
    getter.write_text(original.replace('= Large fallback', '= MultiwordTestCode fallback'))
    command('check', tags, cache, error="Channel_kind: 'Kind::MultiwordTestCode' does not fit u8")
    for value, error in (('ky', "fragment 'ky': expected a quoted byte literal"),
                         (r'"\x4" "1"', 'expected two hex digits')):
        getter.write_text(original.replace('"io/" ..', '"io/" ' + value))
        command('check', tags, cache, error=error)
    for key, error in ((r'"\xff\x41\07"', "duplicate"), ('""', "empty")):
        getter.write_text(original.replace('label = one', 'label = ' + key))
        command('check', tags, cache, error=error + " lookup key")
    for invalid in ('1e-', '0x80000000', '1/0', '-2/-3', '1.5/3'):
        getter.write_text(original.replace('Zero -0.0', 'Zero ' + invalid))
        command('check', tags, cache, error="Sample_gain: expected a decimal f32 literal")
    for cells, label in (('missing: Small Other', 'missing'), ('fallback: Other', 'fallback'),
                         ('kind: Small kind: Large Other', 'kind'), ('Other label:', 'label'),
                         ('Other label: "one" kind: Small', 'kind')):
        getter.write_text(original.replace('First Small Other', 'First ' + cells))
        command('check', tags, cache, error=f"'{label}:'")
    row = original.splitlines().index('  First Small Other') + 1
    for value, error in (("MultiwordTestCode", f"line {row}: Channel_kind: 'Kind::MultiwordTestCode' does not fit u8"),
                         ("Absent", "unknown code 'Kind::Absent'"),
                         ("Channel::Second", "expected a member of 'Kind'")):
        getter.write_text(original.replace('First Small', 'First ' + value))
        command('check', tags, cache, error=error)


if __name__ == "__main__":
    run(package_codes)
