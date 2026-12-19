"""Call open interfaces with edits and returned loans from C and C++."""
import shutil
import subprocess

from check import HERE, ROOT, invoke, run
from scoped_imports import package


def native_returns(tmp):
    """Call named and runtime providers through linked and inline entries."""
    project = shutil.copytree(HERE / 'header', tmp/'header')
    cache, lib = tmp/'headers-cache', project/'lib.vive'
    invoke(project, cache, 'build', '--kind', 'static', '--header', tmp/'exports.h', '-o', tmp/'keys.a')
    for cc in ['cc', 'c++']:
        subprocess.run([cc, '-O2', '-I', ROOT/'core/runtime', '-I', project, '-I', tmp,
                        project/'client.c', tmp/'keys.a', '-o', tmp/'keys'], check=True)
        subprocess.run([tmp/'keys'], check=True)
    original = lib.read_text()
    lib.write_text(original.replace('.code(const Key*) value', '.code value'))
    invoke(project, cache, 'check', error='requires one typed pointer')
    lib.write_text(original.replace('noescape fn selected', 'fn selected'))
    invoke(project, cache, 'check', error='retained noescape word input')
    lib.write_text(original.replace('written used:word', 'written used:i32'))
    invoke(project, cache, 'check', error='C length result requires a word')
    lib.write_text(original.replace('const char*', 'char*', 1))
    invoke(project, cache, 'check', error='incompatible C pointer hint')
    lib.write_text(original.replace('*fp(', '*key_at(', 1))
    invoke(project, cache, 'check', error='first live word input')
    lib.write_text(original.replace('out:uint64_t*) value', 'out:uint64_t*) value(size_t)'))
    invoke(project, cache, 'check', error='product result uses its declared C type')
    lib.write_text(original.replace('pub record Item repr C', 'pub record Item'))
    invoke(project, cache, 'check', error='needs repr C')
    lib.write_text(original.replace('end(data)', 'end(item)'))
    invoke(project, cache, 'check', error='named byte view')


def open_edits(tmp):
    """Inline and linked visitors receive the same exclusive object and range."""
    project = tmp/'visitor'
    project.mkdir()
    manifest = """[package]
language = "1"
name = "visitor"
version = "1"
[exports]
apply = "vive_apply"
open_rows = "vive_rows"
total = "vive_total"
[native]
inline = ["vive_apply", "vive_rows"]
headers = { "visitor@1/lib.vive" = "tally.h" }
"""
    source = """pub record Item repr C tag:u8 count:word derive copy forget
interface Visitor
  fn advance(self:ref<Self>, edit current:Item, edit others:mutview<Item>) -> seen:word
pub dynamic Observer = Visitor
extern c noescape fn tally(item:ref<Item>, count:word) -> seen:word = host_tally
fn add_count(item:ref<Item>, count:word):word => tally(item, count)
pub fn total(items:slice<Item>) -> seen:word
  acc := 0
  for item in &items
    acc = add_count(item, acc)
  return acc
pub fn apply(src:ref<Observer>, edit item:Item, edit items:mutview<Item>) -> seen:word
  count := src.advance(edit item, edit items)
  return add_count(&item, count)
pub fn open_rows(src:ref<Observer>, edit item:Item, edit data:mutbytes, n:word) -> seen:word
  let rows:mutview<Item>
  view.open rows data 0 n ?
  return apply(src, edit item, edit rows)
"""
    toml, lib = project/'vive.toml', project/'lib.vive'
    toml.write_text(manifest)
    lib.write_text(source)
    cache = tmp/'visitor-cache'
    invoke(project, cache, 'emit', '-o', tmp/'denied', error='requires host trust')
    toml.write_text(manifest + 'trust = ["visitor@1/lib.vive"]\n')
    (project/'tally.h').write_text("""#pragma once
#include "limit.h"
#ifdef __cplusplus
extern "C" {
#endif
static inline bool host_tally(const vv_obj_Item *item, uint64_t count, uint64_t *seen) {
    *seen = item->field_count + count;
    return item->field_count < LIMIT;
}
#ifdef __cplusplus
}
#endif
""")
    client = tmp/'visitor.c'
    client.write_text("""#include "visitor.h"
#include <assert.h>

static bool advance(const void *state, vv_obj_Item *current, vv_obj_Item *others,
                    size_t length, uint64_t *seen) {
    ++current->field_count;
    if (length) others[length - 1].field_tag = 7;
    else assert(!others);
    *seen = length;
    return *(const bool *)state;
}

int main(void) {
    static const vv_table_vv_obj_Observer table = {advance};
    bool accept = true;
    const vv_obj_Observer observer = {&accept, &table};
    vv_obj_Item items[3] = {0};
    uint64_t seen = 99;
    assert(vive_apply(&observer, items, items + 1, 2, &seen));
    assert(items[0].field_count == 1 && items[2].field_tag == 7 && seen == 3);
    accept = false;
    assert(!(vive_apply)(&observer, items, items + 1, 1, &seen));
    assert(items[0].field_count == 2 && items[1].field_tag == 7 && seen == 3);
    assert(!vive_apply(&observer, items, items, 1, &seen));
    accept = true;
    uint8_t *unaligned = (uint8_t *)(items + 1) + 1;
    assert(!vive_rows(&observer, items, unaligned, sizeof *items, 1, &seen));
    assert(items[0].field_count == 2);
    assert(vive_rows(&observer, items, unaligned, sizeof *items, 0, &seen));
    assert(items[0].field_count == 3 && seen == 3);
    assert(vive_apply(&observer, items, items + 1, 1, &seen) == (4 < LIMIT));
    assert(items[0].field_count == 4 && seen == (4 < LIMIT ? 5 : 3));
    assert((vive_apply)(&observer, items, items + 1, 1, &seen) == (5 < LIMIT));
    assert(items[0].field_count == 5 && seen == (5 < LIMIT ? 6 : 3));
    items[1].field_count = items[0].field_count;
    items[0].field_count = 2;
    assert(vive_total(items, 3, &seen) == (5 < LIMIT));
    assert(seen == (5 < LIMIT ? 7 : 3));
}
""")
    # Changing a transitive include updates the library and both inline callers.
    for cc, limit in [('cc', 4), ('c++', 6)]:
        (project/'limit.h').write_text(f'#define LIMIT {limit}\n')
        plan = invoke(project, cache, 'build', '--kind', 'static', '--header', tmp/'visitor.h', '-o', tmp/'visitor.a')
        assert plan['imported_bodies']['vive_total']
        subprocess.run([cc, '-O2', '-I', ROOT/'core/runtime', '-I', project,
                        client, tmp/'visitor.a', '-o', tmp/'visit'], check=True)
        subprocess.run([tmp/'visit'], check=True)
    lib.write_text(source.replace('tag:u8', 'tag:bool'))
    invoke(project, cache, 'check', error='open edits require unrestricted elements')


def archived_lender(tmp):
    """The packed reader and the local writer must agree on the buffer's disposer."""
    lib, app, cache = tmp/'catalog', tmp/'catalog-client', tmp/'catalog-cache'
    lib.mkdir()
    app.mkdir()
    trust = '[native]\ntrust = ["catalog@1/lib.vive"]\n'
    (lib/'vive.toml').write_text('[package]\nlanguage="1"\nname="catalog"\nversion="1"\n' + trust)
    (lib/'lib.vive').write_text("""type Labels = bytes[]
pub dynamic Reader(catalog)
  fn get() -> offsets:&buffer<u8>, labels:Labels
pub fn read_label(r:ref<Reader>) -> first:word
  offsets, labels := r.get()
  label := labels[word(offsets[0])]
  return word(label[0])
""")
    invoke(lib, cache, 'pack', '-o', tmp/'catalog.vpkg')
    (app/'vive.toml').write_text("""[package]
language = "1"
name = "client"
version = "1"
[dependencies]
catalog = { artifact = "../catalog.vpkg" }
[exports]
select_label = "vive_select"
read_label = "vive_read"
""" + trust)
    (app/'lib.vive').write_text("""pub import catalog (Reader, read_label)
pub fn select_label(edit offsets:buffer<u8>)
  buffer.reserve offsets 1 ?
  chosen := u8(1)
  buffer.put offsets chosen ?
""")
    invoke(app, cache, 'build', '--kind', 'static', '--header', tmp/'labels.h', '-o', tmp/'labels.a')
    client = tmp/'labels.c'
    client.write_text("""#include "labels.h"
#include <assert.h>
static bool get(const void *p, const vv_buffer_state **offsets, const vv_bytes **labels, size_t *n) {
    static const uint8_t bytes[] = {42};
    static const vv_bytes rows[] = {{NULL, 0}, {bytes, sizeof bytes}};
    *offsets = p;
    *labels = rows;
    *n = 2;
    return true;
}
int main(void) {
    vv_buffer_state offsets = {0};
    const vv_table_vv_obj_Reader table = {get};
    const vv_obj_Reader reader = {&offsets, &table};
    uint64_t value = 0;
    assert(vive_select(&offsets) && vive_read(&reader, &value) && value == 42);
    vv_buffer_state_dispose(&offsets);
}
""")
    subprocess.run(['cc', '-I', ROOT/'core/runtime', client, tmp/'labels.a', '-o', tmp/'read'], check=True)
    subprocess.run([tmp/'read'], check=True)


def inline_disposer_group(tmp):
    """A second host sharing the buffer disposer also pins its inline definitions."""
    cache, archive = tmp / "pricing-cache", tmp / "packed.vpkg"
    rates = package(tmp, "rates", "pub fn fee(n:word):word => n +% 3\n")
    packed = package(tmp, "packed", "pub import rates (fee)\npub fn quote(n:word):word => fee(n)\n", "rates")
    buyer = package(tmp, "buyer", """import packed (fee, quote)
pub fn pay(edit data:buffer<u8>, n:word):word => quote(n)
pub fn current(data:&buffer<u8>, n:word):word => fee(n)
""", "rates")
    with (buyer / "vive.toml").open("a") as f:
        f.write('packed={artifact="../packed.vpkg"}\n[exports]\ncurrent="vive_rate"\npay="vive_pay"\n'
                '[native]\ninline=["vive_rate"]\n')
    invoke(packed, cache, "pack", "-o", archive)
    (rates / "lib.vive").write_text("pub fn fee(n:word):word => n +% 7\n")
    invoke(buyer, cache, "build", error="rates@1/lib.vive::fee")
    invoke(packed, cache, "pack", "--body", "fee", "-o", archive)
    invoke(buyer, cache, "build", "-o", tmp / "rates.so")


if __name__ == "__main__":
    run(native_returns, open_edits, archived_lender, inline_disposer_group)
