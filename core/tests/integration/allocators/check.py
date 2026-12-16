"""Exercise selected storage providers directly and across an opaque package."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
BIN = CORE / '.lake/build/bin'
POOL = HERE / 'pool.vive'
CLIENT = HERE / 'client.vive'


def refused(command, reason):
    result = subprocess.run(command, text=True, capture_output=True)
    assert result.returncode == 1 and reason in result.stderr, result.stderr


def check(work):
    run = [BIN / 'vive', 'run', CLIENT, 'inspect', '42']
    for flags, expected in [([], 50), (['--deny-allocation', '3'], 46)]:
        assert json.loads(subprocess.check_output([*run, *flags])) == {'status': 'ok', 'result': expected}
    rows = HERE / 'rows.vive'
    run = [BIN / 'vive', 'run', rows, 'indexed_rows']
    # Refuse the first row growth, then the rehash after six resident keys.
    for flags, first in [([], 18), (['--deny-allocation', '9'], 2), (['--deny-allocation', '32'], 12)]:
        assert json.loads(subprocess.check_output([*run, *flags])) == {'status': 'ok', 'result': first}
    # The callee changes the source count before each reserve, even on refusal.
    for n, flags, capacity, left in [(0, [], 1, 0), (3, [], 8, 0),
                                     (2**64 - 1, ['--deny-allocation', '2'], None, 2**64 - 3)]:
        run = [BIN / 'vive', 'run', rows, 'repeat_growth', str(n), *flags]
        assert json.loads(subprocess.check_output(run)) == {
            'status': 'err' if capacity is None else 'ok', 'result': capacity, 'edits': {'left': left}}
    export = [BIN / 'nativeC', 'export-many', '--interface', work / 'api.json']
    inspect = [*export, CLIENT, work, 'inspect', 'vive_inspect', 'put', 'vive_put']
    refused([*inspect, '--trust-foreign-module', CLIENT], "allocator 'pool_alloc'")
    grant = ['--trust-foreign-module', POOL]
    subprocess.run([*inspect, *grant], check=True)
    subprocess.run([*export, POOL, work, 'hidden', 'vive_hidden', 'chain', 'vive_chain', *grant], check=True)
    subprocess.run([*export, POOL, work, 'plain', 'vive_plain'], check=True)
    subprocess.run([*export, rows, work, 'indexed_rows', 'vive_indexed_rows', 'repeat_growth', 'vive_growth',
                    '--trust-foreign-module', rows], check=True)
    cc = [os.getenv('CC', 'clang'), '-std=c11', '-O2', '-DVIVE_PAYLOAD_ALIGNMENT=64', '-I', CORE / 'runtime',
          '-I', work, HERE / 'arena.c', '-o', work / 'probe']
    subprocess.run([*cc, *work.glob('*.c')], check=True)
    subprocess.run([work / 'probe'], check=True)

    def package(source, extra):
        directory = work / source.stem
        directory.mkdir()
        shutil.copy(source, directory)
        (directory / 'vive.toml').write_text(
            f'[package]\nlanguage="1"\nname="{source.stem}"\nversion="1"\n'
            f'sources=["{source.name}"]\n' + extra)
        return directory

    native = '[native]\ntrust=["pool@1/pool.vive"]\n'
    library = package(POOL, native)
    cli = [sys.executable, '-S', CORE.parent / 'vive', 'package']
    subprocess.check_output([*cli, 'pack', library, '--cache', work / 'producer-cache',
                             '--no-summaries', '-o', work / 'pool.vpkg'])
    shutil.rmtree(library)
    app = package(CLIENT, '[dependencies]\npool={artifact="../pool.vpkg"}\n'
                          '[exports]\ntemp="vive_hidden"\n')
    build = [*cli, 'build', app, '--cache', work / 'consumer-cache', '--kind', 'static', '-o', work / 'client.a']
    refused(build, "requires host grant 'pool@1/pool.vive'")
    with (app / 'vive.toml').open('a') as f:
        f.write('tree="vive_chain"\ncontrol="vive_plain"\n'
                'inspect="vive_inspect"\nput="vive_put"\n' + native)
    subprocess.check_output(build)
    subprocess.run([*cc, work / 'vive_indexed_rows.c', work / 'vive_growth.c', work / 'client.a'], check=True)
    subprocess.run([work / 'probe'], check=True)


def check_headers(work):
    """Keep the original provider origin when a packed body is inlined."""
    lib, app = work/'tickets', work/'reader'
    lib.mkdir()
    app.mkdir()
    (lib/'lib.vive').write_text("""opaque record Ticket dispose c release_ticket id:word
pub record Cell allocator c get_storage put_storage value:word
record Cache<T> items:buffer<T> pages:slots<T>
record Envelope ticket:Ticket cache:Cache<Ticket> tag:u8
pub fn consume(id:word)
  ticket := Ticket(id)
  drop ticket
fn revise(edit ticket:Ticket)
  ticket.id += 1
  fault()
pub fn interrupted(id:word)
  using ticket := Ticket(id)
  revise(edit ticket)?
pub fn initialize(id:word)
  row:Envelope := .(Ticket(id), ..0, u8(id))
  drop row
pub fn reserve(edit rows:buffer<Cell>)
  buffer.reserve rows 1 ?
""")
    grant = '[native]\ntrust=["tickets@1/lib.vive"]\n'
    header = 'headers={"tickets@1/lib.vive"="providers.h"}\n'
    provider = """#include <stdlib.h>
#ifdef __cplusplus
extern "C" {
#endif
extern uint64_t released;
static inline void release_ticket(uint64_t id) { released += id; }
static inline void *get_storage(size_t n, size_t a) { (void)a; return malloc(n); }
static inline void put_storage(void *p) { free(p); }
#ifdef __cplusplus
}
#endif
"""
    cli = [sys.executable, '-S', CORE.parent/'vive', 'package']
    cache = work/'tickets-cache'
    (lib/'vive.toml').write_text('[package]\nlanguage="1"\nname="tickets"\nversion="1"\n' + grant + header)
    (lib/'providers.h').write_text('#pragma once\n' + provider)
    subprocess.check_output([*cli, 'pack', lib, '--cache', cache, '--body', 'consume', '-o', work/'tickets.vpkg'])
    (app/'lib.vive').write_text('pub import tickets (consume, interrupted, initialize, reserve)\n')
    project = """[package]
language="1"
name="reader"
version="1"
[dependencies]
tickets={artifact="../tickets.vpkg"}
[exports]
consume="vive_consume"
interrupted="vive_interrupted"
initialize="vive_initialize"
reserve="vive_reserve"
""" + grant + 'inline=["vive_consume"]\n'
    (app/'providers.h').write_text('#pragma once\n' + provider)
    client = work/'reader.cc'
    for bindings in ("", header):
        (app/'vive.toml').write_text(project + bindings)
        subprocess.check_output([*cli, 'build', app, '--cache', cache, '--kind', 'static',
                                 '--header', work/'reader.h', '-o', work/'reader.a'])
        external = "" if bindings else provider.replace("static inline ", "")
        client.write_text('#include "reader.h"\n' + external + """
uint64_t released;
int main() {
    vv_buffer_state rows{};
    // The nested fault releases the edited token exactly once.
    if (vive_interrupted(7) || released != 8) return 1;
    released = 0;
    if (!vive_reserve(&rows)) return 1;
    vv_buffer_state_dispose(&rows);
    if (!vive_consume(2) || !(vive_consume)(3) || released != 5) return 1;
  // The final field refuses after the ticket and its empty cache are live.
  return !vive_initialize(7) || vive_initialize(256) || released != 268;
}
""")
        subprocess.run(['c++', '-std=c++17', '-I', CORE/'runtime', '-I', app,
                        client, work/'reader.a', '-o', work/'probe'], check=True)
        subprocess.run([work/'probe'], check=True)


def check_pins(work):
    for entry in ('child', 'note_pin', 'opened_pin'):
        report = subprocess.check_output([BIN / 'vive', 'coverage', HERE / 'pins.vive', entry])
        proof = json.loads(report)['exports'][0]['proofs']['sourceFramed']
        assert proof['status'] == 'proved', proof
    library = work / 'pins'
    library.mkdir()
    source = shutil.copy(HERE / 'pins.vive', library)
    manifest = library / 'vive.toml'
    spec = """[package]
language = "1"
name = "pins"
version = "1"
sources = ["pins.vive"]
[dependencies]
std = { modules = ["slot_state", "acquire", "byte_views", "owned_vector"] }
[exports]
amend = "vive_amend"
note_pin = "vive_note_pin"
extend_window = "vive_extend_window"
revise = "vive_revise"
reread = "vive_reread"
measured = "vive_measured"
positioned = "vive_positioned"
finish = "vive_finish"
update = "vive_update"
update_inline = "vive_update_inline"
resize_box = "vive_resize_box"
batch = "vive_batch"
opened_pin = "vive_opened_pin"
claim_pair = "vive_claim_pair"
pair_of = "vive_pair_of"
marked_pair = "vive_marked_pair"
scoped = "vive_scoped"
transfer_pair = "vive_transfer_pair"
child = "vive_child"
keep_pins = "vive_keep_pins"
paint_page = "vive_paint_page"
open_book = "vive_open_book"
columns = "vive_columns"
mark_book = "vive_mark_book"
key_views = "vive_key_views"
increment_page = "vive_increment_page"
inspect_table = "vive_inspect_table"
window_layout = "vive_window_layout"
place_row = "vive_place_row"
build_window = "vive_build_window"
publish_window = "vive_publish_window"
read_window = "vive_read_window"
note_window = "vive_note_window"
byte_location = "vive_byte_location"
"""
    manifest.write_text(spec)
    build = [sys.executable, '-S', CORE.parent / 'vive', 'package', 'build', library,
             '--cache', work/'pin-cache', '--kind', 'static', '-o', work/'pins.a', '--header', work/'pins.h']
    refused(build, "pins@1/pins.vive")
    manifest.write_text(spec + '[native]\ntrust = ["pins@1/pins.vive"]\n')
    refused(build, "--trust-region-module")
    manifest.write_text(spec + 'remember = "vive_remember"\nqueue = "vive_queue"\n'
                        '[native]\ntrust = ["pins@1/pins.vive", "region:pins@1/pins.vive"]\n'
                        'inline = ["vive_columns", "vive_key_views"]\n')
    subprocess.check_output(build)
    flags = ['-O2', '-I', CORE/'runtime', '-I', work]
    subprocess.run([os.getenv('CC', 'clang'), '-std=c11', *flags, '-c', HERE/'pins.c', '-o', work/'pins.o'], check=True)
    subprocess.run([os.getenv('CXX', 'c++'), '-std=c++20', *flags, HERE/'pins.cc', work/'pins.o',
                    work/'pins.a', '-o', work/'pins-test'], check=True)
    subprocess.run([work/'pins-test'], check=True)
    pin = Path(source)
    valid = pin.read_text()
    pin.write_text(valid.replace('= initialize via make_window', '= initialize via replace_window'))
    refused(build, 'initialize via expects a producer')
    for conflict in ('guard page.extent == data.len', 'drop page', 'second := page_bytes(edit page)?'):
        pin.write_text(valid.replace('  if write', f'  {conflict}\n  if write'))
        refused(build, "Finish using 'data'")
    pin.write_text(valid.replace('  flags[count - 1]', '  drop keys\n  drop book\n  flags[count - 1]'))
    refused(build, "Finish using 'flags'")
    # An inline field can move during reassembly even if a sibling owns a region.
    pin.write_text(valid + """
record Shelf page:PageOwner keys:array<u32,2>
fn inline_keys(edit shelf:Shelf) -> data:view<u32>@shelf
  keys := &shelf.keys
  view.open data keys 0 2 ?
""")
    refused(build, "derive from 'shelf'")
    pin.write_text(valid.replace('fn key_views(', 'fn read_keys(') + """
pub fn key_views(data:bytes) -> flag:view<bool>@data
  view.open flag data 0 1 ?
""")
    refused(build, "borrowed result 'flag' requires unrestricted elements")
    pin.write_text(valid.replace('  rows[index].count', '  drop page\n  rows[index].count'))
    refused(build, "Finish using 'rows'")
    pin.write_text(valid + """
fn dangling_row(take table:PageTable, index:word) -> value:word
  using table
  rows := page_table(&table)?
  row := rows[index]
  drop table
  return row[0]
""")
    refused(build, "'table' has a live read span or reference")
    pin.write_text(valid.replace('release_page page:word', 'release_page page:word derive copy'))
    refused(build, 'without derive')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve())
        check_pins(Path(tmp).resolve())
        check_headers(Path(tmp).resolve())
    print('Pooled storage retained its values, grants and matching releases after refusal and separate compilation.')
