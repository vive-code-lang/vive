"""Check which native objects a consumer receives and rebuilds."""
import ctypes
import json
import shlex
import shutil
from zipfile import ZipFile

from check import HERE, ROOT, invoke, run
from scoped_imports import package


def loop_helpers(work):
    src = work/"repeated"
    src.mkdir()
    (src/"vive.toml").write_text('[package]\nlanguage="1"\nname="repeated"\nversion="1"\n[exports]\ntotal="vive_total"\n')
    (src/"lib.vive").write_text("""import "delta.vive" (delta)
places: word
pub fn total(n) -> result
  sum := 0
  for i in 0..n
    sum += delta(i)
  return sum
""")
    for step in (1, 3):
        (src/"delta.vive").write_text(f"places: word\npub fn delta(n) -> value => n +% {step}\n")
        lib = work/f"total-{step}.so"
        stats = invoke(src, work/"total-cache", "build", "-o", lib)
        assert any(stats["imported_bodies"].values())
        total = ctypes.CDLL(str(lib)).vive_total
        word = ctypes.c_uint64
        total.argtypes, total.restype = [word, ctypes.POINTER(word)], ctypes.c_bool
        out = word()
        assert total(5, ctypes.byref(out)) and out.value == 10 + 5*step


def literal_objects(work):
    work = work / "table-objects"
    work.mkdir()
    data, app, cache = (work / name for name in ("literal", "readers", "literal-cache"))
    data.mkdir()
    app.mkdir()
    (data/"vive.toml").write_text('[package]\nlanguage="1"\nname="literal"\nversion="1"\n')
    source = data/"lib.vive"
    exports = 'read="vive_read"\nbump="vive_bump"\nsecond="vive_second"\n'
    manifest = f'[package]\nlanguage="1"\nname="readers"\nversion="1"\n[exports]\n{exports}[dependencies]\n'
    (app/"vive.toml").write_text(manifest + 'literal={path="../literal"}\n')
    (app/"lib.vive").write_text("""import literal (prices)
pub fn read(val i:word) -> out:word
  invoke prices i ?
  return i
pub fn bump(val i:word) -> out:word
  invoke prices i ?
  return i + 1
pub fn second() -> out:word
  i:word := 1
  invoke prices i ?
  return i
""")

    def observe(step, values, reader=app):
        path = work/f"reads-{step}.so"
        stats = invoke(reader, cache, "build", "-o", path)
        lib = ctypes.CDLL(str(path))
        word = ctypes.c_uint64
        for inc, fn in enumerate((lib.vive_read, lib.vive_bump)):
            fn.argtypes, fn.restype = [word, ctypes.POINTER(word)], ctypes.c_bool
            out = word(987)
            assert not fn(len(values), ctypes.byref(out)) and out.value == 987
            for i, v in enumerate(values):
                assert fn(i, ctypes.byref(out)) and out.value == v + inc
        lib.vive_second.argtypes, lib.vive_second.restype = [ctypes.POINTER(word)], ctypes.c_bool
        out = word(987)
        ok = lib.vive_second(ctypes.byref(out))
        if len(values) > 1:
            assert ok and out.value == values[1]
        else:
            assert not ok and out.value == 987
        return set(stats["objects"])

    rows = [3, 65535]
    larger = [2**40, 1]
    edits = [(16, rows), (16, [9, 7]), (16, rows), (64, larger),
             (64, [*larger, 12]), (64, larger[:1]), (16, rows)]
    for step, (width, values) in enumerate(edits):
        source.write_text(f'pub table prices u{width}\n  {" ".join(map(str, values))}\n')
        changed = observe(step, values)
        if step in (1, 2):
            assert not {"vive_read", "vive_bump"} & changed
    # A reexport-only pack can rebuild these readers from an identical live copy.
    relay = package(work, "relay", "pub import readers (read, bump, second)\n")
    book = package(work, "book", "pub import relay (read, bump, second)\n", "readers")
    for provider, buyer in ((app, relay), (relay, book)):
        name = provider.name
        invoke(provider, cache, "pack", "-o", work / f"{name}.vpkg")
        with (buyer / "vive.toml").open("a") as f:
            f.write(f'{name}={{artifact="../{name}.vpkg"}}\n')
    invoke(book, cache, "pack", "-o", work / "book.vpkg")
    old = invoke(data, cache, "contract", "--entry", "prices")["prices"]["table"]
    invoke(data, cache, "pack", "-o", work/"prices.vpkg")
    source.unlink()
    (app/"vive.toml").write_text(manifest + 'literal={artifact="../prices.vpkg"}\n')
    observe("archive", rows)

    # Packed readers use the callable interface even if the provider changes width.
    consumer = work/"replacement"
    consumer.mkdir()
    (consumer/"vive.toml").write_text(
        '[package]\nlanguage="1"\nname="replacement"\nversion="1"\n'
        f'[exports]\nprices="vive_prices"\n{exports}'
        '[dependencies]\nreaders={artifact="../readers.vpkg"}\nliteral={path="../literal"}\n')
    (consumer/"lib.vive").write_text("pub import readers (read, bump, second)\npub import literal (prices)\n")
    saved = (consumer / "vive.toml").read_text()
    (consumer / "vive.toml").write_text(saved.replace('artifact="../readers.vpkg"', 'package="book",artifact="../book.vpkg"'))
    source.write_text("pub table prices u16\n  3 17\n")
    observe("repacked", [3, 17], consumer)
    (consumer / "vive.toml").write_text(saved)
    source.write_text(f"pub table prices u64\n  {larger[0]}\n")
    current = invoke(data, cache, "contract", "--entry", "prices")["prices"]["table"]
    assert current["cells"] == [str(larger[0])]
    manifest, root = consumer / "vive.toml", consumer / "lib.vive"
    dependency, caller = manifest.read_text(), root.read_text()
    # Sort the source supplier on either side of the archive carrying its old header.
    for alias in ("literal", "supplier"):
        spec = dependency.replace("literal={path=", alias + '={package="literal",path=')
        if alias == "supplier":
            spec = spec.replace('prices="vive_prices"\n', '')
        manifest.write_text(spec.replace("[package]", '[package]\ncontract="prices.json"'))
        root.write_text(caller.replace("import literal", "import " + alias))
        pin = consumer / "prices.json"
        pin.write_text(json.dumps({"prices": {"table": old}}))
        output = work / "replacement.vpkg"
        output.write_bytes(b"prior")
        invoke(consumer, cache, "pack", "-o", output, error="prices.table changed")
        assert output.read_bytes() == b"prior"
        reviewed = invoke(consumer, cache, "contract", "--entry", "prices")
        assert reviewed["prices"]["table"] == current
        pin.write_text(json.dumps({"prices": {"table": current}}))
        observe(alias, larger[:1], consumer)
        invoke(consumer, cache, "pack", "-o", output)
        with ZipFile(output) as archive:
            headers = json.loads(archive.read("interface.json"))["headers"]
        table, = (d for h in headers for d in h["declarations"] if d["header"]["words"][0] == "table")
        assert table["body"][0]["words"] == current["cells"]


def transpose_providers(work):
    data = bytes((i * 137 + (i >> 4) + (i >> 9)) & 255 for i in range(8192))
    u64 = ctypes.c_uint64

    for provider in ("transpose", "native.transpose"):
        native = provider.startswith("native.")
        src = work / provider
        src.mkdir(parents=True)
        names = "load_transposed_panel, transpose_matrix" + (", transpose_strips, transpose_bands" if native else "")
        (src/"lib.vive").write_text(f"""pub import std.{provider} ({names})
import std.transpose_api (ColumnPanelLayout)
places: word
pub fn panel(edit dst:mutbytes, src:bytes, first item side sp dp group span)
  layout := ColumnPanelLayout(item, side, sp, dp, group, span)
  load_transposed_panel(..)
""")
        manifest = src/"vive.toml"
        cfg = ('[package]\nlanguage="1"\nname="matrix"\nversion="1"\n'
               f'[dependencies]\nstd={{modules=["{provider}", "transpose_api"]}}\n'
               '[exports]\ntranspose_matrix="vive_transpose"\npanel="vive_panel"\n')
        path = src/"matrix.so"
        if native:
            cfg += 'transpose_strips="vive_strips"\ntranspose_bands="vive_bands"\n'
            manifest.write_text(cfg)
            error = invoke(src, src/"cache", "build", "-o", path, error="asm-module")
            assert "std@1/native/transpose.vive" in error, error
            cfg += '[native]\ntrust=["asm:std@1/native/transpose.vive"]\n'
        manifest.write_text(cfg)
        invoke(src, src/"cache", "build", "-o", path)
        lib = ctypes.CDLL(str(path))

        def call(fn, size, source, *args):
            dst = ctypes.create_string_buffer(b"\xff" * size, size)
            fn.argtypes = [ctypes.c_void_p, ctypes.c_size_t] * 2 + [u64] * len(args)
            fn.restype = ctypes.c_bool
            ok = fn(dst, size, source, len(source), *args)
            return ok, dst.raw

        def columns(source, size, width, sp, dp, rows, cols):
            out = bytearray(b"\xff" * size)
            for col in range(cols):
                for row in range(rows):
                    a, b = sp * row + col * width, dp * col + row * width
                    if a + width > len(source) or b + width > size:
                        return False, out
                    out[b:b+width] = source[a:a+width]
            return True, out

        for width in (1, 2, 4, 8):
            args = 133, 147, 16, 17, width
            for n in (2261, 743):
                assert call(lib.vive_transpose, n, data, *args) == columns(data, n, width, 147, 133, 16, 17)
            if native and width > 1:
                bands = call(lib.vive_bands, 2261, data, *args)
                if bands[0]:
                    # These rectangles fit both NEON traversals.
                    assert call(lib.vive_strips, 2261, data, *args) == bands == columns(
                        data, 2261, width, 147, 133, 16, 17)
            rows = 67
            for parts in (1, 2, 4):
                sp, dp = parts * width, rows * width + 7
                for active in range(1, parts + 1):
                    last = (rows - 1) * sp + active * width
                    for n in (rows * sp, last, last - 1):
                        expected = columns(data[:n], dp * active, width, sp, dp, rows, active)
                        assert call(lib.vive_transpose, dp * active, data[:n], dp, sp, rows, active, width) == expected
        packed = ((3, 1), (3, 2), (3, 4), (6, 1), (6, 2), (8, 1), (12, 1))
        shapes = [(cols, width, 32 // width + 1, cols * width) for cols, width in packed]
        # Pack byte planes with an odd number of pixels and source padding.
        shapes.extend((37, 1, planes, 41) for planes in (2, 3, 4, 8))
        shapes.extend((37, width, 1, 0) for width in (1, 2, 4, 8))
        # Split pairs and triples shorter than a full native block.
        shapes.extend(((2, 1, 37, 2), (3, 1, 11, 3)))
        # Padded input and incomplete tiles on both edges.
        shapes.extend((cols, 1, 273, cols + 6) for cols in (7, 15, 23))
        for cols, width, rows, sp in shapes:
            used = rows * width
            last = (rows - 1) * sp + cols * width
            for dp in (used, used + 3, used - 1):
                end = dp * (cols - 1) + used
                for n, z in ((last, end), (last - 1, end), (last, end - 1)):
                    expected = columns(data[:n], z, width, sp, dp, rows, cols)
                    assert call(lib.vive_transpose, z, data[:n], dp, sp, rows, cols, width) == expected
        # The first sixteen columns of an eight-row block fit. The
        # ordinary operation stops in its first column on the short row.
        source = data[:457]
        args = 43, 60, 15, 26, 2
        assert call(lib.vive_transpose, 1105, source, *args) == columns(source, 1105, 2, 60, 43, 15, 26)
        words = b"".join(i.to_bytes(8, "little") for i in range(32))
        assert call(lib.vive_transpose, 88, words, 8, 64, 4, 8, 8) == columns(words, 88, 8, 64, 8, 4, 8)
        if native:
            # A refused first strip on a portable host publishes no cells.
            present, overlap = call(lib.vive_strips, 88, words, 8, 64, 4, 8, 8)
            if present:
                assert overlap == b"".join(i.to_bytes(8, "little") for i in (0, 1, *range(16, 24), 31))
                # Large dimensions still publish the complete strips that fit.
                huge = 2**64 - 1
                assert call(lib.vive_strips, 2048, data[:256], 16, 32, 8, huge, 2) == (
                    False, columns(data[:256], 2048, 2, 32, 16, 8, 16)[1])
                assert call(lib.vive_strips, 2048, data[:64], 256, 0, huge, 8, 8) == (
                    False, columns(data[:64], 2048, 8, 0, 256, 32, 8)[1])
            done = 16 if present else 0
            assert call(lib.vive_strips, 1105, source, *args) == (False, columns(source, 1105, 2, 60, 43, 8, done)[1])

        # Complete groups, padding between groups, cropped rows and a
        # final incomplete group. The third layout transposes 2x2 words.
        for item, side, sp, dp, group, span, first, cols, n in [
            (4, 1, 96, 192, 8, 800, 5, 8, 3251),
            (2, 2, 128, 128, 1, 128, 7, 8, 3333),
            (4, 2, 160, 256, 1, 160, 2, 8, 2017),
            (1, 4, 151, 103, 3, 469, 1, 5, 1875),
            (2, 1, 48, 64, 1, 48, 8, 8, 19),
        ]:
            out = bytearray(cols * dp)
            cell = item * side**2
            for row in range(min(n // span * group, dp // cell)):
                row_base = row // group * span + row % group * sp
                for col in range(cols):
                    for x in range(side):
                        for y in range(side):
                            a = row_base + (first + col) * cell + (x * side + y) * item
                            b = col * dp + row * cell + (y * side + x) * item
                            out[b:b+item] = data[a:a+item]
            args = first, item, side, sp, dp, group, span
            assert call(lib.vive_panel, len(out), data[:n], *args) == (True, out)


def check_archive_reuse(project, cache):
    """Reversing two independent admissions must not switch a shared object's provider."""
    from concurrent.futures import ThreadPoolExecutor
    from contextlib import redirect_stdout
    from io import StringIO
    import sys
    from unittest.mock import patch

    with patch.object(sys, "path", [str(ROOT), *sys.path]):
        from core.tools.packages import admission, build as package_driver

    class Readers(ThreadPoolExecutor):
        def map(self, fn, batch):
            if reverse:
                return reversed([fn(item) for item in reversed(batch)])
            return map(fn, batch)

    # Remarks bypass the library fast path and compare the inputs to the link.
    args = ["build", str(project), "--cache", str(cache), "--emit-dir", str(project / "remarks")]
    imports = (project / "lib.vive").read_text()
    for reverse in (False, True):
        # Revisit the dependency graph without changing the workers being linked.
        (project / "lib.vive").write_text(imports + f"# reverse {reverse}\n")
        with patch.object(admission, "reader_pool", Readers), redirect_stdout(StringIO()) as output:
            assert package_driver.main(args) == 0
    assert not json.loads(output.getvalue())["linked"]


def embedded_price(work):
    """Each opaque caller must supply the shared implementation it embedded."""
    cache = work / "price-cache"
    fee = "pub fn fee(n:word):word => n +% {}\n"
    rates = package(work, "rates", fee.format(19))
    vendors = [package(work, name, f"import rates (fee)\npub fn {name}(n:word):word => fee(n)\n",
                       "rates") for name in ("quote", "debit")]
    buyer = package(work, "bill", """import quote (quote)
import debit (debit)
pub fn invoice(n:word):word => quote(n) *% 100 +% debit(n)
""")
    with (buyer / "vive.toml").open("a") as manifest:
        for p in vendors:
            invoke(p, cache, "pack", "-o", p.with_suffix(".vpkg"))
            manifest.write(f'{p.name}="../{p.name}.vpkg"\n')
        manifest.write('[exports]\ninvoice="vive_invoice"\n')

    path = work / "invoice.so"
    path.write_bytes(b"prior")
    conflict = "embedded implementation of rates@1/lib.vive::fee"
    message = invoke(buyer, cache, "build", "-o", path, error=conflict)
    assert path.read_bytes() == b"prior"
    invoke(buyer, cache, "pack", "-o", work / "joint.vpkg", error=conflict)
    selector = shlex.split(message.split("--body ", 1)[1])[0]
    for amount in (19, 11):
        (rates / "lib.vive").write_text(fee.format(amount))
        for p in vendors:
            archive = p.with_suffix(".vpkg")
            invoke(p, cache, "pack", "--body", selector, "-o", archive)
            with ZipFile(archive) as ar:
                members = json.loads(ar.read("interface.json"))["members"]
                retained = [m["signature"]["sourceName"] for i, m in enumerate(members)
                            if f"bodies/{i}.json" in ar.namelist()]
                assert retained == ["fee"]
            if p == vendors[0]:
                # Reissuing one supplier cannot attest to the other's embedded price.
                invoke(buyer, cache, "build", "-o", path, error=conflict if amount == 19 else "conflicting")
                assert path.read_bytes() == b"prior"
        if amount == 11:
            # The last copy of quote omits fee. Use the original quote
            # object and its own checked definition together.
            relay = package(work, "relay", "pub import quote (quote)\n")
            with (relay / "vive.toml").open("a") as f:
                f.write('quote="../quote.vpkg"\n')
            invoke(relay, cache, "pack", "-o", work / "relay.vpkg")
            manifest = buyer / "vive.toml"
            manifest.write_text(manifest.read_text().replace("[exports]", 'relay="../relay.vpkg"\n[exports]'))
        output = work / f"invoice-{amount}.so"
        invoke(buyer, cache, "build", "-o", output)
        invoice = ctypes.CDLL(str(output)).vive_invoice
        word = ctypes.c_uint64
        invoice.argtypes, invoice.restype = [word, ctypes.POINTER(word)], ctypes.c_bool
        total = word()
        assert invoice(4, ctypes.byref(total)) and total.value == 101 * (amount + 4)


def helper_objects(work):
    src, cache = work/"helpers", work/"helper-cache"
    shutil.copytree(HERE/"helpers", src)
    exports = '[exports]\ncompute="vive_compute"\nother="vive_other"\n'
    (src/"vive.toml").write_text('[package]\nlanguage="1"\nname="helpers"\nversion="1"\n' + exports)
    source = src/"lib.vive"
    archive = work/"helpers.vpkg"
    invoke(src, cache, "pack", "-o", archive)
    with ZipFile(archive) as ar:
        members = {m["signature"]["sourceName"]: m for m in json.loads(ar.read("interface.json"))["members"]}
        symbol = {n: m["abi"]["symbol"] for n, m in members.items()}
        assert set(json.loads(ar.read("package.json"))["objects"]) == {symbol["compute"], symbol["other"]}

    def observe(project, stage, expected, build_cache=cache, n=7):
        path = work/(stage+".so")
        stats = invoke(project, build_cache, "build", "-o", path)
        lib = ctypes.CDLL(str(path))
        word = ctypes.c_uint64
        for name, want in zip(("vive_compute", "vive_other"), expected):
            proc = getattr(lib, name)
            proc.argtypes, proc.restype = [word, ctypes.POINTER(word)], ctypes.c_bool
            out = word(123)
            assert proc(n, ctypes.byref(out)) == (want is not None)
            assert out.value == (123 if want is None else want)
        return set(stats["objects"])

    def wrapper_package(name, targets):
        pkg = work/name
        pkg.mkdir()
        (pkg/"vive.toml").write_text(f'[package]\nlanguage="1"\nname="{name}"\nversion="1"\n[dependencies]\nhelpers={{path="../helpers"}}\n')
        imports = f'import helpers ({", ".join(targets)})\n'
        (pkg/"lib.vive").write_text(imports + "".join(f"pub proc {name}_{t} in n:word out?:word ok = out err =\n"
                                           f"  call {t} n out ?\n  return ok\nend\n" for t in targets))
        return pkg

    observe(src, "one-caller", (9, 17))
    # Both compute and twice call bump within one object.
    initial = source.read_text()
    source.write_text(initial.replace("call twice n out ?", "locals next:word\n"
                                      "  call twice n next ?\n  call bump next out ?"))
    assert observe(src, "local-callers", (10, 17)) == {"vive_compute"}
    observe(src, "last-refused", (None, 7), n=2**64 - 3)
    source.write_text(initial.replace("add out n 1\n", "add out n 2\n"))
    assert observe(src, "local-edit", (11, 17)) == {"vive_compute"}
    local = source.read_text()
    source.write_text(local.replace("add out n 10", "call compute n out ?"))
    assert symbol["compute"] in observe(src, "shared-entry", (11, 11))
    source.write_text(local)
    observe(src, "private-entry", (11, 17))
    one = wrapper_package("single", ["compute"])
    invoke(one, cache, "pack", "-o", work/"single.vpkg")
    source.write_text(source.read_text().replace("add out n 10", "call bump n out ?"))
    assert symbol["bump"] in observe(src, "two-callers", (11, 9))

    # The edit to other also changes placement for a distributor that only
    # reaches compute. Both archives must agree on their common native object.
    both = wrapper_package("pair", ["compute", "other"])
    for pkg in (one, both):
        invoke(pkg, cache, "pack", "-o", pkg.with_suffix(".vpkg"))
    diamond = work/"helper-diamond"
    diamond.mkdir()
    (diamond/"lib.vive").write_text("pub import one (single_compute)\npub import pair (pair_other)\n")
    (diamond/"vive.toml").write_text('[package]\nlanguage="1"\nname="diamond"\nversion="1"\n[dependencies]\n'
                                     'one={package="single",artifact="../single.vpkg"}\npair={artifact="../pair.vpkg"}\n'
                                     '[exports]\nsingle_compute="vive_compute"\npair_other="vive_other"\n')
    observe(diamond, "distributed-objects", (11, 9), work/"diamond-cache")
    check_archive_reuse(diamond, work/"diamond-cache")

    # Request a helper in one caller's existing body closure. A target
    # reached only by the other caller has no effect on this object.
    policy = both/"vive.toml"
    base = policy.read_text() + '[exports]\npair_compute="vive_compute"\npair_other="vive_other"\n'
    base += '[native]\nlocal=["lib.vive#pair_compute"]\n'
    policy.write_text(base)
    observe(both, "local-pair", (11, 9))
    selector = '[native.inline_in]\n"lib.vive#pair_compute"=["helpers@1/lib.vive#{}"]\n'
    policy.write_text(base + selector.format("other"))
    assert not observe(both, "outside-closure", (11, 9))
    policy.write_text(base + selector.format("compute"))
    assert len(observe(both, "inline-dependency", (11, 9))) == 1
    assert not observe(both, "inline-dependency-warm", (11, 9))
    policy.write_text(base + selector.format("missing"))
    invoke(both, cache, "build", "-o", work/"missing.so", error="unknown native.inline_in worker")

    body = both/"lib.vive"
    local = body.read_text().replace("(compute, other)", "(other)")
    body.write_text(local + "proc compute in n:word out?:word ok = out err =\n"
                            "  add out n 1\n  return ok\nend\n")
    policy.write_text(base)
    observe(both, "local-name", (8, 9))
    policy.write_text(base + selector.format("compute"))
    assert not observe(both, "shadowed-name", (8, 9))


    source.write_text(source.read_text().replace("add out n 2", "add out n 3"))
    assert observe(src, "shared-edit", (13, 10)) == {symbol["bump"]}
    # The first archive changed. The unchanged second archive must still agree.
    invoke(one, cache, "pack", "-o", work/"single.vpkg")
    error = invoke(diamond, work/"diamond-cache", "build",
                   error="conflicting prebuilt workers for helpers@1/lib.vive::bump")
    assert symbol["bump"] in error

    # The object for other still calls bump when only compute and its helpers
    # have checked bodies in this consumer.
    invoke(src, cache, "pack", "-o", archive, "--body", "compute", "--body", members["bump"]["signature"]["name"])
    consumer = work/"helper-consumer"
    consumer.mkdir()
    (consumer/"vive.toml").write_text('[package]\nlanguage="1"\nname="consumer"\nversion="1"\n'
                                      '[dependencies]\nhelpers={artifact="../helpers.vpkg"}\n' + exports)
    (consumer/"lib.vive").write_text("pub import helpers (compute, other)\n")
    assert symbol["bump"] in observe(consumer, "mixed-objects", (13, 10), work/"consumer-cache")

    # A selected host imports a shared helper. Its other caller still uses
    # the external worker. Changing the helper must refresh both copies.
    manifest = src/"vive.toml"
    manifest.write_text(manifest.read_text() + '[native]\nlocal=["vive_compute"]\n')
    hot = source.read_text()
    source.write_text(hot.replace("proc bump in", "proc bump cold in"))
    observe(src, "local-cold", (13, 10))
    source.write_text(hot)
    assert "vive_compute" in observe(src, "local-host", (13, 10))
    source.write_text(source.read_text().replace("add out n 3", "add out n 4"))
    assert observe(src, "local-rebuild", (15, 11)) == {"vive_compute", symbol["bump"]}

    # Only the object that calls a local copy needs a new rendering.
    host = manifest.read_text()
    manifest.write_text(host + 'inline=["lib.vive#bump"]\n')
    assert observe(src, "inline-bump", (15, 11)) == {"vive_compute"}
    # The imported and external copies both refuse without publishing an output.
    assert not observe(src, "inline-reuse", (None, None), n=2**64-1)

    # Give a private caller its own local copies. An edit below that
    # boundary rebuilds the caller and helper without rebuilding either host.
    manifest.write_text(host.replace('local=["vive_compute"]', 'local=["lib.vive#twice"]'))
    observe(src, "private-local", (15, 11))
    assert not observe(src, "private-warm", (15, 11))
    # Give one caller its own hints, including the call from its adapter.
    # The other caller still reaches bump through its separate entry.
    policy = manifest.read_text() + '[native.inline_in]\n"lib.vive#twice" = '
    for stage, workers in [("root", '["twice"]'), ("both", '["twice", "lib.vive#bump"]')]:
        manifest.write_text(policy + workers + "\n")
        assert observe(src, "inline-" + stage, (15, 11)) == {symbol["twice"]}
    assert not observe(src, "inline-twice-reuse", (15, 11))
    body = source.read_text()
    source.write_text(body.replace("add out n 4", "add out n 6"))
    assert observe(src, "private-rebuild", (19, 13)) == {symbol["twice"], symbol["bump"]}
    source.write_text(body)

    # Each worker stays external even inside a same-file local caller.
    manifest.write_text(host + 'separate=["lib.vive#twice bump"]\n')
    observe(src, "shared-boundary", (15, 11))
    source.write_text(body.replace("add out n 4", "add out n 9"))
    assert observe(src, "boundary-edit", (25, 16)) == {symbol["bump"]}
    # A writable first input changes the cross-unit calling convention.
    source.write_text(body.replace("add out n 4", "add n n 3\n  add out n 5"))
    observe(src, "writable-boundary", (23, 15))
    source.write_text(body)
    manifest.write_text(host)

    # Keep one source's workers under their own C compilation flags.
    arithmetic = src/"arithmetic.vive"
    bump, others = source.read_text().split("proc twice", 1)
    arithmetic.write_text(bump.replace("proc bump", "pub proc bump"))
    source.write_text('import "arithmetic.vive" (bump)\nproc twice' + others)
    base = manifest.read_text().replace("[package]", '[package]\nsources=["lib.vive","arithmetic.vive"]')
    manifest.write_text(base + 'separate=["arithmetic.vive"]\n')
    observe(src, "separate", (15, 11))
    arithmetic.write_text(arithmetic.read_text().replace("add out n 4", "add out n 5"))
    changed = observe(src, "separate-edit", (17, 12))
    assert len(changed) == 1 and "vive_compute" not in changed
    manifest.write_text(base)
    assert "vive_compute" in observe(src, "import-again", (17, 12))


def carried_price(work):
    work = work / "carried-price"
    work.mkdir()
    cache = work / "cache"

    def pack(provider, buyer):
        name = provider.name
        invoke(provider, cache, "pack", "-o", work / f"{name}.vpkg")
        with (buyer / "vive.toml").open("a") as f:
            f.write(f'{name}={{artifact="../{name}.vpkg"}}\n')

    # The prebuilt quote calls an opaque fee through its worker symbol.
    rate = package(work, "rate", "pub fn fee():word => 11\n")
    quote = package(work, "quote", "import rate (fee)\npub fn value():word => fee()\n")
    relay = package(work, "relay", "pub import quote (value)\n")
    pack(rate, quote)
    pack(quote, relay)

    # An unused supplier carries the checked fee, with no native fee object.
    (rate / "lib.vive").write_text("pub fn fee():word => 3\n")
    shelf = package(work, "shelf", "pub fn marker():word => 0\n", "rate")
    pack(shelf, relay)
    for step in ("live", "packed"):
        bill = package(work, "bill", "pub import relay (value)\n")
        if step == "packed":
            pack(relay, bill)
            with ZipFile(work / "relay.vpkg") as archive:
                assert not any(name.startswith("bodies/") for name in archive.namelist())
        with (bill / "vive.toml").open("a") as f:
            if step == "live":
                f.write('relay="../relay"\n')
            f.write('[exports]\nvalue="vive_value"\n')
        lib = work / (step + ".so")
        invoke(bill, cache, "build", "-o", lib)
        value = ctypes.CDLL(str(lib)).vive_value
        value.restype = ctypes.c_bool
        out = ctypes.c_uint64()
        assert value(ctypes.byref(out)) and out.value == 3


def emit_selected_supplier(work):
    provider, app, cache = work/"supplier", work/"choice", work/"choice-cache"
    provider.mkdir()
    app.mkdir()
    (provider/"vive.toml").write_text('[package]\nlanguage="1"\nname="supplier"\nversion="1"\n')
    (provider/"lib.vive").write_text("pub fn outside() -> out:word => 21\n")
    invoke(provider, cache, "pack", "-o", work/"supplier.vpkg")
    (app/"vive.toml").write_text('[package]\nlanguage="1"\nname="choice"\nversion="1"\n'
                                '[dependencies]\nsupplier={artifact="../supplier.vpkg"}\n'
                                '[exports]\nobserved="vive_observed"\n[native]\nlocal=["lib.vive#supplied"]\n')
    source = """import supplier (outside)
method choose<T> in out?:word ok = out err =
fn local_value() -> out:word => 7
fn supplied() -> out:word => outside()
bind choose<i32> local_value
bind choose<word> supplied
fn through<P>() -> out:word => choose<P>()
pub fn observed() -> out:word => through<{ty}>()
"""
    (app/"lib.vive").write_text(source.format(ty="i32"))
    invoke(app, cache, "emit", "-o", work/"selected")
    (app/"lib.vive").write_text(source.format(ty="word"))
    error = invoke(app, cache, "emit", "-o", work/"selected", error="cannot emit C for prebuilt worker")
    assert "supplier@1/lib.vive#outside" in error, error
    invoke(provider, cache, "pack", "--body", "outside", "-o", work/"supplier.vpkg")
    invoke(app, cache, "emit", "-o", work/"selected")


def shared_object_receipt(work):
    cache = work / "receipt-cache"

    def pack(name, source, deps="", *, error=None):
        p = package(work, name, source)
        with (p / "vive.toml").open("a") as manifest:
            manifest.write(deps)
        invoke(p, cache, "pack", "-o", p.with_suffix(".vpkg"), error=error)

    # The narrow input lets C remove the high rate from both objects.
    # One producer had its definition and the other had an outgoing call.
    pack("rates", "pub fn high(k:word):word => k +% 11\n")
    source = """import rates (high)
fn tariff(k:word):word
  if k >= 256 return high(k)
  return k *% 3 +% 11
pub fn small(k:u8):word => tariff(word(k))
"""
    pack("catalog", source, 'rates="../rates"\n')
    pack("shelf", "pub import catalog (small)\n", 'catalog="../catalog.vpkg"\n')
    pack("catalog", source, 'rates="../rates.vpkg"\n')
    inputs = 'catalog="../catalog.vpkg"\nshelf="../shelf.vpkg"\n'
    pack("invoice", "pub import shelf (small)\n", inputs, error="conflicting prebuilt workers")
    pack("catalog", source, 'rates="../rates"\n')
    pack("invoice", "pub import shelf (small)\n", inputs)


def shared_checked_body(work):

    # Neither entry calls price. The bundle still carries its checked body.
    cache = work/"rates-cache"
    bank = package(work, "rates", "pub fn price(x:word):word => x +% 3\n")
    idle = package(work, "idle", "pub fn mark():word => 7\n", "rates")
    invoke(idle, cache, "pack", "-o", work/"idle.vpkg")
    buyer = package(work, "bundle", "pub import idle (mark)\n", "rates")
    with (buyer/"vive.toml").open("a") as f:
        f.write('idle="../idle.vpkg"\n')
    bundle = work/"bundle.vpkg"
    invoke(buyer, cache, "pack", "-o", bundle)
    (bank/"lib.vive").write_text("pub fn price(x:word):word => x +% 11\n")
    invoke(buyer, cache, "pack", "-o", bundle, error="conflicting checked definitions")


if __name__ == "__main__":
    run(loop_helpers, literal_objects, transpose_providers, embedded_price, helper_objects, carried_price, emit_selected_supplier, shared_object_receipt, shared_checked_body)
