"""Build and run complete applications, platform adapters and codecs."""
import ctypes
import json
from pathlib import Path
import shutil
import subprocess
import zlib

from check import HERE, ROOT, invoke, run


def programs(work):
    app = work / "programs"
    app.mkdir()
    (app / "vive.toml").write_text("""[package]
language = "1"
name = "example"
version = "1"
[dependencies]
std = {modules = ["ascii"]}
[bin]
answer = "answer"
[test]
decimal = "decimal"
""")
    src = app / "lib.vive"
    src.write_text("""import std.ascii (ascii_decimal)
places: word
pub fn answer() -> status
  return ascii_decimal("42", 255)?
pub fn decimal()
  status := answer()?
  guard status == 42
""")

    def command(action, expected=0):
        proc = subprocess.run([ROOT / "vive", action, "--cache", work / "cache"],
                              cwd=app, capture_output=True, text=True)
        assert proc.returncode == expected, proc
        return proc.stdout

    product = Path(json.loads(command("build"))["output"])
    product.unlink()
    command("run", 42)
    command("test")
    src.write_text(src.read_text().replace('"42"', '"43"'))
    command("test", 1)
    command("run", 43)
    src.write_text(src.read_text().replace("std.ascii", '"std/ascii.vive"'))
    error = invoke(app, work / "cache", "check", error='cannot load')
    assert str(app / 'std/ascii.vive') in error, error


def platform_programs(work):
    app = work / "platform"
    shutil.copytree(HERE / "platform", app)
    path = work / "two words"
    subprocess.run([ROOT / "vive", "test", app, "--cache", work / "cache", "--", path], check=True)
    assert path.read_bytes() == b"data"


def value_imports(work):
    project = shutil.copytree(HERE / "value_imports", work / "text")
    cache = work / "cache"
    manifest = project / "vive.toml"
    source = manifest.read_text()
    manifest.write_text(source.replace('modules = ["utf8"]', 'modules = ["ascii"]'))
    error = invoke(project, cache, "check", error='std.utf8')
    assert '"utf8" in std.modules' in error, error
    (project / "shadow.vive").write_text("pub fn utf8_validate(data:bytes):word => data.len\n")
    manifest.write_text(source + '\n[[module]]\nname="std.utf8"\nsources=["shadow.vive"]\n')
    invoke(project, cache, "check", error="'std.utf8' is reserved for the standard library")
    manifest.write_text(source)
    exported = work / "length.vive"
    exported.write_bytes(subprocess.check_output(
        [ROOT / "vive", "emit-core-export", project / "lib.vive", "--entry", "length"], cwd=work))
    subprocess.run([ROOT / "core/.lake/build/bin/vive", "check", exported], check=True, stdout=subprocess.PIPE)
    built = invoke(project, cache, "build", "--kind", "shared", "-o", work / "text.so")
    length = ctypes.CDLL(built["output"]).vive_length
    word = ctypes.c_uint64
    length.argtypes = [ctypes.c_char_p, ctypes.c_size_t, word, ctypes.POINTER(word)]
    length.restype = ctypes.c_bool
    for data, limit, expected in [(b"\xc3\xa9", 1, 1), (b"abc", 7, 3), (b"\xc3(", 4, 0)]:
        result = invoke(project, cache, "run", "--entry", "text.length", "--inputs", "hex:" + data.hex(), str(limit))
        assert result == {"status": "ok", "result": expected}
        out = word()
        assert length(data, len(data), limit, ctypes.byref(out)) and out.value == expected
    def splice(first):
        return invoke(project, cache, "run", "--entry", "text.splice", "--inputs",
                      "hex:aaaaaa", "hex:c3a961", "hex:62", str(first), "2")
    assert splice(0) == {"status": "ok", "result": 2, "mutableBytes": [[98, 97, 170]]}
    assert splice(1) == {"status": "err", "result": None, "mutableBytes": [[170, 170, 170]]}


def codecs(work):
    product = invoke(HERE / "codecs", work / "cache", "build", "-o", work / "codec.so")
    native = ctypes.CDLL(product["output"])
    word = ctypes.c_uint64
    view = [ctypes.c_char_p, ctypes.c_size_t]
    out = ctypes.POINTER(word)
    for call, signature in (
        (native.vive_quote, view + view + [word, out]),
        (native.vive_prefix, view * 2 + [out]),
        (native.vive_digest, view + [word, out]),
        (native.vive_translate, view * 3),
        (native.vive_unquote, view + [word] + view + [out, out]),
        (native.vive_number, [word, word] + view + [out]),
        (native.vive_preview, [word, ctypes.c_int64, out, out]),
        (native.vive_decimal_suffix, view + [word, out]),
        (native.vive_hex_suffix, view + [word, out]),
        (native.vive_write, view + view + [word, out]),
        (native.vive_read, view + [word, out, out, out]),
        (native.vive_uleb_prefix, view + [word, word, word, out, out, out]),
        (native.vive_uleb_read, view + [word, out, out]),
        (native.vive_uleb_write, view + [word, word, out]),
    ):
        call.restype, call.argtypes = ctypes.c_bool, signature
    first, size, end = word(), word(), word()
    table = bytes((59 * i + 37) % 256 for i in range(256))
    for n in (0, 15, 16, 31, 32, 63, 64, 65, 256):
        dst = ctypes.create_string_buffer(b"." * (n + 1))
        assert native.vive_translate(table, n, table, len(table), dst, len(dst))
        assert dst.raw[:n+1] == table[:n].translate(table) + b"."
    for table_len, capacity in ((2, 3), (256, 2)):
        dst = ctypes.create_string_buffer(b"...")
        assert not native.vive_translate(b"\1\0\2", 3, table, table_len, dst, capacity)
        assert dst.raw[:3] == bytes([table[1], table[0]]) + b"."
    payload = bytes(range(255))
    assert native.vive_digest(payload, len(payload), 0x1234, first)
    assert first.value == zlib.crc32(payload, 0x1234)
    data = payload * 5
    for pos in (0, 7, 31, 32, 511, 512, 1031, len(data) - 1, len(data)):
        other = data[:pos] + b"\xff" + data[pos:]
        for n in (pos, len(data)):
            assert native.vive_prefix(data, n, other, len(other), first)
            assert first.value == pos
    buf = ctypes.create_string_buffer(256)
    for value in (0, -42, -2**63, 2**63-1, 2**64-1):
        assert native.vive_number(value < 0, value, buf, len(buf), size)
        assert buf.raw[:size.value] == str(value).encode()

    for value in (0, -1234, -2**63, 2**63 - 1):
        label = f"1f:{value}".encode()
        assert native.vive_preview(31, value, first, size)
        assert bool(first.value) == (len(label) <= 8)
        assert size.value.to_bytes(8, "little") == label[:8].ljust(8, b"\0")

    for write, radix in ((native.vive_decimal_suffix, "d"), (native.vive_hex_suffix, "x")):
        for value in (0, 0xabcdef, 2**64 - 1):
            digits = format(value, radix).encode()
            dst = ctypes.create_string_buffer(b"." * 24)
            assert write(dst, 22, value, first)
            assert first.value == 22 - len(digits)
            assert dst.raw[:24] == b"." * first.value + digits + b".."
            short = len(digits) - 1
            assert not write(dst, short, value, first)
            assert dst.raw[:short] == digits[1:]

    for text in ("", '" \\ /', "".join(map(chr, range(32))), "é𝄞水", "é𝄞水" * 8):
        payload = text.encode()
        assert native.vive_quote(payload, len(payload), buf, len(buf), 2, end)
        assert json.loads(buf.raw[2:end.value]) == text
        token = json.dumps(text).encode()
        assert native.vive_unquote(token, len(token), 0, buf, len(buf), end, size)
        assert end.value == len(token) and buf.raw[:size.value] == payload
    for token in (b'"\\udfff"', b'"\\ud800\\u1040"', b'"\\u123"', b'"\xff"', b'"\0"'):
        assert not native.vive_unquote(token, len(token), 0, buf, len(buf), end, size)

    short = ctypes.create_string_buffer(b".......")
    assert not native.vive_quote(b"\x1f", 1, short, 7, 0, end)
    assert short.value == b"......."
    token = b'"a\\ud834\\udd1e"'
    assert not native.vive_unquote(token, len(token), 0, short, 3, end, size)
    assert short.value == b"a\xf0\x9d...."

    for payload, prefix in ((b"", b"\0"), (b"a"*128, b"\x80\1")):
        assert native.vive_write(payload, len(payload), buf, len(buf), 1, end)
        assert buf.raw[1:end.value] == prefix + payload
        assert native.vive_read(buf, end.value, 1, first, size, end)
        assert size.value == len(payload) and buf.raw[first.value:end.value] == payload
        assert not native.vive_read(buf, end.value-1, 1, first, size, end)
    before = buf.raw
    assert not native.vive_write(b"a" * 128, 128, buf, 129, 0, end)
    assert buf.raw == before
    assert not native.vive_uleb_write(buf, 1, 0, 128, end)
    assert buf.raw == b"\x80" + before[1:]
    assert native.vive_uleb_write(buf, 10, 0, 2**64-1, end) and end.value == 10
    assert native.vive_uleb_read(buf, 10, 0, end, size) and size.value == 2**64-1
    for malformed in (b"\x80\0", b"\x80"*9+b"\2"):
        assert not native.vive_uleb_read(malformed, len(malformed), 0, end, size)
    status = word()
    overflow = b"\x81" + b"\x80" * 8 + b"\x03"
    for raw, bounded, minimal, expected in (
        (b"\x80", 0, 0, (1, 0, 0)),
        (b"\x80" * 10, 0, 0, (2, 0, 0)),
        (overflow, 1, 0, (2, 0, 0)),
        (overflow, 0, 1, (0, 11, 2**63 + 1)),
        (b"\x80\0", 1, 1, (3, 0, 0)),
        (b"\x80\0!", 1, 0, (0, 3, 0)),
    ):
        assert native.vive_uleb_prefix(b"!" + raw, len(raw) + 1, 1, bounded, minimal, status, end, size)
        assert (status.value, end.value, size.value) == expected


if __name__ == "__main__":
    run(programs, platform_programs, value_imports, codecs)
