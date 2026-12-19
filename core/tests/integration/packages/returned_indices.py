"""An index promise belongs to one concrete view, width and return edge."""
import ctypes as c
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check import invoke


HELPERS = """pub proc locate in data:bytes i:word result?:word ok = result err =
  locals length:word room:word
  bytes.len length data
  le i length ?
  sub room length i
  le 4 room ?
  set result i
  return ok
end

pub proc relay in data:bytes i:word result?:word ok = result err =
  locals found:word
  call locate data i found ?
  set result found
  return ok
end

pub proc outside in data:bytes i:word ok = err =
  locals length:word
  bytes.len length data
  lt i length -> inside miss
inside:
  return err
miss:
  return ok
end
"""

CASES = {
    "reader": "call relay data i k ?\n  bytes.read t data k u32le ?\n  bytes.load out data k ?\n  add out t out",
    "wide": "call locate data i k ?\n  bytes.read out data k u64le ?",
    "wrong": "call locate data i k ?\n  bytes.load out other k ?",
    "changed": "call locate data i k ?\n  add k k 4\n  bytes.load out data k ?",
    "rebound": ("bytes.window part data 0 4 ?\n  call locate part i k ?\n"
                "  bytes.window part data 0 0 ?\n  bytes.load out part k ?"),
    "inside": "call outside data i -> refuse take\nrefuse:\n  return err\ntake:\n  bytes.load out data i ?",
    "joined": "call outside data i -> take take\ntake:\n  bytes.load out data i ?",
    "short": "call outside data[0,4] i -> refuse take\nrefuse:\n  return err\ntake:\n  bytes.load out data i ?",
}


def exercise(library, minimum):
    word = c.c_uint64
    for name in CASES:
        read = getattr(library, "vive_" + name)
        read.restype = c.c_bool
        read.argtypes = [c.c_char_p, c.c_size_t, c.c_char_p, c.c_size_t, word, c.POINTER(word)]
        for data in (b"", b"x", b"1234", b"abcdefgh"):
            for i in (0, 1, 3, 4, 8, 2**64 - 1):
                room = len(data) - i
                out = word(1234)
                ok = read(data, len(data), b"", 0, i, c.byref(out))
                if name == "reader" and room >= max(minimum, 4):
                    value = int.from_bytes(data[i:i+4], "little") + data[i]
                elif name == "wide" and room >= max(minimum, 8):
                    value = int.from_bytes(data[i:i+8], "little")
                elif name == "changed" and room >= max(minimum, 5):
                    value = data[i+4]
                elif (name in ("inside", "joined") or name == "short" and i < 4) and room > 0:
                    value = data[i]
                else:
                    value = None
                assert (ok, out.value) == (value is not None, 1234 if value is None else value), (name, i, data)


def suite(work):
    provider, client = work/"index", work/"client"
    cache = work/"cache"
    provider.mkdir()
    client.mkdir()
    (provider/"vive.toml").write_text('[package]\nlanguage="1"\nname="index"\nversion="1"\n')
    source = provider/"lib.vive"
    source.write_text(HELPERS)
    manifest = client/"vive.toml"
    manifest.write_text('[package]\nlanguage="1"\nname="client"\nversion="1"\n'
                        f'sources="{" ".join(CASES)}"\n[dependencies]\n'
                        'index={path="../index", version="1"}\n[exports]\n'
                        + "".join(f'{n}="vive_{n}"\n' for n in CASES))
    for name, body in CASES.items():
        (client/f"{name}.vive").write_text(
            "import index (locate, relay, outside)\n"
            f"pub proc {name} in data:bytes other:bytes i:word out?:word ok = out err =\n"
            f"  locals k:word t:word part:bytes\n  {body}\n  return ok\nend\n")

    def build(stage, minimum, bounded_refusal=True):
        output = work/f"{stage}.so"
        plan = invoke(client, cache, "build", "-o", output, "--emit-dir", work/stage)
        # An object-only provider makes the summaries the sole source of
        # cross-unit bounds, even for a check small enough to inline.
        if stage in ("binary", "guarded"):
            assert not any(plan["imported_bodies"].values()), plan
        sites = json.loads((work/stage/"bounds.json").read_text())
        for name in CASES:
            checks = [s["proved"] for s in sites if s["location"].startswith(f"client@1/{name}.vive:")]
            expected = ([minimum >= 4, True] if name == "reader"
                        else [bounded_refusal and name == "inside"])
            assert checks == expected, (stage, name, sites)
        exercise(c.CDLL(str(output)), minimum)

    build("source", 4)
    narrower = HELPERS.replace("le 4 room", "le 1 room")
    source.write_text(narrower)
    build("edited", 1)
    source.write_text(HELPERS)
    manifest.write_text(manifest.read_text().replace('path="../index"', 'artifact="../index.vpkg"'))
    invoke(provider, cache, "pack", "-o", work/"index.vpkg")
    build("binary", 4)

    # The packed reader has already used the width-four promise.
    invoke(client, cache, "pack", "-o", work/"client.vpkg")
    buyer = work/"buyer"
    buyer.mkdir()
    (buyer/"vive.toml").write_text('[package]\nlanguage="1"\nname="buyer"\nversion="1"\n'
                                   '[dependencies]\nclient="../client.vpkg"\nindex="../index"\n'
                                   '[exports]\nreader="vive_reader"\n')
    (buyer/"lib.vive").write_text("pub import client (reader)\n")
    invoke(buyer, cache, "build", "-o", work/"shared.so")
    source.write_text(narrower)
    invoke(buyer, cache, "build", "-o", work/"shared.so", error="conflicting effects")

    # A one-byte success promise leaves the u32 read in reader unproved.
    # Refusing an empty view also requires inside to check its byte load.
    source.write_text(narrower.replace("  lt i length", "  le 1 length ?\n  lt i length"))
    invoke(provider, cache, "pack", "-o", work/"index.vpkg")
    build("guarded", 1, bounded_refusal=False)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="vive-returned-index-") as tmp:
        suite(Path(tmp))
    print("Checked returned indices across source, edited, object-only and shared workers.")
