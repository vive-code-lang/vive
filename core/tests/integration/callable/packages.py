"""Specialize an archived library against a client's own dynamic receiver."""
import ctypes as c
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def main(work):
    def package(action, path, *args):
        subprocess.run([sys.executable, "-S", CORE.parent / "vive", "package", action, path,
                        "--cache", work / "cache", *args], stdout=subprocess.DEVNULL, check=True)

    provider = work / "provider"
    provider.mkdir()
    shutil.copy(CORE / "std/accumulate.vive", provider)
    shutil.copy(HERE / "generic.vive", provider)
    (provider / "vive.toml").write_text('''[package]
language = "1"
name = "accum"
version = "1"
[[module]]
name = "accumulate"
surface = ["accumulate.vive"]
[[module]]
name = "generic"
surface = ["generic.vive"]
''')
    package("pack", provider, "-o", work / "accum.vpkg")
    client = work / "app"
    client.mkdir()
    shutil.copy(HERE / "client.vive", client)
    (client / "vive.toml").write_text('''[package]
language = "1"
name = "client"
version = "1"
[dependencies]
accum = {artifact="../accum.vpkg"}
[[module]]
name = "app"
surface = ["client.vive"]
[exports]
"app.run" = "vive_accum"
"app.generic" = "vive_generic"
''')
    lib = work / "client.so"
    package("build", client, "--kind", "shared", "-o", lib)
    api = c.CDLL(str(lib))
    run = api.vive_accum
    run.argtypes, run.restype = [c.c_char_p, c.c_size_t, c.POINTER(c.c_uint64)], c.c_bool
    data = bytes(range(256))
    value = c.c_uint64()
    assert run(data, len(data), c.byref(value)) and value.value == sum(data)
    generic = api.vive_generic
    generic.argtypes, generic.restype = [c.c_uint64, c.POINTER(c.c_uint64)], c.c_bool
    assert generic(173, c.byref(value)) and value.value == 173
    print("Archived generic methods, closures and client implementation passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp).resolve())
