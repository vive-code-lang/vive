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
    (provider / "vive.toml").write_text('''[package]
name = "accum"
version = "1"
[[module]]
name = "accumulate"
surface = ["accumulate.vive"]
''')
    package("pack", provider, "-o", work / "accum.vpkg")
    client = work / "app"
    client.mkdir()
    shutil.copy(HERE / "client.vive", client)
    (client / "vive.toml").write_text('''[package]
name = "client"
version = "1"
[dependencies]
accum = {artifact="../accum.vpkg"}
[[module]]
name = "app"
surface = ["client.vive"]
[exports]
"app.run" = "vive_accum"
''')
    lib = work / "client.so"
    package("build", client, "--kind", "shared", "-o", lib)
    run = c.CDLL(str(lib)).vive_accum
    run.argtypes, run.restype = [c.c_char_p, c.c_size_t, c.POINTER(c.c_uint64)], c.c_bool
    data = bytes(range(256))
    value = c.c_uint64()
    assert run(data, len(data), c.byref(value)) and value.value == sum(data)
    print("Archived generic accumulator with client implementation passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp).resolve())
