"""Compile a Vive plugin independently and load its table into a C caller."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
BIN = CORE / ".lake/build/bin"
NATIVE = BIN / "nativeC"
PLUGIN = HERE / "plugin.vive"
HOST = HERE / "host.vive"
VIEW = HERE / "decoder.vive"


def reject(args, reason):
    proc = subprocess.run(args, text=True, capture_output=True)
    assert proc.returncode == 1 and reason in proc.stderr, proc.stderr


def package_host(work):
    cmd = [sys.executable, "-S", CORE.parent / "vive", "package"]
    provider, consumer = work / "contract", work / "client"
    provider.mkdir()
    consumer.mkdir()
    view = provider / "decoder.vive"
    source = VIEW.read_text()
    (provider / "vive.toml").write_text("""[package]
language = "1"
name = "contract"
version = "1"
[[module]]
name = "decoder"
sources = ["decoder.vive"]
""")
    pack = [*cmd, "pack", provider, "--cache", work / "cache", "-o", work / "decoder.vpkg"]
    view.write_text(source.replace("value:word derive", "value:bool derive"))
    reject(pack, "'contract@1/decoder.Decoder.accumulate' (contract@1/decoder.Counter): open edits require")
    view.write_text(source)
    subprocess.run(pack, stdout=subprocess.DEVNULL, check=True)
    src = HOST.read_text().replace("import decoder", "import contract.decoder")
    (consumer / "host.vive").write_text(src)
    (consumer / "vive.toml").write_text("""[package]
language = "1"
name = "host"
version = "1"
[dependencies]
contract = { artifact = "../decoder.vpkg" }
[[module]]
name = "host"
sources = ["host.vive"]
[exports]
"host.run" = "vive_run"
"host.verify" = "vive_verify"
[native]
trust = ["contract@1/decoder.vive"]
""")
    archive = work / "host.a"
    subprocess.run([*cmd, "build", consumer, "--cache", work / "cache", "--kind", "static", "-o", archive],
                   stdout=subprocess.DEVNULL, check=True)
    return archive


def main(work):
    cc = [os.getenv("CC", "cc"), "-std=c11", "-O2", "-I", CORE / "runtime", "-I", work]
    emit = [NATIVE, "export-many", "--interface", work / "interface.json"]
    host = [*emit, HOST, work, "run", "vive_run", "verify", "vive_verify"]
    reject(host, "trust")
    subprocess.run([*host, "--trust-foreign-module", VIEW], check=True)
    subprocess.run([*emit, PLUGIN, work, "direct", "vive_direct"], check=True)
    table = [NATIVE, "export-vtable", PLUGIN, "Decoder"]
    subprocess.run([*table, "Scale", "vive_scale", work], check=True)
    reject([*table, "word", "vive_other", work], "no implementation")

    # A provider called by one method shares the table aliases and all bridges.
    (work / "decoder.vive").write_bytes(VIEW.read_bytes())
    source = work / "provider.vive"
    tables = (work / "vive_scale.abi.h").read_text().splitlines()
    table_type = next(line.split()[1] for line in tables if line.endswith(" vive_scale_type;"))
    for name in (table_type, "vive_scale_type", "vive_scale_impl0_bridge", "VV_PLUGIN_vive_scale", "VV_HOST_TYPES"):
        raw = f"extern c proc raw = {name} in x:word y?:word ok x y err x"
        source.write_text(PLUGIN.read_text().replace("fn multiply", raw + "\nfn multiply")
                          .replace("=> s.factor * n", "=> raw(n)?"))
        reject([NATIVE, "export-vtable", source, "Decoder", "Scale", "vive_scale", work / "bad",
                "--trust-foreign-module", source], f"'{name}' conflicts with a local export")

    # A second owner can bear the name of the first owner's bind helper.
    source.write_text("pub record Cell n:word\npub record Cell_bind n:word\n"
                      "pub fn pair() -> a:Cell b:Cell_bind\n  return Cell(1), Cell_bind(2)\n")
    subprocess.run([*emit, source, work, "pair", "vive_pair"], check=True)
    subprocess.run([*cc, "-c", work / "vive_pair.c", "-o", work / "pair.o"], check=True)

    source.write_text(source.read_text() +
                      "extern c noescape fn raw() -> n:word = vv_value_Cell_loan_bind\n"
                      "pub fn other() -> n:word\n  return raw()?\n")
    reject([NATIVE, "export-local", source, "pair", "vive_pair", "other", "vive_other",
            "--trust-foreign-module", source], "conflicts with a host carrier or helper")

    # The public header already declares these functions.
    helpers = ["extern c noescape fn reset(p:word) = vv_word_workspace_dispose(vv_word_workspace*) void\n"
               "pub fn probe(p:word) -> n:word\n  reset(p)?\n  return 1\n"]
    for store in ("slot", "buffer"):
        helpers.append(f"extern c noescape fn link(p:word, q:word) = vv_{store}_loan_bind(vv_{store}_loan*,vv_{store}_state*) void\n"
                       "pub fn probe(p:word, q:word) -> n:word\n  link(p, q)?\n  return 1\n")
    for helper in helpers:
        source.write_text(helper)
        subprocess.run([NATIVE, "export-many", source, work, "probe", "vive_probe",
                        "--trust-foreign-module", source], check=True)
        subprocess.run([*cc, "-c", work / "vive_probe.c", "-o", work / "probe.o"], check=True)

    plugin = work / "scale.so"
    client = work / "runner"
    subprocess.run([*cc, "-shared", "-fPIC", work / "vive_scale.c", "-o", plugin], check=True)
    dl = ["-ldl"] if sys.platform.startswith("linux") else []
    for workers in [[work / "vive_run.c", work / "vive_verify.c"], [package_host(work)]]:
        subprocess.run([*cc, HERE / "host.c", *workers, work / "vive_direct.c", *dl, "-o", client], check=True)
        subprocess.run([client, plugin], check=True)

    rows = HERE / "rows.vive"
    subprocess.run([*emit, rows, work, "summary", "vive_summary", "--value-root", "vive_summary",
                    "--trust-foreign-module", rows], check=True)
    subprocess.run([*cc, HERE / "rows.c", work / "vive_summary.c", "-o", client], check=True)
    subprocess.run([client], check=True)

    source.write_text(rows.read_text().replace("= label_octets", "= vv_table_vv_obj_Catalog"))
    reject([*emit, source, work / "bad", "summary", "vive_summary", "--trust-foreign-module", source],
           "conflicts with a C type name")

    # A stale interface can have the same nominal name but a different
    # slot order. Including both headers must diagnose that mismatch.
    contract = VIEW.read_text().splitlines(keepends=True)
    start = next(i for i, line in enumerate(contract) if "active(" in line)
    contract[start:start+2] = reversed(contract[start:start+2])
    (work / "decoder.vive").write_text("".join(contract))
    (work / "host.vive").write_text(HOST.read_text())
    subprocess.run([*emit, work / "host.vive", work, "run", "vive_changed",
                    "--trust-foreign-module", work / "decoder.vive"], check=True)
    reject([*cc, "-include", work / "vive_changed.abi.h", "-c", HERE / "host.c",
            "-o", work / "bad.o"], "Decoder")

    # Two headers for the same entry must expose incompatible vtable layouts.
    # Returning a loan adds an entry guard that could hide the second layout.
    record = work / "cargo.vive"
    for entry, fields in [("raw", "repr C id:word derive copy forget"), ("owned", "id:word")]:
        record.write_text(f"""record Cargo {fields}
record Port_vtable repr C n:word derive copy forget
interface Sink
  fn send(self:&Self, take cargo:Cargo)
  fn typeof(self:&Self) -> tag:Port_vtable
dynamic Port = Sink
pub fn run(port:&Port, data:bytes) -> sent:bytes@data
  port.send(Cargo(data.len))?
  return data[..]
""")
        subprocess.run([*emit, record, work / entry, "run", "vive_send", "--trust-foreign-module", record], check=True)
    # Port_vtable is a result record. GNU C++ can bind typeof explicitly.
    subprocess.run([os.getenv("CXX", "c++"), "-std=gnu++20", "-DVIVE_CPP_SPANS", "-I", CORE / "runtime",
                    "-x", "c++", "-c", work / "raw/vive_send.abi.h", "-o", work / "sink.o"], check=True)
    reject([*cc, "-include", work / "raw/vive_send.abi.h", "-x", "c", "-c", work / "owned/vive_send.abi.h",
            "-o", work / "bad.o"], "vv_table_vv_obj_Port")

    bad = work / "bad.vive"
    src = VIEW.read_text().split("pub fn measure")[0]
    for text, reason in [
        ("dynamic Port\n  fn ready(num:word)\n", "bad.vive:2:3: S_SYNTAX: the first method input must be Self or &Self"),
        (src.replace("self:&Self", "edit self:Self"), "shared &Self"),
        (src.replace("n:word", "edit n:word"), "'Decoder.active' (word): open edits require"),
        (src.replace("n:word) -> ready:bool", "take data:buffer<Value>) ! data"), "both exits"),
        (src.replace("input:bytes) -> weight:Value", "input:&Value) -> weight:&Value@input"), "borrow the receiver"),
        (src + "pub fn fake(d:Decoder)\n  return\n", "borrowed interface receiver"),
        ("record Decoder vtable weight\n"
         "record Pair count:word decoder:Decoder\n"
         "proc next in pair:Pair ok pair err pair\n"
         "  add pair.count pair.count 1\n"
         "  return ok\n"
         "end\n", "borrowed interface receiver"),
    ]:
        bad.write_text(text)
        reject([BIN / "vive", "check", bad], reason)
    print("Loaded plugin, archived interface, shared table, static dispatch, refusal and loan checks passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp).resolve())
