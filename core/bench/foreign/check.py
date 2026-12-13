"""Exercise host-selected foreign bindings and file custody through generated C on Unix."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
EXAMPLE = CORE / "examples/resource"
NATIVE = CORE / ".lake/build/bin/nativeC"
ALIAS = """import "cursor.vive"
extern c proc duplicate = vf_destroy in handle:word ok - err -
pub proc forged in id:word out?:word ok id out err id
  locals copy:word
  set copy id
  call duplicate copy else refused
  set out 1
  return ok
refused: return err
end
"""
RETRY = """import "cursor.vive" (Cursor, cursor_destroy, cursor_try_destroy)
pub proc close_retry in cursor:Cursor ok - err -
  call {closer} cursor else retry
  return ok
retry:
  call cursor_destroy cursor else refused
  return ok
refused: return err
end
"""
CANCEL = """import "pending-read.vive" as job (Reading, Cancelling, read_cancel)
pub proc invalid in reading:Reading ok - err reading
  locals cancelling:Cancelling again:Cancelling
  call read_cancel reading cancelling else refused
  {action}
  return ok
refused: return err
end
"""


def emit(source, proc, modules):
    args = [NATIVE, "export", source, proc, "vive_" + proc]
    for module in modules:
        args += ["--trust-foreign-module", module]
    return subprocess.run(args, capture_output=True, text=True)


def run_adapter(temp, provider, client, entries, driver, data):
    cc = os.environ.get("CC", "cc")
    objects = []
    for entry in entries:
        result = emit(client, entry, [provider])
        result.check_returncode()
        c, obj = temp / (entry + ".c"), temp / (entry + ".o")
        c.write_text(result.stdout)
        subprocess.run([cc, "-std=c11", "-O2", "-I", CORE / "runtime", "-c", c, "-o", obj], check=True)
        objects.append(obj)
    subprocess.run(["ar", "rcs", temp / f"lib{driver}.a", *objects], check=True)
    exe = temp / driver
    subprocess.run(["rustc", "--edition=2021", "-C", "panic=abort", HERE / f"{driver}.rs", "-L", f"native={temp}",
                    "-l", f"static={driver}", "-o", exe], check=True)
    subprocess.run([exe, data], check=True, timeout=30)


def check_provider_headers(temp):
    source = temp / "steps.vive"
    source.write_text("""extern c noescape fn ambient(x:word, step:word=5) -> n:word = host_step
pub extern c noescape proc explicit_step = host_step in x:word step:word n?:word ok = n err =
pub fn step(x:word):word => ambient(x)?
""")
    code = subprocess.check_output([NATIVE, "export-local", source, "step", "vive_step",
                                    "explicit_step", "vive_explicit", "--trust-foreign-module", source], text=True)
    # Both entries call the same provider. Only the logical caller supplies the default.
    code += """
bool host_step(uint64_t x, uint64_t step, uint64_t *n) { *n = x + step; return true; }
int main(void) {
    uint64_t n;
    if (!vive_step(7, &n) || n != 12) return 1;
    return !vive_explicit(7, 3, &n) || n != 10;
}
"""
    exe = temp / "steps"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-I", CORE / "runtime",
                    "-x", "c", "-", "-o", exe], input=code, text=True, check=True)
    subprocess.run([exe], check=True)


def check_batch_names(temp):
    source = HERE / "batch-names.vive"
    output = temp / "batch"
    for caller in ("through_provider", "through_scalar"):
        public = ("local_leaf", "vive_local_leaf")
        imported = (caller, "vive_caller")
        for first, second in ((public, imported), (imported, public)):
            result = subprocess.run([NATIVE, "export-many", source, output, *first, *second,
                                     "--trust-foreign-module", source], capture_output=True, text=True)
            assert result.returncode == 1 and "conflicts with a public export in this batch" in result.stderr, result
            assert not output.exists()
    subprocess.run([NATIVE, "export-many", source, output, "through_provider", "vive_caller",
                    "local_leaf", "vive_separate_leaf", "--trust-foreign-module", source], check=True)


def check_imported_worker_names(temp):
    source, helper = temp/"caller.vive", temp/"helper.vive"
    source.write_text('import "helper.vive" (input)\n'
                      "extern c fn fetch(x:word):word = vv_p_3\n"
                      "pub fn run(x:word):word => fetch(input(x)?)?\n")
    host = """
bool vv_p_3(uint64_t x, uint64_t *y) { *y = x + 1; return true; }
int main(void) {
    uint64_t out;
    return !(vive_run(6, &out) && out == 7);
}
"""
    # The unchanged client must still link when the imported module gains a worker.
    for body in ("pub fn input(x:word):word => x\n",
                 "fn step(x:word):word => x\npub fn input(x:word):word => step(x)?\n"):
        helper.write_text(body)
        unit = emit(source, "run", [source])
        assert unit.returncode == 0, unit.stderr
        binary = temp/"provider"
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-I", CORE/"runtime",
                        "-x", "c", "-", "-o", binary], input=unit.stdout + host, text=True, check=True)
        subprocess.run([binary], check=True)


def main():
    with TemporaryDirectory() as directory:
        temp = Path(directory).resolve()
        check_provider_headers(temp)
        check_batch_names(temp)
        check_imported_worker_names(temp)
        provider = EXAMPLE / "cursor.vive"
        client = EXAMPLE / "read-cursors.vive"
        alias = temp / "alias.vive"
        alias.write_text(ALIAS)
        shutil.copyfile(provider, temp / provider.name)
        retry = temp / "retry.vive"
        for closer, accepted in (("cursor_try_destroy", True), ("cursor_destroy", False)):
            retry.write_text(RETRY.format(closer=closer))
            r = subprocess.run([CORE / ".lake/build/bin/vive", "check", retry], capture_output=True, text=True)
            if accepted:
                r.check_returncode()
            else:
                assert r.returncode == 1 and "'cursor' is not definitely live" in r.stderr, r
        for src, proc, modules, denied in [
            (client, "walk_pair", [], provider),
            (client, "walk_pair", [client], provider),
            (alias, "forged", [temp / provider.name], alias),
        ]:
            r = emit(src, proc, modules)
            assert r.returncode == 1 and not r.stdout, r
            assert f"requires host trust for declaring module '{denied}'" in r.stderr, r.stderr
        pending = EXAMPLE / "pending-read.vive"
        shutil.copyfile(pending, temp / pending.name)
        invalid = temp / "invalid.vive"
        for action, diagnostic in (("drop cancelling", "'job.ReadJob<job.CancelRequested>' has no implicit disposer"),
                                   ("call read_cancel cancelling again else refused", "expected job.ReadJob<job.ActiveRead>, found job.ReadJob<job.CancelRequested>")):
            invalid.write_text(CANCEL.format(action=action))
            r = subprocess.run([CORE / ".lake/build/bin/vive", "check", invalid], capture_output=True, text=True)
            assert r.returncode == 1 and diagnostic in r.stderr, r
        data = temp / "bytes"
        data.write_bytes(bytes([11, 23, 37, 49]))
        run_adapter(temp, provider, client, ("walk_pair", "retry_close"), "files", data)
        run_adapter(temp, pending, EXAMPLE / "read-jobs.vive", ("read_jobs",), "workers", data)
        source = HERE / "writebacks.vive"
        roots = ("ordinary_outputs", "recorded_outputs")
        entries = [arg for root in roots for arg in (root, "vive_" + root)]
        subprocess.run([NATIVE, "export-many", source, temp, *entries,
                        "--trust-foreign-module", source], check=True)
        units = [temp / ("vive_" + root + ".c") for root in roots]
        exe = temp / "outputs"
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-I", CORE / "runtime",
                        "-I", temp, *units, HERE / "writebacks.c", "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    main()
