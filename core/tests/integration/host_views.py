"""Run the same host reads through checked execution, C, Rust and the C FFI."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]
FIXTURES = CORE / "tests/integration/checked_optimizer"
MAPPING = FIXTURES / "members.c-host"


def main():
    source = FIXTURES / "hosts.vive"
    binary = CORE / ".lake/build/bin"
    cc = os.environ.get("CC", "clang")
    runtime = CORE / "runtime"
    run = subprocess.run
    with tempfile.TemporaryDirectory(prefix="vive-host-views-") as tmp:
        out = Path(tmp).resolve()
        for name, inputs, expected in [
            ("exchange", ["1", "9", "true"], '{"status":"ok","result":[9,2]}'),
            ("exchange", ["1", "9", "false"], '{"status":"err","result":null,"error":[2,9]}'),
            ("split_status", ["0"], '{"status":"err","result":null,"error":7}'),
        ]:
            run([binary / "vive", "opt", "probe", source, name, "--expect", expected, "--", *inputs], check=True)
        check_host_writes(binary / "vive", out)
        run(["lake", "env", "lean", "--run", FIXTURES / "HostViews.lean", source, out / "bare_field.inc"], cwd=CORE, check=True)
        run([binary / "nativeC", "export-many", "--rust-bindings", source, out,
             "sum_pairs", "vive_sum_pairs", "guarded", "vive_guarded", "dynamic", "vive_dynamic", "stored", "vive_stored",
             "observe_field", "vive_observe_field", "observe_status", "vive_observe_status", "guarded", "vive_value",
             "lookup_at", "vive_lookup_at", "--value-root", "vive_lookup_at", "--value-root", "vive_value",
             "--value-root", "vive_observe_status"], check=True)
        run([binary / "nativeC", "export-many", "--rust-bindings",
             FIXTURES.parent / "host_text/results.vive", out, "lookup", "vive_lookup",
             "denied", "vive_denied", "--value-root", "vive_lookup"], check=True)
        bundle = out / "requests"
        run([CORE.parent / "vive", "emit-core-exports", FIXTURES.parent / "host_text/inputs.vive",
             "--entry", "select", "--bundle", "--output-dir", bundle], check=True, stdout=subprocess.DEVNULL)
        manifest = json.loads((bundle / "manifest.json").read_text())
        run([binary / "nativeC", "export-many", "--rust-bindings", bundle / manifest["core_module"], out,
             manifest["entries"][0]["core_entry"], "vive_select", "--value-root", "vive_select"], check=True)
        observations = CORE.parent / "surface/spec/examples/observations.vive"
        run([binary / "nativeC", "export-many", observations, out, "cells", "vive_cells"], check=True)
        rust = [CORE / "tools/rust_host.py", "export-many", "--lib-dir", out, "--library", "hosts"]
        # The Rust driver distinguishes these workers even though their Rust interfaces match.
        run([*rust, source, "dynamic", out / "guarded.rs"], check=True)
        original = (out / "guarded.rs").stat().st_mtime_ns
        rust_exports = [(source, name, out / f"{name}.rs")
                        for name in ("guarded", "dynamic", "sum_pairs", "split_status", "observe_status",
                                     "scan_status", "window_status", "equal_names", "exchange", "checked_code")]
        run([*rust, *(arg for entry in rust_exports for arg in entry)], check=True)
        assert (out / "guarded.rs").stat().st_mtime_ns == original
        with (out / "concrete.rs").open("w") as binding:
            run([CORE / "tools/rust_host.py", "export", source, "dynamic", "--host", "super::Observed"],
                stdout=binding, check=True)
        run([CORE / "tools/rust_host.py", "export-many", CORE / "spec/examples/storage-u48.vive", "swap_field",
             out / "swap.rs", CORE / "bench/ieee/sqrt.vive", "root32", out / "root32.rs",
             CORE / "std/bit_reader_le.vive", "bits_ones_le", out / "ones.rs",
             observations, "cells", out / "cells.rs",
             observations, "skip", out / "skip.rs",
             observations, "tagged", out / "tagged.rs",
             CORE / "std/byte_views.vive", "byte_split_mut", out / "halves.rs",
             CORE / "spec/examples/borrowed-rust-boundaries.vive", "recursive", out / "recursive.rs"], check=True)
        probe_test = out / "rust-view-probe-test"
        run([os.environ.get("RUSTC", "rustc"), "--edition=2021", "--test", CORE / "tools/rust_views.rs",
             "-o", probe_test], check=True)
        run([probe_test], check=True)
        members = out / "members.txt"
        mapped = [CORE / "tools/rust_host.py", "export-many", "--lib-dir", out, "--library", "mapped",
                  FIXTURES / "members.vive", "inspect", out / "members.rs",
                  "--host", "super::MemberHost", "--members", members]
        fields = (FIXTURES / "members.txt").read_text()
        members.write_text(fields.replace("Row.label name", "Row.label previous_name"))
        run(mapped, check=True)
        views = out / "libvive_mapped_views.rlib"
        original = views.stat().st_mtime_ns
        # A field rename changes the binding while the Rust layout probe stays the same.
        members.write_text(fields)
        run(mapped, check=True)
        assert views.stat().st_mtime_ns == original
        compile_c = [cc, "-std=c11", "-pthread", "-I", runtime, "-I", FIXTURES]
        check_projection(binary / "nativeC", out, compile_c)
        check_nested_projection(binary / "nativeC", out, compile_c)
        check_invalidation(binary / "nativeC", out)
        objects = []
        for src in [*sorted(out.glob("*.c")), runtime / "runtime.c"]:
            obj = out / (src.stem + ".o")
            run([*compile_c, "-c", src, "-o", obj], check=True)
            objects.append(obj)
        # The bare workers in this translation unit select fitted loops at -O2.
        for opt in ("-O0", "-O2"):
            run([*compile_c, opt, "-I", out, FIXTURES / "host_driver.c",
                 *objects, "-o", out / "c-driver"], check=True)
            run([out / "c-driver"], check=True)
        run([CORE / "tools/rust_host.py", "rustc", "--edition=2021", "-Awarnings", "-L", out, FIXTURES / "host_driver.rs",
             "-C", f"link-arg={out / 'vive_value.o'}", "-C", f"link-arg={out / 'runtime.o'}",
             "-C", f"link-arg={out / 'vive_lookup_at.o'}",
             "-C", f"link-arg={out / 'vive_lookup.o'}",
             "-C", f"link-arg={out / 'vive_select.o'}",
             "-C", "link-arg=-pthread", "-o", out / "rust-driver"],
            env={**os.environ, "VIVE_TEST_EXPORTS": str(out)}, check=True)
        run([out / "rust-driver"], check=True)
        # Reusing a symbol for a scalar entry retires its generated host-layout header.
        run([binary / "nativeC", "export-many", source, out, "exchange", "vive_guarded"], check=True)
        assert not (out / "vive_guarded.h").exists()
    print("Reference, native C and both Rust binding interfaces agreed on host access and refusal.")


def expect_rejection(command, diagnostic):
    result = subprocess.run(command, capture_output=True, text=True)
    assert result.returncode > 0 and diagnostic in result.stderr, (command, result.returncode, result.stderr)


def check_host_writes(vive, out):
    file = out / "write.vive"
    schema = ("host Row amount:word\n"
              "host Group rows:Row[]\n"
              "fn edit_row(view g:Group, i:word) -> amount:word\n"
              "  view row := g.rows[i]\n")
    for lhs in ("row.amount", "g.rows[i].amount"):
        file.write_text(schema + f"  {lhs} = 7\n  return row.amount\n")
        expect_rejection([vive, "check", file], f":5:3: S_EFFECT: '{lhs.split('.')[0]}' borrows read-only host data")


def check_nested_projection(native, out, compile_c):
    # The facade and the nested field owner use m.X for distinct records.
    d = out / "nested"
    d.mkdir()
    (d / "cell.vive").write_text("module m\npub host X value:word\n")
    (d / "row.vive").write_text('import "cell.vive" (X)\npub host R child:X\n')
    (d / "other.vive").write_text("pub host X value:word\n")
    (d / "worker.vive").write_text('import "row.vive" (R)\nimport "other.vive" (X)\n'
                                   'pub fn inspect(row:R, other:X):word\n'
                                   '  return row.child.value *% 2 +% other.value\n')
    facade = d / "facade.vive"
    facade.write_text('pub import "worker.vive" (inspect)\nimport "other.vive" as m\nhost R tag:word\n')
    members = d / "members"
    members.write_text("R.child item\n::m.X.value a\nm.X.value b\n")
    run = subprocess.run
    saved = d / "saved.vive"
    run([native.with_name("surfaceCompiler"), "emit-core-export", facade, "--entry", "inspect",
         "--export-name", "renamed", "-o", saved], check=True)
    run([native, "bind-rust", "--host", "super::App", "--members", members,
         saved, d, "renamed", "vive_nested"], check=True)
    (d / "caller.rs").write_text(
        "mod vive_nested; struct App; struct A { a: u64 } struct B { b: u64 } struct R { item: A }\n"
        "impl vive_nested::Host for App { type R = R; type ViveEsc_58_58_109_46_88 = A;"
        " type ViveEsc_109_46_88 = B; }\n"
        "fn main() { assert_eq!(vive_nested::evaluate(&R {item:A {a:42}}, &B {b:7}), Some(91)); }\n")
    run([*compile_c, "-c", d / "vive_nested.c", "-o", d / "worker.o"], check=True)
    run([os.environ.get("RUSTC", "rustc"), "--edition=2021", "-Awarnings", d / "caller.rs",
         "-C", f"link-arg={d / 'worker.o'}", "-o", d / "caller"], check=True)
    run([d / "caller"], check=True)

    (d / "rows.h").write_text("struct A { uint64_t a; }; struct B { uint64_t b; }; struct R { struct A item; };\n")
    mapping = d / "rows.c-host"
    mapping.write_text("include rows.h\ntype R struct R\ntype ::m.X struct A\ntype m.X struct B\n"
                       "R.child item address\n::m.X.value a\nm.X.value b\n")
    run([native, "export-many", facade, d, "inspect", "vive_mapped", "--c-host", mapping], check=True)
    run([*compile_c, "-I", d, "-c", d / "vive_mapped.c", "-o", d / "mapped.o"], check=True)

    facade.write_text(facade.read_text() + "pub fn tag(r:R):word => r.tag\n")
    mapping.write_text(mapping.read_text().replace("type R ", "type ::R ").replace("R.child", "::R.child")
                       + "type R struct B\nR.tag b\n")
    run([native, "export-many", facade, d, "inspect", "vive_mapped", "tag", "vive_tag", "--c-host", mapping], check=True)
    bundle = d / "bundle.vive"
    bundle.write_text('pub import "saved.vive" (renamed)\npub import "facade.vive" (inspect)\n')
    # Publishing R adds worker.R. The explicit ::R must still select row.vive.
    worker = d / "worker.vive"
    worker.write_text("pub " + worker.read_text())
    run([native, "export-many", bundle, d, "renamed", "vive_saved", "--c-host", mapping], check=True)
    run([*compile_c, "-I", d, "-c", d / "vive_saved.c", "-o", d / "saved.o"], check=True)


def check_projection(native, out, compile_c):
    facade = out / "facade.vive"
    path = os.path.relpath(FIXTURES / "members.vive", out)
    facade.write_text(f'pub import "{path}" as api (inspect)\n')
    export = [native, "export-many", facade, out, "inspect", "vive_inspect", "--c-host"]
    narrow = out / "narrow.c-host"
    narrow.write_text(MAPPING.read_text().replace("borrow Group active", "borrow Group active.data"))
    expect_rejection([*export, narrow], "active.size")
    subprocess.run([*export, MAPPING], check=True)
    expect_rejection([*compile_c, "-DTEST_POINTER_NAME", "-c", out / "vive_inspect.c", "-o", os.devnull],
                     "Row.label")


def check_invalidation(native, out):
    source = FIXTURES / "host_callbacks.vive"
    export = [native, "export-many", source, out]
    flags = ["--trust-foreign-module", source, "--c-host"]
    cached = ("cached", "cached_change", "copied_rows")
    for name in ("missed_refresh", *cached):
        expect_rejection([*export, name, f"vive_{name}", *flags, MAPPING], "invalidated")
    cache = out / "cache.c-host"
    cache.write_text(MAPPING.read_text() + "\npreserves touch_cache\n")
    entries = [arg for name in ("after_edit", *cached) for arg in (name, f"vive_{name}")]
    subprocess.run([*export, *entries, *flags, cache], check=True)


if __name__ == "__main__":
    main()
