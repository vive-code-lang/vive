"""Check source, toolchain and checkout changes against incremental builds."""
import ctypes
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess

from check import run
from edit_plans import build, driver, emit, value
from scoped_imports import invoke, package


def toolchain_edits(work):
    """Nested compiler options and linker inputs affect different build stages."""
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="flags"\nversion="1"\n'
                                    '[exports]\nlevel="vive_level"\n[native]\n'
                                    'trust=["flags@1/lib.vive"]\nheaders={"flags@1/lib.vive"="level.h"}\n')
    (work / "lib.vive").write_text("extern c fn number() -> n:word = const LEVEL value\n"
                                   "pub fn level(x:word) -> n:word => x +% number()\n")
    (work / "level.h").write_text("#include <offset.h>\nunsigned extra(void);\n#define LEVEL (BASE + OFFSET + extra())\n")
    for offset in (0, 4):
        directory = work / str(offset)
        directory.mkdir()
        (directory / "offset.h").write_text(f"#define OFFSET {offset}\n")
    extra = work / "extra.c"
    extra.write_text("unsigned extra(void) { return EXTRA; }\n")
    compiler, nested, linker = (work / name for name in ("cc", "nested flags", "ld"))
    compiler.write_text(f'@"{nested}"')
    nested.write_text("-DBASE=1")
    linker.write_text(f'"{extra}" -DEXTRA=10')

    def compile_package(offset=0, *options, cwd=None):
        return json.loads(subprocess.check_output([
            driver, "build", work, "--cache", work / "cache", f"--cflag=@{compiler}", f"--ldflag=@{linker}", *options
        ], cwd=cwd, env={**os.environ, "CPATH": str(work / str(offset))}))

    compile_package()
    assert compile_package()["cache_hit"]
    nested.write_text("-DBASE=2")
    assert compile_package()["objects"]
    linker.write_text(f'"{extra}" -DEXTRA=20')
    linked = compile_package()
    assert linked["linked"] and not linked["objects"]
    redirected = compile_package(offset=4)
    assert value(ctypes.CDLL(redirected["output"]), "level", 3) == (True, 29)

    # The same -l option can select different code after an archive edit.
    linker.write_text(f'-L"{work}" -lextra')
    obj = work / "extra.o"
    for amount in (30, 40):
        subprocess.run([os.getenv("CC", "cc"), "-fPIC", f"-DEXTRA={amount}", "-c", extra, "-o", obj], check=True)
        subprocess.run(["ar", "rcs", work / "libextra.a", obj], check=True)
        # Distinct paths let the dynamic loader observe both library images.
        args = (4, "-o", work / str(amount) / "libflags.so")
        linked = compile_package(*args)
        assert linked["linked"] and not linked["objects"]
        assert value(ctypes.CDLL(linked["output"]), "level", 3) == (True, 9 + amount)
        assert compile_package(*args)["cache_hit"]
        shutil.copyfile(work / "libextra.a", work / str(amount) / "libextra.a")

    # Keep the options and package fixed while changing their working directory.
    linker.write_text("-L. -lextra")
    for amount in (30, 40):
        cwd = work / str(amount)
        linked = compile_package(4, "-o", cwd / "relative.so", cwd=cwd)
        assert not linked["objects"]
        assert value(ctypes.CDLL(linked["output"]), "level", 3) == (True, 9 + amount)
    linker.write_text(f'-L"{work}" -lextra')
    for offset in (0, 4):
        cwd = work / str(offset)
        linked = compile_package(4, "--cflag=-I.", "-o", cwd / "relative.so", cwd=cwd)
        assert value(ctypes.CDLL(linked["output"]), "level", 3) == (True, 45 + offset)

    # Supply the header through a compiler response and compile C while linking.
    manifest = work / "vive.toml"
    manifest.write_text(manifest.read_text().partition("headers=")[0])
    nested.write_text(f'-DBASE=2 -include "{work / "level.h"}"')
    linker.write_text(f'"{extra}" -DEXTRA=20')
    # Keep the install name fixed while giving the loader distinct paths.
    name = Path(compile_package()["output"]).name
    provider = work / "extra.h"
    provider.write_text("#define BONUS 1\n")
    edits = [
        (extra, '#include "extra.h"\nunsigned extra(void) { return EXTRA + BONUS; }\n', 26, False),
        (provider, "#define BONUS 2\n", 27, False),
        (work / "0/offset.h", "#define OFFSET 4\n", 31, True),
    ]
    for path, text, score, recompile in edits:
        path.write_text(text)
        linked = compile_package(0, "-o", work / str(score) / name)
        assert linked["linked"] and bool(linked["objects"]) == recompile
        assert value(ctypes.CDLL(linked["output"]), "level", 3) == (True, score)
    assert compile_package()["cache_hit"]


def image_ownership(work):
    """Editing a shared table recompiles its provider, even with a local copy."""
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="colors"\nversion="1"\n[exports]\n'
                                    'consume="vive_consume"\nreader="vive_reader"\n'
                                    '[native]\nlocal=["lib.vive#consume"]\n')
    (work / "lib.vive").write_text("""pub import "rows.vive" (reader)
pub fn consume(i:word):word
  v := reader(i)
  return v +% 4
""")
    for shift in (1, 2):
        (work / "rows.vive").write_text(f"""fn shade(i:word):u8
  tabulate 16
  guard i < 16
  return u8(i +% {shift})
pub fn reader(i:word):word => word(shade(i))
""")
        report = build(work, shift)
        if shift == 2:
            reader, = (name for names in report["imported_bodies"].values() for name in names)
            assert report["objects"] == [reader], report
        lib = ctypes.CDLL(str(work / f"{shift}.so"))
        assert value(lib, "consume", 7) == (True, 11 + shift)


def spelling_edits(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="words"\nversion="1"\n[exports]\n'
                                    'probe="vive_probe"\n')
    (work / "lib.vive").write_text('import "words.vive" (find)\npub fn probe(name:bytes) -> tag:word => find(name)\n')
    prefix = b"prefix_with_a_shared_center_and_tail_"
    # One moving window distinguishes the pair. A third name differing
    # at byte 24 requires the indexed search to compare two distant bytes.
    pair = [b"aaaaaaaa" + c + b"x" * 251 for c in (b"A", b"B")]
    third = pair[0][:24] + b"y" + pair[0][25:]
    # The missing length and the changed middle byte select the final
    # member's slot. Its length and full spelling must both agree.
    spaced = [b"start" + b"x" * n + b"stop" for n in (0, 1, 3, 4, 5)]
    # Move between the literal, single-candidate and colliding indexed forms.
    # Edit spellings at the same width before changing the input shape.
    groups = ([b"x", b"y"], [b"z", prefix+b"one", prefix+b"two", prefix+b"\xff\0"],
              [b"z", prefix+b"two", prefix+b"one", prefix+b"\0\xff"],
              pair, [*pair, third], spaced, [b"x", b"y"])
    missing = {b"", b"?", prefix, b"startxxstop", b"startxXxxxstop"}
    word = ctypes.c_uint64
    for i, keys in enumerate(groups):
        rows = ['pub codes Terms lookup find by key columns key:bytes']
        for j, name in enumerate(keys):
            spelling = ''.join(f'\\x{b:02x}' for b in name)
            if name.startswith(prefix):
                split = 4 * len(prefix)
                rows.append(f'  row{j} (b"{spelling[:split]}" b"{spelling[split:]}")')
            else:
                rows.append(f'  row{j} b"{spelling}"')
            missing.update([name, name[:-1], name+b"!"])
        (work / "words.vive").write_text("\n".join([*rows, ""]))
        build(work, str(i))
        find = ctypes.CDLL(str(work / f"{i}.so")).vive_probe
        find.argtypes = (ctypes.c_char_p, ctypes.c_size_t, ctypes.POINTER(word))
        find.restype = ctypes.c_bool
        for name in missing:
            tag = word(42)
            assert find(name, len(name), ctypes.byref(tag)) == (name in keys)
            assert tag.value == (keys.index(name) if name in keys else 42)


def shared(work):
    manifest = work/"vive.toml"
    manifest.write_text('[package]\nlanguage="1"\nname="edits"\nversion="1"\n[exports]\nmapped="vive_mapped"\n'
                        'a="vive_a"\nb="vive_b"\nkeyed="vive_keyed"\n')
    source = work/"lib.vive"
    original = """proc read<T> cold in v:T copy?:T out?:word ok = copy out err =
  dup copy v
  set out 7
  return ok
end
pub map mapped u8 u8 identity_word
proc identity_word in x:word ok = err =
  return ok
end
pub proc keyed in n:word out?:word ok = out err =
  value.hash out n
  return ok
end
pub proc Other in n:word out?:word ok = out err =
  add out n 1
  return ok
end
""" + "".join(f"""pub proc {name} in n:word out?:word ok = out err =
  locals copied:word
  call read<word> n copied out ?
  return ok
end
""" for name in ("a", "b"))
    source.write_text(original)
    initial = build(work, "cold")
    # Adding a root can renumber the shared specialization without changing either caller.
    manifest.write_text(manifest.read_text().replace('[exports]', '[exports]\nOther="vive_other"'))
    added = build(work, "added")
    assert not set(initial["optimized"]).intersection(added["optimized"]), added
    assert value(ctypes.CDLL(added["output"]), "a", 10) == (True, 7)
    source.write_text(original.replace("set out 7", "set out 8"))
    edit = build(work, "edit")
    lib = ctypes.CDLL(edit["output"])
    assert len(edit["planned"]) == 1 and edit["planned"] == edit["objects"], edit
    assert value(lib, "a", 10) == value(lib, "b", 10) == (True, 8)

    source.write_text(original.replace("dup copy v", "eq 1 0 ?\n  dup copy v"))
    refusal = build(work, "refusal")
    lib = ctypes.CDLL(refusal["output"])
    assert value(lib, "a", 10) == value(lib, "b", 10) == (False, 99)
    assert value(lib, "other", 10) == (True, 11)
    assert "vive_other" not in refusal["planned"], refusal

    # The host owns the leaf until another procedure calls it.
    leaf = source.read_text().replace("add out n 1", "add out n 2")
    source.write_text(leaf)
    edit = build(work, "leaf")
    assert edit["objects"] == ["vive_other"], edit
    assert value(ctypes.CDLL(edit["output"]), "other", 10) == (True, 12)
    # A new caller shares the existing key operation.
    source.write_text(leaf.replace("add out n 2", "value.hash out n"))
    keyed = ctypes.CDLL(build(work, "keyed")["output"])
    assert value(keyed, "other", 10) == value(lib, "keyed", 10)
    # Changing one key user should visit its callees, even if a different
    # input type is encountered first when all exports are linked together.
    keys = source.read_text().replace("pub proc Other in n:word", "pub proc Other in n:u8")
    source.write_text(keys)
    full = build(work, "two-keys")
    source.write_text(keys.replace("value.hash out n", "value.hash out n\n  add out out 1", 1))
    partial = build(work, "one-key")
    assert partial["plan_workers"] < full["plan_workers"]
    assert emit(work, "cache")[1] == emit(work, "clean")[1]
    assert value(ctypes.CDLL(partial["output"]), "keyed", 10) == (True, value(keyed, "keyed", 10)[1] + 1)
    source.write_text(leaf.replace("call read<word> n copied out ?", "call Other n out ?", 1))
    lib = ctypes.CDLL(build(work, "shared-leaf")["output"])
    assert value(lib, "a", 10) == value(lib, "other", 10) == (True, 12)


def loop(work):
    (work/"vive.toml").write_text('[package]\nlanguage="1"\nname="sum"\nversion="1"\n[exports]\ntotal="vive_total"\n')
    source = work/"lib.vive"
    original = """places: word
pub fn total(n) -> result
  sum := 0
  for i in 0..n
    sum += delta(i)
  return sum
pub proc delta in n:word out?:word ok = out err =
  set out n
"""
    for size, step in ((64, 1), (64, 2), (1, 1)):
        source.write_text(original + f"  add out out {step}\n" * size + "  return ok\nend\n")
        result = build(work, f"loop{size}_{step}")
        if step == 2:
            assert len(result["planned"]) == 1, result
        assert any(result["imported_bodies"].values()) == (size == 1)
        report = json.loads(subprocess.check_output(
            [driver, "package", "loops", work, "--cache", work/"cache", "--entry", "total"]))
        caller = next(unit for unit in report["units"].values() if unit["profiles"])
        callees = caller["imports"] if size == 1 else caller["calls"]
        assert any(report["sources"][name]["name"] == "delta" for name in callees)
        assert value(ctypes.CDLL(result["output"]), "total", 5) == (True, 10 + step * size * 5)

    manifest = work / "vive.toml"
    config = manifest.read_text()
    for selector in ("lib.vive", "lib.vive#delta"):
        manifest.write_text(config + f'[native]\nseparate=["{selector}"]\n')
        report = json.loads(subprocess.check_output(
            [driver, "package", "loops", work, "--cache", work/"cache", "--entry", "total"]))
        caller = next(unit for unit in report["units"].values() if unit["profiles"])
        if selector == "lib.vive":
            assert caller["imports"] and "separateCalls" not in caller
        else:
            assert list(caller["separateCalls"].values()) == [selector]
    manifest.write_text(config)

    # Making offsets constant changes the import cost at the same graph size.
    prefix = original.replace("  set out n", "  locals seed:word offset:word\n  set out n")
    steps = "".join(f"  add offset seed {i}\n  add out out offset\n" for i in range(1, 13))
    for base, expected in (("n", 580), ("0", 460)):
        source.write_text(prefix + f"  add seed {base} 1\n" + steps + "  return ok\nend\n")
        result = build(work, "offset-" + base)
        assert any(result["imported_bodies"].values()) == (base == "0")
        assert value(ctypes.CDLL(result["output"]), "total", 5) == (True, expected)

    nested = original.replace("pub fn total", """pub fn total(n) -> result
  sum := 0
  for i in 0..n
    sum += row(i)
    sum += i * i
  return sum
pub fn row""")
    # Move the input copy across the branch without changing body size.
    # Only the entry seed is unconditional. The private edit must replan row.
    for seed, fallback, imported, expected in (("n", "7", True, 65), ("7", "n", False, 57)):
        choose = f"  set out {seed}\n  eq n 0 else advance\n  set out {fallback}\nadvance:"
        source.write_text(nested.replace("  set out n", choose) + "  add out out 1\n" * 15 + "  return ok\nend\n")
        result = build(work, "seed-" + seed)
        assert any(result["imported_bodies"].values()) == imported
        assert value(ctypes.CDLL(result["output"]), "total", 3) == (True, expected)

    # The row fits alone. The smaller group fits once the planner discounts
    # the local copies and cleanup introduced by the source loop and call.
    # Once both bodies fit in total, the standalone row is unreachable.
    for size, expected in ((17, [1]), (12, [2])):
        source.write_text(nested + "  add out out 1\n" * size + "  return ok\nend\n")
        result = build(work, f"nested{size}")
        groups = sorted(len(v) for v in result["imported_bodies"].values() if v)
        assert groups == expected, result
        assert value(ctypes.CDLL(result["output"]), "total", 5) == (True, 40 + 10 * size)


def concurrent_generations(work):
    """A plan can consume a body revision without fetching the body itself."""
    import sys
    from unittest.mock import patch
    with patch.object(sys, "path", [str(driver.parent), *sys.path]):
        from core.tools.packages.cache import CacheRace, Store

    def snapshot():
        return closing(Store(work, "demo", "compiler"))

    with snapshot() as plan, snapshot() as edit, snapshot() as other:
        plan.save("plan", "bump", plan.expected("body", "bump"))
        edit.save("body", "bump", "new body")
        other.save("body", "sum", "independent edit")
        edit.commit()
        other.commit()
        try:
            plan.commit()
        except CacheRace:
            pass
        else:
            raise AssertionError("published a plan for a stale body revision")


def shared_graphs(work):
    """Feature variants share a dependency slot despite using different source trees."""
    for n in (3, 7):
        project = work / str(n)
        dep = project / "dep"
        dep.mkdir(parents=True)
        (dep / "vive.toml").write_text('[package]\nlanguage="1"\nname="base"\nversion="1"\n')
        (dep / "lib.vive").write_text(f"pub fn delta():word => {n}\n")
        (project / "vive.toml").write_text('[package]\nlanguage="1"\nname="app"\nversion="1"\n'
                                          '[features.other]\n[dependencies]\nbase="dep"\n')
        (project / "lib.vive").write_text("import base (delta)\npub fn read():word => delta()\n")
    # Returning to the unchanged first tree must restore its dependency.
    for n in (3, 7, 3):
        flags = ["--feature", "other"] if n == 7 else []
        result = subprocess.check_output([driver, "package", "run", work/str(n), "--entry", "read",
                                          "--cache", work/"cache", "--cache-key", "shared", *flags])
        assert json.loads(result)["result"] == n


def live_worker(work):
    """A prebuilt reader still calls the live step after the provider changes."""
    base = package(work, "base", "pub fn step(n:word):word => n +% 1\n")
    reader = package(work, "reader", "import base (step)\npub fn read(n:word):word => step(n)\n", "base")
    invoke(reader, "pack", "--profile", "dev", "-o", work / "reader.vpkg")
    client = package(work, "client", """import base (step)
import reader (read)
pub fn probe(n:word):word
  guard read(n) != 0
  return step(n)
""", "base")
    with (client / "vive.toml").open("a") as manifest:
        manifest.write('reader={artifact="../reader.vpkg"}\n[exports]\nprobe="vive_probe"\n')
    for k in (1, 9):
        (base / "lib.vive").write_text(f"pub fn step(n:word):word => n +% {k}\n")
        target = work / f"worker{k}.so"
        invoke(client, "build", "-o", target)
        lib = ctypes.CDLL(str(target))
        assert value(lib, "probe", 7) == (True, 7 + k)
        assert value(lib, "probe", (1 << 64) - k) == (False, 99)


def unused_native_binding(work):
    """The packed u8 call needs the grant only when the buyer selects it."""
    base = package(work, "base", """extern c threadsafe fn host() -> n:word = tick_row effect pure
pub fn pick<T>(n:word):word => n
fn alternate(n:word):word => n +% host()
bind pick<u8> alternate
""")
    reader = package(work, "reader", """import base (pick)
pub fn relay<T>(n:word):word => pick<T>(n)
pub fn sample(n:word):word => relay<u8>(n)
""", "base")
    with (reader / "vive.toml").open("a") as manifest:
        manifest.write('[native]\ntrust=["base@1/lib.vive"]\n')
    invoke(reader, "pack", "-o", work / "reader.vpkg")
    source = "import reader (relay)\npub fn probe(n:word):word => relay<word>(n)\n"
    client = package(work, "client", source, "base")
    with (client / "vive.toml").open("a") as manifest:
        manifest.write('reader={artifact="../reader.vpkg"}\n[exports]\nprobe="vive_probe"\n')
    target = work / "probe.so"
    invoke(client, "build", "-o", target)
    assert value(ctypes.CDLL(str(target)), "probe", 7) == (True, 7)
    (client / "lib.vive").write_text(source.replace("relay<word>", "relay<u8>"))
    invoke(client, "build", "-o", target, error="requires host trust for declaring module 'base@1/lib.vive'")

    # Naming a separate worker in the supplier cannot select the u8 binding.
    with (base / "lib.vive").open("a") as source_file:
        source_file.write("pub fn direct(n:word):word => pick<word>(n)\n")
    with (base / "vive.toml").open("a") as manifest:
        manifest.write('[exports]\ndirect="vive_direct"\n[native]\nseparate=["lib.vive#alternate"]\n')
    invoke(base, "build", "-o", work / "direct.so")


def checkouts(work):
    # Same public symbols, different implementation, one shared cache.
    other = work / "other"
    other.mkdir()
    (other / "vive.toml").write_text((work / "vive.toml").read_text())
    (other / "lib.vive").write_text((work / "lib.vive").read_text().replace("add out out 1", "add out out 2"))
    cache = work / "checkout-cache"

    def emit(project, dest="generated", *opts):
        return json.loads(subprocess.check_output([driver, "package", "emit", project,
                          "--cache", cache, "-o", project/dest, *opts]))

    fork = work / "fork"
    fork.mkdir()
    for name in ("vive.toml", "lib.vive"):
        (fork/name).write_bytes((other/name).read_bytes())
    cold = emit(work, "cold", "--reuse-from", fork)
    assert cold["seed_status"] == "missing" and not list(cache.rglob("*.sqlite"))
    emit(work)
    # Keep a write open while another checkout builds and reads the seed.
    # The trial must see the committed snapshot, including the old helper.
    with closing(sqlite3.connect(next(cache.rglob("*.sqlite")))) as writer, ThreadPoolExecutor() as pool:
        writer.execute("BEGIN IMMEDIATE")
        writer.execute("DELETE FROM artifacts")
        first, second = pool.map(emit, (other, other), ("generated", "copy"))
        variant = emit(other, "trial", "--reuse-from", work)
        saved = emit(fork, "generated", "--seed-from", work)
        writer.rollback()
    # Only the edited delta worker changes across all three checkouts.
    delta, = saved["checked"]
    assert saved["seed_status"] == "copied" and len(saved["reused"]) == 2
    leaf = emit(other, "leaf", "--reuse-from", fork)
    assert not leaf["admitted_packages"] and not leaf["checked"] and not leaf["optimized"]
    assert not emit(fork, "repeat", "--seed-from", work)["checked"]
    assert first["units"] == second["units"]
    assert variant["checked"] == [delta] and variant["reused"] == saved["reused"]
    assert str(other / "lib.vive") in variant["sources"] and str(work / "lib.vive") not in variant["sources"]
    for path in [*first["units"], "package.h"]:
        expected = (other/"generated"/path).read_bytes()
        assert expected == (other/"copy"/path).read_bytes() == (other/"trial"/path).read_bytes()
        assert expected == (fork/"generated"/path).read_bytes() == (other/"leaf"/path).read_bytes()
    for project in (work, other):
        assert not emit(project)["optimized"]

    # Matching files on disk cannot revive a stale admission.
    (fork / "lib.vive").write_bytes((work / "lib.vive").read_bytes())
    assert emit(work, "stale", "--reuse-from", fork)["checked"] == [delta]

    # A family keeps the location of its definition across successive copies.
    base, branch, child = (work / n for n in ("base", "branch", "child"))
    for d in (base, branch, child):
        d.mkdir()
        (d/"vive.toml").write_text('[package]\nlanguage="1"\nname="score"\nversion="1"\n[exports]\nscore="vive_score"\n')
        (d/"lib.vive").write_text('import "family.vive" (Pick)\ninstantiate Pick(score)\n')
        (d/"family.vive").write_text("pub family Pick(name)\n  pub fn {name}(x:word) -> out:word\n    guard x != 0\n    return x +% 1\n")
    emit(base)
    for src, dst in ((base, branch), (branch, child)):
        copied = emit(dst, "generated", "--seed-from", src)
        assert not copied["admitted_packages"] and str(dst/"family.vive") in copied["sources"]
    debug = emit(child, "debug", "--debug-info")
    assert any(f'#line 3 "{child / "family.vive"}"' in (child/"debug"/unit).read_text() for unit in debug["units"])

    # Nested checkouts share a writable cache only through an explicit key.
    for d in (base, branch, child):
        (d / "src").mkdir()
        for filename in ("lib.vive", "family.vive"):
            (d / filename).rename(d / "src" / filename)
        manifest = d / "vive.toml"
        manifest.write_text(manifest.read_text().replace("[exports]", 'sources=["src/lib.vive"]\n[exports]'))
    emit(base)
    named = ("--cache-key", "edits")
    shared = emit(branch, "shared", *named, "--seed-from", base)
    assert shared["seed_status"] == "copied" and not shared["admitted_packages"]
    for d in (branch, child):
        family = d / "src/family.vive"
        family.write_text(family.read_text().replace("x +% 1", "x +% 2"))
        r = emit(d, "shared", *named)
        assert r["cache_entry"] == shared["cache_entry"]
        assert bool(r["checked"]) == (d == branch)
        assert str(family) in r["sources"]
    # Redirecting a directory or its contents can preserve every file stamp.
    for d in (child, branch):
        emit(d, "shared", *named)
        src, actual = d / "src", d / "actual"
        src.rename(actual)
        if d == child:
            src.symlink_to(actual)
        else:
            src.mkdir()
            for f in actual.iterdir():
                (src / f.name).symlink_to(f)
        redirected = emit(d, "shared", *named)
        assert str(actual / "family.vive") in redirected["sources"]
        assert {row["path"] for row in redirected["origins"].values()} == {"actual/lib.vive"}

    # A relative C include can differ even when the Vive files are identical.
    before = shutil.copytree(Path(__file__).with_name("header"), work / "before")
    after = shutil.copytree(before, work / "after")
    provider = after / "catalog.h"
    provider.write_text(provider.read_text().replace("return x;", "return -x;"))
    cmd = [driver, "package", "build"]
    subprocess.check_output([*cmd, before, "--cache", cache])
    trial = json.loads(subprocess.check_output([*cmd, after, "--cache", cache, "--reuse-from", before,
                                                "-o", work / "trial.so"]))
    assert trial["seed_status"] == "read" and trial["objects"] and trial["linked"]
    assert value(ctypes.CDLL(trial["output"]), "echo", 0) == (True, 1 << 63)
    built = json.loads(subprocess.check_output([*cmd, after, "--cache", cache, "--seed-from", before]))
    assert built["seed_status"] == "copied" and not built["checked"]
    assert value(ctypes.CDLL(built["output"]), "echo", 0) == (True, 1 << 63)


def report_sites(work):
    (work/"vive.toml").write_text('[package]\nlanguage="1"\nname="sites"\nversion="1"\n[exports]\ntotal="vive_total"\nread="vive_read"\n')
    original = """places: word
pub fn total(n) -> result
  sum := 0
  for i in 0..n
    sum += i
  return sum
pub proc read in data:bytes index:word out?:word ok = out err =
  bytes.read out data index u32le ?
  return ok
end
"""
    source = work/"lib.vive"
    cache, emitted = work/"cache", work/"c"

    def regions():
        report = json.loads(subprocess.check_output([driver, "package", "loops", work, "--cache", cache]))
        return {r["location"] for p in report["units"]["vive_total"]["profiles"] for r in p["plan"]["regions"]}

    def bounds():
        subprocess.check_output([driver, "build", work, "--cache", cache, "--emit-dir", emitted, "-o", work/"sites.so"])
        return {r["location"] for r in json.loads((emitted/"bounds.json").read_text())}

    source.write_text(original)
    assert regions() == {"sites@1/lib.vive:4"}
    assert bounds() == {"sites@1/lib.vive:8"}
    source.write_text("\n" * 7 + original)
    assert regions() == {"sites@1/lib.vive:11"}
    source.write_text("\n" * 2 + original)
    assert bounds() == {"sites@1/lib.vive:10"}


def shared_targets(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="targets"\nversion="1"\n'
                                    '[exports]\nanswer="vive_program"\n[bin]\nanswer="answer"\n')
    source, binary = work / "lib.vive", work / "answer"
    args = [work, "--cache", work / "cache"]
    program = [driver, "build", *args, "--bin", "answer", "-o", binary]
    library = [driver, "build", *args, "--kind", "static", "-o", work / "lib.a"]
    source.write_text("pub fn answer() -> status:word => 27\n")
    subprocess.check_output(library)
    assert not json.loads(subprocess.check_output(program))["optimized"]
    # Inspecting loops updates the library plan without rendering its new body.
    source.write_text("pub fn answer() -> status:word => 37\n")
    subprocess.check_output([driver, "package", "loops", *args])
    subprocess.check_output(program)
    assert subprocess.run([binary]).returncode == 37
    # Two link targets can use the same local indices for different definitions.
    source.write_text("pub fn answer() -> status:word => 43\n")
    subprocess.check_output(library)
    source.write_text("pub fn answer() -> status:word => 51\n")
    subprocess.check_output(program)
    assert subprocess.run([binary]).returncode == 51


if __name__ == "__main__":
    run(image_ownership)
    run(spelling_edits)
    run(toolchain_edits)
    run(concurrent_generations)
    run(shared_graphs, live_worker)
    run(unused_native_binding)
    # checkouts starts from the final source and manifest written by loop.
    run(shared, loop, checkouts, report_sites, shared_targets)
