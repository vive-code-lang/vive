"""Instantiate the original slice workloads for the portable runner."""
import importlib.util
import os
from pathlib import Path
import re


def join(root, directory, *, generic):
    bench = root / "core/bench/slice-join"
    source = (bench / "cost.vive.in").read_text()
    library = directory / "repo/core/std/slice_join.vive"
    source = source.replace("@LIBRARY@", os.path.relpath(library, directory))
    source = source.replace("@GENERIC@", (bench / "generic.vive.in").read_text() if generic else "")
    source = source.replace("@JOIN@", "join_generic" if generic else "slice_join_words")
    source = re.sub(r"^(  call (?:join_generic|slice_join_words) view between dest else absent)$",
                    r"  call slice_begin 0 -> join_ready join_ready\njoin_ready:\n\1\n  call slice_end 0 -> join_done join_done\njoin_done:",
                    source, flags=re.MULTILINE)
    source = ("import repo/benchmarks/cases/stdlib/slices/std_slice_common/clock.vive\n" + source
              + clock_wrapper("measure_join", "count:word width:word gap:word"))
    path = directory / "join.vive"
    path.write_text(source)
    return path


def ranges(root, directory, kind):
    path = root / "core/bench/slice-range-transforms/client.py"
    spec = importlib.util.spec_from_file_location("range_workload", path)
    client = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(client)
    generated = client.make(directory, kind)
    text = generated.read_text()
    text = text.replace("  eq mode 0 -> separate sibling_test",
                        "  call slice_begin 0 -> ranges_ready ranges_ready\nranges_ready:\n  eq mode 0 -> separate sibling_test")
    text = text.replace("fold:\n  call drain", "fold:\n  call slice_end 0 -> ranges_done ranges_done\nranges_done:\n  call drain")
    text = ("import repo/benchmarks/cases/stdlib/slices/std_slice_common/clock.vive\n" + text
            + clock_wrapper("ranges", "n:word m:word a:word b:word c:word d:word mode:word same:word"))
    generated.write_text(text)
    return generated


def unmeter(root, directory, relative):
    source = root / relative
    # The original probes invoke foreign markers solely to start or stop their clock.
    # This runner times each complete public call at its native ABI boundary.
    def no_op(match):
        name, parameters = match.groups()
        return f"private proc {name} in {parameters} ok = err =\n  return ok\nend"

    text = re.sub(r"^private foreign trusted nounwind proc (\w+) c \w+ in ([^\n]+) ok = err =$",
                  no_op, source.read_text(), flags=re.MULTILINE)
    base = directory / "repo" / Path(relative).parent
    text = re.sub(r"^import (.+)$",
                  lambda match: "import " + os.path.relpath(base / match[1], directory),
                  text, flags=re.MULTILINE)
    path = directory / source.name
    path.write_text(text)
    return path


def resident(root, directory, relative, entry):
    source = root / relative
    base = directory / "repo" / Path(relative).parent
    text = re.sub(r"^import (.+)$", lambda m: "import " + os.path.relpath(base / m[1], directory),
                  source.read_text(), flags=re.MULTILINE)
    # The match lifecycle normally computes a whole-vector sum. The query-only
    # study returns only the query result and leaves the resident data untouched.
    if entry.startswith("match_"):
        text = re.sub(r"^  call sum_(word|owner) data sum else discard_pat\n", "", text,
                      flags=re.MULTILINE)
        text = text.replace("  mul result sum 33\n  add result result h", "  move h result")
    text = re.sub(r"^(  call (?:traverse|query)<(?:word|owner)> .+ else (\w+))$",
                  lambda m: f"  call slice_begin 0 -> query_ready query_ready\nquery_ready:\n{m[1]}\n  call slice_end 0 -> query_done query_done\nquery_done:",
                  text, flags=re.MULTILINE)
    clock = "import repo/benchmarks/cases/stdlib/slices/std_slice_common/clock.vive\n"
    wrapper = f"""
proc resident_query in n:word mode:word result?:word ok = result err =
  eq n 18446744073709551615 -> clock run
clock:
  call slice_elapsed mode result ?
  return ok
run:
  call {entry} n mode result ?
  return ok
end
"""
    path = directory / "query.vive"
    path.write_text(clock + text + wrapper)
    return path


def scalar_copy(root, directory, kind):
    history = root / "core/bench/slice-range-transforms"
    helpers = (root / "core/bench/slice-join/bulk/case.vive.in").read_text().split("proc append_case")[0]
    operation = "vector_copy_from_" + ("words" if kind == "word" else kind)
    worker = f"""
private proc measured_copy in dst:buffer<{kind}> val first:word val stop:word src:slice<{kind}> ok = err =
  call slice_begin first ?
  call {operation} dst first stop src -> copied refused
copied:
  call slice_end first ?
  return ok
refused:
  call slice_end first ?
  return err
end
"""
    entry = (history / "copy_from.vive.in").read_text().replace("@COPY@", "measured_copy")
    text = ("import repo/core/std/slice_range_transfer.vive\n"
            "import repo/benchmarks/cases/stdlib/slices/std_slice_common/clock.vive\n" + helpers + worker + entry)
    from_bits = {"word": "set item bits", "f32": "fp.from_bits item bits else discard",
                 "f64": "fp.from_bits item bits"}
    text = (text.replace("@T@", kind).replace("@FROM_BITS@", from_bits[kind])
            .replace("@TO_BITS@", "set bits item" if kind == "word" else "fp.bits bits item"))
    text = text.replace("  call load_words input 0 n cap dst ?", """  eq n 18446744073709551615 -> clock run
clock:
  call slice_elapsed cap result ?
  return ok
run:
  call load_words input 0 n cap dst ?""")
    path = directory / "copy.vive"
    path.write_text(text)
    return path


def mutation(root, directory, relative, entry):
    path = unmeter(root, directory, relative)
    text = path.read_text()
    marker = re.search(r"^private foreign trusted nounwind proc (\w+) c rotation_meter ",
                       (root / relative).read_text(), flags=re.MULTILINE)[1]
    text = re.sub(rf"private proc {marker} in (\w+):word ok = err =\n  return ok\nend",
                  lambda m: f"""private proc {marker} in {m[1]}:word ok = err =
  eq {m[1]} 1 -> begin finish
begin:
  call slice_begin {m[1]} ?
  return ok
finish:
  call slice_end {m[1]} ?
  return ok
end""", text)
    params = re.search(rf"^proc {entry} in (.*?) result\?:word ", text, flags=re.MULTILINE)[1]
    args = [p.split(":")[0] for p in params.split()]
    text += f"""
proc mutation_case in {params} result?:word ok = result err =
  eq n 18446744073709551615 -> clock run
clock:
  call slice_elapsed {args[1]} result ?
  return ok
run:
  call {entry} {' '.join(args)} result ?
  return ok
end
"""
    path.write_text("import repo/benchmarks/cases/stdlib/slices/std_slice_common/clock.vive\n" + text)
    return path


def mutable_rust(root, destination, relative, arguments, *, indices=False):
    """Move the retained Rust CLI's measured branch behind the suite's scalar ABI."""
    helpers, main = (root / relative).read_text().split("fn main() {", 1)
    body = main.split("    } else {\n", 1)[1].rsplit("\n    };", 1)[0]
    parameter_type = "usize" if indices else "u64"
    parameters = ", ".join(f"{a}: {parameter_type}" for a in arguments)
    rust = f"""{helpers}
extern "C" {{ fn slice_clock_elapsed(reset: u64, result: &mut u64) -> bool; }}

#[no_mangle]
pub extern "C" fn vive_mutation({parameters}, out: &mut u64) -> bool {{
    if n == {parameter_type}::MAX {{ return unsafe {{ slice_clock_elapsed({arguments[1]} as u64, out) }}; }}
    *out = {{
{body}
    }};
    true
}}
"""
    (destination / "baseline.rs").write_text(rust)


def clock_wrapper(entry, parameters):
    names = [field.split(":")[0] for field in parameters.split()]
    return f"""
proc timed_case in {parameters} result?:word ok = result err =
  eq {names[0]} 18446744073709551615 -> clock run
clock:
  call slice_elapsed {names[1]} result ?
  return ok
run:
  call {entry} {' '.join(names)} result ?
  return ok
end
"""


def comparator(root, directory, entry):
    relative = "core/bench/slice-bound-sort/" + ("probe.vive" if entry.startswith("words_") else "owners.vive")
    path = unmeter(root, directory, relative)
    text = path.read_text()
    if entry.startswith("words_"):
        site = "  split.call sort_half<P> vec cut policy which else failed"
        text = text.replace(site, "  call slice_begin cut -> sorting sorting\nsorting:\n" + site
                            + "\n  call slice_end cut -> checked checked\nchecked:")
    else:
        text = text.replace("  call phase 1 -> sort sort", "  call slice_begin 1 -> sort sort")
        text = text.replace("  call phase 2 -> drain drain", "  call slice_end 2 -> drain drain")
    parameters = re.search(rf"^proc {entry} in (.*?) result\?:word ", text, flags=re.MULTILINE)[1]
    path.write_text("import repo/benchmarks/cases/stdlib/slices/std_slice_common/clock.vive\n" + text
                    + clock_wrapper(entry, parameters))
    return path


def rotate(root, directory, owner):
    kind, ty = ("boxes", "owner") if owner else ("words", "word")
    make = "owner.from item i else failed" if owner else "set item i"
    read = "owner.load value item 0 else failed_item" if owner else "set value item"
    history = root / "core/bench/typed-slice-loans/lexical/rotation_cost.vive.in"
    source = history.read_text().replace("TYPE", ty).replace("KIND", kind).replace("MAKE", make).replace("READ", read)
    helpers = """import repo/core/std/slice_rotate.vive
import repo/benchmarks/cases/stdlib/slices/std_slice_common/clock.vive
private proc rotate_suffix<T> in left:mutslice<T> right:mutslice<T> amount:word direction:word ok = err =
  eq direction 0 -> forward backward
forward:
  call slice_rotate_left_mut<T> right amount ?
  return ok
backward:
  call slice_rotate_right_mut<T> right amount ?
  return ok
end
"""
    source = (source.replace("call mark gate -> run run", "call slice_begin gate -> run run")
              .replace("call mark gate -> drain drain", "call slice_end gate -> drain drain")
              .replace("call mark gate -> failed failed", "call slice_end gate -> failed failed"))
    path = directory / "rotate.vive"
    path.write_text(helpers + source + clock_wrapper("rotate_" + kind,
                    "n:word outer:word amount:word direction:word"))
    return path


def range_cpp(root, destination, owner):
    original = (root / "core/bench/slice-range-transforms/cost.cpp").read_text()
    original = original.replace("    auto left = bank(n, 0, same);",
                                "    if (n == UINT64_MAX) return slice_clock_elapsed(m, result);\n"
                                "    auto left = bank(n, 0, same);")
    original = original.replace("    bool ok;\n    if (mode == 0)", "    bool ok;\n    slice_clock_begin(0);\n    if (mode == 0)")
    original = original.replace("    *result = drain(right,", "    slice_clock_end(0);\n    *result = drain(right,")
    declarations = """#include <cstdint>
extern "C" bool slice_clock_begin(std::uint64_t), slice_clock_end(std::uint64_t);
extern "C" bool slice_clock_elapsed(std::uint64_t, std::uint64_t *);
"""
    (destination / "baseline.cpp").write_text(("#define OWNED\n" if owner else "") + declarations + original)


def equality(root, directory, owner):
    relative = "core/bench/slice-split/query/equal.vive"
    entry = "split_owner" if owner else "split_word"
    path = resident(root, directory, relative, entry)
    text = path.read_text().replace("  eq mode 2 else refused", "  lt mode 4 else refused")
    text = text.replace("  mul id i 33\n  add id id 7", """  eq mode 3 -> repeated unique
repeated:
  and id i 3
  jump tagged
unique:
  set id i
tagged:
  mul id id 33
  add id id 7""")
    path.write_text(text)
    return path


def assignment(root, directory, operation, kind):
    relative = f"core/bench/slice-{operation}/{kind}.vive"
    path = unmeter(root, directory, relative)
    text = path.read_text()
    if operation == "fill" and kind == "words":
        entry = "fill_words"
        text = text.replace("fill:\n  call slice_fill_words", "fill:\n  call slice_begin 0 -> ready ready\nready:\n  call slice_fill_words")
        text = text.replace("  set h 11\n  jump drain", "  set h 11\n  jump filled_range")
        text = text.replace("  set h 13\ndrain:", "  set h 13\nfilled_range:\n  call slice_end 0 -> drain drain\ndrain:")
    elif operation == "fill":
        entry = "filled"
        text = text.replace("fill:\n  set edge 0", "fill:\n  call slice_begin 0 -> ready ready\nready:\n  set edge 0")
        text = text.replace("digest:\n  mul h edge", "digest:\n  call slice_end 0 -> digest_ready digest_ready\ndigest_ready:\n  mul h edge")
    elif kind == "words":
        entry = "words"
        text = text.replace("  eq one 0 -> repeat single", "  call slice_begin 0 -> ready ready\nready:\n  eq one 0 -> repeat single")
        text = text.replace("release:\n  drop view", "release:\n  call slice_end 0 -> copied copied\ncopied:\n  drop view")
    else:
        entry = "owners"
        text = text.replace("  call collect view scan limit retry dest copied else unfinished",
                            "  call slice_begin 0 -> ready ready\nready:\n  call collect view scan limit retry dest copied else unfinished"
                            "\n  call slice_end 0 -> cloned cloned\ncloned:")
    params = re.search(rf"^proc {entry} in (.*?) result\?:word ", text, flags=re.MULTILINE)[1]
    path.write_text("import repo/benchmarks/cases/stdlib/slices/std_slice_common/clock.vive\n"+text+clock_wrapper(entry,params))
    return path


def assignment_controls(root, destination, operation, kind, replacing=False):
    """Retain the released worker and place the portable clock at its call site."""
    history = root / ("core/bench/slice-" + operation)
    text = (history / "cost.cpp").read_text()
    if operation == "fill":
        text = re.sub(r"^(    std::vector<(?:Word|Item)> v;v.reserve\(n\);)$",
                      r"    if (n == UINT64_MAX) return slice_clock_elapsed(lo,out);\n\1", text, flags=re.MULTILINE)
        text = re.sub(r"^(    Word (?:h=xatu_fill_words|edge=mode\?xatu_fill_clone).+;)$",
                      r"    slice_clock_begin(0);\n\1\n    slice_clock_end(0);", text, flags=re.MULTILINE)
        rust = (history / "cost.rs").read_text()
        declarations = """extern "C" {
    fn slice_clock_begin(mark:u64)->bool;
    fn slice_clock_end(mark:u64)->bool;
    fn slice_clock_elapsed(reset:u64,out:&mut u64)->bool;
}
"""
        rust = rust.replace("fn fold(", declarations + "\nfn fold(", 1)
        rust = re.sub(r"^( +)(let mut v:Vec<_>=\(0\.\.n\).+)$",
                      r"\1if n == u64::MAX { return unsafe {crate::slice_clock_elapsed(lo,h)}; }\n\1\2", rust, flags=re.MULTILINE)
        rust = re.sub(r"^( +)(let edge=if .*?;)$",
                      r"\1unsafe {crate::slice_clock_begin(0);}\n\1\2\n\1unsafe {crate::slice_clock_end(0);}",
                      rust, flags=re.MULTILINE | re.DOTALL)
        (destination / "baseline.rs").write_text(rust)
    else:
        text = re.sub(r"^(    (?:Words|Owners) src, dest;)$",
                      r"    if (n == UINT64_MAX) return slice_clock_elapsed(first,result);\n\1", text, flags=re.MULTILINE)
        text = text.replace("    if (!vive_repeat_region(", "    slice_clock_begin(0);\n    if (!vive_repeat_region(")
        text = text.replace("    Words{}.swap(src);", "    slice_clock_end(0);\n    Words{}.swap(src);")
        text = text.replace("    vive_clone_region(src,first,stop,limit,dest);",
                            "    slice_clock_begin(0);\n    vive_clone_region(src,first,stop,limit,dest);\n    slice_clock_end(0);")
    macros = ("#define WORDS\n" if kind == "words" else "") + ("#define REPLACING\n" if replacing else "")
    declarations = """#include <cstdint>
extern "C" bool slice_clock_begin(std::uint64_t), slice_clock_end(std::uint64_t);
extern "C" bool slice_clock_elapsed(std::uint64_t, std::uint64_t *);
"""
    (destination / "baseline.cpp").write_text(macros + declarations + text)


def reverse(root, directory, owner):
    path = unmeter(root, directory, "core/bench/typed-slice-loans/lexical/reverse_cost.vive")
    text = path.read_text()
    for marker, clock in [("tick", "slice_begin"), ("tock", "slice_end")]:
        text = text.replace(f"private proc {marker} in mark:word ok = err =\n  return ok",
                            f"private proc {marker} in mark:word ok = err =\n  call {clock} mark ?\n  return ok")
    entry = "reverse_sized_boxes" if owner else "reverse_words"
    path.write_text("import repo/benchmarks/cases/stdlib/slices/std_slice_common/clock.vive\n" + text
                    + clock_wrapper(entry, "n:word cut:word both:word"))
    return path
