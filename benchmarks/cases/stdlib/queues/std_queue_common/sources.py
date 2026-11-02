"""Instantiate the checked-in queue studies in the benchmark's isolated source directory."""
import os
import runpy


def template(directory, path, substitutions):
    source = path.read_text()
    for token, value in substitutions.items():
        if token not in source:
            raise ValueError(f"{path} no longer contains the benchmark substitution {token!r}")
        source = source.replace(token, value)
    target = directory / "entry.vive"
    target.write_text(source)
    return target


def trace(root, directory, family, payload):
    client = root / "core/bench" / family / "client.py"
    target = runpy.run_path(str(client))["make"](directory, payload)
    call = {
        "deque-drain": "call drain_range q first stop style limit h else cleanup",
        "deque-filter": "call filter_trace q limit predicate mode h else cleanup",
    }[family]
    source = target.read_text().replace(call, "call queue_mark 1 else cleanup\n  " + call + "\n  call queue_mark 0 else cleanup")
    target.write_text(region_import(root, directory) + "\n" + source)
    return target


def swap(root, directory):
    source = root / "core/bench/deque-swap/workload.vive"
    return template(directory, source, {
        "../../std/owned_deque.vive": os.path.relpath(root / "core/std/owned_deque.vive", directory),
        "deque_swap_control": "deque_swap",
    })


def fifo_ring(root, directory, payload):
    study = root / "core/bench/compare-fifo"
    adapter = (study / "deque-api.vive").read_text().replace(
        "../../std/owned_deque.vive", os.path.relpath(root / "core/std/owned_deque.vive", directory))
    (directory / "api.vive").write_text(adapter)
    (directory / "pattern.vive").write_text((study / "pattern.vive").read_text())
    entry = directory / "entry.vive"
    entry.write_text((study / f"fifo_{payload}.vive").read_text())
    return entry


def heap_placement(root, directory, policy, payload):
    library = root / "core/std/binary_heap.vive"
    snippets = root / "benchmarks/cases/stdlib/queues/std_queue_common"
    code = library.read_text()
    code = "\n".join("import " + os.path.relpath(library.parent / line.removeprefix("import "), directory)
                     if line.startswith("import ") else line for line in code.splitlines()) + "\n"
    reserve = "  buffer.reserve base total else refused\n"
    if code.count(reserve + "transfer:") != 1:
        raise ValueError("the checked heap append changed its reserve point; review the placement variants")
    replacement = (snippets / "heap_geometric.vive.inc").read_text() if policy in ("geometric", "combined") else reserve
    if policy in ("adopt", "combined"):
        code = code.replace("# Reserve before taking", (snippets / "heap_adopt.vive.inc").read_text() + "\n# Reserve before taking")
        replacement += (snippets / "heap_choose.vive.inc").read_text()
    else:
        replacement += "choose:\n"
    (directory / "heap.vive").write_text(code.replace(reserve + "transfer:", replacement + "transfer:"))
    study = root / "core/bench/heap-append"
    (directory / "append.vive").write_text((study / "append.vive").read_text().replace("../../std/binary_heap.vive", "heap.vive"))
    (directory / "workload.vive").write_text((study / "workload.vive").read_text())
    entry = directory / "entry.vive"
    entry.write_text((study / f"append_{payload}.vive").read_text())
    return entry


def heap_retain(root, directory, payload):
    owner = payload == "owner"
    return template(directory, root / "core/bench/heap-retain/lifecycle.vive.in", {
        "@STD@": os.path.relpath(root / "core/std/binary_heap.vive", directory),
        "@KIND@": "retain_" + payload,
        "@T@": payload,
        "@MAKE@": "xor tail tag 90\n  owner.from box tag tail else failed_cells" if owner else "set box tag",
        "@READ@": "ref.load tag item 0 else failed_item" if owner else "ref.word tag item",
        "@READ_ERROR@": "failed_item:\n  drop item\n  drop r" if owner else "",
        "@PEAK@": "ref.load tag item 0 else failed_peak" if owner else "ref.word tag item",
        "@PEAK_ERROR@": "failed_peak:\n  drop item" if owner else "",
    })


def incremental_heap(root, directory, payload):
    study = root / "core/bench/heap-bulk/workload.vive"
    common, words = study.read_text().split("proc bulk_words in ", 1)
    words, owners = words.split("proc bulk_owners in ", 1)
    body = words if payload == "word" else owners
    body = body.split("sorted_vector:\n", 1)[0]
    fill, tail = body.split("build:\n", 1)
    tail = "peek_max:\n" + tail.split("peek_max:\n", 1)[1]
    fill = fill.replace("sorted:word ", "").replace("n mode sorted", "n mode")
    fill = fill.replace(f"vec:Vector<{payload}> ", "")
    fill = fill.replace("buffer.init vec n", f"call heap_init<{payload}> heap n")
    fill = fill.replace("else build", "else peek_max").replace("else bad_vec", "else bad_heap")
    fill = fill.replace("buffer.put vec item", f"call heap_push<{payload}> heap item")
    finish = "bad_item:\n  drop item\nbad_heap:\n  drop heap\n  drop result\nrefused:\n  return err\nend\n"
    target = directory / "entry.vive"
    common = common.replace("../../std/binary_heap.vive", os.path.relpath(root / "core/std/binary_heap.vive", directory))
    target.write_text(common + "proc incremental in " + fill + tail + finish)
    return target


def projected_search(root, directory, payload):
    owner = payload == "owner"
    return template(directory, root / "core/bench/deque-search/by-cost.vive.in", {
        "@LIB@": os.path.relpath(root / "core/std/deque_search.vive", directory) + "\n" + region_import(root, directory),
        "@T@": payload,
        "@MAKE@": "xor tail key 90\n  owner.from item key tail else refused" if owner else "set item key",
        "@READ@": "ref.load key item 0 else bad_item" if owner else "ref.word key item",
        "@READ_FAILURE@": "bad_item:\n  drop item" if owner else "",
        "  call queries data n rounds mode total else bad_data":
            "  call queue_mark 1 else bad_data\n  call queries data n rounds mode total else bad_data\n  call queue_mark 0 else bad_data",
    })


def priority(root, directory):
    study = root / "core/bench/priority-algorithms/records.vive"
    std = os.path.relpath(root / "core/std", directory)
    return template(directory, study, {
        "../../std/": std + "/",
        "task:Task rank:word payload:owner\n  buffer.init":
            "task:Task rank:word payload:owner at:word id:word ids:word\n  buffer.init",
        "drain:\n  buffer.take": "drain:\n  set at n\n  set ids 0\nconsume:\n  buffer.take",
        "  drop payload\n  jump drain\nempty:": """  sub at at 1
  owner.load id payload 0 else unread
  add ids ids id
  eq action 1 -> selected observe
selected:
  eq at target -> observe settle
observe:
  mul result result 33
  add result result rank
settle:
  drop payload
  jump consume
unread:
  drop payload
  set result 3
  jump consume
empty:
  xor result result ids""",
    })


def region_import(root, directory):
    return "import " + os.path.relpath(root / "benchmarks/cases/stdlib/queues/std_queue_common/region.vive", directory)


def linked_extract(root, directory):
    study = root / "core/bench/linked-extract"
    return template(directory, study / "cost.vive.in", {
        "@LIBRARY@": os.path.relpath(root / "core/std/linked_list.vive", directory),
        "@WORKER@": region_import(root, directory) + "\n\n" + (study / "walk.vive.in").read_text(),
        "  call measure_walk list mask limit digest else bad_digest":
            "  call queue_mark 1 else bad_digest\n  call measure_walk list mask limit digest else bad_digest\n"
            "  call queue_mark 0 else bad_digest",
    })


def resident_range(root, directory):
    study = root / "core/bench/deque-range/resident/workload.vive"
    changes = {
        "../../../std/owned_deque.vive": os.path.relpath(root / "core/std/owned_deque.vive", directory)
                                          + "\n" + region_import(root, directory),
        "traverse<T:ord> in root:ref<Deque<T>> mode:word h?":
            "traverse<T:ord> in root:ref<Deque<T>> mode:word mid:word h?",
        "n:word q:word mid:word op:word": "n:word q:word op:word",
        "  shr mid n 1\n": "",
    }
    for payload in ("word", "owner"):
        changes[f"range_{payload} in n:word mode:word h?"] = f"range_{payload} in n:word mode:word rounds:word h?"
        changes[f"  locals q:Deque<{payload}> root:ref<Deque<{payload}>>"] = (
            f"  locals q:Deque<{payload}> root:ref<Deque<{payload}>> i:word mid:word mask:word one:word")
        changes[f"  call traverse<{payload}> root mode h else bad_view"] = f"""  set h 0
  set i 0
  sub mask n 1
  call queue_mark 1 else bad_batch
next:
  lt i rounds else measured
  mul mid i 37
  add mid mid 19
  and mid mid mask
  call traverse<{payload}> root mode mid one else bad_batch
  mul h h 33
  add h h one
  drop one
  add i i 1
  jump next
bad_batch:
  drop h
  jump bad_view
measured:
  call queue_mark 0 else bad_batch"""
    return template(directory, study, changes)


def exact_reserve(root, directory, payload):
    owner = payload == "owner"
    return template(directory, root / "core/bench/deque-exact/cost.vive.in", {
        "@LIB@": os.path.relpath(root / "core/std/owned_deque.vive", directory) + "\n" + region_import(root, directory),
        "@T@": payload,
        "@RESERVE@": "deque_reserve_exact",
        "@MAKE@": "xor tail tag 90\n  owner.from item tag tail else discard" if owner else "set item tag",
        "@READ@": "owner.load tag item 0 else bad_item\n  owner.load tail item 1 else bad_item\n"
                  "  xor tail tail tag\n  eq tail 90 else bad_item" if owner else "set tag item",
        "in out:mutbytes n:word": "in n:word",
        "actual:word at:word": "actual:word h:word",
        "  call reserve_work seq extra turns else discard":
            "  call queue_mark 1 else discard\n  call reserve_work seq extra turns else discard\n"
            "  call queue_mark 0 else discard",
        "  set i n\ndrain:": "  set h actual\n  set i n\ndrain:",
        "  shl at i 3\n  bytes.write out at u64le tag else discard": "  mul h h 257\n  add h h tag",
        "  set result actual": "  move h result",
    })


def marked_controls(root, prepared, family, payload):
    study = root / "core/bench" / family
    cpp_call, rust_call = {
        "deque-drain": ("xatu_drain(q,lo,hi,style,limit,h);",
                        "xatu_drain(&mut q,lo as usize,hi as usize,style,limit,&mut h);"),
        "deque-filter": ("xatu_filter(q,limit,pred,mode,h);", "xatu_filter(&mut q,limit,pred,mode,&mut h);"),
        "deque-search": ("*result=deque_queries(ring,n,rounds,mode);", "result.write(deque_queries(&ring, n, rounds, mode));"),
        "deque-swap": ("std::uint64_t h=xatu_deque_swap_region(q,left,right)?11:13;", None),
    }[family]
    stem = {"deque-search": "by-cost", "deque-swap": "resident_cost"}.get(family, "cost")
    cpp = (study / (stem + ".cpp")).read_text()
    if cpp.count(cpp_call) != 1:
        raise ValueError(f"the {family} C++ control changed its measurement boundary")
    cpp = ('#define OWNED\n' if payload == "owner" else "") + (
        '#include <cstdint>\nextern "C" bool queue_mark(std::uint64_t);\n' + cpp)
    cpp = cpp.replace(cpp_call, "queue_mark(1); " + cpp_call + " queue_mark(0);")
    (prepared / "baseline.cpp").write_text(cpp)
    if rust_call:
        rust = (study / (stem + ".rs")).read_text()
        if rust.count(rust_call) != 1:
            raise ValueError(f"the {family} Rust control changed its measurement boundary")
        rust = rust.replace(rust_call, "unsafe { queue_mark(1); }\n    " + rust_call + "\n    unsafe { queue_mark(0); }")
        (prepared / "baseline.rs").write_text(rust + '\ninclude!("region.rs");\n')


def resident_swap(root, directory, payload):
    owner = payload == "owner"
    return template(directory, root / "core/bench/deque-swap/resident_cost.vive.in", {
        "@MODULE@": os.path.relpath(root / "core/std/owned_deque.vive", directory) + "\n" + region_import(root, directory),
        "@T@": payload,
        "@MAKE@": "xor tail tag 90\n  owner.from item tag tail else failed" if owner else "set item tag",
        "@READ@": "owner.load tag item 0 else lost" if owner else "set tag item",
        "  call deque_swap<": "  call queue_mark 1 else failed\n  call deque_swap<",
        "swapped:\n": "swapped:\n  call queue_mark 0 else failed\n",
        "missed:\n": "missed:\n  call queue_mark 0 else failed\n",
    })

