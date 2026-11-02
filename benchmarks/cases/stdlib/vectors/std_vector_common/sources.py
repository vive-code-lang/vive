"""Instantiate the original typed collection fixtures for the paired native driver."""
import re
import runpy


def _module(root, family, name):
    return runpy.run_path(str(root / "core/bench" / family / name))


def _publish_source(work, text):
    target = work / "entry.vive"
    target.write_text(text)
    return target


def _anchor(root, work, text):
    # Published generators calculate imports relative to their temporary
    # directory. Use the suite's portable repository symlink for those imports.
    def relocate(match):
        path = (work / match[1]).resolve()
        if path.is_relative_to(root):
            return "import repo/" + path.relative_to(root).as_posix()
        return match[0]
    return re.sub(r"^import (\S+)$", relocate, text, flags=re.MULTILINE)


def extend(root, work, payload):
    make = _module(root, "vector-extend-within", "client.py")["fixture"]
    source = make(work, payload, direct_words=payload == "word")
    return _publish_source(work, _anchor(root, work, source.read_text()))


def seeded_resize(root, work, collection, payload):
    make = _module(root, "sequence-resize", "client.py")["fixture"]
    source = make(work, collection, payload, interrupt=False, repeated_words=payload == "word")
    return _publish_source(work, _anchor(root, work, source.read_text()))


def shrink(root, work, collection, payload):
    family = root / "core/bench/sequence-shrink"
    make = _module(root, "sequence-shrink", "check.py")["fixture"]
    trace = make(work, collection, payload)
    lifecycle = (family / "lifecycle.vive.in").read_text()
    lifecycle = lifecycle.replace("@KIND@", f"seq_{collection}_{payload}")
    # Include the instantiated trace in the same standalone translation unit.
    return _publish_source(work, _anchor(root, work, trace.read_text()) + "\n" + lifecycle.partition("\n")[2])


def borrowed_clone(root, work, payload):
    render = _module(root, "clone-from-slice", "fixture.py")["render"]
    source = render(work, borrowed=True, word=payload == "word")
    source = source.replace("import word_item.vive", "import repo/benchmarks/cases/stdlib/vectors/std_vector_clone_borrowed_word/word_item.vive")
    return _publish_source(work, _anchor(root, work, source))


def predicate(root, work, family):
    templates = {
        "vector-pop-if": ("vector_pop_if", dict(MAKE="set item tag", READ="set tag item",
                                                MUTATE="xor item item 256\n  set tag item")),
        "vector-resize": ("vector_resize", dict(MAKE="set item pos", INITIAL="set item pos", READ="set pos item")),
        "vector-extract": ("vector_retain", dict(MAKE="set item i", READ="set tag item",
                                                MUTATE="xor item item 256\n  set tag item", REFUSE="")),
        "vector-dedup-by": ("vector_dedup_by", dict(MAKE="set item tag", READ="set tag item",
                                                   LATER="set a later", EARLIER="set b earlier", RESTORE="")),
    }
    module, fields = templates[family]
    source = (root / "core/bench" / family / "cost.vive.in").read_text()
    for name, value in {"MODULE": "repo/core/std/" + module + ".vive", "T": "word", **fields}.items():
        source = source.replace("@" + name + "@", value)
    return _publish_source(work, source)


def whole_call(root, work, family, marker):
    source = (root / "core/bench" / family / "measure.vive").read_text()
    source = source.replace("import ../../std/", "import repo/core/std/")
    # Keep the measured public operation and its digest. The shared driver
    # owns the whole-call clock, so the historical inner markers are redundant.
    source = re.sub(r"private foreign trusted nounwind proc [^\n]+\n\n", "", source)
    source = re.sub(r"  call " + marker + r" [^ ]+ -> (\w+) \1", r"  jump \1", source)
    if marker == "mark":
        source = source.replace(" gate:word", "")
        source = re.sub(r"  set gate [01]\n", "", source)
    return _publish_source(work, source)


def linked(root, work):
    family = root / "core/bench/linked-extract"
    source = (family / "cost.vive.in").read_text()
    source = source.replace("@LIBRARY@", "repo/core/std/linked_list.vive")
    source = source.replace("@WORKER@", (family / "walk.vive.in").read_text().strip())
    return _publish_source(work, source)


def fixed_back(root, work):
    source = (root / "core/bench/vector-iteration/results/back-only/sources/public.vive").read_text()
    return _publish_source(work, source.replace("import ../core/", "import repo/core/"))


def scalar_bits(root, work):
    template = (root / "core/bench/scalar-extend/case.vive.in").read_text()
    inputs = {"word": "set item bits", "f32": "fp.from_bits item bits else discard", "f64": "fp.from_bits item bits"}
    bodies = []
    for kind, read in inputs.items():
        write = "set bits item" if kind == "word" else "fp.bits bits item"
        source = template.replace("extend_case", "extend_" + kind).replace("@T@", kind)
        bodies.append(source.replace("@FROM_BITS@", read).replace("@TO_BITS@", write))
    dispatch = root / "benchmarks/cases/stdlib/vectors/std_vector_scalar_bits/dispatch.vive"
    return _publish_source(work, "\n".join([*bodies, dispatch.read_text()]))
