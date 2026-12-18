"""Run with an installed SDK and the development headers for its CPython host."""
import ctypes as c
import gc
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import sysconfig
import tempfile
import traceback
from unittest import TestCase
import weakref

import vive


def build(work):
    fixture = Path(__file__).resolve().parent / "examples/cpython"
    out = work / "staged"
    report = vive.export_package(fixture / "host.toml", out, cache=work / "cache")
    # Compile the ABI header as a separate caller with just the Vive headers.
    cc = os.environ.get("CC", "cc")
    subprocess.run([cc, "-x", "c", "-c", "-I", vive.runtime, "-I", out,
                    "-o", work / "consumer.o", "-"], input=b'#include "package.h"\n', check=True)
    flags = ["-undefined", "dynamic_lookup"] if sys.platform == "darwin" else []
    product = work / "host.so"
    subprocess.run([cc, "-I", out, "-shared", "-fPIC",
                    "-I", sysconfig.get_path("include"), "-I", out / "runtime",
                    "-I", vive.runtime, *(out / file for file in report["units"]), *flags,
                    "-x", "c", "-", "-lm", "-o", product], input=b"""
#include <fenv.h>
int other_mode(void) { return fegetround() == FE_UPWARD ? FE_DOWNWARD : FE_UPWARD; }
""", check=True)
    if sys.version_info >= (3, 12):
        module = vive.build_extension(fixture, work / "objects.so", cache=work / "cache", cc=cc)
        before = module.stat().st_mtime_ns
        vive.build_extension(fixture, module, cache=work / "cache", cc=cc)
        assert module.stat().st_mtime_ns == before
        exercise_module(module)
    lib = c.PyDLL(str(product))
    for name, inputs, outputs in (
        ("first_column", 1, 1), ("lookup", 3, 1), ("echo", 2, 0), ("assemble", 5, 1),
        ("release_pair", 2, 0), ("round_after_release", 3, 1),
        ("stack_site", 2, 1), ("report_stride", 2, 0),
        ("allocate_ticket", 1, 1), ("ticket_address", 1, 1),
        ("collect", 1, 1), ("replace", 4, 0), ("inspect", 4, 3),
        ("extend", 2, 1), ("float_pair", 1, 1), ("visit_lines", 3, 0), ("visit_once", 3, 0),
        ("recover", 1, 1), ("names", 1, 1), ("choose", 3, 1),
    ):
        fn = getattr(lib, "vive_" + name)
        fn.restype = c.c_bool
        fn.argtypes = [c.c_uint64] * inputs + [c.POINTER(c.c_uint64)] * outputs
    return lib


def exercise_capsules(lib):
    token, address = c.c_uint64(), c.c_uint64()
    assert lib.vive_allocate_ticket(17, c.byref(token))
    assert lib.vive_ticket_address(token, c.byref(address))
    assert c.string_at(address.value, 17) == bytes(17)
    c.pythonapi.Py_DecRef(c.c_void_p(token.value))


def exercise_module(product):
    spec = importlib.util.spec_from_file_location("objects", product)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)

    seen = []
    class Index:
        def __index__(self):
            seen.append(module.advance(-1, 2))
            return 3

    check = TestCase()
    with check.assertRaises(TypeError):
        module.advance(Index(), start=1, count=2)
    assert not seen
    assert module.advance(count=Index(), start=-1) == 2 and seen == [1]
    with check.assertRaises(OverflowError):
        module.advance(-1, 65536)

    class Key(str):
        __hash__ = str.__hash__

        def __eq__(self, other):
            raise LookupError(other)

    with check.assertRaises(LookupError):
        module.advance(0, **{Key("count"): 3})

    calls = []
    def cleanup(key):
        calls.append(module.first(key))
        raise ValueError("cleanup failed")

    assert module.lookup({"a": 1}, "a", cleanup) == 1
    with check.assertRaises(KeyError) as caught:
        module.lookup({}, "b", cleanup)
    assert caught.exception.args == ("b",) and calls == ["b"]

    class Box(module.Box):
        pass

    wrapped = Box(9)
    held = weakref.ref(wrapped)
    previous = Box(7)
    old = weakref.ref(previous)
    token = module.capsule(previous, wrapped)
    del previous, wrapped
    assert old() is None and held()() == 9
    assert c.pythonapi.PyCapsule_SetName(c.py_object(token), b"renamed") == 0
    del token
    assert held() is None

    item = Box(7)
    ref = weakref.ref(item)
    box = module.Box(module.first(item))
    del item
    box.__init__(None)
    assert box() is ref() and not gc.is_tracked(box)
    try:
        box.apply(lambda b: b().apply(lambda _: 1 // 0))
    except ZeroDivisionError:
        assert box()() == 7
    else:
        raise AssertionError("lost the nested exception")
    assert box.apply(lambda b: b.apply(lambda q: q()() + 2) + 1) == 10
    assert box() == 10 and ref() is None

    assert box.apply(argument=None, callback=lambda x: x is None)
    seen = []
    for args, kw in [((), {}), ((seen.append,), {"callback": seen.append}),
                     ((seen.append, 9), {}), ((seen.append,), {"extra": 9})]:
        try:
            box.apply(*args, **kw)
        except RuntimeError:
            assert box() is True and not seen
        else:
            raise AssertionError("accepted an invalid call to apply")

    class Labeled(Box, module.Label):
        def __init__(self, item, label):
            module.Label.__init__(self, label)
            Box.__init__(self, item)

    value = Labeled(Box(1), Box(2))
    item, label = weakref.ref(value()), weakref.ref(value.label())
    assert value.apply(lambda b: b()() + b.label()()) == 3
    assert item() is None and label()() == 2
    del value
    assert label() is None

    class Incomplete(Labeled):
        def __init__(self):
            Box.__init__(self, 1)

    try:
        Incomplete()
    except TypeError:
        pass
    else:
        raise AssertionError("subclass skipped the native initializer")

    events = []
    box = Box(Box(0))
    inner = weakref.ref(box(), lambda _: events.append(outer() is None))
    outer = weakref.ref(box, lambda _: events.append("closed"))
    del box
    assert inner() is None and events == [True, "closed"]

    value = Labeled(1, Box(2))
    assert module.Label.text.__doc__ == "" and module.Label.text.fset is None
    value.contents = value.text
    assert value() is value.label()
    copy = Box.from_label(value)
    assert type(copy) is module.Box and copy.contents is value.text
    value.contents = 3
    assert copy() is value.label()
    for peer in (None, Box(0), module.Label.__new__(module.Label)):
        try:
            Box.from_label(peer)
        except RuntimeError:
            pass
        else:
            raise AssertionError("projection needs an initialized label")

    original = module.Box
    module.Box = module.Label
    assert type(Box.from_label(value)) is original
    assert original.default().contents is Box.default().contents
    other = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(other)
    assert type(other.Box.default()) is other.DefaultBox
    assert other.Box.default()() == "default text"
    assert other.Box.default()() is not original.default()()

    default = original.default()
    assert type(default) is module.DefaultBox and isinstance(default, original)
    default.contents = 42
    assert default() == 42
    try:
        module.DefaultBox(1)
    except TypeError:
        pass
    else:
        raise AssertionError("factory-only class accepted a public constructor")

    class Alias(module.Label):
        copy = module.Label.as_box

    assert Alias.copy is vars(module.Label)["as_box"]
    value = Alias(default)
    assert value.copy()() is default

    class Mapping(dict):
        pass

    box = Box(Mapping(count=7))
    captured = weakref.ref(box())
    read = box.reader
    box.contents = None
    assert read.__self__ is captured() and read(key="count") == 7
    with check.assertRaises(KeyError):
        read("missing")
    del read
    assert captured() is None


def result(fn, *inputs):
    out = c.c_uint64()
    if fn(*inputs, c.byref(out)):
        value = c.cast(out.value, c.py_object).value
        c.pythonapi.Py_DecRef(c.c_void_p(out.value))
        return value


def exercise(lib):
    c.pythonapi.Py_DecRef.argtypes = [c.c_void_p]
    c.pythonapi.Py_DecRef.restype = None

    positions = result(lib.vive_names, 0)
    assert positions == ("First", "Other", "Last")
    for tag, slot in ((2**64 - 1, 2), (300, 0), (1, 1), (300, 0)):
        assert result(lib.vive_choose, 0, id(positions), tag) is positions[slot]
    assert result(lib.vive_choose, 0, id(positions), 64) is None
    kept = result(lib.vive_choose, 0, id(positions), 1)
    del positions
    assert kept == "Other"

    aliases = result(lib.vive_names, 1)
    assert aliases == ("Right", "Left")
    assert result(lib.vive_choose, 1, id(aliases), 1) is aliases[1]
    try:
        result(lib.vive_choose, 0, id(()), 1)
    except IndexError:
        pass
    else:
        raise AssertionError("missing name did not raise IndexError")

    class Entry:
        def __getitem__(self, index):
            gc.collect()
            assert active() is not None and index == 0
            return self

    class Rows:
        def __iter__(self):
            source["x"] = []
            assert result(lib.vive_first_column, id(source)) == {"x": []}
            return iter([entry])

    entry = Entry()
    source = {"x": Rows()}
    active = weakref.ref(source["x"])
    assert result(lib.vive_first_column, id(source))["x"][0] is entry
    assert active() is None

    def broken():
        yield [entry]
        raise LookupError("iterator failed")

    source["x"] = broken()
    refs = sys.getrefcount(entry)
    with TestCase().assertRaisesRegex(LookupError, "iterator failed"):
        result(lib.vive_first_column, id(source))
    assert sys.getrefcount(entry) == refs

    released = []

    class Item:
        def __init__(self, index):
            self.index = index

        def __del__(self):
            released.append(self.index)

        @property
        def entry(self):
            return Item(2)

    source = [Item(1)]

    def remove(item):
        assert source.pop() is item
        return item

    kept = result(lib.vive_lookup, id(source), id(0), id(remove))
    assert kept.index == 1 and not released
    copies = result(lib.vive_collect, id(kept))
    assert len(copies) == 3 and copies[0].index == 2
    assert all(obj is copies[0] for obj in copies)
    del kept
    assert released == [1]
    del copies
    assert released == [1, 2]

    target = [None]
    assert lib.vive_replace(id(target), 0, id(Item), id(3))
    try:
        lib.vive_replace(id(target), 1, id(Item), id(4))
    except IndexError:
        pass
    else:
        raise AssertionError("invalid index")
    assert target.pop().index == 3 and released[-2:] == [4, 3]

    def discard(item):
        remove(item)

    for index, callback in enumerate((remove, discard), 5):
        source.append(Item(index))
        raw = id(source[0])
        c.pythonapi.Py_IncRef(c.c_void_p(raw))
        assert lib.vive_echo(raw, id(callback)) == (callback is remove)
        assert not source and released[-1] == index

    class Finalizer:
        def __init__(self, first):
            self.first = first

        def __del__(self):
            released.append((self.first, lib.fegetround()))
            if self.first:
                lib.fesetround(lib.other_mode())

    def owned(first):
        item = Finalizer(first)
        c.pythonapi.Py_IncRef(c.c_void_p(id(item)))
        return id(item)

    mode, other = lib.fegetround(), lib.other_mode()
    one, bits = 0x3FF0000000000000, c.c_uint64()
    try:
        assert lib.vive_round_after_release(owned(True), owned(False), one, c.byref(bits))
        assert released[-2:] == [(True, mode), (False, other)]
        assert bits.value == one and lib.fegetround() == mode
        assert lib.vive_release_pair(owned(True), owned(False))
        assert released[-2:] == [(True, mode), (False, other)]
        assert lib.fegetround() == other
    finally:
        lib.fesetround(mode)

    def assemble(kind, count, attempts, fail=None):
        released.clear()
        index = 0
        first = Item(0)

        def item(_):
            nonlocal index
            gc.collect()
            if index == fail:
                raise LookupError("source")
            if index and index < count:
                assert not any(isinstance(r, (tuple, list)) and len(r) == count
                               for r in gc.get_referrers(first))
            value = Item(index) if index else first
            index += 1
            return value

        try:
            row = result(lib.vive_assemble, int(kind is tuple), count, attempts, id(item), id(None))
        except LookupError as error:
            assert error.args == ("source",) and index == fail
        else:
            assert fail is None
            if count == attempts:
                assert type(row) is kind and [v.index for v in row] == list(range(count))
                if count:
                    assert gc.is_tracked(row)
            else:
                assert row is None
            del row
        del first
        gc.collect()
        assert sorted(released) == list(range(max(1, index)))

    for kind in (list, tuple):
        for count, expected in ((0, []), (2, [-4000, -4000]), (5, [-4000, -4000, 29, False, True])):
            row = result(lib.vive_extend, int(kind is tuple), count)
            assert row == kind(expected)
            if count:
                assert row[0] is row[1]
            if count == 5:
                assert row[-2] is False and row[-1] is True

        assert result(lib.vive_float_pair, int(kind is tuple)) == kind((1.5, -0.25))

        assemble(kind, 0, 0)
        assemble(kind, 3, 3)
        assemble(kind, 3, 3, 2)
        assemble(kind, 3, 2)
        assemble(kind, 2, 3)


def exercise_threads(lib):
    def lines(source, visit, report):
        return lib.vive_visit_lines(id(source), id(visit), id(report))

    seen = []
    assert lines(b"a\nb\n", seen.append, None) and seen == [b"a", b"b"]
    assert not lines(b"tail", None, None)
    original = LookupError("line")

    def visit(row):
        raise original

    def report(error):
        assert error is original
        assert lines(b"nested\n", seen.append, None)
        error.__traceback__ = None

    def once(source, visit, report):
        return lib.vive_visit_once(id(source), id(visit), id(report))

    for run in (lines, once):
        try:
            run(b"one\n", visit, report)
        except LookupError as error:
            assert error is original and seen[-1] == b"nested"
            assert traceback.extract_tb(error.__traceback__)[-1].name == "visit"
        else:
            raise AssertionError("lost callback error")

        try:
            run(b"one\n", visit, lambda _: 1 / 0)
        except ZeroDivisionError:
            pass
        else:
            raise AssertionError("lost reporting error")


def exercise_stack(lib):
    def clear(error):
        error.__traceback__ = None

    def inner():
        raise LookupError("inner")

    try:
        inner()
    except LookupError as error:
        site = traceback.extract_tb(error.__traceback__)[-1]
        location = result(lib.vive_stack_site, id(error), id(clear))
        assert location == ("LookupError", site.filename, site.name, site.lineno, "exercise_stack")
        assert error.__traceback__ is None
        assert result(lib.vive_stack_site, id(error), id(clear)) is None


def exercise_views(lib):
    data = bytearray(b"window")
    seen = []

    def stride(step):
        seen.append(step)
        with TestCase().assertRaises(BufferError):
            data.append(0)
        if step == 1:
            raise LookupError("callback")

    with memoryview(data)[::-2] as backward:
        assert lib.vive_report_stride(id(backward), id(stride))
    with TestCase().assertRaisesRegex(LookupError, "callback"):
        lib.vive_report_stride(id(data), id(stride))
    assert seen == [-2, 1]
    data.append(0)

    released = []

    class Text(str):
        def __del__(self):
            released.append("text")

    class Binary(bytes):
        def __del__(self):
            released.append("bytes")

    def read(kind, source, change):
        raw, address, size = c.c_uint64(), c.c_uint64(), c.c_uint64()
        assert lib.vive_inspect(kind, source, id(change), id(None),
                                c.byref(raw), c.byref(address), c.byref(size))
        try:
            return raw.value, c.string_at(address.value, size.value)
        finally:
            c.pythonapi.Py_DecRef(c.c_void_p(raw.value))

    for value in ("plain\0ascii", "café", b"\xff\0bytes"):
        binary = isinstance(value, bytes)
        if binary:
            assert result(lib.vive_recover, id(value)) is value
        owner, data = read(int(binary), id(value), lambda _: None)
        assert owner == id(value) and data == (value if binary else value.encode())

    for kind, factory in enumerate((Text, Binary, bytearray, Binary)):
        released.clear()
        data = "é\0x".encode()
        values = [factory(data.decode() if kind == 0 else data)]
        original = id(values[0])

        def change(_):
            if kind == 2:
                values[0][:] = b"changed"
            values.clear()
            assert released == (["bytes"] if kind == 3 else [])

        owner, payload = read(kind, original, change)
        assert payload == data
        assert (owner == original) == (kind < 2)
        assert released == (["text"], ["bytes"], [], ["bytes"])[kind]

    def unexpected(_):
        raise AssertionError("callback after a failed conversion")

    for kind, source, error in ((0, "\udfff", UnicodeEncodeError), (0, 3, TypeError), (1, 3, TypeError)):
        try:
            read(kind, id(source), unexpected)
        except error:
            pass
        else:
            raise AssertionError("conversion")

    released.clear()
    values = [Text("held")]

    def fail(_):
        values.clear()
        assert not released
        raise LookupError("callback")

    try:
        read(0, id(values[0]), fail)
    except LookupError as error:
        assert error.args == ("callback",) and released == ["text"]
    else:
        raise AssertionError("callback")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        library = build(Path(tmp))
        exercise(library)
        exercise_capsules(library)
        exercise_stack(library)
        exercise_views(library)
        exercise_threads(library)
