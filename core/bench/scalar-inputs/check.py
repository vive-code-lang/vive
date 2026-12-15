"""Exercise scalar call inputs in the reference machine and generated C."""
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
TOOL = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE.parents[1] / ".lake/build/bin/nativeC"
SOURCE = HERE / "inputs.vive"
BORROWED = HERE / "borrowed.vive"
BINDINGS = HERE / "value-bindings.vive"


def invoke(*args):
    return subprocess.run([TOOL, *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)


observations = [
    ("mixed_divisor", 0, None), ("mixed_divisor", 9, 5),
    ("dynamic_state", 0, 6), ("dynamic_state", 9, 24),
    ("repeated", 0, None), ("repeated", 17, 1), ("integer", 1, 0),
    ("integer", 2**64-1, 1), ("looped", 35, 0), ("float_bits", 0x40000000, 0x40800000),
    ("float_bits", 2**32, None), ("record_literal", 73, 73),
    ("record_words", 0, None), ("record_words", 17, 49), ("record_words", 2**64-1, 31),
    ("weight_sum", 3, 14), ("weight_sum", 4, None),
    ("recover_state", 0, 20), ("recover_state", 9, 28),
    ("counted_prefix", 0, 10), ("counted_prefix", 2, 11), ("counted_prefix", 4, 116),
    ("field_snapshot", 5, 18), ("field_snapshot", 2**64-1, 0),
    ("layout_and_local", 47, 102), ("joined_literal", 17, 28),
]
for name, input_word, expected in observations:
    result = invoke("reference", SOURCE, name, str(input_word))
    assert result.stdout, result.stderr
    output = json.loads(result.stdout)
    assert output["status"] == ("err" if expected is None else "ok") and output.get("result") == expected, output

for options, expected in (((), 4), (("--deny-allocation", "0"), None), (("--deny-allocation", "1"), None)):
    result = invoke("reference", SOURCE, "storage_literal", *options)
    assert json.loads(result.stdout) == dict(status="ok" if expected is not None else "err", result=expected), result.stderr

for value in (0, 4, 5, 6, 2**64 - 1):
    order = (value >= 5) + (value > 5)
    expected = 4 * value + 2 * (8 * order + (value == 5) + 1)
    observed = json.loads(invoke("reference", BORROWED, "borrowed", str(value)).stdout)
    assert observed == (dict(status="err", result=None) if value == 2**64 - 1
                        else dict(status="ok", result=expected))

for seed in (0, 1, 6, 7, 2**64 - 1):
    for root, expected in (
        ("value_mixed", 256 * seed + 11 + (0 if seed & 1 else seed + 7)),
        ("value_alias", 18 * seed + 87),
        ("value_loop", (seed & 7) + 5),
        ("value_generic", 2 * seed + 11),
    ):
        result = invoke("reference", BINDINGS, root, str(seed))
        assert json.loads(result.stdout) == dict(status="ok", result=expected % 2**64), result.stderr

with tempfile.TemporaryDirectory() as scratch:
    temp = Path(scratch).resolve()
    units = []
    for name in ("repeated", "mixed_divisor", "dynamic_state", "integer", "looped", "float_bits", "double_bits", "windowed", "byte_alias", "record_literal", "record_words", "weight_sum", "recover_state", "counted_prefix", "field_snapshot", "layout_and_local", "joined_literal"):
        unit = temp / f"{name}.c"
        with unit.open("w") as output:
            subprocess.run([TOOL, "export", SOURCE, name, "vive_" + name], stdout=output, check=True)
        units.append(unit)
    unit = temp / "borrowed.c"
    with unit.open("w") as output:
        subprocess.run([TOOL, "export", BORROWED, "borrowed", "vive_borrowed"], stdout=output, check=True)
    units.append(unit)
    for name in ("advance", "value_mixed", "value_alias", "value_loop", "value_generic"):
        unit = temp / (name + ".c")
        with unit.open("w") as output:
            subprocess.run([TOOL, "export", BINDINGS, name, "vive_" + name], stdout=output, check=True)
        units.append(unit)
    foreign_source = HERE / "foreign.vive"
    for name in ("foreign_inputs", "forwarded_inputs", "repeated_float"):
        unit = temp / (name + ".c")
        with unit.open("w") as output:
            subprocess.run([TOOL, "export", foreign_source, name, "vive_" + name,
                            "--trust-foreign-module", foreign_source], stdout=output, check=True)
        units.append(unit)
    executable = temp / "caller"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", *shlex.split(os.environ.get("CFLAGS", "-O2")),
                    "-I", HERE.parents[1] / "runtime", HERE / "native.c", *units, "-pthread", "-lm", "-o", executable], check=True)
    subprocess.run([executable], check=True)

    path = temp / "writes.vive"
    numeric = """proc sum<T:float> in x:T y:T out?:T ok = out err =
  fp.add out x y
  return ok
end
pub fn twice_bits(raw:word):word
  x := f32.from_bits(raw)?
  invoke sum(x,x,y)?
  return y.bits
"""
    path.write_text(numeric)
    answer = invoke("reference", path, "twice_bits", str(0x3f800000))
    assert json.loads(answer.stdout) == dict(status="ok", result=0x40000000), answer.stderr
    path.write_text(numeric.replace("fp.add", "fp.neg x x\n  fp.add"))
    rejected = invoke("export", path, "twice_bits", "vive_test")
    assert rejected.returncode == 1 and "'sum.x' may write back" in rejected.stderr, rejected.stderr

    source = SOURCE.read_text()
    consumed = source.replace("table weights u8\n  2 4 8",
                              "proc weights(arg:word) ok - err =\n  drop arg\n  return ok\nend")
    for invalid, entry, reason in (
        (source.replace("parallel bump_worker a |", "parallel bump_worker bias |"),
         "joined_literal", "'joined_sum.bias' may write back"),
        (consumed, "weight_sum", "result of call weights cursor => weight"),
        (source.replace("value => changed ->", "value => saved ->"), "recover_state", "duplicate scalar call result 'saved'"),
        (source.replace("weight_sum(count:word", "weight_sum(count:word, dst:mutbytes").replace("cursor => weight ?", "cursor => dst ?"),
         "weight_sum", "'dst': expected word, found mutbytes"),
    ):
        path.write_text(invalid)
        rejected = invoke("export", path, entry, "vive_test")
        assert rejected.returncode == 1 and reason in rejected.stderr, rejected.stderr

    result = invoke("reference", BORROWED, "capacity_write", "17")
    assert json.loads(result.stdout) == dict(status="ok", result=5), result.stderr
    path.write_text(BORROWED.read_text().replace("call read_capacity data value", "call read_capacity data 7"))
    rejected = invoke("export", path, "capacity_write", "vive_test")
    assert rejected.returncode == 1 and "'read_capacity.value' may write back" in rejected.stderr, rejected.stderr

    values = BINDINGS.read_text()
    writable = values.replace("val right:word", "right:word").replace("ok result err -", "ok = result err =")
    for source, reason in (
        (values.replace("drop mirror", "drop mirror\n  add pos pos mirror"), "'mirror' is not definitely live"),
        (values.replace("val mirror:word", "val mirror?:word"), "value parameter 'mirror' must be live"),
        (values.replace("val mirror:word", "val mirror:bytes"), "'bytes' does not permit copying"),
        (writable, "repeated 'seed' requires a verified read-only scalar parameter. 'pair.right' may write back"),
        (writable.replace("call pair seed seed a ?", "set a seed"),
         "a word literal requires a verified read-only scalar parameter. 'pair.right' may write back"),
    ):
        path.write_text(source)
        result = invoke("export", path, "value_alias", "vive_test")
        assert result.returncode == 1 and reason in result.stderr, result.stderr
    path.write_text(SOURCE.read_text().replace("unpack pair a b", "unpack pair width b\n  set a width"))
    result = invoke("export", path, "record_words", "vive_test")
    assert result.returncode == 1 and "'unpack_pair.width' may write back" in result.stderr, result.stderr
    path.write_text(SOURCE.read_text().replace("bytes.load out data at ?", "bytes.load at data at ?\n  set out at"))
    result = invoke("export", path, "byte_alias", "vive_test")
    assert result.returncode == 1 and "'put_byte.at' may write back" in result.stderr, result.stderr

    path.write_text(BORROWED.read_text().replace("refused:\n  return err", "refused:\n  set bias 0\n  return err"))
    rejected = invoke("export", path, "borrowed", "vive_test")
    assert rejected.returncode == 1 and "'relation.bias' may write back" in rejected.stderr, rejected.stderr

    # Writable record fields are places. Use an actual shared reference to
    # exercise the read-only field-argument certificate, and admit/run its
    # unchanged helper before testing the one-write mutation.
    shared_field = SOURCE.read_text().replace(
        "i:word total:word last:word", "i:word total:word last:word held:ref<PairHolder>")
    shared_field = shared_field.replace(
        "again: call accumulate row.pair.first total else fail",
        "again: ref.local held row\n  call accumulate held.pair.first total else fail\n  drop held")
    shared_field = shared_field.replace("fail: unpack row pair", "fail: drop held\n  unpack row pair")
    path.write_text(shared_field)
    result = invoke("reference", path, "field_snapshot", "5")
    assert result.returncode == 0 and json.loads(result.stdout) == dict(status="ok", result=18), result.stderr
    path.write_text(shared_field.replace("add total total value", "add value total value"))
    rejected = invoke("export", path, "field_snapshot", "vive_test")
    assert rejected.returncode == 1 and "'accumulate.value' may write back" in rejected.stderr, rejected.stderr

    path.write_text(f"""import "{os.path.relpath(BORROWED, temp)}" (Pair)
pub proc external(pair:ref<Pair>, word?:word) ok = word err =
  set word pair.left
  return ok
end
""")
    rejected = invoke("export", path, "external", "vive_test")
    assert rejected.returncode == 1 and "record 'Pair' is private to its module" in rejected.stderr, rejected.stderr

    path.write_text(SOURCE.read_text().replace("item_extent", "PacketLayout"))
    rejected = invoke("export", path, "layout_and_local", "vive_test")
    assert rejected.returncode == 1 and "'PacketLayout.extent' is ambiguous" in rejected.stderr, rejected.stderr

    sample = SOURCE.read_text().replace("set total item_extent.extent", "set total seed")
    for opcode in ("call.isolated", "call.permit[]"):
        call = sample.replace("call accumulate item_extent.extent", opcode + " accumulate item_extent.extent")
        path.write_text(call)
        result = invoke("reference", path, "layout_and_local", "47")
        assert json.loads(result.stdout) == dict(status="ok", result=102), result.stderr
        path.write_text(call.replace("item_extent", "PacketLayout"))
        rejected = invoke("export", path, "layout_and_local", "vive_test")
        assert rejected.returncode == 1 and "'PacketLayout.extent' is ambiguous" in rejected.stderr, rejected.stderr

    for written in ("a", "b"):
        for edge in ("ok", "err"):
            change_exit = "set out b\n  return ok" if edge == "ok" else "return err"
            helper = f"""proc choose(a:word, b:word, out?:word) ok = out err =
  eq a 0 -> change unchanged
change: set {written} 3
  {change_exit}
unchanged: set out b
  return ok
end
pub proc entry(x:word, out?:word) ok = out err =
  locals other:word
  set other x
"""
            for args, allowed in (("x other", True), ("x x", False),
                                  (("2 other" if written == "a" else "x 2"), False)):
                path.write_text(helper + f"  call choose {args} out ?\n  return ok\nend\n")
                result = invoke("export", path, "entry", "vive_test")
                assert result.returncode == (0 if allowed else 1), result.stderr
                if not allowed:
                    assert f"'choose.{written}' may write back" in result.stderr, result.stderr

    # The unpacked scalar may really change while the owned record stays live.
    swap = """resource Sample value:word
proc exchange(sample:Sample, mode:word) ok sample mode err sample mode
  locals old:word other:Sample
  unpack sample old
  pack sample mode
  pack other old
  unpack other mode
  return ok
end
pub proc demo(input:word, out?:word) ok = out err =
  locals sample:Sample payload:word mode:word
  set payload input
  pack sample payload
  set mode 1
  call exchange sample mode -> yes no
yes: unpack sample payload
  set out mode
  return ok
no: unpack sample payload
  return err
end
"""
    path.write_text(swap)
    result = invoke("reference", path, "demo", "73")
    assert result.returncode == 0 and json.loads(result.stdout)["result"] == 73
    path.write_text(swap.replace("call exchange sample mode", "call exchange sample 1"))
    result = invoke("export", path, "demo", "vive_demo")
    assert result.returncode == 1 and "'exchange.mode' may write back" in result.stderr

    reader = """proc read(a:word, b:word, out?:word) ok = out err =
  add out a b
  return ok
end
"""
    forward = """proc choose(a:word, b:word, out?:word) ok = out err =
  call read a b out ?
  return ok
end
"""
    foreign = "extern c proc choose = vf_reader in a:word b:word out?:word ok = out err =\n"
    for declaration, grants in ((reader + forward, []), (foreign, ["--trust-foreign-module", path])):
        for actuals in ("x other", "x x", "0 other"):
            path.write_text(declaration + f"""pub proc entry(x:word, out?:word) ok = out err =
  locals other:word
  set other x
  call choose {actuals} out ?
  return ok
end
""")
            result = invoke("export", path, "entry", "vive_test", *grants)
            assert result.returncode == 0, result.stderr
    for operands, consumed, other in (("0 x", "a", "b"), ("held held", "b", "a")):
        caller = f"""pub proc entry(x:word, out?:word) ok = out err =
  locals held:word
  set held x
  call choose {operands} out ?
  return ok
end
"""
        for exits in (f"ok {other} out err =", f"ok = out err {other}"):
            direct = foreign.replace("ok = out err =", exits)
            helper = f"proc choose(a:word, b:word, out?:word) {exits}\n  call leaf a b out ?\n  return ok\nend\n"
            for declarations in (direct, direct.replace("proc choose", "proc leaf") + helper):
                path.write_text(declarations + caller)
                result = invoke("export", path, "entry", "vive_test", "--trust-foreign-module", path)
                assert result.returncode == 1 and f"'choose.{consumed}' may write back" in result.stderr, result.stderr
    recursive = """proc descend(value:word, count:word, out?:word) ok = out err =
  eq count 0 -> base again
base: set out value
  return ok
again: sub count count 1
  call relay value count out ?
  return ok
end
proc relay(value:word, count:word, out?:word) ok = out err =
  call descend value count out ?
  return ok
end
pub proc entry(count:word, out?:word) ok = out err =
  call relay 29 count out ?
  return ok
end
"""
    path.write_text(recursive)
    for depth in (0, 1, 8):
        answer = json.loads(invoke("reference", path, "entry", str(depth)).stdout)
        assert answer["status"] == "ok" and answer["result"] == 29, answer
    for edge in ("ok", "err"):
        finish = "set out value\n  return ok" if edge == "ok" else "return err"
        path.write_text(recursive.replace("base: set out value\n  return ok", f"base: set value 7\n  {finish}"))
        result = invoke("export", path, "entry", "vive_test")
        assert result.returncode == 1 and "'relay.value' may write back" in result.stderr, result.stderr
print("Scalar inputs passed reference, native, value bindings, foreign, and recursive writeback controls")
