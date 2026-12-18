"""Exercise additive exit declarations through the Core checker and interpreter."""

import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

CORE = Path(__file__).resolve().parents[3]
VIVE = CORE / ".lake/build/bin/vive"
DIMS = """proc dimensions( # a closing ) in a comment has no effect
packed w? h?:word) ok = w h err =
  eq packed 0 -> missing ready
ready:
  and w packed 255
  shr h packed 8
  return ok
missing:
  return err
end
fn scale(edit x:word, y:word)
  x *%= y

pub proc area in packed:word out?:word ok = out err =
  locals w h:word
  call dimensions packed w h else missing
  call scale w h -> ready missing
ready:
  set out w
  return ok
missing:
  return err
end
"""
REPEATED_INPUT = """proc consume(val first second:word) ok - err -
  drop first
  drop second
  return ok
end

pub proc keep in result input:word ok = result:word err =
  call consume input input ?
  set result input
  return ok
end
"""
READ_METHOD = """method Lookup<T>(tag:T read x:word
  out?:word) ok = out err =
proc selected(tag:word read x:word out?:word) ok = out err =
  add out tag x
  return ok
end
bind Lookup<word> selected
pub proc main in tag:word x:word out?:word ok = out err =
  call Lookup tag x out ?
  return ok
end
"""
GENERIC_READ = """method Lookup<P,T>(read p:P read x y:T out?:word) ok = out err =
fn selected(p x y:word) -> out:word => p + x + y
bind Lookup<word,word> selected
fn relay<P,T>(p:P,x y:T) -> out:word
  invoke Lookup(p,x,y,out)?
proc twice<P>(read p:P read x:word out?:word) ok = out err =
  call relay p x x out ?
  return ok
end
pub fn main(p x:word) -> out:word => twice(p,x)
"""
BORROW = """record Box item:word
proc choose(left right:ref<Box>, found?:ref<word>@left) ok = found:ref<word>@left err =
  ref.field found left item
  return ok
end
"""


def reject(path, source, error):
    path.write_text(source)
    result = subprocess.run([VIVE, "check", path], capture_output=True, text=True)
    assert result.returncode == 1 and error in result.stderr, (error, result.stderr)


def method_api(path, header):
    path.write_text(f"pub method find<T>{header}\n")
    return json.loads(subprocess.check_output([CORE / ".lake/build/bin/surfaceCompiler", "api", path]))


def main():
    with TemporaryDirectory() as directory:
        path = Path(directory) / "dimensions.vive"
        path.write_text(DIMS)
        for packed, expected in [(773, {"status": "ok", "result": 15}), (0, {"status": "err", "result": None})]:
            actual = subprocess.check_output([VIVE, "run", path, "area", str(packed)], text=True)
            assert json.loads(actual) == expected, actual
        reject(path, "pub fn echo(x:word):word {\n  return x;\n}\n", "indent the procedure body")
        reject(path, "fn f():word\n  if true {\n    n := 1\n  }\n  return 3\n",
               ":2:11: S_SYNTAX: expected an indented block")
        reject(path, "fn f():word\n  n := 4 n = 5\n  return n\n", ":2:10: S_SYNTAX: expected a line break")
        reject(path, "fn f():word\n  {\n  n := 1\n  }\n  return 3\n", ":2:3: S_SYNTAX")
        reject(path, "fn f():word\n  return 3;\n", ":2:11: S_SYNTAX: unexpected ';'")
        reject(path, "fn f():word\n  n := 3; return n\n", ":2:9: S_SYNTAX: unexpected ';'")
        path.write_text("pub fn echo(x:word):word\n  return x\n")
        actual = subprocess.check_output([VIVE, "run", path, "echo", "7"])
        assert json.loads(actual) == {"status": "ok", "result": 7}
        path.write_text("pub fn three():word => {(1 + 2)}\n")
        actual = subprocess.check_output([VIVE, "run", path, "three"])
        assert json.loads(actual) == {"status": "ok", "result": 3}
        reject(path, "places ? x:word\nfn f(take x) -> x\n  return\n", "expected a place name")
        reject(path, "places: word\nfn f()\n  let a b = =\n  return\n", "'let' declares vacant storage")
        reject(path, DIMS.replace("locals w h:word", "locals w\n  locals h:word"), "expected name:type")
        reject(path, DIMS.replace("w?", "w??"), "invalid name 'w?'")
        reject(path, DIMS.replace("w? h?:word", "w? w?:word"), "duplicate argument name 'w'")
        reject(path, DIMS.replace("ok = w h", "ok = packed w h"), "duplicate exit slot")
        reject(path, DIMS.replace("ok = w h", "ok = w w h"), "duplicate exit slot")
        reject(path, DIMS.replace("ok = w h", "ok = w missing"), "unknown exit slot 'missing'")
        reject(path, DIMS.replace("  shr h packed 8\n", ""), "'h' is not definitely live")
        reject(path, "proc f in - ok - err -\n  branch ?\n  return err\nelse:\n  return ok\nend\n",
               "malformed instruction 'branch ?'")
        for place, operands in [("with", " with out"), ("else", "")]:
            path.write_text(f"""proc get in first:word result?:word ok = result err =
  set result first
  return ok
end
pub proc main in {place}:word out?:word ok = out err =
  call get{operands} ?
  return ok
end
""")
            actual = subprocess.check_output([VIVE, "run", path, "main", "42"], text=True)
            assert json.loads(actual) == {"status": "ok", "result": 42}, actual
        path.write_text("""pub proc echo in x:word out?:word ok = out err =
  locals cells:array<word,1 + 1> at:ref<word>
  array.fill cells x
  array.get at cells 1 ?
  ref.word out at
  return ok
end
""")
        actual = subprocess.check_output([VIVE, "run", path, "echo", "91"])
        assert json.loads(actual) == {"status": "ok", "result": 91}
        pair = method_api(path, "(key:T data:u8[2]) ok = err =")
        for ty in ("array<`u8`,2>", "array<u8,u8(2)>", "array<u8,0x2>", "array<u8,1 + 1>"):
            assert method_api(path, f" in key:T data:{ty} ok = err =") == pair
        lookup = method_api(path, "(key item?:T) ok = item err =")
        assert lookup == method_api(path, " in key:T item?:T ok = item err =")
        assert lookup["fingerprint"] != method_api(path, "(key item?:T) ok = item err = item")["fingerprint"]
        assert lookup["fingerprint"] != method_api(path, "(read key:T,item?:T) ok = item err =")["fingerprint"]
        owner = "pub record Pool p:destinations<word>\npub proc hold<T>(row:T) ok = err =\n  return ok\nend\n"
        loan = owner.replace("  return ok", "  locals key:ref<T>\n  ref.local key row\n  drop key\n  return ok")
        api = [CORE / ".lake/build/bin/surfaceCompiler", "api", path, "--entry", "hold"]
        watch = "pub proc watch(read row:Pool) ok = err =\n  call hold<Pool> row ?\n  return ok\nend\n"
        bound = loan + "proc quiet(row:Pool) ok = err =\n  return ok\nend\nbind hold<Pool> quiet\n"
        loop = "proc loop<T,U>(row:T) ok = err =\n  return ok\nunused:\n  call loop<T,cell<U>> row ?\n  return ok\nend\n"
        growing = [src.replace("  return ok", "  call loop<T,word> row ?\n  return ok") + loop for src in (owner, loan)]
        for reader, writer in [(owner, loan), (bound, bound.replace("quiet(row", "quiet(edit row")), growing]:
            path.write_text(reader)
            before = json.loads(subprocess.check_output(api))
            path.write_text(reader + watch)
            subprocess.run([VIVE, "check", path], check=True, stdout=subprocess.DEVNULL)
            path.write_text(writer)
            after = json.loads(subprocess.check_output(api))
            assert before["fingerprint"] != after["fingerprint"]
            reject(path, writer + watch, "requires edit")
        bounded = method_api(path, " in key:range<1,99> item?:T ok = item err =")
        assert bounded == method_api(path, "(key:range<1,99>,item?:T) ok = item err =")
        reject(path, REPEATED_INPUT.replace("first second:word", "first first:word"),
               "duplicate argument name 'first'")
        reject(path, "proc f(read x y:word) ok = err =\n  set x y\n  return ok\nend\n", "requires edit")
        reject(path, "proc f(edit x?:word) ok x err -\n  set x 7\n  return ok\nend\n",
               "edit input 'x' must be live")
        for source, args in ((READ_METHOD, ["17", "25"]), (GENERIC_READ, ["2", "20"])):
            path.write_text(source)
            actual = subprocess.check_output([VIVE, "run", path, "main", *args], text=True)
            assert json.loads(actual) == {"status": "ok", "result": 42}, actual
        reject(path, GENERIC_READ.replace("read x y:T", "x y:T"), "requires a verified read-only scalar")
        reject(path, READ_METHOD.replace("tag:word read x", "tag:word x"), "requires stronger access")
        reject(path, READ_METHOD.replace("add out tag x", "set x tag\n  add out tag x"), "requires edit")
        path.write_text(REPEATED_INPUT)
        actual = subprocess.check_output([VIVE, "run", path, "keep", "42"], text=True)
        assert json.loads(actual) == {"status": "ok", "result": 42}, actual
        path.write_text(BORROW)
        subprocess.run([VIVE, "check", path], capture_output=True, check=True)
        reject(path, BORROW.replace("@left err", "@right err"), "wrong loan origin")
        reject(path, BORROW.replace("@left err", "@left@right err"), "expected one borrow-source annotation")
    print("Core source forms: additive multi-result exits, clean refusal, invalid names and missing initialization passed")


if __name__ == "__main__":
    main()
