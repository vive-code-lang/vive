"""Native calls, defaults and result publication."""
import ctypes as c
import os
import unittest

from caller import BYTE, Caller, NATIVE, SOURCE, VIVE, WORD, observe


class NativeCalls(Caller):
    def test_wide_call(self):
        names = " ".join(f"x{i}" for i in range(128))
        args = ", ".join("seed" if i % 2 else str(i) for i in range(128))
        fn = self.export(f"""places: word
arithmetic wrapping
signature Row val {names}
fn pick(edit seen, part:bytes, ..r:Row) -> value
  seen += 1
  guard r.x1 != 0
  return r.x127 + part[0] + r.x2
pub fn caller(data:bytes, seed) -> seen value old
  seen = 0
  on fail return seen, 77, seed
  if try invoke pick(edit seen, data[seed,1], {args}, item)
    return seen, item, seed
  return seen, 99, seed
""", [BYTE, WORD, WORD])
        data = (c.c_uint8 * 2)(5, 6)
        assert observe(fn, data, 2, 1) == (1, 9, 1)
        assert observe(fn, data, 2, 0) == (1, 99, 0)
        assert observe(fn, data, 2, 2) == (0, 77, 2)

    def test_default_results(self):
        fn = self.export("""places: word
fn next(x):word
  guard x != 0
  return x +% 1
fn full(x) -> key, note width => 0, x, 8
codes Packet
  Header=5
fn decode(x) -> value:word delta:i8=-2 ! offset:word reason:u8[Packet::Header + 1]
  if x == 0 fail 5, ..0
  return x
pub fn caller(mode x) -> key, note width=13
  if mode == 0 return next(x)?
  if mode == 1 return full(x)?
  if mode == 2 return x, ..0
  if mode == 3
    key = x
    note = 6
    width = 7
    return
  if mode == 5
    if try invoke decode(x, value, delta, offset, reason)
      return value, delta.bits & 255, 0
    return offset, reason.len, 1
  if mode == 6 return x, 6
  fail
""", [WORD, WORD])
        assert observe(fn, 0, 4) == (5, 13, 13)
        assert observe(fn, 1, 4) == (0, 4, 8)
        assert observe(fn, 2, 4) == (4, 0, 0)
        assert observe(fn, 3, 4) == (4, 6, 7)
        assert observe(fn, 5, 4) == (4, 254, 0)
        assert observe(fn, 5, 0) == (5, 6, 1)
        assert observe(fn, 6, 4) == (4, 6, 13)
        for mode, x in [(0, 0), (4, 4)]:
            outputs = [WORD(v) for v in (23, 45, 67)]
            assert not fn(mode, x, *(c.byref(v) for v in outputs))
            assert [v.value for v in outputs] == [23, 45, 67]

        for results, values, error in [
            ("x y, z=3", "1", "expected 3 return values"),
            ("x, y:f32=-0", "1", "integer result in range"),
            ("x, y:i8=128", "1, 0", "integer result in range"),
        ]:
            src = self.work / "bad.vive"
            src.write_text(f"places: word\npub fn caller(tag) -> {results}\n  return {values}\n")
            self.assert_rejected([NATIVE, "export", src, "caller", "vive_bad"], error)

    def test_protected_forwarding(self):
        source = """places: word
fragment Plain place left raw
  left = raw
fragment Protected place right {value}
  right = {value}
fragment Echo v place seen
  seen = word(v)
fragment Pair place left raw place right local {value}
  {value} := 17
  expand Plain ..
  expand Protected(..)
pub fn caller(raw) -> first second third
  let seen:word
  expand Pair(first, .., second)
  expand Echo((raw in 0..5), seen)
  return first, second, seen
"""
        explicit = source.replace("expand Plain ..", "expand Plain left raw").replace(
            "expand Protected(..)", "expand Protected(right, {value})")
        joined = source.replace("Protected(..)", "Protected(\n    ..)")
        for text in (source, explicit, joined):
            fn = self.export(text, [WORD])
            assert observe(fn, 3) == (3, 17, 1)
            assert observe(fn, 5) == (5, 17, 0)

        site = self.work / "missing.vive"
        site.write_text("""fragment Set(place result, value)
  result = value
pub fn caller() -> result:word
  expand Set(
    ..
  )
""")
        self.assert_rejected([NATIVE, "export", site, "caller", "vive_caller"],
                             f"{site}:5:5:", "unknown place 'value'")

    def test_result_lifetimes(self):
        fn = self.export("""places: word
record Item value:word
type Result = Item
fn fetch(x) -> item:Item ! item
  item = Item(x +% 1)
  guard x != 0
pub fn caller(x) -> a b c
  on fail goto failed
  value:Result := fetch(x)?
  a = value.value
  seen := 0
  again:
  drop value
  value = fetch(x -% seen)?
  seen = seen +% 1
  if seen < 3 goto again
  b = value.value
  drop value
  return a, b, 1
  failed:
  a = value.value
  drop value
  return a, 0, 0
""", [WORD])
        assert observe(fn, 0) == (1, 0, 0)
        assert observe(fn, 1) == (1, 0, 0)
        assert observe(fn, 7) == (8, 6, 1)

    def test_variant_retry(self):
        fn = self.export("""places: word
variant Parcel = Empty | Loaded payload:owner attempts:word
record Delivery zone:word parcel:Parcel

fn retire(take box:Delivery) ! box
  with move box
    with move box.parcel as Empty()?
      return

fn deliver(edit box:Delivery)
  with edit box.parcel as Loaded(..)?
    attempts += 1
    guard attempts == 2

pub fn caller(x) -> value count zone
  let data:owner
  owner.from data x ?
  box := Delivery(7, Loaded(move data, 0))
  if try invoke retire(move box)
    fail
  on fail drop(box)
  if try invoke deliver(edit box)
    drop(box)
    fail
  deliver(edit box)?
  with move box
    with move box.parcel as Loaded(item, n)?
      owner.load value item 0 ?
      drop(item)
      return value, n, box.zone
""", [WORD])
        assert observe(fn, 41) == (41, 2, 7)

    def test_imported_input_type(self):
        # The defining file gives its spliced input a checked byte range.
        (self.work / "next_byte.vive").write_text("""places: u8
signature Input n
pub fn advance(..Input) -> out:word => word(n + 1)
""")
        fn = self.export("""import "next_byte.vive" (advance)
places: word
signature Input n
pub fn caller(..Input) -> a b c
  value := advance(u8(n))?
  return value, n, 1
""", [WORD])
        assert observe(fn, 254) == (255, 254, 1)
        assert not fn(255, *(c.byref(WORD()) for _ in range(3)))

    def test_tuple_binding(self):
        fn = self.export("""places: word
fn swap_widths(a:u16, b:u32) -> first:u32, second:u16
  return b, a

pub fn caller(n) -> a b c
  x, y := u16(n), u32(n +% 1)
  let combined:word
  if n != 0
    x y := u16(word(y)), u32(word(x))
    first second := swap_widths(x,y)?
    combined = word(first) * 10 + word(second)
  else
    combined = 0
  return combined, word(x), word(y)
""", [WORD])
        assert observe(fn, 7) == (78, 7, 8)
        assert observe(fn, 0) == (0, 0, 1)

    def test_initializer_scope(self):
        fn = self.export("""places: word
fn tick(edit x) -> v
  x += 1
  return x + 3

pub fn caller(val x) -> a b c
  outer, inner := 0, 0
  if x != 0
    x:word := tick(edit x)?
    if x != 0
      goto next
      next:
      x := x + 2
      inner = x
    outer = x
  return outer, inner, x
""", [WORD])
        assert observe(fn, 7) == (11, 13, 8)
        assert observe(fn, 0) == (0, 0, 0)

    def test_qualified_namespace(self):
        (self.work / "numbers.vive").write_text("""places: word
fn step(x) -> out => x +% 20
namespace lane
  fn step(x) -> out => x +% 2
  pub fn advance(x) -> out => lane_step(x)?
  pub fn total(step) -> out => advance(step)? +% step
pub fn ordinary(x) -> out => step(x)?
""")
        fn = self.export("""import "numbers.vive" (lane_advance, ordinary, lane_total)
places: word
pub fn caller(x) -> named regular total
  return lane_advance(x)?, ordinary(x)?, lane_total(x)?
""", [WORD])
        assert observe(fn, 3) == (5, 23, 8)

    def test_nested_namespace_defaults(self):
        fn = self.export("""places: word
namespace lane
  places: u8
  arithmetic wrapping
  fn step(x) -> y => x + 1
  namespace strict
    arithmetic checked
    fn step(x) -> y
      on fail return 99
      return x + 1
  fn again(x) -> y => lane_step(x)? - 1
fn step(x) -> y => x + 1
pub fn caller(n:u8) -> a b c
  return word(lane_again(n)?), word(lane_strict_step(n)?), step(word(n))?
""", [c.c_uint8])
        assert observe(fn, 255) == (255, 99, 256)
        self.check_framed()

    def test_generated_namespace(self):
        fn = self.export("""places: word
family Counter group
  namespace group
    arithmetic wrapping
    places: u8
    fn next(n) -> y => n + 1
namespace one
  instantiate Counter tiny
  fn next(n) -> y => n + 1
namespace
  arithmetic wrapping
  places: u8
  fn previous(n) -> y => n - 1
pub fn caller() -> a b c
  return word(one_tiny_next(255)?), one_next(255)?, word(previous(0)?)
""", [])
        assert observe(fn) == (0, 256, 255)
        self.check_framed()

    def test_inherited_place_roles(self):
        fn = self.export("""places: word
places y:u16
signature edit: x:word
namespace lane
  signature: x y:u8
  fn next(x):u16
    let y
    y = u16(x) + 1
    return y
fn update(x) -> y
  x += 1
  return 65535
pub fn caller(seed:u8) -> a b c
  n := 256
  result := update(edit n)?
  return word(lane_next(seed)?), n, word(result +% 1)
""", [c.c_uint8])
        assert observe(fn, 255) == (256, 257, 0)
        self.check_framed()

    def test_signature_scope(self):
        fn = self.export("""places: word
signature edit: x:word
namespace
  places: u8
  signature: x:u8
  signature Byte x
  signature Step x -> y
pub signature Visible ..Byte
fn visible(..Visible):word => word(x +% 1)
fn wide:Byte -> z
  let work
  work = word(x) + 1
  return work
fn step:Step => x +% 1
pub fn caller(x:u8) -> a b c
  return visible(x)?, wide(x)?, word(step(x)?)
""", [c.c_uint8])
        assert observe(fn, 255) == (0, 256, 0)
        self.check_framed()

    def test_invalid_namespace_settings(self):
        for rows, error in [
            ("places: u8\nplaces: word", "duplicate places default"),
            ("arithmetic wrapping\narithmetic trap", "duplicate arithmetic policy"),
            ("end namespace\npub signature Byte(x:u8):u8", "dedent to end a namespace"),
        ]:
            self.source.write_text(rows + "\nfn value():word => 1\n")
            self.assert_rejected([VIVE, "check", self.source], error)

    def test_chained_assignment(self):
        fn = self.export("""places: word
fn step(edit calls, x) -> next ! next
  calls +%= 1
  next = 51
  guard x < 8
  return x +% calls
pub fn caller(x) -> left right calls
  left, right, calls = 41, 42, 0
  let lo hi:word
  on fail goto done
  if x == 0
    lo = hi = 3
  else
    lo = hi = x
  right = left = step(edit calls, lo)?
  done:
""", [WORD])
        for x, expected in [(0, (4, 4, 1)), (5, (6, 6, 1)), (8, (41, 42, 1))]:
            assert observe(fn, x) == expected

    def test_generic_pair(self):
        fn = self.export("""places: word
fn pair<A,B>(val x) -> a b => x, x
pub fn caller(val input) -> first second less
  let x y:word
  if input != 0
    x, y = input, 1
  else
    x, y = 2, 3
  first, second = pair<word,word>(input)?
  less, second = x<y, x
  first = y
""", [WORD])
        for n, expected in [(0, (3, 2, 1)), (1, (1, 1, 0)), (7, (1, 7, 0))]:
            assert observe(fn, n) == expected

    def test_box_exits(self):
        fn = self.export("""places: word
record Box<T> payload:T
fn open_box<T>(take box:Box<T>, x) -> result:T, next ! result
  unpack(box, result)
  guard x < 8
  next = x +% 1
fn split(x) -> low high
  return x & 255, x >> 8
pub fn caller(val x) -> a b ok
  let box:Box<word>
  payload := x ^ 255
  pack(box, payload)
  invoke split(x, _, _)?
  on fail goto refused
  invoke open_box<word>(move box, x, resident, step)?
  return resident, step, 1
  refused:
  return resident, 0, 0
""", [WORD])
        for x in (0, 7, 8, 2**64-1):
            assert observe(fn, x) == (x ^ 255, x + 1 if x < 8 else 0, int(x < 8))

    def test_success_and_refusal(self):
        for callee in ("observe", "observe_choice"):
            fn = self.export(f"""import "{os.path.relpath(SOURCE, self.work)}" ({callee})
pub fn caller(x:word) -> a b accepted:word
  if try invoke {callee}(x, a, b) return a, b, 1
  return a, b, 0
""", [WORD])
            for x in (0, 7, 8, 15, 2**64-1):
                assert observe(fn, x) == (x, (x+1) % 2**64, x<8)

    def test_recover_owned(self):
        fn = self.export(f"""import "{os.path.relpath(SOURCE, self.work)}" (recover_owned, observe_exchange)
pub fn caller(x:word) -> value unused accepted:word
  return recover_owned(x)?, observe_exchange(x)?, 1
""", [WORD])
        for x in (0, 2, 3):
            assert observe(fn, x) == (((x+1) << 4) | (3 if x<3 else 7), 30+x, 1)

    def test_cycle_words(self):
        fn = self.export(f"""import "{os.path.relpath(SOURCE, self.work)}" (cycle_words)
pub fn caller(x:word) -> a b accepted:word
  a, b = cycle_words(x)?
  return a, b, 1
""", [WORD])
        assert observe(fn, 17) == (3, 17, 1)


if __name__ == "__main__":
    unittest.main()
