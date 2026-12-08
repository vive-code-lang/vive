-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Operands
import Vive.Core.Native.LaneAccess
import Vive.C.Word

namespace Vive.Core.Native.PrefixLanes

open Loops.Lanes

/-- Return the lanes per vector and the vectors per backedge. Grouping
    32-bit cells shares the loop test while each bitwise vector commits
    its carry and stores before the next load. -/
def grouping (plan : Plan p) (scan : StoredPrefix) : Nat × Nat :=
  let n := if scan.output matches .bitwise _ then plan.naturalBatch else plan.groupWidth
  (n, if scan.src.layout == .u32le then 4 else 1)

private def scanWord (arg : Arg → String) (v : Value) : Option String := do
  let x ← match v with
    | .term i => pure s!"lv{i}"
    | .literal n => do
      guard (n.toNat < UInt32.size)
      pure s!"UINT32_C({n.toNat})"
    | .input i => pure s!"((uint32_t)({arg (.reg i)}))"
  if v matches .term _ then return x
  return "((V){0} + " ++ x ++ ")"

private def complement (cmp : Cmp) (a b : String) :=
  match cmp with
  | .eq => a ++ " != " ++ b
  | .lt => C.compare .le b a
  | .le => C.compare .lt b a

private def scanExpr? (arg : Arg → String) (t : Term) : Option String := do
  let use := scanWord arg
  match t with
  | .binary .shl l r => return s!"({← use l} << {← use r})"
  | .binary .shr l r => return s!"({← use l} >> {← use r})"
  | .binary op l r =>
    return "(" ++ C.binary op (← use l) (← use r) ++ ")"
  | .select t l r =>
    let take := if t.takeTrue then l else r
    let skip := if t.takeTrue then r else l
    let x ← use take
    let y ← use skip
    let a ← use t.left
    let b ← use t.right
    let c := C.compare t.cmp a b
    let other := complement t.cmp a b
    -- The vector comparison already supplies all the bits on that arm.
    if take == .literal 0 then return s!"((V)({other}) & {y})"
    if skip == .literal 0 then return s!"((V)({c}) & {x})"
    if take == .literal 0xffffffff then return s!"((V)({c}) | {y})"
    if skip == .literal 0xffffffff then return s!"((V)({other}) | {x})"
    return s!"({y} ^ ((V)({c}) & ({x} ^ {y})))"
  | _ => none

private def shuffle (n : Nat) (x : String) (indices : Nat → Nat) (other := x) : String :=
  let lanes := String.intercalate "," ((List.range n).map (fun j => toString (indices j)))
  s!"__builtin_shufflevector({x},{other},{lanes})"

/-- Prefixes within a vector are independent of the carry from the preceding
    group. Saturating subtraction repeats the first lane where a shuffle
    would go past the boundary, which is valid for an idempotent operation. -/
private def vector? (plan : Plan p) (arg : Arg → String) (place : Nat → String)
    (scan : StoredPrefix) (stored : Value) (used : Array Bool) (guards : List String) : Option (Array String) := do
  let (n,tiles) := grouping plan scan
  let rounds := Nat.log2 n
  guard (n == 2^rounds)
  let count := n * tiles
  let r := scan.update
  let cmp := if r.op == .greatest then ">" else "<"
  let join := fun (y : String) => "        { const V y = " ++ y ++ s!"; x = y ^ ((V)(x {cmp} y) & (x ^ y));" ++ " }"
  let last := fun x => shuffle n x (fun _ => n-1)
  let address := fun (s : Span) =>
    let offset := if s.descending then s!"((tile + 1) * {n} - 1)" else s!"(tile * {n})"
    s!"{place s.view}.data + {s.indexExpr arg (some offset)}"
  let each := s!"for (unsigned tile = 0; tile < {tiles}; ++tile)"
  let mut load := #[]
  let mut suffix := #[]
  let seed ← scanWord arg (.input r.slot)
  let key ← scanWord arg r.value
  let result ← scanWord arg stored
  for (node,i) in plan.body.terms.toList.zipIdx do
    unless used[i]! do continue
    if let .read span := node then
      load := load ++ #[s!"        V lv{i};",s!"        (memcpy)(&lv{i}, {address span}, sizeof(V));"]
      if span.descending then
        let positions := shuffle n s!"lv{i}" (fun j => n - 1 - j)
        load := load.push s!"        lv{i} = {positions};"
    else if i == scan.site then
      suffix := suffix.push s!"        const V lv{i} = x;"
    else
      let rhs ← scanExpr? arg node
      let line := s!"        const V lv{i} = {rhs};"
      if i < scan.site then load := load.push line else suffix := suffix.push line
  -- Mapping the carry once makes a run of unchanged keys just a broadcast.
  let test := String.intercalate " && " (s!"lane_count >= {count}" :: guards)
  let dst := address scan.dst
  let mut network := #[]
  for i in [:rounds] do
    let stride := 2^i
    network := network.push (join (shuffle n "x" (· - stride)))
  let mut lines := #[s!"  if ({test})" ++ " {",s!"    typedef uint32_t V __attribute__((vector_size({4*n})));",
    s!"    V prev = {seed}, prior;", "    { const V x = prev;"] ++ suffix ++ #[s!"      prior = {result};", "    }",
    "    do {",s!"      V keys[{tiles}];","      V raised = {0}, zero = {0};", "      " ++ each ++ " {"] ++ load ++
    #[s!"        keys[tile] = {key};",s!"        raised |= (V)({key} {cmp} prev);", "      }",
    "      if (!(memcmp)(&raised, &zero, sizeof(V))) {",
    s!"        {each} (memcpy)({dst}, &prior, sizeof(V));",
    "      } else " ++ each ++ " {", "        V x = keys[tile];"] ++ network ++ #[join "prev"] ++ suffix ++
    #[s!"        const V output = {result};",s!"        (memcpy)({dst}, &output, sizeof(V));",
      s!"        prev = {last "x"};",s!"        prior = {last "output"};", "      }"]
  for i in plan.cursors do lines := lines.push s!"      {place i} += {count};"
  return lines ++ #[s!"      lane_count -= {count};","    } while (lane_count >= " ++ toString count ++ ");",
    s!"    {place r.slot} = prev[0];","  }"]

/-- A vector scans adjacent prefixes, and its last cell seeds the
    next vector. Narrow AND uses complemented OR with zero padding.
    Word shuffles use a neutral vector. Four tiles amortize the backedge. -/
private def bitwise? (e : Emitter) (plan : Plan e.proc) (scan : StoredPrefix)
    (mask : Value) (arg : Arg → String) (place : Nat → String) : Option (Array String) := do
  let (n,tiles) := grouping plan scan
  let bits := scan.src.layout.bytes * 8
  let cell := s!"uint{bits}_t"
  let address := fun (s : Span) => s!"{place s.view}.data + {s.indexExpr arg}"
  let value : Value → String
    | .literal n => arg (.lit n)
    | .input i => s!"((uint64_t)({arg (.reg i)}))"
    | .term i => s!"flip{i}"
  let used := plan.body.liveTerms [mask]
  let mut lines := #[]
  for i in [:used.size] do
    unless used[i]! do continue
    let .binary op a b := plan.body.terms[i]! | none
    lines := lines.push s!"  const uint64_t flip{i} = {C.binary op (value a) (value b)};"
  let state := place scan.update.slot
  let fits := fun (x : String) => s!"{x} <= UINT{bits}_MAX"
  let andOp := scan.update.op == .band
  let invert := andOp && bits < 32
  let ones := andOp && !invert
  let seed := if andOp then [] else [fits state]
  let apart := (plan.withBatch n).cSeparationTests "lane_count" place arg e.admittedByteLoans
  let count := tiles * n
  let test := String.intercalate " && " ([s!"lane_count >= {count}",fits (value mask)] ++ seed ++ apart)
  let complement := fun (x : String) => if invert then s!"({cell})~({x})" else s!"({cell})({x})"
  let merge := if ones then "&=" else if scan.update.op == .xor then "^=" else "|="
  let pad := if ones then "~zero" else "zero"
  let output := complement (value mask)
  lines := lines ++ #[s!"  if ({test}) " ++ "{",
    s!"    typedef {cell} V __attribute__((vector_size({n * scan.src.layout.bytes})));", "    const V zero = {0};",
    s!"    V prev = zero + {complement state};", s!"    const V flip = zero + {output};",
    "    do {"]
  let mut tile := #["      V x;", s!"      (memcpy)(&x, {address scan.src}, sizeof(V));"]
  if invert then tile := tile.push "      x = ~x;"
  for j in [:Nat.log2 n] do
    let stride := 2^j
    let shifted := shuffle n "x" (fun k => if k < stride then n else k - stride) pad
    tile := tile.push s!"      x {merge} {shifted};"
  tile := tile ++ #[s!"      x {merge} prev;",
    "      const V out = x ^ flip;", s!"      (memcpy)({address scan.dst}, &out, sizeof(V));",
    s!"      prev = {shuffle n "x" (fun _ => n-1)};"]
  for i in plan.cursors do tile := tile.push s!"      {place i} += {n};"
  if tiles == 1 then lines := lines ++ tile
  else
    lines := lines.push (s!"      for (unsigned tile = 0; tile < {tiles}; ++tile) " ++ "{")
    lines := lines ++ tile.map ("  " ++ ·) ++ #["      }"]
  return lines ++ #[s!"      lane_count -= {count};","    } while (lane_count >= " ++ toString count ++ ");",
    s!"    {state} = {complement "prev[0]"};","  }"]

private def extrema? (e : Emitter) (plan : Plan e.proc) (scan : StoredPrefix)
    (result : Value) (arg : Arg → String) (place : Nat → String) : Option (Array String) := do
  let mut guards := []
  if (plan.disjoint? e.admittedByteLoans scan.src.view scan.dst.view).isNone then
    let a := place scan.src.view
    let b := place scan.dst.view
    guards := [s!"!vv_byte_ranges_overlap({a}.data, {a}.len, {b}.data, {b}.len)"]
  let mut inputs := [scan.update.slot]
  for t in plan.body.tests do
    if let .input j := t.left then inputs := j :: inputs
  let used := plan.termsFor plan.body.tests
  for i in [:used.size] do
    if used[i]! then
      for v in plan.body.terms[i]!.operands do
        if let .input j := v then inputs := j :: inputs
  for i in inputs.eraseDups do guards := s!"{arg (.reg i)} <= UINT32_MAX" :: guards
  vector? plan arg place scan result used guards

def render? (e : Emitter) (plan : Plan e.proc) (scan : StoredPrefix)
    (arg : Arg → String) (place : Nat → String) : Option (Array String) := do
  let condition := "#if !defined(VV_LANES_PORTABLE) && VV_HAS_BUILTIN(__builtin_shufflevector)"
  let endian := if scan.src.layout == .u8 then "" else
    " && defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__"
  let body ← match scan.output with
    | .bitwise mask => bitwise? e plan scan mask arg place
    | .extrema result => extrema? e plan scan result arg place
  return #[condition ++ endian] ++ body ++ #["#endif"]

end Vive.Core.Native.PrefixLanes
