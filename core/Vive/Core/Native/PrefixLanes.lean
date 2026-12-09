-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Operands
import Vive.Core.Native.LaneAccess
import Vive.C.Word

namespace Vive.Core.Native.PrefixLanes

open Loops.Lanes

private def singleCell (scan : StoredPrefix) : Bool :=
  (scan.src.layout.bytes >= 4 && scan.op == .mul) ||
  (scan.src.layout == .u64le && (scan.op matches .least | .greatest))

/-- Return the lanes per vector and the vectors per backedge. Grouping
    larger cells shares the loop test while each vector commits
    its carry and stores before the next load. -/
def grouping (plan : Plan p) (scan : StoredPrefix) : Nat × Nat :=
  let n := if scan.output matches .extrema .. then plan.groupWidth else plan.naturalBatch
  if singleCell scan then (1,n*4)
  else (n, if scan.src.layout.bytes >= 4 then 4 else 1)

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

private def scanExpr? (use : Value → Option String) (t : Term) (ones : UInt64 := 0xffffffff) : Option String := do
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
    if take == .literal ones then return s!"((V)({c}) | {y})"
    if skip == .literal ones then return s!"((V)({other}) | {x})"
    return s!"({y} ^ ((V)({c}) & ({x} ^ {y})))"
  | _ => none

private def shuffle (n : Nat) (x : String) (indices : Nat → Nat) (other := x) : String :=
  let lanes := String.intercalate "," ((List.range n).map (fun j => toString (indices j)))
  s!"__builtin_shufflevector({x},{other},{lanes})"

/-- Prefixes within a vector are independent of the carry from the preceding
    group. Saturating subtraction repeats the first lane where a shuffle
    would go past the boundary, which is valid for an idempotent operation. -/
private def vector? (plan : Plan p) (arg : Arg → String) (place : Nat → String)
    (scan : StoredPrefix) (largest : Bool) (input stored : Value) (used : Array Bool) (guards : List String) : Option (Array String) := do
  let (n,tiles) := grouping plan scan
  let rounds := Nat.log2 n
  guard (n == 2^rounds)
  let count := n * tiles
  let cmp := if largest then ">" else "<"
  let join := fun (y : String) => "        { const V y = " ++ y ++ s!"; x = y ^ ((V)(x {cmp} y) & (x ^ y));" ++ " }"
  let last := fun x => shuffle n x (fun _ => n-1)
  let address := fun (s : Span) =>
    let offset := if s.descending then s!"((tile + 1) * {n} - 1)" else s!"(tile * {n})"
    s!"{place s.view}.data + {s.indexExpr arg (some offset)}"
  let each := s!"for (unsigned tile = 0; tile < {tiles}; ++tile)"
  let mut load := #[]
  let mut suffix := #[]
  let seed ← scanWord arg (.input scan.slot)
  let key ← scanWord arg input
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
      let rhs ← scanExpr? (scanWord arg) node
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
    s!"    {place scan.slot} = prev[0];","  }"]

/-- The packed publication substitutes the prefix for its masked
    key. Products, sums and bitwise operations commute with narrowing. -/
private def lowResult? (body : Body) (site : Nat) (stored : Value) (cell key : String)
    (arg : Arg → String) : Option (Array String × String) := do
  let value : Value → String
    | .term i => if i == site then key else s!"lv{i}"
    | .literal n => s!"(zero + ({cell}){arg (.lit n)})"
    | .input i => s!"(zero + ({cell})({arg (.reg i)}))"
  let used := body.liveTerms [stored] false (some site)
  let mut lines := #[]
  for i in [:used.size] do
    if i == site || !used[i]! then continue
    let rhs ← match body.terms[i]! with
      | .binary op a b => some (C.binary op (value a) (value b))
      | .select t a b => do
        let word : Value → Option String
          | .literal n => some (arg (.lit n))
          | .input i => some (arg (.reg i))
          | _ => none
        let test := C.compare t.cmp (← word t.left) (← word t.right)
        let yes := value (if t.takeTrue then a else b)
        let no := value (if t.takeTrue then b else a)
        pure s!"({test}) ? {yes} : {no}"
      | _ => none
    lines := lines.push s!"      const V lv{i} = {rhs};"
  return (lines,value stored)

private def coefficient? (plan : Plan p) (mask : Value) (arg : Arg → String) : Option (Array String × String) := do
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
  return (lines,value mask)

private def cellType (scan : StoredPrefix) := s!"uint{scan.src.layout.bytes * 8}_t"

/-- Each cell's bit for incoming zero and its sensitivity to the previous
    bit are enough to compose two adjacent intervals. When ordinal zero
    initializes a full cell, also evaluate its successor from that cell. -/
private def predicate? (plan : Plan p) (scan : StoredPrefix) (rule : Value) (first : Bool)
    (arg : Arg → String) (place : Nat → String) : Option (Array String) := do
  let cell := cellType scan
  let used := plan.body.liveTerms [rule] false
  let step := fun (seed name indent : String) => do
    let value : Value → Option String
      | .term i => some s!"lv{i}"
      | .literal n => some s!"(zero + ({cell}){arg (.lit n)})"
      | .input i => some (if i == scan.slot then seed else s!"(zero + ({cell})({arg (.reg i)}))")
    let mut lines := #[indent ++ "{"]
    for i in [:used.size] do
      unless used[i]! do continue
      let t := plan.body.terms[i]!
      let x ← match t with
        | .read _ => some "x"
        | _ => scanExpr? value t scan.src.layout.maxValue
      lines := lines.push s!"{indent}  const V lv{i} = {x};"
    return lines ++ #[s!"{indent}  {name} = {← value rule};", indent ++ "}"]
  let mut lines := #["      V g, p;"] ++ (← step "zero" "g" "      ") ++
    (← step "(zero + 1)" "p" "      ") ++ #["      p = -(p ^ g);"]
  if first then
    lines := lines ++ #[s!"      if (!{place plan.counter}) " ++ "{","        V second;"] ++
      (← step "(zero + x[0])" "second" "        ") ++
      #["        g[0] = x[0];","        g[1] = second[1];","        p[0] = p[1] = 0;","      }"]
  return lines.push "      x = g;"

private structure Publication where
  prelude : Array String := #[]
  guards : List String := []
  setup : Array String := #[]
  input : Array String := #[]
  suffix : Array String := #[]
  output : String
  carry : String

private def unit (op : Combine) : String :=
  match op with
  | .band | .least => "~zero"
  | .mul => "(zero + 1)"
  | _ => "zero"

/-- The network runs in the encoded key space. Convert to the original
    value before publishing and before returning the final carry. -/
private def publication? (plan : Plan p) (scan : StoredPrefix) (invert : Bool)
    (combine : Combine) (arg : Arg → String) (place : Nat → String) (source : String) :
    Option Publication := do
  let cell := cellType scan
  let fits := fun (x : String) => s!"{x} <= UINT{scan.src.layout.bytes * 8}_MAX"
  let state := place scan.slot
  let complement := fun (x : String) => if invert then s!"({cell})~({x})" else s!"({cell})({x})"
  let scalar := singleCell scan
  let carry := fun (v : String) => if scalar then v else v ++ "[0]"
  let seed := s!"    V prev = zero + {complement state};"
  let mut pub : Publication := {setup := #[seed], output := "x", carry := complement (carry "prev")}
  if invert then pub := {pub with input := #["      x = ~x;"]}
  match scan.output with
  | .extrema .. => none
  | .bitwise mask =>
    let (prelude,mask) ← coefficient? plan mask arg
    let guards := if scan.op == .band then [fits mask] else [fits mask,fits state]
    return {pub with
      prelude, guards
      output := "x ^ flip"
      setup := pub.setup.push s!"    const V flip = zero + {complement mask};"}
  | .modular input stored first =>
    -- Seed an invertible transition one step before the raw first cell.
    -- The same fixed operand now applies to every lane of every vector.
    let prior? := match input with
      | .negated => some "(first + first)"
      | .constant x =>
        match combine with
        | .add => some s!"(first - {arg (.lit x)})"
        | .xor => some s!"(first ^ {arg (.lit x)})"
        | _ => none
      | _ => none
    let mut key := if invert then "(~x)" else "x"
    match input with
    | .direct => pure ()
    | .constant v =>
      let val := arg (.lit (if invert then ~~~v else v))
      let assign := s!"      x = zero + ({cell}){val};"
      let head := carry "x"
      let lines := if first && prior?.isNone then
        #[s!"      {cell} start = {head};", assign, s!"      if (!{place plan.counter}) {head} = start;"]
        else #[assign]
      pub := {pub with input := pub.input ++ lines}
    | .predicate rule =>
      let valid := if first then s!"(!{place plan.counter} || {state} <= 1)" else s!"{state} <= 1"
      let input ← predicate? plan scan rule first arg place
      pub := {pub with input,guards := [valid]}
    | .negated => pub := {pub with input := #["      x = -x;"]}
    | .biased bias =>
      let (prelude,bias) ← coefficient? plan bias arg
      pub := {pub with
        prelude
        guards := [fits state,fits bias]
        input := #["      x ^= bias;"]
        setup := pub.setup ++ #[s!"    const V bias = zero + ({cell}){bias};","    prev ^= bias;"],
        carry := carry "prev" ++ " ^ " ++ carry "bias"}
      key := "(x ^ bias)"
    if first && !(input matches .predicate _) then
      let atZero := s!"    if (!{place plan.counter}) "
      let init := if let some prior := prior? then
        #[atZero ++ "{",s!"      {cell} first;",
          s!"      (memcpy)(&first, {source}, sizeof(first));",
          s!"      prev = zero + ({cell}){prior};","    }"]
        else #[atZero ++ s!"prev = {unit combine};"]
      pub := {pub with setup := pub.setup ++ init}
    let (suffix,output) ← lowResult? plan.body scan.site stored cell key arg
    return {pub with suffix,output}

private def merge (op : Combine) (y : String) : String :=
  let cmp := fun (test : String) => "      { const V y = " ++ y ++ s!"; x = y ^ ((V)(x {test} y) & (x ^ y));" ++ " }"
  op.apply (fun bin => s!"      x = {C.binary bin "x" y};") (cmp "<") (cmp ">")

/-- Shuffle adjacent cells and join the previous tile's last prefix.
    Narrow AND uses complemented OR with zero padding. -/
private def packed? (e : Emitter) (plan : Plan e.proc) (scan : StoredPrefix)
    (arg : Arg → String) (place : Nat → String) : Option (Array String) := do
  let (n,tiles) := grouping plan scan
  let single := singleCell scan
  let count := n * tiles
  let invert := scan.op == .band && scan.src.layout.bytes < 4
  let combine := if invert then Combine.bor else scan.op
  let address := fun (s : Span) => s!"{place s.view}.data + {s.indexExpr arg}"
  let pub ← publication? plan scan invert combine arg place (address scan.src)
  let apart := (plan.withBatch n).cSeparationTests "lane_count" place arg e.admittedByteLoans
  let test := String.intercalate " && " ([s!"lane_count >= {count}"] ++ pub.guards ++ apart)
  let attr := if single then "" else s!" __attribute__((vector_size({n * scan.src.layout.bytes})))"
  let last := if single then "x" else shuffle n "x" (fun _ => n-1)
  let carry := pub.carry
  let mut lines := pub.prelude ++ #[s!"  if ({test}) " ++ "{",
    s!"    typedef {cellType scan} V{attr};",
    "    const V zero = {0};"] ++ pub.setup ++ #["    do {"]
  let mut tile := #["      V x;"]
  unless (scan.output matches .modular (.constant _) ..) && (combine == .xor || combine == .add) do
    tile := tile.push s!"      (memcpy)(&x, {address scan.src}, sizeof(V));"
  tile := tile ++ pub.input
  let truth := scan.output matches .modular (.predicate _) ..
  let join := fun x =>
    if truth then s!"      x ^= p & {x};"
    else if single && (combine matches .least) then s!"      x = x < {x} ? x : {x};"
    else if single && (combine matches .greatest) then s!"      x = x > {x} ? x : {x};"
    else merge combine x
  for j in [:Nat.log2 n] do
    let stride := 2^j
    let index := fun k => if k < stride then n else k - stride
    let shifted := shuffle n "x" index (unit combine)
    tile := tile.push (join shifted)
    if truth then tile := tile.push s!"      p &= {shuffle n "p" index "~zero"};"
  tile := tile ++ #[join "prev"] ++ pub.suffix ++ #[s!"      const V out = {pub.output};",
    s!"      (memcpy)({address scan.dst}, &out, sizeof(V));"]
  -- An even number of identical XOR steps restores the incoming carry.
  unless combine == .xor && n % 2 == 0 && (scan.output matches .modular (.constant _) ..) do
    tile := tile.push s!"      prev = {last};"
  for i in plan.cursors do tile := tile.push s!"      {place i} += {n};"
  if tiles == 1 then lines := lines ++ tile
  else
    lines := lines.push (s!"      for (unsigned tile = 0; tile < {tiles}; ++tile) " ++ "{")
    lines := lines ++ tile.map ("  " ++ ·) ++ #["      }"]
  return lines ++ #[s!"      lane_count -= {count};","    } while (lane_count >= " ++ toString count ++ ");",
    s!"    {place scan.slot} = {carry};","  }"]

private def extrema? (e : Emitter) (plan : Plan e.proc) (scan : StoredPrefix)
    (largest : Bool) (input result : Value) (arg : Arg → String) (place : Nat → String) : Option (Array String) := do
  let mut guards := []
  if (plan.disjoint? e.admittedByteLoans scan.src.view scan.dst.view).isNone then
    let a := place scan.src.view
    let b := place scan.dst.view
    guards := [s!"!vv_byte_ranges_overlap({a}.data, {a}.len, {b}.data, {b}.len)"]
  let mut inputs := [scan.slot]
  for t in plan.body.tests do
    if let .input j := t.left then inputs := j :: inputs
  let used := plan.termsFor plan.body.tests
  for i in [:used.size] do
    if used[i]! then
      for v in plan.body.terms[i]!.operands do
        if let .input j := v then inputs := j :: inputs
  for i in inputs.eraseDups do guards := s!"{arg (.reg i)} <= UINT32_MAX" :: guards
  vector? plan arg place scan largest input result used guards

def render? (e : Emitter) (plan : Plan e.proc) (scan : StoredPrefix)
    (arg : Arg → String) (place : Nat → String) : Option (Array String) := do
  let condition := "#if !defined(VV_LANES_PORTABLE) && VV_HAS_BUILTIN(__builtin_shufflevector)"
  let endian := if scan.src.layout == .u8 then "" else
    " && defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__"
  let body ← match scan.output with
    | .extrema key result => extrema? e plan scan (scan.op == .greatest) key result arg place
    | _ => packed? e plan scan arg place
  return #[condition ++ endian] ++ body ++ #["#endif"]

end Vive.Core.Native.PrefixLanes
