-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Rust.ABI
import Vive.Core.Rust.ControlFlow
import Vive.Core.Optimize.Pipeline
import Vive.Core.Optimize.Loops.Observed

/-! Render an optimized instruction and its outgoing edges. -/
namespace Vive.Core.Rust

private def equalSpan (edge : Edge) (plan : EqualFields.Plan p pc) (scalar : String) : String × List Nat :=
  let r := plan.loop.reads
  let mismatch := plan.loop.latch.onEqual.exits.less
  let same := plan.finish.test.stop
  let caps := (plan.loop.latch.bound.limits.erase plan.finish.limit).map fun cap => "end <= " ++ arg cap
  let range := "first as usize..end as usize"
  let views := s!"(v{r.left}.get({range}), v{r.right}.get({range}))"
  let cmp := s!"if let (Some(left), Some(right)) = {views}" ++ " {\nif left == right { " ++
    edge pc same ++ " } " ++ edge pc mismatch ++ "\n}"
  let cmp := if caps.isEmpty then cmp else "if " ++ String.intercalate " && " caps ++ " {\n" ++ cmp ++ "\n}"
  (s!"let (first, end) = (v{r.index}, {arg plan.finish.limit});\n" ++ cmp ++ "\n" ++ scalar,
    [same,mismatch])

/-- Compare a complete range. The source loop handles observable partial writes
    on a miss. On success its four updated words reach the original exit. -/
private def tableScan (edge : Edge) (pc : Nat) (plan : TableScans.Plan)
    (table : String) (terminal : Bool) (scalar : String) : String × List Nat :=
  let stop := arg plan.limit
  let source := s!"v{plan.view}.get(v{plan.cursor} as usize..).and_then(|tail| tail.get(..wanted.len()))"
  let wanted := s!"{table}.get(v{plan.index} as usize..{stop} as usize).filter(|wanted| {source} == Some(*wanted))"
  let update := s!"v{plan.actual} = u64::from(wanted[wanted.len()-1]); v{plan.expected} = v{plan.actual}; " ++
    s!"v{plan.cursor} = v{plan.cursor}.wrapping_add(wanted.len() as u64); v{plan.index} = {stop};"
  let failure := plan.readNo
  let finish := edge pc plan.finish
  let miss := if terminal then edge pc failure else ""
  let after := if terminal then finish else scalar
  let code := s!"if v{plan.index} < {stop}" ++ " {\n" ++
    s!"if let Some(wanted) = {wanted}" ++ " { " ++ update ++ " " ++ finish ++
    " }\n" ++ miss ++ "\n}\n" ++ after
  (code,if terminal then [plan.finish,failure] else [plan.finish])

/-- Run the same straight-line instructions on one checked array. A short
    view takes the scalar path, including any earlier writes on refusal. -/
private def readWindow (edge : Edge) (workers : Workers) (schema : List Record) (values : Values) (decl : Proc)
    (first : Nat) (plan : ReadWindows.Plan) (scalar : String) : Result (String × List Nat) := do
  let mut lines := #[]
  let mut exits := [plan.finish]
  for step in plan.steps do
    match step with
    | .read dst offset none => lines := lines.push s!"v{dst} = window[{offset}];"
    | .read dst offset (some layout) =>
      let bytes := (List.range layout.bytes).map fun i => s!"window[{offset+i}]"
      lines := lines.push ("{ let b = &[" ++ String.intercalate ", " bytes ++ s!"]; v{dst} = {decoded layout};" ++ " }")
    | .invoke name args no =>
      lines := lines.push ((← call workers name args) ++ " if !ok { " ++ edge first no ++ " }")
      exits := no :: exits
    | .test fn left right no =>
      lines := lines.push ("if !(" ++ pred fn left right ++ ") { " ++ edge first no ++ " }")
      exits := no :: exits
    | .calculate op => lines := lines.push ((← primitive schema decl values op) {yes := "", no := ""})
  let slice := match plan.base with
    | .lit 0 => s!"v{plan.view}.first_chunk::<{plan.width}>()"
    | base => s!"v{plan.view}.get({arg base} as usize..).and_then(|s| s.first_chunk::<{plan.width}>())"
  let fallback := (plan.shortRefusal.map (edge first)).getD scalar
  return ("if let Some(window) = " ++ slice ++ " {\n" ++
    String.intercalate "\n" (lines.push (edge first plan.finish)).toList ++ "\n}\n" ++ fallback,exits)

private def byteTest (t : BytePredicates.Test) : String :=
  let b := "u64::from(b)"
  let result := if t.byteOnLeft then comparison t.cmp b (arg t.bound) else comparison t.cmp (arg t.bound) b
  if t.onTrue then result else "!(" ++ result ++ ")"

private def bytePredicate : BytePredicates.Predicate → String
  | .atom t => byteTest t
  | .either t rest => "(" ++ byteTest t ++ " || " ++ bytePredicate rest ++ ")"
  | .both t rest => "(" ++ byteTest t ++ " && " ++ bytePredicate rest ++ ")"

/-- Emit independent zero/one lane results. Consecutive ORs extend the block
    accumulator so the backend can combine vector masks before reducing them. -/
private def byteMask (p : BytePredicates.Predicate) : String :=
  let lane := fun (t : BytePredicates.Test) => "u8::from(" ++ byteTest t ++ ")"
  match p with
  | .atom t => lane t
  | .either t rest => lane t ++ " | " ++ byteMask rest
  | .both t rest => lane t ++ " & (" ++ byteMask rest ++ ")"

/-- Skip only the accepted prefix. The original checked read and its
    comparisons still choose among the distinct rejecting continuations. -/
def predicatePrefix (pc : Nat) (s : BytePredicates.Plan) : String × String :=
  let pos := s!"v{s.cursor}"
  let view := s!"v{s.view}"
  let limit := arg s.limit
  let matchesByte := bytePredicate s.predicate
  let badLane := byteMask s.predicate.negate
  let name := s!"vive_prefix_{pc}"
  let bounds := s.predicate.bounds.eraseDups.filterMap fun a => match a with
    | .reg i => some s!"v{i}"
    | .lit _ => none
  let params := String.intercalate ", " ("bytes: &[u8]" :: bounds.map (· ++ ": u64"))
  let args := String.intercalate ", " ("bytes" :: bounds)
  let helper := String.intercalate "\n" ["#[inline(never)]", s!"fn {name}({params}) -> usize" ++ " {",
    "let (blocks, tail) = bytes.as_chunks::<32>();",
    "let hit = blocks.iter().enumerate().find(|(_,block)| block.iter().fold(0u8, |mask, &b| mask | " ++ badLane ++ ") != 0);",
    "let (index, group) = hit.map_or((blocks.len(), tail), |(i, block)| (i, &block[..]));",
    "let base = index * 32;",
    s!"base + group.iter().position(|&b| !({matchesByte})).unwrap_or(group.len())", "}"]
  let entry := String.intercalate "\n" [s!"if {pos} < {limit}" ++ " {",
    s!"let end = ({limit} as usize).min({view}.len());",
    s!"if let Some(bytes) = {view}.get({pos} as usize..end)" ++ " {",
    "if bytes.len() >= 32 {", s!"let count = {name}({args});",
    "if let Some(&last) = bytes.get(..count).and_then(|run| run.last()) { " ++
      s!"v{s.value} = u64::from(last); {pos} += count as u64;" ++ " }",
    "}", "}", "}", ""]
  (helper,entry)

/-- Find the first failing block before scanning its bytes. Checking the
    first byte separately keeps a mismatch at the current cursor cheap. -/
private def firstNonAscii (value pos reject : String) : String :=
  String.intercalate "\n" [
    "if let Some(&first) = bytes.first() { if !first.is_ascii() { " ++
      s!"{value} = u64::from(first); " ++ reject ++ " } }",
    "if !bytes.is_ascii() {", "let (blocks, tail) = bytes.as_chunks::<32>();",
    "let bad = blocks.iter().position(|block| !block.is_ascii());",
    "let start = bad.unwrap_or(blocks.len()) * 32;",
    "let group = bad.map_or(tail, |i| &blocks[i][..]);",
    "if let Some(i) = group.iter().position(|b| !b.is_ascii()) {",
    s!"{value} = u64::from(group[i]); {pos} += (start + i) as u64; " ++ reject,"}","}"]

/-- Reduce a checked byte predicate over a slice. A visible failure restores
    the exact cursor and loaded byte at the first mismatch or short read. -/
def predicateScan (s : BytePredicates.Plan) (reject : Nat) (terminal : Bool) (edge : Nat → String) : Block := Id.run do
  let pos := s!"v{s.cursor}"
  let test := bytePredicate s.predicate
  let ascii := s.predicate.isAscii
  let allPass := if ascii then "bytes.is_ascii()" else s!"bytes.iter().all(|&b| {test})"
  let start := s!"let start = {pos} as usize; let end = {arg s.limit} as usize;"
  let empty := "if start >= end { " ++ edge s.finish ++ " }"
  let view := s!"v{s.view}"
  let value := s!"v{s.value}"
  if terminal then
    let matchAll := s!"if {allPass}" ++ " { " ++
      s!"{value} = u64::from(bytes[bytes.len()-1]); {pos} = end as u64; " ++ edge s.finish ++ " }"
    return ⟨String.intercalate "\n" [start,empty,s!"if let Some(bytes) = {view}.get(start..end)" ++ " {",
      matchAll,"}",edge s.short],[s.finish,s.short],[]⟩
  let find := s!"if let Some(offset) = bytes.iter().position(|&b| !({test}))" ++ " { " ++
    s!"{value} = u64::from(bytes[offset]); {pos} += offset as u64; " ++ edge reject ++ " }"
  let miss := if ascii then firstNonAscii value pos (edge reject) else find
  return ⟨String.intercalate "\n" [start,empty,s!"let stop = end.min({view}.len());",
    s!"if let Some(bytes) = {view}.get(start..stop)" ++ " {",miss,
    "if let Some(&last) = bytes.last() { " ++ s!"{value} = u64::from(last); {pos} = stop as u64;" ++ " }","}",
    s!"if {pos} == end as u64" ++ " { " ++ edge s.finish ++ " } " ++ edge s.short],
    [s.finish,reject,s.short],[]⟩

structure ReadPlans where
  windows : Array (Option ReadWindows.Plan) := #[]
  scans : Std.HashMap Nat (Loops.Observed.Table × String) := {}

/-- All block choices belong to one optimized procedure and its calling convention. -/
structure Emitter where
  schema : List Record
  values : Values
  plan : Optimizer.Procedure
  workers : Workers
  fn : Function
  observed : Loops.Observed.Reads
  selected : Loops.Selection

/-- Render one original checked operation in the supplied control-flow layout.
    Only its caller can supply the evidence that permits a bounded access. -/
def Emitter.original (e : Emitter) (edge : Edge) (pc : Nat) (bounded : Bool) : Instr → Result Block
  | .jump dst => pure ⟨edge pc dst,[dst],[]⟩
  | .ret ok => pure ⟨"return " ++ e.fn.result ok ++ ";",[],[]⟩
  | .fault => throw "borrowed Rust export cannot lower a faulting instruction"
  | .step (.call name _ args windows) yes no => do
    return ⟨(← call e.workers name args windows (edge pc no)) ++ " if ok { " ++ edge pc yes ++ " } " ++ edge pc no,
      [yes,no],[.worker name]⟩
  | .step op yes no => do
    let shared := e.fn.table
    let code := (← primitive e.schema e.plan.proc.decl e.values op) ⟨edge pc yes,edge pc no,shared,bounded,e.plan.bitDemand.read pc,e.plan.bitDemand.branches[pc]?⟩
    let uses := match op with | .lookup .. => shared.toList.map Reference.table | _ => []
    return ⟨code,if op.canTakeFailure then [yes,no] else [yes],uses⟩

def Emitter.block (e : Emitter) (reads : ReadPlans) (edge : Edge) (pc : Nat) (ins : Instr) : Result Block := do
    let .step op yes no := ins | return ← e.original edge pc false ins
    if e.selected.kindAt? pc == some .counterCycle then
      let some rewrite := e.plan.loops.cycles.rewrite? pc op yes no
        | throw "missing selected counter cycle"
      match rewrite with
      | .advance cycle =>
        return ⟨s!"v{cycle.index} = v{cycle.index}.max({arg cycle.limit}); " ++ edge pc cycle.finish,
          [cycle.finish],[]⟩
      | .jump target => return ⟨edge pc target,[target],[]⟩
    let original ← e.original edge pc (e.plan.inBounds pc) ins
    let scalar := original.code
    if let some (scan,table) := reads.scans[pc]? then
      let (code,extra) := tableScan edge pc scan.plan table scan.terminal scalar
      return ⟨code,if scan.terminal then extra else yes :: no :: extra,[.table table]⟩
    if let some window := reads.windows[pc]?.join then
      let (code,extra) ← readWindow edge e.workers e.schema e.values e.plan.proc.decl pc window scalar
      let uses := window.steps.filterMap fun | .invoke name .. => some (.worker name) | _ => none
      return ⟨code,(window.shortRefusal.map (fun dst => [dst])).getD [yes,no] ++ extra,uses⟩
    if e.selected.kindAt? pc == some .equalFields then
      let some scan := e.plan.loops.patterns.equalFields.get? pc
        | throw "missing selected equal-field loop"
      if let some full := scan.terminal? then
        let (code,extra) := equalSpan edge full scalar
        return {original with code,targets := original.targets ++ extra}
      let r := scan.loop.reads
      if let some o := scan.order? then
        let code := String.intercalate "\n" [s!"let end = {arg o.limit};",
          s!"if v{r.index} < end && end <= v{r.left}.len() as u64 && end <= v{r.right}.len() as u64 " ++ "{",
          s!"let range = v{r.index} as usize..end as usize;",
          s!"match v{r.left}[range.clone()].cmp(&v{r.right}[range]) " ++ "{",
          "std::cmp::Ordering::Less => { " ++ edge pc o.less ++ " }",
          "std::cmp::Ordering::Greater => { " ++ edge pc o.greater ++ " }",
          "std::cmp::Ordering::Equal => { " ++ edge pc o.done_ ++ " }","}","}",scalar]
        return {original with code, targets := original.targets ++ [o.less,o.greater,o.done_]}
      let first := s!"v{r.index}"
      let end_ := scan.loop.latch.bound.limits.foldl (fun s a => s!"{s}.min({arg a})")
        s!"(v{r.left}.len().min(v{r.right}.len()) as u64)"
      let skip := String.intercalate "\n" [s!"let end = {end_};",
        s!"if {first} < end " ++ "{",s!"let range = {first} as usize..end as usize;",
        s!"let a = &v{r.left}[range.clone()]; let b = &v{r.right}[range];",
        "let n = a.iter().zip(b).position(|(x,y)| x != y).unwrap_or(a.len());",
        "if n > 0 { " ++ s!"v{r.a} = u64::from(a[n-1]); v{r.b} = v{r.a}; {first} += n as u64;" ++ " }", "}"]
      return {original with code := skip ++ "\n" ++ scalar}
    return original

end Vive.Core.Rust
