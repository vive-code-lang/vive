import Vive.HostView.Rust
import Vive.RustControl
import Vive.Core.Optimize.Pipeline
import Vive.Core.ScalarInputs.Preservation
import Vive.Core.Tabulate
import Vive.Core.Optimize.LoadRunPlan
import Vive.Core.Optimize.EqualFields
import Vive.Core.Optimize.ReadWindows
import Vive.Core.Optimize.TableScans
import Vive.Core.Optimize.CounterCycles
import Vive.Core.Optimize.BytePredicates
import Vive.Core.Optimize.RecordValidation
import Vive.Core.RustStridePairs

/-! Safe Rust exports of checked, read-only word and byte procedures. -/
namespace Vive.Core.Rust

private def arg : Arg → String
  | .lit n => s!"{n}u64"
  | .reg i => s!"v{i}"

private def comparison (f : Cmp) (a b : String) : String :=
  let sign := match f with | .eq => "==" | .lt => "<" | .le => "<="
  s!"{a} {sign} {b}"

private def pred (f : Cmp) (a b : Arg) : String := comparison f (arg a) (arg b)

private def binary (f : Bin) (a b : Arg) : String :=
  let x := arg a; let y := arg b
  match f with
  | .add => s!"{x}.wrapping_add({y})" | .sub => s!"{x}.wrapping_sub({y})"
  | .mul => s!"{x}.wrapping_mul({y})" | .xor => s!"{x} ^ {y}"
  | .mulHi => s!"((u128::from({x}) * u128::from({y})) >> 64) as u64"
  | .band => s!"{x} & {y}" | .bor => s!"{x} | {y}"
  | .shl => s!"{x}.wrapping_shl({y} as u32)" | .shr => s!"{x}.wrapping_shr({y} as u32)"
  | .order => s!"u64::from({x} >= {y}) + u64::from({x} > {y})"
  | .ashr width => s!"({x} as i{width.bits}).wrapping_shr({y} as u32) as u64"

private def decoded (layout : ByteLayout) : String :=
  match layout with
  | .u8 => "u64::from(b[0])"
  | .u24le => "u64::from(u32::from_le_bytes([b[0], b[1], b[2], 0]))"
  | .u24be => "u64::from(u32::from_be_bytes([0, b[0], b[1], b[2]]))"
  | .u48le => "u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], 0, 0])"
  | .u48be => "u64::from_be_bytes([0, 0, b[0], b[1], b[2], b[3], b[4], b[5]])"
  | .u16le | .u16be | .u32le | .u32be | .u64le | .u64be =>
    let order := if layout.bigEndian then "be" else "le"
    s!"u64::from(u{layout.bytes*8}::from_{order}_bytes(*b))"

private def staticTable (name : String) (table : WordTable) : String :=
  let rows := String.intercalate ", " (table.words.toList.map toString)
  s!"static {name}: [u{table.width.bits}; {table.words.size}] = [{rows}];"

private def lookup (table : WordTable) (index : String) (hit miss : String) (shared : Option String := none) : String :=
  let name := shared.getD "TABLE"
  "{\n" ++ (if shared.isSome then "" else staticTable name table ++ "\n") ++
    s!"if let Some(&value) = {name}.get({index} as usize)" ++ " { " ++ hit ++ " } " ++ miss ++ "\n}"

private structure Continuations where
  yes : String
  no : String
  shared : Option String
  bounded : Bool

private def Continuations.next (k : Continuations) (stmt : String) := stmt ++ " " ++ k.yes
private def Continuations.branch (k : Continuations) (cond : String) :=
  "if " ++ cond ++ " { " ++ k.yes ++ " } " ++ k.no

/-- The host profile admits exactly the primitives with a safe Rust lowering. -/
private def primitive (schema : List Record) (decl : Proc) : Op → Option (Continuations → String)
  | .host op => some fun k => HostView.Rust.operation schema decl arg op k.next k.branch k.yes k.no k.bounded
  | .boolEq a b => some fun k => k.branch s!"v{a} == v{b}"
  | .scalar d (.copy src) => some fun k => k.next s!"v{d} = v{src};"
  | .scalar d (.boolSet value) => some fun k => k.next s!"v{d} = {value};"
  | .scalar d (.boolXor a b) => some fun k => k.next s!"v{d} = v{a} ^ v{b};"
  | .scalar d (.wordOfBool src) => some fun k => k.next s!"v{d} = u64::from(v{src});"
  | .clear _ => some (·.yes)
  | .set dst a => some fun k => k.next s!"v{dst} = {arg a};"
  | .bin f dst a b => some fun k => k.next s!"v{dst} = {binary f a b};"
  | .cmp f a b => some fun k => k.branch (pred f a b)
  | .select f dst a b x y => some fun k =>
    k.next (s!"v{dst} = if {pred f a b}" ++ " { " ++ arg x ++ " } else { " ++ arg y ++ " };")
  | .lookup i table => some fun k =>
    lookup table s!"v{i}" (k.next s!"v{i} = u64::from(value);") k.no k.shared
  | .countZeros side dst a => some fun k =>
    let count := match side with | .high => "leading_zeros" | .low => "trailing_zeros"
    k.next s!"v{dst} = u64::from({arg a}.{count}());"
  | .move src dst => if decl.slots[src]!.ty == .owner then none else
    some fun k => k.next s!"v{dst} = v{src};"
  | .drop slot => if decl.slots[slot]!.ty == .owner then none else some (·.yes)
  | .len dst view => some fun k => k.next s!"v{dst} = {HostView.Rust.read decl view}.len() as u64;"
  | .load dst view index => some fun k =>
    if k.bounded then k.next s!"v{dst} = v{view}[{arg index} as usize];" else
      let load := s!"v{view}.get({arg index} as usize)"
      "if let Some(&value) = " ++ load ++ " { " ++ k.next s!"v{dst} = value;" ++ " } " ++ k.no
  | .byteLoad dst view index layout | .octetLoad dst view index layout => some fun k =>
    if k.bounded then
      if layout == .u8 then k.next s!"v{dst} = u64::from(v{view}[{arg index} as usize]);"
      else k.next s!"let b = v{view}[{arg index} as usize..].first_chunk::<{layout.bytes}>().unwrap(); v{dst} = {decoded layout};"
    else
      let load := s!"v{view}.get({arg index} as usize..).and_then(|s| s.first_chunk::<{layout.bytes}>())"
      "if let Some(b) = " ++ load ++ " { " ++ k.next s!"v{dst} = {decoded layout};" ++ " } " ++ k.no
  | .octetFind dst view needle reverse => some fun k =>
    let position := if reverse then "rposition" else "position"
    let search := s!"v{view}.iter().{position}(|&b| b == v{needle})"
    "if let Some(i) = " ++ search ++ " { " ++ k.next s!"v{dst} = i as u64;" ++ " } " ++ k.no
  | op@(.divmod q rem a b) => some fun k =>
    let x := arg a
    let y := arg b
    let refuse := if op.canTakeFailure then "if " ++ y ++ " == 0 { " ++ k.no ++ " } " else ""
    refuse ++ s!"let (q, r) = ({x} / {y}, {x} % {y}); " ++ k.next s!"v{q} = q; v{rem} = r;"
  | _ => none

private def opCode (op : Op) (yes no : String) (shared : Option String := none) (bounded := false) (schema : List Record := []) (decl : Proc := default) : Result String := do
  let some render := primitive schema decl op | throw "borrowed Rust export needs read-only byte and word operations"
  return render ⟨yes,no,shared,bounded⟩

/-- Compare checked slices directly. A partial view or limit follows the scalar edge. -/
private def equalSpan (edge : Nat → Nat → String) (plan : EqualFields.Plan p pc) (scalar : String) : String × List Nat :=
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

private def tuple (xs : List String) : String := match xs with
  | [x] => x
  | _ => "(" ++ String.intercalate ", " xs ++ ")"

private structure Worker where
  decl : Proc
  symbol : String
  writebacks : List Nat
  octets : Option String
  generic : Bool

private abbrev Workers := List Worker

/-- Compare a complete range. The source loop handles observable partial writes
    on a miss. On success its four updated words reach the original exit. -/
private def tableScan (edge : Nat → Nat → String) (pc : Nat) (plan : TableScans.Plan)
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

/-- An ordinary return restores the callee's formals on either edge, in actual argument order. -/
private def call (workers : Workers) (name : String) (args : List Nat)
    (windows : List CallWindow := []) (refused : String := "") : Result String := do
  let some worker := workers.find? (·.decl.name == name)
    | throw s!"missing borrowed Rust worker '{name}'"
  let narrowed := fun j => windows.any (·.position == j)
  let children := windows.map fun w =>
    let parent := s!"v{args[w.position]!}"
    let child := s!"child{w.position}"
    let range := s!"{parent}.get({arg w.start} as usize..).and_then(|tail| tail.get(..{arg w.count} as usize))"
    -- The reference keeps the parent address for an empty child.
    s!"let Some({child}) = {range} else " ++ "{ " ++ refused ++ " }; " ++
      s!"let {child} = if {child}.is_empty() " ++ "{ &" ++ parent ++ "[..0] } else { " ++ child ++ " };"
  let inputs := (worker.decl.args.zip args).zipIdx.filterMap fun ((s,i),j) =>
    if s.live then some (if narrowed j then s!"child{j}" else s!"v{i}") else none
  let returned := worker.writebacks.map fun j => if narrowed j then "_" else s!"r{j}"
  let invoke := "let " ++ tuple ("ok" :: returned) ++ " = " ++ worker.symbol ++ (if worker.generic then "::<H>" else "") ++ "(" ++ String.intercalate ", " inputs ++ ");"
  let writes := worker.writebacks.filterMap fun j =>
    let i := args[j]!
    if narrowed j || (args.drop (j+1)).contains i then none else some s!"v{i} = r{j};"
  return String.intercalate " " (children ++ invoke :: writes)

/-- Run the same straight-line instructions on one checked array. A short
    view takes the scalar path, including any earlier writes on refusal. -/
private def readWindow (edge : Nat → Nat → String) (workers : Workers)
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
    | .calculate op => lines := lines.push (← opCode op "" "")
  let slice := match plan.base with
    | .lit 0 => s!"v{plan.view}.first_chunk::<{plan.width}>()"
    | base => s!"v{plan.view}.get({arg base} as usize..).and_then(|s| s.first_chunk::<{plan.width}>())"
  let fallback := (plan.shortRefusal.map (edge first)).getD scalar
  return ("if let Some(window) = " ++ slice ++ " {\n" ++
    String.intercalate "\n" (lines.push (edge first plan.finish)).toList ++ "\n}\n" ++ fallback,exits)

private inductive Reference where
  | worker (name : String)
  | table (symbol : String)
  deriving BEq

private structure Block where
  code : String
  targets : List Nat
  uses : List Reference := []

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
private def predicatePrefix (pc : Nat) (s : BytePredicates.Plan) : String × String :=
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
private def predicateScan (s : BytePredicates.Plan) (reject : Nat) (terminal : Bool) (edge : Nat → String) : Block := Id.run do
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

private def block (schema : List Record) (edge : Nat → Nat → String) (p : CheckedProc) (patterns : Optimizer.Patterns p) (workers : Workers)
    (cycles : CounterCycles.Analysis p)
    (windows : Array (Option ReadWindows.Plan)) (scans : Array (Option (TableScans.Plan × String)))
    (shared : Option String) (observed : List Nat) (result : Bool → String) (pc : Nat) (bounded : Bool) :
    Instr → Result Block
  | .jump dst => pure ⟨edge pc dst,[dst],[]⟩
  | .ret ok => pure ⟨"return " ++ result ok ++ ";",[],[]⟩
  | .fault => throw "borrowed Rust export cannot lower a faulting instruction"
  | .step (.call name _ args windows) yes no => do
    return ⟨(← call workers name args windows (edge pc no)) ++ " if ok { " ++ edge pc yes ++ " } " ++ edge pc no,
      [yes,no],[.worker name]⟩
  | .step op yes no => do
    if let some rewrite := cycles.rewrite? pc op yes no then
      match rewrite with
      | .advance cycle =>
        return ⟨s!"v{cycle.index} = v{cycle.index}.max({arg cycle.limit}); " ++ edge pc cycle.finish,
          [cycle.finish],[]⟩
      | .jump target => return ⟨edge pc target,[target],[]⟩
    let scalar ← opCode op (edge pc yes) (edge pc no) shared bounded schema p.decl
    if let some (scan,table) := scans[pc]! then
      let terminal := scan.terminal p observed
      let (code,extra) := tableScan edge pc scan table terminal scalar
      return ⟨code,if terminal then extra else yes :: no :: extra,[.table table]⟩
    if let some window := windows[pc]! then
      let (code,extra) ← readWindow edge workers pc window scalar
      let uses := window.steps.filterMap fun | .invoke name .. => some (.worker name) | _ => none
      return ⟨code,(window.shortRefusal.map (fun dst => [dst])).getD [yes,no] ++ extra,uses⟩
    let plan := patterns.equalFields.get? pc
    let (code,extra) := plan.elim (scalar,[]) fun scan => equalSpan edge scan scalar
    let uses := match op with | .lookup .. => shared.toList.map Reference.table | _ => []
    return ⟨code,(if op.canTakeFailure then [yes,no] else [yes]) ++ extra,uses⟩

private def argumentTypes (decl : Proc) : Result (List String) := do
  unless decl.locals.all (fun s => s.ty == .word || s.ty == .boolean || (s.ty matches .host _) || s.byteSource.isSome) do
    throw "borrowed Rust export needs word or initialized immutable byte locals"
  decl.args.mapM fun s => match s.ty with
    | .boolean => pure "bool"
    | .word => pure "u64"
    | .host h => pure (HostView.Rust.ty h)
    | .owner => do
      unless s.live && decl.liveOnExit true s && decl.liveOnExit false s do
        throw "borrowed Rust workers must retain an incoming owner on both exits"
      return "&'call [u64]"
    | .bytes | .span => do
      unless s.live do throw "borrowed Rust workers need live view inputs"
      return if s.ty == .bytes then "&'call [u8]" else "&'call [u64]"
    | _ => throw "borrowed Rust export takes words and shared word or byte views"

/-- The two declared exits determine the Rust carrier independently of the
    operations or input types of the procedure. -/
private inductive EntryResults where
  | success (slots : List Nat)
  | both (slots : List Nat)
  | separate (yes no : List Nat)

private def EntryResults.make (decl : Proc) (outputs : List (Slot × Nat)) : Result EntryResults := do
  for (s,_) in outputs do
    unless decl.liveOnExit true s || decl.liveOnExit false s do
      throw s!"Rust entry result '{s.name}' must be live on an exit"
  let slots := fun ok => outputs.filterMap fun (s,i) => if decl.liveOnExit ok s then some i else none
  let yes := slots true
  let no := slots false
  if no.isEmpty then return .success yes
  if no == yes then return .both yes
  return .separate yes no

private def EntryResults.slots : EntryResults → Bool → List Nat
  | .success slots, ok => if ok then slots else []
  | .both slots, _ => slots
  | .separate yes no, ok => if ok then yes else no

private def EntryResults.type (results : EntryResults) (types : List String) : String :=
  let fields := fun (slots : List Nat) => slots.map (types[·]!)
  match results with
  | .success slots => "Option<" ++ tuple (fields slots) ++ ">"
  | .both slots => tuple ("bool" :: fields slots)
  | .separate yes no => "Result<" ++ tuple (fields yes) ++ ", " ++ tuple (fields no) ++ ">"

private inductive Function where
  | entry (results : EntryResults)
  | worker (callee : Worker)

private def Function.observed : Function → Bool → List Nat
  | .entry results, ok => results.slots ok
  | .worker callee, _ => callee.writebacks

private def Function.returnValue : Function → Bool → List String → String
  | .entry (.success _), true, words => "Some(" ++ tuple words ++ ")"
  | .entry (.success _), false, _ => "None"
  | .entry (.separate ..), ok, words => (if ok then "Ok(" else "Err(") ++ tuple words ++ ")"
  | .entry (.both _), ok, words | .worker _, ok, words => tuple (toString ok :: words)

private def Function.returnExit (fn : Function) (exit : TerminalWords.Exit) : String :=
  "return " ++ fn.returnValue exit.ok (exit.words.map arg) ++ ";"

/-- A record can contain padding, overlap its successor, or end at the last
    field before its padding. The bound and the slice length are independent. -/
private def validateExtent (plan : RecordValidation.Plan) (fn : Function)
    (complete : TerminalWords.Exit) (short : Option TerminalWords.Exit) : String :=
  let pos := s!"v{plan.cursor}"
  let limit := arg plan.limit
  let yes := fn.returnExit complete
  let general := String.intercalate "\n" [
    s!"let tail = bytes.saturating_sub({pos});",
    s!"let fitted = if tail < {plan.extent}" ++ " { 0 } else { " ++
      s!"1 + (tail - {plan.extent}) / {plan.stride}" ++ " };",
    s!"distance.div_ceil({plan.stride}) <= fitted"]
  let test := if plan.extent ≤ plan.stride then
    let last := if plan.extent == plan.stride then "last == 0" else s!"last == 0 || last >= {plan.extent}"
    s!"if {limit} == bytes" ++ " {\n" ++ s!"let last = distance % {plan.stride};\n{last}" ++
      "\n} else {\n" ++ general ++ "\n}"
    else "{\n" ++ general ++ "\n}"
  String.intercalate "\n" [
    s!"if {pos} >= {limit}" ++ " { " ++ yes ++ " }", s!"let distance = {limit} - {pos};",
    s!"let bytes = v{plan.view}.len() as u64;", "let complete = " ++ test ++ ";",
    "if complete { " ++ yes ++ " }", (short.map fn.returnExit).getD ""]

private def recordOp : RecordValidation.RowOp → String
  | .copy dst a => s!"v{dst} = {arg a};"
  | .binary fn dst a b => s!"v{dst} = {binary fn a b};"
  | .read dst _ offset layout _ =>
    let b := s!"let b: &[u8; {layout.bytes}] = row[{offset}..{offset+layout.bytes}].try_into().unwrap();"
    "{ " ++ b ++ s!" v{dst} = {decoded layout};" ++ " }"

private def finishRow (plan : RecordValidation.Plan) (row : RecordValidation.FittedRow plan.cursor plan.extent)
    (fn : Function) (exit : TerminalWords.Exit) : String :=
  let ops := row.forWords (RecordReplay.registers exit.words)
  let borrow := if ops.any (fun | .read .. => true | _ => false) then
    [s!"let row = &v{plan.view}[start..start + {plan.extent}];"] else []
  String.intercalate "\n" ([s!"let start = (v{plan.cursor} + skip) as usize;"] ++ borrow ++
    [s!"v{plan.cursor} = start as u64;"] ++ ops.map recordOp ++ [fn.returnExit exit])

/-- If the last visited row fits, return its live operands directly. A short
    view enters the original row code with all its observable scratch words. -/
private def returnLastRow (plan : RecordValidation.Plan) (row : RecordValidation.FittedRow plan.cursor plan.extent)
    (fn : Function) (finish : TerminalWords.Exit) (short : Option TerminalWords.Exit) : String :=
  let pos := s!"v{plan.cursor}"
  let limit := arg plan.limit
  let minimum := if short.isNone then plan.extent + plan.stride else plan.extent
  let room := s!"(tail - {plan.extent})"
  let refuse := short.map fn.returnExit
  let fallback := refuse.getD s!"{pos} += {room} / {plan.stride} * {plan.stride};"
  String.intercalate "\n" [
    s!"if {pos} < {limit}" ++ " {",s!"let tail = (v{plan.view}.len() as u64).saturating_sub({pos});",
    s!"if tail >= {minimum}" ++ " {",
    s!"let skip = ({limit} - 1 - {pos}) / {plan.stride} * {plan.stride};",
    s!"if skip <= {room}" ++ " {",finishRow plan row fn finish,"}",fallback,
    refuse.elim "}" (fun exit => "} else { " ++ exit ++ " }"),
    "} else { " ++ fn.returnExit finish ++ " }",""]

/-- When the state after one full row depends only on its cursor and
    unchanged words, replay the last fitted row to reconstruct that state.
    A partial row then takes its original checked edge. -/
private def recordValidation (plan : RecordValidation.Plan) (fn : Function) : String :=
  match plan.action with
  | .validate complete short => validateExtent plan fn complete short
  | .replay (.afterRow exit) short row => returnLastRow plan row fn exit short
  | .replay completion short _ =>
    let complete := completion.stable?
    let pos := s!"v{plan.cursor}"
    let limit := arg plan.limit
    let finish := complete.map fn.returnExit
    let refuse := short.map fn.returnExit
    -- With two observable exits, skipping pays only once two fitted rows exist.
    let minimum := if complete.isNone && short.isNone then plan.extent + plan.stride else plan.extent
    let visit := s!"({limit} - 1 - {pos})"
    let room := s!"(tail - {plan.extent})"
    let round (n : String) := s!"{n} / {plan.stride} * {plan.stride}"
    let advance := s!"{pos} += skip;"
    let skip := match finish,refuse with
      | some done,_ => [s!"let skip = {round room};",
          s!"if {limit} - {pos} <= skip + {plan.stride}" ++ " { " ++ done ++ " }",refuse.getD advance]
      | none,some fail => [s!"let skip = {round visit};",
          s!"if skip > {room}" ++ " { " ++ fail ++ " }",advance]
      | none,none => [s!"let last = {visit}.min(tail - {plan.extent});",s!"let skip = {round "last"};",advance]
    String.intercalate "\n" ([s!"if {pos} < {limit}" ++ " {",
      s!"let tail = (v{plan.view}.len() as u64).saturating_sub({pos});",
      s!"if tail >= {minimum}" ++ " {"] ++ skip ++
      [refuse.elim "}" (fun exit => "} else { " ++ exit ++ " }"),
       finish.elim "}" (fun exit => "} else { " ++ exit ++ " }"),""])

private structure Source where
  code : String
  uses : List Reference

private def liveUses (blocks : List Block) (live : Array Bool) : List Reference :=
  blocks.zipIdx.flatMap fun (b,i) => if live[i]! then b.uses else []

/-- Check the source profile and order callees before their callers, before
    constant folding or dead-edge removal can hide a source operation or cycle. -/
private def admission (graph : Checked) (entry : String) (entryTypes : List String) : Result (List (String × List String)) := do
  let mut pending := graph.procs
  let mut seen : Std.HashSet String := {}
  let mut order := #[]
  while !pending.isEmpty do
    let (ready,rest) := pending.partition fun q => q.code.all fun
      | .step (.call name ..) .. => seen.contains name
      | _ => true
    if ready.isEmpty then throw "borrowed Rust export needs acyclic procedure calls"
    for q in ready do
      if q.decl.foreignSymbol.isSome then throw "borrowed Rust export cannot call a foreign procedure"
      let types ← if q.decl.name == entry then pure entryTypes else argumentTypes q.decl
      for ins in q.code do
        match ins with
        | .fault => throw "borrowed Rust export cannot lower a faulting instruction"
        | .step (.call ..) .. | .jump _ | .ret _ => pure ()
        | .step op .. => unless (primitive graph.records q.decl op).isSome do
            throw "borrowed Rust export needs read-only byte and word operations"
      seen := seen.insert q.decl.name
      order := order.push (q.decl.name,types)
    pending := rest
  return order.toList

private def definition (schema : List Record) (generic : Bool) (program : Checked) (tables : PreparedTables) (workers : Workers) (fn : Function) (plan : Optimizer.Procedure) (types : List String) : Result Source := do
  let proc := plan.proc
  let decl := proc.decl
  let formals := (decl.args.zip types).zipIdx.filterMap fun ((s,ty),i) =>
    if !s.live then none else
    let ty := if s.ty.isHostBorrow && (fn matches .worker _) then s!"Option<{ty}>" else ty
    some s!"mut v{i}: {ty}"
  let locals := decl.slots.zipIdx.filterMap fun (s,i) =>
    if i < decl.args.length && s.live then
      if s.ty.isHostBorrow && (fn matches .entry ..) then some s!"let mut v{i} = Some(v{i});" else none
    else if s.ty == .boolean then some s!"let mut v{i} = false;"
    else if let .host h := s.ty then some s!"let mut v{i}: Option<{HostView.Rust.ty h}> = None;"
    else if let some literal := s.byteLiteral then
      some (s!"let mut v{i}: &[u8] = &[" ++ String.intercalate ", " (literal.data.toList.map toString) ++ "];")
    else if let some (.input src) := s.byteSource then some s!"let v{i}: &[u8] = v{src};"
    else some s!"let mut v{i}: u64 = 0;"
  let (name,ty) : String × String := match fn with
    | .entry results => ("pub fn evaluate", results.type types)
    | .worker callee => ("fn " ++ callee.symbol, tuple ("bool" :: callee.writebacks.map fun i =>
      if decl.args[i]!.ty.isHostBorrow then s!"Option<{types[i]!}>" else types[i]!))
  let result (ok : Bool) := fn.returnValue ok ((fn.observed ok).map fun i => s!"v{i}")
  let observed := match fn with | .entry .. => [] | .worker callee => callee.writebacks
  let shared := match fn with | .entry .. => none | .worker callee => callee.octets
  let scans := proc.code.mapIdx fun i _ => do
    let plan ← plan.patterns.tableScans[i]?
    let callee ← workers.find? (·.decl.name == plan.accessor)
    let table ← callee.octets
    return (plan,table)
  let observation := Optimizer.FrameOutputs.mk observed fn.observed
  let windows := observation.windows proc
  let cycles := plan.cycles
  let pairs := plan.patterns.strides.map fun _ pair =>
    (pair, (pair.commonExit proc fn.observed).map fn.returnExit)
  let paired := pairs.map fun _ (pair, terminal) => (pair, RustStridePairs.enter pair arg terminal)
  let observeCursors := pairs.toList.any fun (_, _, terminal) => terminal.isNone
  let predicates := plan.patterns.predicates
  let prefixes := Std.HashMap.ofList <| predicates.toList.filterMap fun (pc,plan) =>
    if plan.rejections == .distinct then some (pc,predicatePrefix pc plan) else none
  let validation := observation.records proc
  let blocks plans ranges (edge : Nat → Nat → String) := do
    let strideEdge := if paired.isEmpty then edge else fun src dst =>
      match paired[dst]? with
      | some (pair, code) =>
        if src != pair.left.back && src != pair.right.back then code ++ edge src dst else edge src dst
      | none => edge src dst
    let prefixEdge := if prefixes.isEmpty then strideEdge else fun src dst =>
      match (if src < dst then prefixes[dst]? else none) with
      | some (_,code) => code ++ strideEdge src dst
      | none => strideEdge src dst
    let enter := if validation.isEmpty then prefixEdge else fun src dst =>
      match validation[dst]? with
      | some plan => if !plan.action.total && src != plan.back then
          recordValidation plan fn ++ prefixEdge src dst else prefixEdge src dst
      | none => prefixEdge src dst
    proc.code.toList.zipIdx.mapM fun (ins,i) => do
      let emit := fun _ : Unit => block schema enter proc plan.patterns workers cycles plans ranges shared observed result i (plan.inBounds i) ins
      let b ← match predicates[i]? with
        | some plan => match plan.rejections with
          | .one reject => pure (predicateScan plan reject (plan.terminal proc observed reject) (enter i))
          | .distinct => emit ()
        | none => emit ()
      return match validation[i]? with
        | some plan => if plan.action.total then ⟨recordValidation plan fn,[],[]⟩ else b
        | none => b
  let structured plans ranges : Result (Option Source) := do
    let labelled ← blocks plans ranges RustControl.edge
    let targets := labelled.map (·.targets)
    let live ← RustControl.reachable targets
    return (RustControl.emit targets (labelled.map (·.code)) live).toOption.map
      fun code => ⟨code,liveUses labelled live⟩
  let mut direct ← structured windows scans
  -- A fast window can introduce a jump into the middle of a source loop.
  -- Keep a structured scalar function when that jump would require dispatch.
  if direct.isNone && (windows.any Option.isSome || scans.any Option.isSome) then
    direct ← structured (Array.replicate proc.code.size none) (Array.replicate proc.code.size none)
  let body ← match direct with
    | some body => pure body
    | none => do
      -- Retry in graph order before falling back to dispatch for irreducible control.
      let states ← blocks windows scans fun _ dst => s!"pc = {dst}; continue;"
      let targets := states.map (·.targets)
      let live ← RustControl.reachable targets
      let render (edge : Nat → Nat → String) : Result (Array String) := do
        return ((← blocks windows scans edge).map (·.code)).toArray
      let reordered ← RustControl.emitReordered targets.toArray render
      let structured ← match reordered with
        | some _ => pure reordered
        | none => RustControl.emitSplit targets.toArray live render
      let body := match structured with
        | some text => text
        | none =>
          let arms := states.zipIdx.filterMap fun (b,i) =>
            if live[i]! then some (s!"{i} => " ++ "{ " ++ b.code ++ " }") else none
          "let mut pc: usize = 0;\nloop { match pc {\n" ++ String.intercalate ",\n" arms ++
            ",\n_ => unreachable!(),\n} }"
      pure ⟨body,liveUses states live⟩
  -- Only the success-only carrier can return before earlier writes on a refusal.
  let minimum := match fn with | .entry (.success _) => LoadRuns.entryMinimum? proc | _ => none
  let guard := minimum.toList.map fun m =>
    s!"if v{m.source}.len() <= {LoadRuns.maximum m.group.reads}usize" ++ " { return None; }"
  let cached ← decl.tabulate.toList.mapM fun spec => do
    let rows ← tables.words program decl.name spec
    return lookup ⟨spec.width,rows⟩ "v0" ("v0 = u64::from(value); return " ++ result true ++ ";") ""
  let rootValidation := (validation[0]?).filter (!·.action.total)
  return ⟨String.intercalate "\n" (["#[allow(unused_assignments, unused_labels, unused_mut, unused_variables)]", "#[inline]",
    name ++ (if generic then "<'call,H:Host>(" else "<'call>(") ++ String.intercalate ", " formals ++ ") -> " ++ ty ++
      (if generic then HostView.Rust.bounds schema else "") ++ " {"] ++ locals ++ guard ++ cached ++
    prefixes.toList.map (fun (_,helper,_) => helper) ++ rootValidation.toList.map (recordValidation · fn) ++
    (prefixes[0]?).toList.map Prod.snd ++ (if paired.isEmpty then [] else [RustStridePairs.helper]) ++
    (if observeCursors then [RustStridePairs.prefixHelper] else []) ++
    (paired[0]?).toList.map Prod.snd ++ [body.code,"}"]),body.uses⟩

private def emitUsing (program : Checked) (lower : String → Result Checked) (tables : PreparedTables)
    (name : String) : Result String := do
  let some root := program.findProc? name | throw s!"unknown procedure '{name}'"
  let outputs ← root.decl.hostEntryResults true
  if root.decl.foreignSymbol.isSome then throw "borrowed Rust export cannot call a foreign procedure"
  let entryTypes ← argumentTypes root.decl
  let header := "#[cfg(not(target_pointer_width = \"64\"))] compile_error!(\"requires 64-bit target\");"
  let concrete ← lower name
  let results ← EntryResults.make root.decl outputs
  let order ← admission concrete name entryTypes
  let optimized ← Optimizer.run concrete name
  let graph := optimized.graph
  let schema := HostView.schema graph.records (optimized.procedures.flatMap (·.proc.decl.slots.map (·.ty)))
  let generic := !schema.isEmpty
  let scannedTables := optimized.procedures.flatMap fun p => p.patterns.tableScans.toList.map (·.2.accessor)
  let plans := Std.HashMap.ofList (optimized.procedures.map fun w => (w.proc.decl.name,w))
  let mut workers : Workers := []
  let mut sections : List (Reference × Source) := []
  for (callee,types) in order do
    let some plan := plans[callee]? | continue
    let proc := plan.proc
    if proc.decl.name == name then
      sections := (.worker name,← definition schema generic concrete tables workers (.entry results) plan types) :: sections
    else
      let writebacks := proc.decl.args.zipIdx.filterMap fun (_,i) =>
        if ScalarInputs.retainsFormal graph proc i then none else some i
      let octets := if scannedTables.contains proc.decl.name && writebacks == [0] then
        (TableScans.accessor? proc).map fun t => (s!"VIVE_OCTETS_{workers.length}",t.table)
        else none
      if let some (symbol,table) := octets then
        sections := (.table symbol,⟨staticTable symbol table,[]⟩) :: sections
      let worker := { decl := proc.decl, symbol := s!"vive_worker_{workers.length}",
                      writebacks, octets := octets.map Prod.fst, generic : Worker }
      sections := (.worker proc.decl.name,← definition schema generic concrete tables workers (.worker worker) plan types) :: sections
      workers := worker :: workers
  -- Definitions were lowered callee first. In reverse order, each surviving
  -- caller marks exactly the workers and tables its emitted blocks refer to.
  let mut used := [Reference.worker name]
  let mut code := []
  for (ref,source) in sections do
    if used.contains ref then
      used := source.uses ++ used
      code := source.code :: code
  return String.intercalate "\n" (header :: (if generic then [HostView.Rust.trait schema] else []) ++ code)

def emit (program : Checked) (name : String) : Result String :=
  emitUsing program (lowerKeys program ·) .empty name

/-- Each source group checks its declarations once. Independently emitted
    roots can share the source's lazy, name-independent table results. -/
def prepare (p : Checked) (multipleEntries : Bool) : String → Result String :=
  let (source, lower, tables) := withCheckedLowering p (fun source lower =>
    (source, lower, if multipleEntries then PreparedTables.ofSource source lower else .empty)) multipleEntries
  emitUsing source lower tables


end Vive.Core.Rust
