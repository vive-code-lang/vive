import Vive.Values.Syntax

/-! Check element procedures once, with the element type abstract. Each edge of a
    fallible move carries its own ownership state; a caller applies exactly the
    signature checked at the callee's returns. -/
namespace Vive.Values

private def atSource (loc : String) (r : Result α) : Result α :=
  r.mapError fun msg => s!"{loc}: {msg}"

private def unique [BEq α] (what : String) (xs : List α) : Result Unit := do
  unless xs.eraseDups.length == xs.length do throw s!"duplicate {what}"

private def findRecord (p : Program) (name : String) : Result Record :=
  (p.records.find? (·.name == name)).elim (.error s!"unknown record '{name}'") .ok

private def findProc (p : Program) (name : String) : Result Proc :=
  (p.procs.find? (·.name == name)).elim (.error s!"unknown procedure '{name}'") .ok

private def validTy (p : Program) (param : Option String) : Ty → Result Unit
  | .word | .owner => pure ()
  | .var n => unless param == some n do throw s!"unknown type parameter '{n}'"
  | .named n => do let _ ← findRecord p n; pure ()
  | .buf e => validTy p param e

/-- Return declaration order within each dependency layer, so by-value C fields
    have a complete type when their enclosing records are emitted. -/
private def checkRecords (p : Program) : Result (List Record) := do
  unique "record name" (p.records.map (·.name))
  for r in p.records do
    if ["word", "owner", "buffer"].contains r.name then throw s!"reserved record name '{r.name}'"
    unique s!"field in '{r.name}'" (r.fields.map (·.name))
    for f in r.fields do
      match f.ty with
      | .word | .owner => pure ()
      | .named n => let _ ← findRecord p n; pure ()
      | _ => throw s!"{r.name}.{f.name}: record fields must be word, owner or a concrete record"
  let mut sorted : List Record := []
  let mut pending := p.records
  for _ in [:p.records.length] do
    if pending.isEmpty then break
    let (ready, rest) := pending.partition fun r => r.fields.all fun f =>
      match f.ty with
      | .named n => sorted.any (·.name == n)
      | _ => true
    if ready.isEmpty then throw s!"cyclic record layout: {String.intercalate ", " (pending.map (·.name))}"
    sorted := sorted ++ ready
    pending := rest
  return sorted

private def checkDecl (p : Program) (d : Proc) : Result Unit := do
  if let some name := d.param then
    if ["word", "owner", "buffer"].contains name || p.records.any (·.name == name) then
      throw s!"type parameter '{name}' shadows a concrete type"
  unique "slot name" (d.slots.map (·.name))
  for s in d.slots do validTy p d.param s.ty
  for s in d.locals do if s.live then throw s!"local '{s.name}' must start vacant"
  for names in [d.yes, d.no] do
    unique "argument in return signature" names
    for name in names do
      unless d.args.any (·.name == name) do throw s!"unknown return argument '{name}'"
  unique "label" (d.labels.map Prod.fst)
  for (name, pc) in d.labels do
    unless pc < d.body.size do throw s!"label '{name}' has no instruction"
  if d.body.isEmpty then throw "empty procedure"

private def slotIndex (d : Proc) (name : String) : Result Nat :=
  (d.slots.findIdx? (·.name == name)).elim (.error s!"unknown slot '{name}'") .ok

private def slotAt (d : Proc) (i : Nat) : Slot := d.slots[i]!

private def expectTy (d : Proc) (i : Nat) (ty : Ty) : Result Unit := do
  let slot := slotAt d i
  unless slot.ty == ty do throw s!"'{slot.name}': expected {ty.spelling}, found {slot.ty.spelling}"

private def typedSlot (d : Proc) (name : String) (ty : Ty) : Result Nat := do
  let i ← slotIndex d name
  expectTy d i ty
  return i

private def wordArg (d : Proc) (s : String) : Result Arg := do
  if let some n := s.toNat? then
    unless n < 2^64 do throw s!"word literal '{s}' is out of range"
    return .lit n.toUInt64
  return .reg (← typedSlot d s .word)

private def bufferElem (d : Proc) (i : Nat) : Result Ty := do
  let slot := slotAt d i
  let .buf elem := slot.ty | throw s!"'{slot.name}' is not a buffer"
  return elem

private def fieldsFor (p : Program) (d : Proc) (record : Nat) (names : List String) : Result (List Nat) := do
  let slot := slotAt d record
  let .named name := slot.ty | throw s!"'{slot.name}' is not a record"
  let r ← findRecord p name
  unless names.length == r.fields.length do throw s!"'{name}' has {r.fields.length} fields"
  let fields ← names.mapM (slotIndex d)
  unique "slot in record transfer" (record :: fields)
  for (i, f) in fields.zip r.fields do expectTy d i f.ty
  return fields

private def resolveCall (p : Program) (d : Proc) (spec : String) (names : List String) : Result Op := do
  let (name, spelling) ← nameArg spec
  let callee ← findProc p name
  if callee.isPrivate && callee.origin != d.origin then throw s!"procedure '{name}' is private to its module"
  unless callee.param.isSome == spelling.isSome do throw s!"wrong number of type arguments for '{name}'"
  let arg ← spelling.mapM fun s => do
    let t ← parseTy d.param s
    if let .buf _ := t then throw "a buffer is not a supported generic type argument"
    validTy p d.param t
    pure t
  unless names.length == callee.args.length do throw s!"'{name}' expects {callee.args.length} arguments"
  let indices ← names.mapM (slotIndex d)
  unique "slot in call" indices
  for (i, formal) in indices.zip callee.args do expectTy d i (formal.ty.subst arg)
  return .call name arg indices

private def resolveOp (p : Program) (d : Proc) (words : List String) : Result Op := do
  let i := slotIndex d
  let w := wordArg d
  let dst := fun n => typedSlot d n .word
  match words with
  | ["set", x, a] => return .set (← dst x) (← w a)
  | [fn, x, a, b] =>
    let op : Option Bin := match fn with
      | "add" => some .add | "sub" => some .sub | "mul" => some .mul
      | "xor" => some .xor | "shr" => some .shr | _ => none
    if let some op := op then return .bin op (← dst x) (← w a) (← w b)
    if fn == "owner.store" then return .store (← typedSlot d x .owner) (← w a) (← w b)
    if fn == "owner.load" then return .load (← dst x) (← typedSlot d a .owner) (← w b)
  | [fn, a, b] =>
    let cmp : Option Cmp := match fn with
      | "eq" => some .eq | "lt" => some .lt | "le" => some .le | _ => none
    if let some cmp := cmp then return .cmp cmp (← w a) (← w b)
    if fn == "move" then
      let src ← i a; let target ← i b
      if src == target then throw "a move needs distinct slots"
      expectTy d target (slotAt d src).ty
      return .move src target
    if fn == "owner.new" then return .alloc (← typedSlot d a .owner) (← w b)
    if ["buffer.init", "buffer.reserve"].contains fn then
      let buf ← i a; let _ ← bufferElem d buf; let cap ← w b
      return if fn == "buffer.init" then .init buf cap else .reserve buf cap
    if ["buffer.len", "buffer.capacity"].contains fn then
      let buf ← i b; let _ ← bufferElem d buf; let target ← dst a
      return if fn == "buffer.len" then .len target buf else .capacity target buf
    if ["buffer.put", "buffer.take"].contains fn then
      let buf ← i a; let elem ← typedSlot d b (← bufferElem d buf)
      return if fn == "buffer.put" then .put buf elem else .take buf elem
  | _ => pure ()
  match words with
  | ["drop", name] => return .drop (← i name)
  | "pack" :: name :: names => let r ← i name; return .pack r (← fieldsFor p d r names)
  | "unpack" :: name :: names => let r ← i name; return .unpack r (← fieldsFor p d r names)
  | "call" :: spec :: names => resolveCall p d spec names
  | _ => throw s!"unknown or malformed instruction '{String.intercalate " " words}'"

private def resolveLine (p : Program) (d : Proc) (pc : Nat) (line : Line) : Result Instr := do
  let label := fun (s : String) =>
    (d.labels.lookup s).elim (.error s!"unknown label '{s}'") (pure : Nat → Result Nat)
  let next : Result Nat := if pc+1 < d.body.size then pure (pc+1) else throw "control falls off the end of the procedure"
  match line.words with
  | ["return", "ok"] => return .ret true
  | ["return", "err"] => return .ret false
  | ["jump", target] => return .jump (← label target)
  | ws =>
    let (words, suffix) := ws.span (fun s => s != "->" && s != "else")
    let op ← resolveOp p d words
    match suffix with
    | [] =>
      if op.mayFail then throw "a fallible operation requires a failure edge"
      let n ← next; return .step op n n
    | ["->", yes, no] =>
      unless op.mayFail do throw "an infallible operation cannot branch"
      return .step op (← label yes) (← label no)
    | ["else", no] =>
      unless op.mayFail do throw "an infallible operation cannot branch"
      return .step op (← next) (← label no)
    | _ => throw "expected '-> success failure' or 'else failure'"

/-- `none` means a word was initialized on some predecessors but not all. Owned
    values may never reach a join in two different states. -/
private abbrev Live := Array (Option Bool)

private def requireState (d : Proc) (s : Live) (i : Nat) (want : Bool) : Result Unit := do
  unless s[i]! == some want do
    let reason := if want then "is not definitely live (possibly moved, dropped, or uninitialized)" else "must be vacant"
    throw s!"'{(slotAt d i).name}' {reason}"

private def newValue (d : Proc) (s : Live) (i : Nat) : Result Unit := do
  unless (slotAt d i).ty == .word do requireState d s i false

private def readWord (d : Proc) (s : Live) : Arg → Result Unit
  | .lit _ => pure ()
  | .reg i => requireState d s i true

private def mark (s : Live) (i : Nat) (live : Bool) : Live := s.set! i (some live)

private def effect (p : Program) (d : Proc) (s : Live) (op : Op) : Result (Live × Live) := do
  let need := fun i => requireState d s i true
  let word := readWord d s
  let fresh := newValue d s
  -- A failed primitive leaves every slot untouched; calls use the declared error exit.
  let unchanged := fun (success : Result Live) => do return (← success, s)
  match op with
  | .set dst a => unchanged do word a; pure (mark s dst true)
  | .bin _ dst a b => unchanged do word a; word b; pure (mark s dst true)
  | .cmp _ a b => unchanged do word a; word b; pure s
  | .move src dst => unchanged do need src; fresh dst; pure (mark (mark s src false) dst true)
  | .drop i => unchanged do need i; pure (mark s i false)
  | .pack dst fields => unchanged do
    fresh dst; fields.forM need
    pure (mark (fields.foldl (fun a i => mark a i false) s) dst true)
  | .unpack src fields => unchanged do
    need src; fields.forM fresh
    pure (fields.foldl (fun a i => mark a i true) (mark s src false))
  | .alloc dst n | .init dst n => unchanged do fresh dst; word n; pure (mark s dst true)
  | .store owner idx val => unchanged do need owner; word idx; word val; pure s
  | .load dst owner idx => unchanged do need owner; word idx; pure (mark s dst true)
  | .reserve buf n => unchanged do need buf; word n; pure s
  | .len dst buf | .capacity dst buf => unchanged do need buf; pure (mark s dst true)
  | .put buf elem => unchanged do need buf; need elem; pure (mark s elem false)
  | .take buf elem => unchanged do need buf; requireState d s elem false; pure (mark s elem true)
  | .call name _ args => do
    let callee ← findProc p name
    let mut yes := s
    let mut no := s
    for (actual, formal) in args.zip callee.args do
      requireState d s actual formal.live
      yes := mark yes actual (callee.yes.contains formal.name)
      no := mark no actual (callee.no.contains formal.name)
    return (yes, no)

private def checkReturn (d : Proc) (s : Live) (ok : Bool) : Result Unit := do
  let out := if ok then d.yes else d.no
  for (arg, i) in d.args.zipIdx do requireState d s i (out.contains arg.name)
  for (localSlot, i) in d.locals.zipIdx d.args.length do
    unless localSlot.ty == .word do requireState d s i false

private def joinLive (d : Proc) (old incoming : Live) : Result Live := do
  let mut result := old
  for (slot, i) in d.slots.zipIdx do
    if old[i]! != incoming[i]! then
      unless slot.ty == .word do throw s!"different ownership states for '{slot.name}' at join"
      result := result.set! i none
  return result

/-- Each new visit either reaches an instruction for the first time or removes at
    least one definite word fact. Affine facts must agree immediately. -/
private partial def checkFlow (p : Program) (d : Proc) (code : Array Instr) : Result Unit := do
  let entry : Live := d.slots.toArray.map fun slot => some slot.live
  let mut seen : Array (Option Live) := Array.replicate code.size none
  let mut work := [(0, entry)]
  while !work.isEmpty do
    let (pc, incoming) := work.head!
    work := work.tail!
    let loc := d.body[pc]!.location
    let mut s := incoming
    if let some old := seen[pc]! then
      s ← atSource loc (joinLive d old incoming)
      if old == s then continue
    seen := seen.set! pc (some s)
    match code[pc]! with
    | .ret ok => atSource loc (checkReturn d s ok)
    | .jump dst => work := (dst, s) :: work
    | .step op yes no =>
      let (onYes, onNo) ← atSource loc (effect p d s op)
      work := (yes, onYes) :: work
      if op.mayFail then work := (no, onNo) :: work
  return ()

/-- Check source programs before native specialization. The only trusted inputs
    here are the primitive operations' stated move and failure semantics. -/
def check (p : Program) : Result Checked := do
  let records ← checkRecords p
  unique "procedure name" (p.procs.map (·.name))
  for d in p.procs do atSource d.location (checkDecl p d)
  let procs ← p.procs.mapM fun d => do
    let mut code := #[]
    for (line, pc) in d.body.toList.zipIdx do
      code := code.push (← atSource line.location (resolveLine p d pc line))
    checkFlow p d code
    pure { decl := d, code := code : CheckedProc }
  return { records, procs }

end Vive.Values
