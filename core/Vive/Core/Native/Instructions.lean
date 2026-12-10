import Vive.Core.Native.Progression
import Vive.Core.Native.Scan
import Vive.Core.Native.Mask
import Vive.Core.Native.Scalar
import Vive.Core.Native.ObjectAccess
import Vive.Core.ValueInputs
import Vive.NativeViews
import Vive.Std.Native
import Vive.Core.Native.CallOperands
import Vive.Core.Check.Refusals
import Vive.Core.CallEffects
import Vive.Core.Parallel.Site
import Vive.Core.Native.Operands
import Vive.Core.Native.LoopStorage
import Vive.Core.Native.Target
import Vive.Core.Native.GuardedAccess
import Vive.Core.WordNarrow.Shift
import Vive.Core.Optimize.LiteralBranches
import Vive.Core.Optimize.WordProducts
import Vive.Core.Optimize.MaskedRotate
import Vive.Core.Optimize.RelativeIndices
import Vive.Core.Optimize.Compaction.Close

/-! Render individual checked instructions as C statements. -/
open Vive.C (Statement)

namespace Vive.Core
namespace Native



/-- A C string has static storage duration. Three octal digits per byte
    keep arbitrary data independent of source encoding and adjacent digits. -/
private def byteString (data : Array UInt8) : String :=
  "\"" ++ String.mk (data.toList.flatMap fun b =>
    let n := b.toNat
    ['\\', (n / 64).digitChar, (n / 8 % 8).digitChar, (n % 8).digitChar]) ++ "\""

def Emitter.byteLiteralDecl (e : Emitter) (i : Nat) (literal : ByteLiteral) : String :=
  match literal.linked with
  | some (symbol,extent) =>
    s!"  extern const uint8_t {symbol}[{extent}];\n" ++
      "  vv_bytes " ++ e.place i ++ " = { " ++ symbol ++ ", sizeof " ++ symbol ++ " };"
  | none =>
    "  vv_bytes " ++ e.place i ++ " = { (const uint8_t *)" ++ byteString literal.data ++
      ", " ++ toString literal.data.size ++ " };"

def Emitter.contents (e : Emitter) (i : Nat) : Result String := do
  return e.storagePlace i (← e.typeAt i)

open Instructions

private abbrev cond := C.branch

def Instructions.finiteFmaTarget := Target.speed ++ " && VV_HAS_BUILTIN(__builtin_elementwise_fma) && VV_HAS_BUILTIN(__builtin_reduce_or)"

def Instructions.binExpr (namePrefix : String) (op : Bin) (x y : String) := C.binary op x y namePrefix

/-- C guarantees at least 65535 for SIZE_MAX. A larger literal offset
    can exceed the target's largest array. Convert it to size_t in the
    runtime helper after the logical bounds check. -/
def Instructions.wordIndex (offset : Arg) (spelling : String) :=
  match offset with
  | .lit n => if n.toNat < 65535 / 8 then spelling else s!"vv_word_index({spelling})"
  | .reg _ => spelling

def Instructions.defaultIndex (n : Nat) :=
  wordIndex (.lit n.toUInt64) s!"UINT64_C({n})"

/-- A typed snapshot lets the C optimizer transfer a small numeric product
    in one lane. Its bytes all belong to initialized, unrestricted leaves.
    The final typed assignment also establishes the type of fresh storage. -/
private def snapshotWrite? (e : Emitter) (ty : Ty) (dst src : String) (exchange : Bool) : Option String := do
  guard (ty matches .named ..)
  let shape ← (ObjectShape.ofType e.graph.records ty).toOption
  guard ([1,2,4,8].contains shape.layout.size && shape.bytePlain)
  let t := e.layout.ctype ty
  let save := if exchange then s!"{t} old = {dst}; " else ""
  let restore := if exchange then s!" {src} = old;" else ""
  return "{ " ++ save ++ s!"{t} item; (memcpy)(&item, &({src}), sizeof(item)); {dst} = item;" ++ restore ++ " }"

private def restoreCell (e : Emitter) (fact : SlotRestore.Vacancy) (t : Ty) (cell : String) (elem : Nat) :
    Result String := do
  let src := e.place elem
  if fact.resident elem 0 then return ""
  if fact.origins.size > 1 then
    let fields ← concreteFields e.graph t
    let changed := fields.zipIdx.filter fun (_,j) => !fact.resident elem (j+1)
    if changed.length < fields.length then
      let writes := changed.map fun (f,j) =>
        let path := "." ++ e.layout.field t j
        e.layout.transfer f.ty (cell ++ path) (src ++ path)
      return String.intercalate " " writes
  return e.layout.transfer t cell src

private def elemType (e : Emitter) (i : Nat) : Result Ty := do
  match ← e.typeAt i with
  | .destinations t | .ref (.destinations t)
  | .cell t | .ref (.cell t) | .array _ t | .ref (.array _ t) | .arrayPrefix _ t | .buf t | .slots t | .compact t | .ref (.buf t) | .ref (.slots t) | .slice t => return t
  | _ => throw "expected native element storage"

/-- A faulting callee settled every actual slot it received. A caller's
    other live owners, in checker-defined unwind order, are its responsibility. -/
def Emitter.cleanup (e : Emitter) (pc : Nat) (passed : List Nat) : Result (List Nat) := do
  let some live := (e.proc.unwindAt? (pc)) | throw s!"missing checked unwind plan at {e.proc.decl.name}:{pc}"
  return live.filter fun i => !passed.contains i

def Emitter.cleanups (e : Emitter) (code : List (Instr × Nat)) : Result (List (List Nat)) :=
  code.foldlM add []
where
  add (plans : List (List Nat)) (site : Instr × Nat) : Result (List (List Nat)) := do
    let some args := site.1.faultArgs e.faulty | return plans
    let plan ← e.cleanup site.2 args
    return if plans.contains plan then plans else plans ++ [plan]

def Emitter.faultExits (e : Emitter) (plans : List (List Nat)) : Result (List Statement) :=
  plans.zipIdx.mapM fun (plan,i) => do
    let drops ← plan.mapM fun slot => do return e.disposeValue (← e.typeAt slot) (e.place slot)
    return Statement.mark ("F" ++ toString i) ++ " " ++ String.intercalate " " (drops ++ ["return -1;"])

def Emitter.faultJump (e : Emitter) (plans : List (List Nat)) (pc : Nat) (args : List Nat) :
    Result Statement := do
  return .jump ("F" ++ toString (plans.idxOf (← e.cleanup pc args)))

/-- Group literals into lines. Only 64-bit entries need an unsigned suffix. -/
def Instructions.tableDeclaration (words : Array UInt64) (width : WordWidth) (name : Option String := none) : String := Id.run do
  let mut rows := #[]
  let mut row := #[]
  let suffix := if width == .u64 then "ULL" else ""
  for w in words do
    row := row.push (toString w ++ suffix)
    if row.size == 24 then
      rows := rows.push ("    " ++ String.intercalate "," row.toList)
      row := #[]
  unless row.isEmpty do rows := rows.push ("    " ++ String.intercalate "," row.toList)
  let spec := "const uint" ++ toString width.bits ++ "_t "
  let header := name.elim ("static " ++ spec ++ "table") (spec ++ ·)
  return header ++ "[] = {\n" ++
    String.intercalate ",\n" rows.toList ++ "\n  };"

private def progression? (words : Array UInt64) (index : String) : Option String := do
  let p ← Progression.infer? words
  return s!"UINT64_C({p.first}) + UINT64_C({p.step}) * {index}"

def Emitter.resultTable? (e : Emitter) (pc : Nat) : Option ResultTables.Plan := do
  let picked ← e.resultTables.get.get? pc
  guard (picked.table.fields.all fun c => !e.discardedDivResults.contains c.slot)
  return picked.table

def Instructions.resultTable (e : Emitter) (t : ResultTables.Plan) : Statement := Id.run do
  let key := e.arg (.reg t.slot)
  let ix := if t.base == 0 then key else key ++ " - " ++ e.arg (.lit t.base)
  let word := progression? t.data.words "row"
  let mut out : Statement := Statement.text "{"
  if word.isNone then out := out ++ "\n  " ++ tableDeclaration t.data.words t.data.width
  out := out ++ "\n  uint64_t row;"
  if t.total then
    out := out ++ "\n  row = vv_word_min(" ++ ix ++ ", " ++ e.arg (.lit (UInt64.ofNat t.last)) ++ ");"
  else
    out := out ++ "\n  row = " ++ ix ++ ";\n  if (!(row < UINT64_C(" ++ toString t.data.words.size ++ "))) " ++ go t.miss
  out := out ++ "\n  row = " ++ word.getD "table[row]" ++ ";"
  if t.holes then out := out ++ "\n  if (row == UINT64_C(0)) " ++ go t.miss
  if t.bias then out := out ++ "\n  row = row - UINT64_C(1);"
  for c in t.fields do
    let bits := if c.shift == 0 then "row" else "(" ++ C.binary .shr "row" (e.arg (.lit (UInt64.ofNat c.shift))) "" ++ ")"
    let value := if c.mask == UInt64.ofNat (2^64-1) then bits else bits ++ " & " ++ e.arg (.lit c.mask)
    out := out ++ "\n  " ++ e.place c.slot ++ " = " ++ value ++ ";"
  return out ++ "\n  " ++ go t.hit ++ "\n}"
private def Emitter.joinName (e : Emitter) (pc : Nat) : String :=
  e.toModule.symbol e.proc.decl.name ++ "_joined_" ++ toString pc

def Frames.forkCount (frames : Frames) (s : Parallel.Site) : Nat :=
  frames.forkLocals s.left.name + frames.forkLocals s.right.name

/-- The first arm to enter claims the pair's entire range. Both arms wait
    for that claim before calling a worker, including an arm with no locals
    that might itself call another procedure. A refused launch claims nothing. -/
def Emitter.forkCall (e : Emitter) (s : Parallel.Site) (right : Bool)
    (pair : String) (args : List String) : String :=
  let arm := if right then s.right else s.left
  let symbol := e.toModule.symbol arm.name
  let call := fun target params => target ++ "(" ++ String.intercalate ", " params ++ ")"
  if e.frames.forkCount s == 0 then call symbol args else
    let claim := "vive_pair_first(&" ++ pair ++ ")"
    if e.frames.forkLocals arm.name == 0 then "(" ++ claim ++ ", " ++ call symbol args ++ ")" else
      let first := if right then claim ++ " + " ++ toString (e.frames.forkLocals s.left.name) else claim
      call (symbol ++ "_reserved") (first :: args)

def trampoline (channel : Bool) (call : String) : Mask.Region where
  prepare := if channel then ["  vive_channel_local = frame->channel;"] else []
  invoke := "  frame->ok = " ++ call ++ ";"
  publish := if channel then ["  frame->channel = vive_channel_local;"] else []

def Emitter.joinTrampoline (e : Emitter) (s : Parallel.Site) : Result String := do
  let name := e.joinName s.gate
  let callee ← lookupProc e.graph s.right.name
  let values := e.inputs[s.right.name]?.getD []
  let channel := e.frames.channel
  let fields := callee.decl.args.zipIdx.map fun (formal,j) =>
    let field := if values.contains j then " s" else " *s"
    let qual := if !values.contains j && formal.ty.isBorrowed && formal.live then "const " else ""
    "  " ++ qual ++ e.layout.ctype formal.ty ++ field ++ toString j ++ ";"
  let args := s.right.slots.zipIdx.map fun (_,j) => "frame->s" ++ toString j
  let invoke := e.forkCall s true "frame->pair" ((if e.frames.banked s.right.name then ["frame->banks"] else []) ++ args)
  let pair := if e.frames.forkCount s == 0 then [] else ["  struct vive_bank_pair pair;"]
  let head := String.intercalate "\n" (["typedef struct {"] ++ (if e.frames.banked s.right.name then ["  struct vive_row *const *banks;"] else []) ++ fields ++ (if channel then ["  struct vive_channel_observation channel;"] else []) ++ pair ++ ["  bool ok;", "} " ++ name ++ "_frame;",
    "static void *" ++ name ++ "(void *arg) {", "  " ++ name ++ "_frame *frame = arg;"])
  return head ++ "\n" ++ Mask.render (Mask.child (trampoline channel invoke)) ++ "\n}"

def Emitter.joined (e : Emitter) (s : Parallel.Site) : Result Statement := do
  let name := e.joinName s.gate
  let channel := e.frames.channel
  let actuals := fun (arm : Parallel.Arm) => do
    return e.bankActuals arm.name arm.slots ++ (← e.joinActuals arm)
  let left := e.forkCall s false "frame.pair" (← actuals s.left)
  let rightArgs ← actuals s.right
  let right := e.forkCall s true "frame.pair" rightArgs
  let total := e.proc.decl.body[s.gate]!.totalFork
  let lhs := e.frames.silent[s.left.name]?
  let rhs := e.frames.silent[s.right.name]?
  -- A silent tail chain can still consume private identities. Execute it
  -- directly alongside its peer when the service observes the sequence.
  let direct := total && (lhs.isSome || rhs.isSome)
  if direct && !(e.frames.reportBanks && (e.frames.banked s.left.name || e.frames.banked s.right.name)) then
    if let some l := lhs then
      if let some r := rhs then return go (s.continuation l r)
      return cond right (s.continuation l true) (s.continuation l false)
    if let some r := rhs then
      let edge := cond "ok" (s.continuation true r) (s.continuation false r)
      if channel then
        return "{ struct vive_channel_observation saved = vive_channel_local; bool ok = " ++ left ++ "; vive_channel_local = saved; " ++ edge ++ " }"
      return cond left (s.continuation true r) (s.continuation false r)
  let count := e.frames.forkCount s
  let pair := if count == 0 then [] else ["{" ++ toString count ++ ", 0}"]
  let fields := String.intercalate ", " (rightArgs ++ (if channel then ["vive_channel_local"] else []) ++ pair ++ ["false"])
  let start := "pthread_create(&thread, NULL, " ++ name ++ ", &frame)"
  let join := "if (pthread_join(thread, NULL)) abort();" ++ (if channel then " vive_channel_local = frame.channel;" else "")
  -- Independence is transitive and local to these two concrete workers.
  -- A threadsafe provider can still wait for a sibling.
  let serial := total && !e.frames.interacting.contains s.left.name &&
    !e.frames.interacting.contains s.right.name
  let failed : Statement := if total then "_Exit(70);" else go s.unstarted
  let dispatch : Statement := if serial then "bool started = !" ++ start ++ ";"
    else "if (" ++ start ++ ") " ++ failed
  let fallback := (if channel then "vive_channel_local = frame.channel; " else "") ++ "frame.ok = " ++ right ++ ";"
  let finish := if direct then fallback else if serial then "if (started) { " ++ join ++ " } else { " ++ fallback ++ " }" else join
  let thread : List Statement := if direct then [] else ["  pthread_t thread;", "  " ++ dispatch]
  let frame : List Statement := ["{", "  " ++ name ++ "_frame frame = { " ++ fields ++ " };"]
  let result : List Statement := ["  bool left_ok = " ++ left ++ ";", "  " ++ finish,
    "  if (left_ok) { " ++ cond "frame.ok" s.both s.leftOnly ++ " }",
    "  " ++ cond "frame.ok" s.rightOnly s.neither, "}"]
  return Statement.join "\n" (frame ++ thread ++ result)

/-- Keep observable intermediate words, including aliases with the result.
    Keep the scalar path when the host cannot establish which side of the lane boundary the count falls on. -/
private def Emitter.maskedRotate (e : Emitter) (first : Nat) (x n : Arg)
    (run : MaskedRotate.Run) : Statement :=
  let width := run.width.bits
  let mask := s!"UINT32_C({2^width-1})"
  let r := e.place
  let (firstOp, secondOp) := if run.leftFirst then ("<<", ">>") else (">>", "<<")
  let rightShift := if run.leftFirst then s!"({width}u - incoming) & 63" else "incoming"
  let builtin := "__builtin_rotate" ++ (if run.leftFirst then "left" else "right") ++ toString width
  let available := s!"VV_HAS_BUILTIN({builtin})"
  let scalarLane := s!"((uint32_t)low {firstOp} k) | ((uint32_t)low {secondOp} ((0u - k) & {width-1}))"
  let lines := ["{", "const uint64_t value = " ++ e.arg x ++ ", count = " ++ e.arg n ++ ";",
    "const unsigned incoming = (unsigned)count & 63;", s!"const unsigned shift = {rightShift};",
    s!"const uint64_t high = value >> {width};",
    s!"if (__builtin_constant_p(shift > {width}) && (shift > {width} || (__builtin_constant_p(high) &&",
    s!"    ({available} || high == 0 || __builtin_constant_p(shift))))) " ++ "{",
    s!"{r first} = value {firstOp} incoming;", s!"{r run.complement} = UINT64_C({width}) - count;",
    s!"{r run.second} = value {secondOp} ({r run.complement} & 63);",
    s!"{r run.merged} = {r first} | {r run.second};",
    s!"if (shift <= {width}) " ++ "{",
    s!"  const uint{width}_t low = (uint{width}_t)value;",
    s!"  const unsigned k = incoming & {width-1};",
    s!"#if {available}", s!"  const uint{width}_t rotated = {builtin}(low, k);", "#else",
    s!"  const uint{width}_t rotated = {scalarLane};", "#endif",
    s!"  {r run.result} = (rotated | (uint32_t)(high << ({width} - shift))) & {mask};",
    "} else " ++ s!"{r run.result} = (value >> shift) & {mask};"]
  Statement.text (String.intercalate "\n" lines ++ "\n") ++ go run.finish ++ " }\n}\n"

@[inline] def Emitter.stored32 (e : Emitter) (pc : Nat) (operand : Arg) : Bool :=
  (e.storedWords.upper? pc operand).any (· < UInt32.size)

@[inline] def Emitter.fits32 (e : Emitter) (pc : Nat) (operand : Arg) : Bool :=
  e.stored32 pc operand ||
    match operand with | .reg i => e.narrowWords.contains i | _ => false

@[inline] def Emitter.narrowBinary (e : Emitter) (pc dst : Nat) (op : Bin) (x y : Arg) : Bool :=
  (LowWord.modular op && e.lowWords.contains dst) || LowWord.bitwise32 (e.fits32 pc) op x y

def Emitter.invariantRegister (e : Emitter) (pc : Nat) (arg : Arg) : Bool := Id.run do
  let .reg i := arg | return false
  let info := e.loops.info
  let some loop := info.directOwners[pc]?.bind (info.regions[·]?) | return false
  return (e.proc.graph.valueAt? pc i).any (Loops.invariant loop)

/-- Saturate a wide comparison limit at the lane maximum. The left lane
    must be strictly below that maximum to keep an unsigned less-than exact. -/
private def Emitter.clippedTest (e : Emitter) (pc : Nat) (op : Cmp) (x y : Arg) : Bool :=
  let bound := e.storedWords.upper? pc
  op == .lt && (((bound x).any (· < UInt32.size - 1) && e.invariantRegister pc y) ||
    ((bound y).any (· < UInt32.size) && e.invariantRegister pc x))

private def clippedLimit (raw : String) : String :=
  let word := s!"(uint64_t)({raw})"
  s!"(uint32_t)({word} | (0 - (({word} >> 32) != 0)))"

private def Emitter.lowInput (e : Emitter) (pc : Nat) (clip : Bool) (x : Arg) : String :=
  let word := C.word e.place x
  if clip && !e.fits32 pc x then clippedLimit word else s!"(uint32_t)({word})"

private def joinedMask (both : Bool) (terms : Array String) :=
  String.intercalate (if both then " & " else " | ") terms.toList

/-- Accumulate one associative group in source order. Give mixed child
    groups fresh locals so C expression depth is independent of tree depth. -/
private def Emitter.maskTerms (e : Emitter) (outer : Bool) (defs terms : Array String) :
    BooleanMasks.Predicate → Array String × Array String
  | .bit b => (defs,terms.push (if b then "1" else "0"))
  | .test pc op x y pos =>
    let clip := e.clippedTest pc op x y
    let arg := if clip || (e.fits32 pc x && e.fits32 pc y) then e.lowInput pc clip else e.arg
    let test := (if pos then "(" else "!(") ++ C.compare op (arg x) (arg y) ++ ")"
    (defs,terms.push test)
  | .join both x y =>
    let (held,group) := if both == outer then (none,terms) else (some terms,#[])
    let (defs,group) := e.maskTerms both defs group x
    let (defs,group) := e.maskTerms both defs group y
    match held with
    | none => (defs,group)
    | some parent =>
      let name := s!"predicate_{defs.size}"
      let decl := s!"const uint32_t {name} = {joinedMask both group};"
      (defs.push decl,parent.push name)

private def Emitter.maskAssignment (e : Emitter) (m : BooleanMasks.Choice) : String :=
  let both := match m.value with | .join op .. => op | _ => false
  let (defs,terms) := e.maskTerms both #[] #[] m.value
  let result := e.place m.dst ++ " = " ++ joinedMask both terms ++ ";"
  if defs.isEmpty then result else "{\n" ++ String.intercalate "\n" (defs.push result).toList ++ "\n}"

/-- A narrow trailing count isolates the lowest bit. Keep that arithmetic
    with a narrow producer so it can vectorize. For a word carried around
    a loop, leave the count as a single operation on the whole word. -/
private def Emitter.narrowCount (e : Emitter) (pc slot : Nat) (side : BitEnd) : Bool := Id.run do
  unless (e.storedWords.bound? pc slot).any (· < UInt32.size) do return false
  if side == .high then return true
  let some (.result producer _ true) := e.proc.graph.valueAt? pc slot | return false
  let .step (.bin op dst x y) .. := e.proc.code[producer]! | return false
  return e.narrowBinary producer dst op x y

/-- A select that returns the lesser or greater of its two unsigned operands. -/
def Instructions.extremumSymbol? (cmp : Cmp) (x y yes no : Arg) : Option String :=
  if StoredWord.selectsMin cmp x y yes no then some "vv_word_min"
  else if StoredWord.selectsMin cmp x y no yes then some "vv_word_max"
  else none

/-- Move the full value and, when present, its auxiliary bank. The old
    descriptor bytes need not be cleared after ownership has passed. -/
structure PlaceMove where
  source : String
  destination : String
  ty : Ty
  banks : Option (String × String)

def Emitter.placeMove (e : Emitter) (ty : Ty) (src dst : Nat) : PlaceMove :=
  let swap := e.banked && (e.frames.reportBanks || ty == .owner || e.savedBanks.contains src)
  ⟨e.place src,e.place dst,ty,if swap then some (e.bank src,e.bank dst) else none⟩

def PlaceMove.render (t : PlaceMove) (layout : Layout) : String :=
  let exchange := t.banks.elim "" fun (a,b) => s!"vive_swap_banks({a}, {b}); "
  exchange ++ layout.transfer t.ty t.destination t.source

/-- With no body, only a sealed worker's published exit can rule out refusal.
    This affects the reply, never the caller's window preflight or fault cleanup. -/
def refusalTarget (d : Proc) (yes no : Nat) :=
  if d.fixedExit #[] then yes else no

def Emitter.invoke (e : Emitter) (plans : List (List Nat)) (pc yes no : Nat) (callee : CheckedProc)
    (name : String) (args : List Nat) (windows : List CallWindow) (operands : Array String × Array String) : Result Statement := do
  let (actuals,guards) := operands
  let check : Statement := if guards.isEmpty then "" else "if (" ++ String.intercalate " || " guards.toList ++ ") " ++ go no ++ " "
  if let some row := e.rowImage? name then
    if let [key,dst] := args then
      if e.borrowedRows.get.contains dst then
        let index := e.place key
        let miss := refusalTarget callee.decl yes no
        let test := s!"if ((uint64_t){index} >= UINT64_C({row.count})) "
        let select := s!" {e.rowName dst} = &{row.symbol name}[{index}]; "
        return check ++ test ++ go miss ++ select ++ go yes
  let direct := e.toFrame.usesDirect pc name args windows
  let prepared := (e.bound.atCall[pc]?).filter fun _ => match e.proc.code[pc]? with
    | some (.step (.call callee _ values original) ..) => callee == name && args == values &&
        windows.map (·.position) == original.map (·.position)
    | _ => false
  let target := e.toModule.symbol name ++ (if prepared.isSome then "_bound" else if direct then "_full" else "")
  let banks := e.bankActuals name args
  let arguments := "(" ++ String.intercalate ", " (prepared.toList ++ banks ++ actuals.toList) ++ ")"
  let invocation := target ++ arguments
  if let some tail := e.frames.tails[(e.proc.decl.name,pc)]? then
    match tail with
    | .restart => return go 0
    | .sameABI => return "{\n#if defined(__clang__) && __has_attribute(musttail)\n__attribute__((musttail))\n#endif\nreturn " ++ invocation ++ "; }"
    | .direct => return "return " ++ invocation ++ ";"
  if e.finiteCaller.any (fun c => c.calls.lookup pc == some name) && !direct then
    let selected := "vv_finite_inputs ? " ++ target ++ "_finite" ++ arguments ++ " : " ++ invocation
    return check ++ Statement.target finiteFmaTarget (cond selected yes no) (cond invocation yes no)
  let no := refusalTarget callee.decl yes no
  let channel := callee.decl.capabilities.entry.ends
  let observe := !e.proc.decl.body[pc]!.tailCall && (channel.tx || channel.rx)
  let signed := e.faulty.contains name
  unless observe || signed do return check ++ cond invocation yes no
  let save := if observe then "struct vive_channel_observation saved = vive_channel_local; " else ""
  let restore := if observe then "vive_channel_local = saved; " else ""
  let reply ← if signed then do
    -- Success takes one branch even when refusal and fault need different cleanup.
    let bad ← e.faultJump plans pc args
    pure ("if (status > 0) " ++ go yes ++ " if (status < 0) " ++ bad ++ " " ++ go no)
  else pure (cond "status" yes no)
  return check ++ "{ " ++ save ++ "int status = " ++ invocation ++ "; " ++ restore ++ reply ++ " }"

/-- Arithmetic choices for one instruction in a scheduled loop. -/
inductive Instructions.Arithmetic
  | scalar
  | zeroHigh
  | reciprocal
  deriving BEq

/-- A low product can fuse with the next high product. A quotient can
    reuse a reciprocal when only the dividend changes across laps. -/
@[inline] def Instructions.arithmetic (op : Op) (here next : Nat) (zero : Nat → Bool)
    (reuseDivisor : Nat → Arg → Bool := fun _ _ => false) : Instructions.Arithmetic :=
  match op with
  | .bin .mulHi .. => if zero here then .zeroHigh else .scalar
  | .bin .mul .. => if zero next then .zeroHigh else .scalar
  | .divmod _ _ (.reg src) d => if reuseDivisor src d then .reciprocal else .scalar
  | _ => .scalar

/-- Capacity zero creates only a descriptor. Even with a custom allocator
    the runtime neither visits a resident nor requests storage. -/
def Instructions.emptyStore? : Op → Option Nat
  | .init dst (.lit 0) | .sinit dst (.lit 0) => some dst
  | _ => none

def byteTableName (pc : Nat) : String := "vv_rows" ++ toString pc

def Instructions.emitOp (e : Emitter) (plans : List (List Nat)) (pc : Nat) (op : Op) (yes no : Nat)
    (body : Optimizer.Body) (gate : Option (GuardedAccess e.proc e.elisions.descriptors) := none)
    (fitsBinary32 := false) (fittedWindow := false) (arithmetic : Instructions.Arithmetic := .scalar)
    (writeView? : Option String := none) : Result Statement := do
  let slotFn := fun i op => do return e.layout.slotFunction (← elemType e i) op
  let r := e.place
  let a := e.arg
  let low := e.lowInput pc false
  let success := fun (stmt : String) => stmt ++ " " ++ go yes
  let guarded := fun test stmt => "if (!(" ++ test ++ ")) " ++ go no ++ " " ++ success stmt
  let knownCell := fun dense => e.knownCells.get[pc]?.join.bind (ElementCheck.Claim.decision dense)
  let checkedCell := fun dense test stmt =>
    match knownCell dense with
    | some true => success stmt
    | some false => go no
    | none => guarded test stmt
  let (address,fittedCursor) := GuardedAccess.resolve e.toProcedure pc op body gate
  let position := fun i => fittedCursor.getD (a i)
  let elementAccess := fun test stmt => (address.test? test).elim (success stmt) (guarded · stmt)
  match op with
  | .boolEq x y => return cond (s!"{r x} == {r y}") yes no
  | .object access => Object.render e pc access yes no
  | .host h =>
    match h with
    | .field dst src record member _ =>
      let ty ← e.typeAt dst
      let expr := e.layout.viewABI.readField e.layout.hostViews (r src) record member ty
      return success (s!"{r dst} = {expr};")
    | .shareBytes dst src =>
      let extent := match (← e.typeAt src).referent with
        | .array count _ => LoanExtent.fixed count none
        | _ => .slice
      Object.render e pc (.lend dst src extent .octet) yes no
    | .table dst _ rows =>
      if (e.tableSize? dst).isSome then return success (ByteTable.init (r dst) (rows.map r))
      let name := byteTableName pc
      let stores := rows.zipIdx.map fun (src,i) => s!"{name}[{i}] = {r src}; "
      return success (String.join stores ++ r dst ++ " = VV_LITERAL(vv_slice){" ++ name ++ ", " ++ toString rows.length ++ "};")
    | .get dst src idx =>
      if (← e.typeAt src) == .slice .bytes then
        let cell := if (e.tableSize? src).isSome then ByteTable.element (r src) (position idx)
          else e.layout.typedCell .bytes (r src) (position idx) true
        return elementAccess (s!"{position idx} < {r src}.len") s!"{r dst} = {cell};"
      let .host (.slice elem) ← e.typeAt src | throw "expected a host slice"
      let cell := e.layout.viewABI.element e.layout.namePrefix e.layout.hostViews (r src) (position idx) elem
      let assign := s!"{r dst} = {cell};"
      return elementAccess (s!"{position idx} < {r src}.len") assign
    | .textEq x y =>
      return cond (e.layout.viewABI.textEq (r x) (r y)) yes no
  | .scalar i instr =>
    if let .integer fn x y := instr then
      if let some plan := Integer.checkedPlan? fn then return plan.render (a x) (a y) (r i) (go no) ++ go yes
    let expression := match instr with
      | .sqrt p src => squareRoot p (orderedValue (e.place src)) (e.domainRoots.get.contains pc)
      | _ => checkedScalar e.place e.arg instr (fun src => e.layout.tag e.slots[src]!.ty.referent) e.labels
    let rhs := if instr.arithmetic then checkedResult e.admittedFP expression else expression
    let assign := r i ++ " = " ++ rhs ++ ";"
    if let .octetOfWord x := instr then return guarded (a x ++ " <= UINT8_MAX") assign
    if let .fromBits .binary32 x := instr then
      unless fitsBinary32 do return guarded (a x ++ " <= UINT32_MAX") assign
    return success assign
  | .set i x =>
    if e.discardedDivResults.contains i then return go yes
    let src := match x with
      | .lit v => if e.lowWords.contains i then .lit v.toUInt32.toUInt64 else x
      | _ => x
    return success (r i ++ " = " ++ a src ++ ";")
  | .countZeros side i x =>
    let expr := match x with
      | .lit v => a (.lit (side.count v))
      | .reg slot => C.countZeros side (e.narrowCount pc slot side) (a x)
    return success (r i ++ " = " ++ expr ++ ";")
  | .bin f i x y =>
    let highZero := arithmetic == .zeroHigh
    if highZero && f matches .mulHi then return success (r i ++ " = " ++ a (.lit 0) ++ ";")
    let scalar := fun () => success (r i ++ " = " ++ binExpr e.layout.namePrefix f (a x) (a y) ++ ";")
    if e.debugInfo.any (·.stepping) then return scalar ()
    if let some pair := (if highZero then none else WordProducts.followedBy? e.proc f i x y yes) then
      return "{ const vv_product_words product = vv_word_product(" ++ a x ++ ", " ++ a y ++ "); " ++
        r pair.high ++ " = product.hi; " ++ r pair.low ++ " = product.lo; " ++ go pair.finish ++ " }"
    -- These operations commute with truncation to the low 32 bits.
    -- Keep the operands narrow when the destination already discards the
    -- upper bits or the operand bounds show they are zero.
    if e.narrowBinary pc i f x y then
      return success (r i ++ " = " ++ binExpr e.layout.namePrefix f (low x) (low y) ++ ";")
    if let (.shr, .reg j, .lit k) := (f,x,y) then
      if let some rule := WordNarrow.shift? e.narrowWords j k then
        let expr := match rule with
          | .word32 n => "(uint32_t)(" ++ r j ++ ") >> " ++ toString n
          | .zero => "UINT64_C(0)"
        return success (r i ++ " = " ++ expr ++ ";")
    if let (.shr, .reg _) := (f,y) then
      let cap := fun v => (e.storedWords.upper? pc v).getD StoredWord.wordMax
      if WordNarrow.fitsShift32 (cap x) (cap y) then
        return success s!"{r i} = (uint32_t)({a x}) >> (uint32_t)({a y});"
    let scalar := scalar ()
    if let some rotate := MaskedRotate.afterShift? e.proc f i x y yes then
      let fast := Statement.whenTarget
        "defined(__OPTIMIZE__) && (defined(__clang__) || (defined(__GNUC__) && !defined(__OPTIMIZE_SIZE__)))"
        (e.maskedRotate i x y rotate)
      return fast ++ "\n" ++ scalar
    return scalar
  | .divmod q rem x y =>
    if y == .lit 0 then return go no
    let proceed := fun test action => if op.canTakeFailure then guarded test action else success action
    let (decl, quotient, remainder) :=
      if arithmetic != .reciprocal then ("", "n / d", "n % d")
      else if e.fits32 pc x then
        let bits := Loops.Lanes.storageBits ((e.storedWords.upper? pc x).getD 0xffffffff)
        let ty := s!"uint{bits}_t"
        (s!"const {ty} k = vv_invariant_quotient32(n, d); ", "k", s!"({ty})(n - k * d)")
      else
        ("const uint64_t trial = vv_word_product(n, UINT64_MAX / d).hi, residual = n - trial * d; ",
          "trial + (residual >= d)", "residual >= d ? residual - d : residual")
    let writes := [(q, quotient), (rem, remainder)].filterMap fun (dst, expr) =>
      if e.discardedDivResults.contains dst then none else some (r dst ++ " = " ++ expr ++ ";")
    if writes.isEmpty then return proceed (a y ++ " != 0") ""
    let ty := if e.stored32 pc x && e.stored32 pc y then "uint32_t" else "uint64_t"
    return "{ const " ++ ty ++ " n = " ++ a x ++ ", d = " ++ a y ++ "; " ++
      proceed "d != 0" (decl ++ String.intercalate " " writes) ++ " }"
  | .clear _ | .endLoans _ | .returnOctets .. => return go yes
  | .lendOctets dst src => Object.render e pc (.lend dst src (.buffer (.scalar .octet)) .octet) yes no
  | .bank op =>
    match op with
    | .save i value => return success s!"vive_save({e.bank i}, {a value});"
    | .restore dst i => return cond s!"vive_restore({e.bank i}, &{r dst})" yes no
    | .copy dst offset src start count =>
      return cond s!"vive_copy_cells({r dst}.data, {r dst}.len, {a offset}, {r src}.data, {r src}.len, {a start}, {a count}, false)" yes no
    | .views i body => return Statement.join " " (NativeViews.emitCells (r i ++ ".data") (r i ++ ".len") yes no body)
    | .cleanup =>
      let owners := (e.proc.unwindAt (pc)).filter fun i => e.slots[i]!.ty == .owner
      let drops := owners.map fun i => e.disposeValue .owner (r i)
      let forget := if e.banked then ((e.frames.saved.getD e.proc.decl.name []).filter (fun i => !ValueInputs.retained e.proc.decl i)).map fun i => s!"vive_forget_saved({e.bank i});" else []
      return success (String.intercalate " " (drops ++ forget))
  | .choice => return cond "vive_branch" yes no
  | .protocol op =>
    match ← Vive.Std.Native.lower op r with
    | .test expr => return cond expr yes no
    | .step code ok => return Statement.join " " (code.map Statement.text ++ [go (if ok then yes else no)])
  | .joinStart => e.joined (← Parallel.site e.proc pc)
  | .cmp f x y =>
    if let some take := e.toProcedure.wordDecision? pc f x y then return go (if take then yes else no)
    let test := C.compare f (a x) (a y)
    if e.debugInfo.any (·.stepping) then return cond test yes no
    if f == .eq then
      if let some table := e.resultTable? pc then return resultTable e table
    if let some choice := LiteralBranches.find? e.proc yes no then
      unless e.discardedDivResults.contains choice.onTrue.dst do
        let mask := LiteralBranches.mask choice.onTrue.value choice.onFalse.value
        return r choice.onTrue.dst ++ " = " ++ a (.lit choice.onFalse.value) ++
          " ^ ((UINT64_C(0) - (uint64_t)(" ++ test ++ ")) & " ++ a (.lit mask) ++ "); " ++ go choice.onTrue.finish
    if e.loopLowering && !e.loops.info.regions.isEmpty && e.loops.info.directOwners[pc]! < e.loops.info.regions.size then
      if let some m := e.masks.get[pc]?.join then
        unless e.discardedDivResults.contains m.dst do
          return Statement.target Target.speed (e.maskAssignment m ++ " " ++ go m.finish) (cond test yes no)
    return cond test yes no
  | .select f dst x y t v =>
    let fits := e.fits32 pc
    let narrow := fits x && fits y
    let value := match Instructions.extremumSymbol? f x y t v with
      | some symbol => if narrow then
          s!"{C.compare f (low x) (low y)} ? {low t} : {low v}"
        else symbol ++ "(" ++ a x ++ ", " ++ a y ++ ")"
      | none =>
        -- Literal alternatives fix the minimum width of the selection.
        -- For dynamic results a narrow test can still feed a wide choice.
        let predicate := (t,v) matches (.lit 1,.lit 0) | (.lit 0,.lit 1)
        let clip := !narrow && predicate && e.clippedTest pc f x y && e.maskProducers.get.1.contains pc
        let small := clip || (narrow && fits t && fits v)
        let useLow := small || (narrow && !((t,v) matches (.lit _,.lit _)))
        let cmp := if useLow then e.lowInput pc clip else a
        let read := if useLow then C.word r else a
        let choose := if small then "vv_select32" else "vv_select"
        s!"{choose}({C.compare f (cmp x) (cmp y)}, {read t}, {read v})"
    return success (r dst ++ " = " ++ value ++ ";")
  | .lookup index t =>
    let i := r index
    let access := fun value => guarded (i ++ " < UINT64_C(" ++ toString t.words.size ++ ")")
      (i ++ " = " ++ value ++ ";")
    if let some (name,_) := e.literalBytes e.proc.decl.name then return access (name ++ "[" ++ i ++ "]")
    if let some word := progression? t.words i then return access word
    return "{\n  " ++ tableDeclaration t.words t.width ++ "\n  " ++ access ("table[" ++ i ++ "]") ++ "\n}"
  | .move src dst =>
    let ty ← e.typeAt src
    return success ((e.placeMove ty src dst).render e.layout)
  | .drop i =>
    let type ← e.typeAt i
    return success (e.disposeValue type (r i))
  | .inject dst tag fields | .caseOf dst tag fields _ =>
    let ty ← e.typeAt dst
    let .named name args := ty.referent | throw "expected variant"
    let some variant := e.graph.records.find? (·.name == name) | throw s!"unknown variant '{name}'"
    let injecting := op matches .inject ..
    let place := (← e.contents dst)
    let borrowed := op matches .caseOf _ _ _ true
    let copies ← (fields.zip (variant.caseFields args tag)).mapM fun (i,(f,j)) => do
      let member := place ++ "." ++ e.layout.field ty j
      if borrowed then return r i ++ " = &" ++ member ++ ";"
      return if injecting then e.layout.transfer f.ty member (r i) else e.layout.transfer f.ty (r i) member
    let body := String.intercalate " " copies
    let active := e.layout.tag ty.referent place
    return if injecting then success (e.layout.setTag ty.referent tag place ++ body)
      else match e.caseDecisions[pc]?.join with
        | some true => success body
        | some false => go no
        | none => guarded (active ++ " == " ++ toString tag) body
  | .openWindow ⟨dst,src,start,count,series⟩ =>
    let (outside,child) := e.byteWindow (← e.typeAt dst) (r src) start count series fittedWindow
    let assign := r dst ++ " = " ++ child ++ ";"
    return if fittedWindow then success assign else guarded ("!(" ++ outside ++ ")") assign
  | .pack dst fields =>
    if e.recordFields.contains dst then return go yes
    let init? := Object.zero? e pc dst yes
    if let some init := init? then
      if dst >= e.argumentCount then return init
    let ty ← e.typeAt dst
    let assigns ← fields.zipIdx.mapM fun (i,f) => do
      let member := if ty matches .array .. then s!".data[{f}]" else "." ++ e.layout.field ty f
      let fieldTy ← e.typeAt i
      let value := if Object.zeroField e pc i then s!"VV_ZERO({e.layout.ctype fieldTy})" else r i
      return e.layout.transfer fieldTy (r dst ++ member) value
    let stores := success (if assigns.isEmpty then r dst ++ ".unused = 0;" else String.intercalate " " assigns)
    -- An unoptimized compound literal can require another record on the stack.
    return init?.elim stores (fun init => Statement.target Target.speed init stores)
  | .unpack src fields =>
    if e.recordFields.contains src then return go yes
    let ty ← e.typeAt src
    let assigns ← fields.zipIdx.mapM fun (i,f) => do
      let member := if ty matches .array .. then s!".data[{f}]" else "." ++ e.layout.field ty f
      return e.layout.transfer (← e.typeAt i) (r i) (r src ++ member)
    return success (String.intercalate " " assigns)
  | .alloc i n =>
    let defaults := e.freshOwners[pc]?
    let allocation := if defaults.isSome then "vv_owner_overwrite" else "vv_owner_new"
    let allocate := s!"{allocation}(&{r i}, {a n})"
    let zeros := (defaults.getD []).map fun (lo,hi) =>
      if hi == lo+1 then s!"{r i}.data[{defaultIndex lo}] = 0;"
      else s!"(memset)({r i}.data + {defaultIndex lo}, 0, {defaultIndex (hi-lo)} * sizeof(uint64_t));"
    if e.banked then
      let test := s!"vive_allocation_allowed({e.bank i}, {a n}) && {e.bank i}->next != UINT64_MAX && " ++ allocate
      return guarded test (String.intercalate " " (zeros ++ [s!"vv_issue_owner({e.bank i}, &{r i});"]))
    if zeros.isEmpty then return cond allocate yes no
    return guarded allocate (String.intercalate " " zeros)
  | .fromWords i words =>
    let initial := if words.isEmpty then "NULL" else
      "(const uint64_t[]){" ++ String.intercalate ", " (words.map a) ++ "}"
    let allocate := s!"vv_owner_from(&{r i}, {initial}, {words.length})"
    if e.banked then return guarded (s!"vive_allocation_allowed({e.bank i}, {words.length}) && {e.bank i}->next != UINT64_MAX && " ++ allocate) s!"vv_issue_owner({e.bank i}, &{r i});"
    return cond allocate yes no
  | .store i idx val =>
    let write := r i ++ ".data[" ++ wordIndex idx (position idx) ++ "] = " ++ a val ++ ";"
    return elementAccess (position idx ++ " < " ++ r i ++ ".len") write
  | .load dst i idx =>
    let src ← e.contents i
    let (test,read) := e.storageLoad pc op (position idx ++ " < " ++ src ++ ".len")
      (r dst) (src ++ ".data[" ++ wordIndex idx (position idx) ++ "]")
    return elementAccess test read
  | .octetFind dst src needle reverse =>
    let view := r src
    let k := if reverse then Scan.Kernel.rfind else .find
    let args := "VV_LITERAL(vv_bytes){" ++ view ++ ".data, " ++ view ++ ".len}, " ++
      (if reverse then "" else "0, ") ++ r needle ++ ", &at"
    return "{ uint64_t at; " ++ guarded (k.symbol e.toModule ++ "(" ++ args ++ ") && at != " ++ view ++ ".len")
      (r dst ++ " = at;") ++ " }"
  | .byteLoad dst i idx layout | .octetLoad dst i idx layout =>
    let octets := match op with | .octetLoad .. => true | _ => false
    let src ← if !octets && layout == .u8 then e.contents i else pure (r i)
    return ByteAccess.read (r dst) src ⟨idx,position idx,address⟩ (e.toProcedure.readField pc layout) octets yes no
  | .byteStore i idx val layout =>
    return ByteAccess.write (writeView?.getD (r i)) ⟨idx,position idx,address⟩ layout (a val) (e.storedWords.admits pc val layout) yes no
  | .openSpan dst i start count =>
    let src ← e.contents i
    return cond ("vv_span_open(&" ++ r dst ++ ", " ++ src ++ ".data, " ++ src ++ ".len, " ++
      a start ++ ", " ++ a count ++ ")") yes no
  | .openSlice dst src start count =>
    let store ← e.contents src
    let elem := e.layout.ctype (← elemType e dst)
    let source ← match ← e.typeAt src with
      | .array n _ | .ref (.array n _) => pure ("vv_slice_open(&" ++ r dst ++ ", " ++ store ++ ".data, " ++ toString n)
      | .compact _ | .ref (.compact _) => pure ("vv_compact_slice_open(&" ++ r dst ++ ", &" ++ store)
      | _ => pure ("vv_slice_open(&" ++ r dst ++ ", " ++ store ++ ".data, " ++ store ++ ".len")
    return cond (source ++ ", " ++ a start ++ ", " ++ a count ++ ", sizeof(" ++ elem ++ "))") yes no
  | .equalViews dst left right =>
    if left == right then return success (s!"{r dst} = 1;")
    if (← e.typeAt left).isByteView then
      let x := r left
      let y := r right
      return success (s!"{r dst} = {x}.len == {y}.len && (!{x}.len || memcmp({x}.data, {y}.data, {x}.len) == 0);")
    let elem := e.layout.ctype (← elemType e left)
    return success (s!"{r dst} = vv_slices_equal(&{r left}, &{r right}, sizeof({elem}));")
  | .borrow dst src path => return success (r dst ++ " = &" ++ placeExpression (r src) path (e.labels src) ++ ";")
  | .borrowCell dst i idx =>
    let store ← e.contents i
    let type ← e.typeAt i
    let test ← match type with
      | .cell _ | .ref (.cell _) => pure (if idx matches .lit 0 then "true" else a idx ++ " == 0")
      | .array n _ | .ref (.array n _) => pure (a idx ++ " < " ++ toString n)
      | .buf _ | .ref (.buf _) | .slice _ => pure (a idx ++ " < " ++ store ++ ".len")
      | .slots _ | .ref (.slots _) => pure ((← slotFn i "has") ++ "(&" ++ store ++ ", " ++ a idx ++ ")")
      | _ => throw "expected element storage"
    let cell := e.layout.typedCell (← elemType e i) store (a idx) true
    let dense := ElementCheck.denseStore type
    let bind := e.storageNext pc op (a idx) ++ r dst ++ " = &" ++ cell ++ ";"
    if Optimizer.Access.scalarSlice type && GuardedAccess.lends e.proc pc i idx gate then return success bind
    return checkedCell dense test bind
  | .compactOpen dst src start =>
    return guarded (a start ++ " <= " ++ r src ++ ".len")
      (r dst ++ " = (vv_compact){.storage = " ++ r src ++ ", .kept = " ++ a start ++
        ", .read = " ++ a start ++ "};")
  | .compactClose dst src =>
    let c := r src
    if CursorClose.admits e.proc pc src then
      return success (r dst ++ " = " ++ c ++ ".storage; " ++ r dst ++ ".len = " ++ c ++ ".kept;")
    let contiguous := c ++ ".kept == " ++ c ++ ".read || " ++ c ++ ".read == " ++ c ++ ".storage.len"
    return guarded contiguous (r dst ++ " = " ++ c ++ ".storage; " ++ r dst ++ ".len -= " ++
      c ++ ".read - " ++ c ++ ".kept;")
  | .compactNext i dst =>
    let c := r i
    let cell := e.layout.typedCell (← elemType e i) (c ++ ".storage") (c ++ ".read++")
    let transfer := e.layout.transfer (← elemType e i) (r dst) cell
    if e.cursors.admits pc i then return success transfer
    return guarded (c ++ ".read < " ++ c ++ ".storage.len") transfer
  | .compactNextBack i dst =>
    let c := r i
    let cell := e.layout.typedCell (← elemType e i) (c ++ ".storage") ("--" ++ c ++ ".storage.len")
    return guarded (c ++ ".read < " ++ c ++ ".storage.len") (e.layout.transfer (← elemType e i) (r dst) cell)
  | .compactKeep i src =>
    let c := r i
    let cell := e.layout.typedCell (← elemType e i) (c ++ ".storage") (c ++ ".kept++")
    let transfer := e.layout.transfer (← elemType e i) cell (r src)
    if e.vacancies.admits pc i then return success transfer
    return guarded (c ++ ".kept < " ++ c ++ ".read") transfer
  | .compactLast dst i =>
    let c := r i
    let cell := e.layout.typedCell (← elemType e i) (c ++ ".storage") (c ++ ".kept - 1")
    return guarded (c ++ ".kept != 0") (r dst ++ " = &" ++ cell ++ ";")
  | .cellStorage dst src narrow =>
    if narrow then
      return guarded (r src ++ ".len == 1 && " ++ r src ++ ".cap == 1")
        (r dst ++ ".data = " ++ r src ++ ".data;")
    return success (r dst ++ " = (vv_buffer){" ++ r src ++ ".data, 1, 1};")
  | .cellNew i item =>
    let elem ← e.typeAt item
    let alloc := e.layout.storeFunction elem "buffer_init" ++ "(&storage, 1" ++ e.layout.storeArgs elem ++ ")"
    let value := if e.zeroConstructions.get.contains pc && (e.layout.hostBinding elem).isNone then
      "VV_ZERO(" ++ e.layout.ctype elem ++ ")"
    else r item
    let put := e.layout.transfer elem (e.layout.typedCell elem "storage" "0") value
    return "{ vv_buffer storage; " ++ guarded alloc (put ++ " " ++ r i ++ ".data = storage.data;") ++ " }"
  | .cellTake i item =>
    let elem ← e.typeAt item
    let get := e.layout.transfer elem (r item) (e.layout.typedCell elem (r i) "0")
    return success (get ++ " " ++ e.layout.cellFree elem (r i ++ ".data"))
  | .exchangeField i index field item =>
    let elem ← elemType e i
    let slot := e.layout.typedCell elem (r i) (a index)
    let test := (← slotFn i "has") ++ "(&" ++ r i ++ ", " ++ a index ++ ")"
    return guarded test (← e.layout.exchange e.graph (← e.typeAt item) (slot ++ "." ++ e.layout.field elem field) (r item))
  | .init i n | .sinit i n | .reserve i n =>
    let ty ← e.typeAt i
    let args := "(&" ++ r i ++ ", " ++ a n
    if ty == .owner then
      let gate := if e.banked then s!"vive_allocation_allowed({e.bank i}, {a n}) && " else ""
      return cond (gate ++ "vv_owner_grow" ++ args ++ ")") yes no
    if (Instructions.emptyStore? op).isSome then
      return success s!"{r i} = VV_ZERO({e.layout.ctype ty});"
    let elem ← elemType e i
    let operation := match op, ty with
      | .init .., _ => "buffer_init"
      | .sinit .., _ => if e.layout.runStores.contains elem then "slots_init_runs" else "slots_init"
      | _, .slots _ => if e.layout.runStores.contains elem then "slots_reserve_runs" else "slots_reserve"
      | _, _ => "buffer_reserve"
    return cond (e.layout.storeFunction elem operation ++ args ++ e.layout.storeArgs elem ++ ")") yes no
  | .shrinkTo i floor =>
    let elem ← elemType e i
    let shrink := e.layout.storeFunction elem "buffer_shrink_to"
    return cond (shrink ++ "(&" ++ r i ++ ", " ++ a floor ++ e.layout.storeArgs elem ++ ")") yes no
  | .len dst i | .slen dst i =>
    let store ← e.contents i
    let length := match ← e.typeAt i with
      | .array n _ | .ref (.array n _) => toString n
      | .compact _ | .ref (.compact _) => "vv_compact_unread(&" ++ store ++ ")"
      | _ => store ++ ".len"
    return success (r dst ++ " = " ++ length ++ ";")
  | .sfind dst i start limit =>
    return success (r dst ++ " = " ++ (← slotFn i "find") ++ "(&" ++ (← e.contents i) ++ ", " ++ a start ++ ", " ++ a limit ++ ");")
  | .smask dst i start =>
    return success (r dst ++ " = " ++ (← slotFn i "mask") ++ "(&" ++ (← e.contents i) ++ ", " ++ a start ++ ");")
  | .capacity dst i | .scap dst i => return success (r dst ++ " = " ++ (← e.contents i) ++ ".cap;")
  | .put i elem =>
    let t ← elemType e i
    let place := e.layout.typedCell t (r i) (r i ++ ".len++")
    let store := (snapshotWrite? e t place (r elem) false).getD (e.layout.transfer t place (r elem))
    let check := guarded (r i ++ ".len < " ++ r i ++ ".cap")
    if t matches .named .. | .array .. then
      if let some (.input src) := e.proc.graph.valueAt? pc elem then
        if (e.zeroInputs.get[e.proc.decl.name]?).any (·.contains src) &&
            (ObjectShape.byteLayoutOf e.graph.records t).toOption.any Prod.snd then
          let init := s!"{place} = VV_ZERO({e.layout.ctype t});"
          return Statement.target Target.speed (check init) (check store)
    return check store
  | .take i elem =>
    let place := e.layout.typedCell (← elemType e i) (r i) ("--" ++ r i ++ ".len")
    return guarded (r i ++ ".len != 0") (e.layout.transfer (← elemType e i) (r elem) place)
  | .exchange i idx elem =>
    let t ← elemType e i
    let ty ← e.typeAt i
    let storage := if ty matches .arrayPrefix .. then r i ++ ".f0" else r i
    let cell := e.layout.typedCell t storage (a idx)
    let length := match ty with | .array n _ => toString n | _ => r i ++ ".len"
    let unchanged := if t matches .named .. then e.unchangedFields.get.getD pc {} else {}
    let condition := a idx ++ " < " ++ length
    if e.writtenPrefixes.get.contains pc then
      return guarded condition (e.layout.transfer t cell (r elem))
    if unchanged.isEmpty then
      if let some value := snapshotWrite? e t cell (r elem) true then return guarded condition value
    return guarded condition (← e.layout.exchange e.graph t cell (r elem) unchanged)
  | .swap i left right =>
    let t ← elemType e i
    let cell := e.layout.typedCell t (r i)
    let x := cell (a left); let y := cell (a right)
    let len := r i ++ ".len"
    let absolute := s!"{a left} < {len} && {a right} < {len}"
    let test := match RelativeIndices.span? e.proc e.valueInputs pc left right with
      | none => absolute
      | some (base,count) =>
        let first := a base; let size := a count
        s!"({first} <= {len} && {size} <= {len} - {first} && {a left} - {first} < {size} && {a right} - {first} < {size}) || ({absolute})"
    return guarded test (← e.layout.exchange e.graph t x y)
  | .reverseRange i first count =>
    let t ← elemType e i
    let cell := e.layout.typedCell t (r i)
    let exchange ← e.layout.exchange e.graph t (cell "lo + k") (cell "lo + n - 1 - k")
    let length := r i ++ ".len"
    return guarded (a first ++ " <= " ++ length ++ " && " ++ a count ++ " <= " ++ length ++ " - " ++ a first)
      ("{ size_t lo = " ++ a first ++ ", n = " ++ a count ++
       "; for (size_t k = 0; k < n / 2; ++k) { " ++ exchange ++ " } }")
  | .copyWithin i first stop dest =>
    let elem := e.layout.ctype (← elemType e i)
    return cond (s!"vv_buffer_copy_within(&{r i}, {a first}, {a stop}, {a dest}, sizeof({elem}))") yes no
  | .extendWithin i first stop =>
    let elem := e.layout.ctype (← elemType e i)
    return cond (s!"vv_buffer_extend_within(&{r i}, {a first}, {a stop}, sizeof({elem}))") yes no
  | .copyFromSlice i first stop src =>
    let elem := e.layout.ctype (← elemType e i)
    return cond (s!"vv_buffer_copy_from_slice(&{r i}, {a first}, {a stop}, &{r src}, sizeof({elem}))") yes no
  | .appendSlice i src =>
    let elem := e.layout.ctype (← elemType e i)
    return cond (s!"vv_buffer_append_slice(&{r i}, &{r src}, sizeof({elem}))") yes no
  | .releaseEmpty i =>
    let free ← match ← e.typeAt i with
      | .buf elem => pure (e.layout.storeFree elem false ("&" ++ r i))
      | .slots elem => pure (e.layout.storeFree elem true ("&" ++ r i))
      | _ => throw "expected native element storage"
    return guarded (r i ++ ".len == 0") free
  | .destination (.prepare dst n) =>
    let elem ← elemType e dst
    return cond (e.layout.storeFunction elem "slots_init" ++ "(&" ++ r dst ++ ", " ++ a n ++ e.layout.storeArgs elem ++ ")") yes no
  | .destination (.claim ticket view index) =>
    return cond s!"vv_destination_claim({r view}, {a index}, &{r ticket})" yes no
  | .destination (.fill view ticket item) =>
    let elem ← elemType e view
    let dst := e.layout.typedCell elem (← e.contents view) (r ticket)
    return success (e.layout.transfer elem dst (r item))
  | .destination (.cancel view ticket) =>
    return success s!"vv_destination_cancel({r view}, {r ticket});"
  | .destination (.finish dst pool) =>
    return success s!"{r dst} = vv_destinations_finish({r pool});"
  | .shas i idx =>
    if let some ok := knownCell false then return go (if ok then yes else no)
    return cond ((← slotFn i "has") ++ "(&" ++ (← e.contents i) ++ ", " ++ a idx ++ ")") yes no
  | .sput i idx elem =>
    let t ← elemType e i
    let cell := e.layout.typedCell t (r i) (a idx)
    let write := e.layout.transfer t cell (r elem)
    if e.layout.runStores.contains t then
      return guarded (s!"vv_slots_change_one(&{r i}, {a idx}, true)") write
    let occupy := (← slotFn i "occupy") ++ "(&" ++ r i ++ ", " ++ a idx ++ ");"
    if let some v := e.restores.get[pc]?.join then
      let retained ← restoreCell e v t cell elem
      return success (if retained.isEmpty then occupy else retained ++ " " ++ occupy)
    return guarded ((← slotFn i "vacant") ++ "(&" ++ r i ++ ", " ++ a idx ++ ")") (write ++ " " ++ occupy)
  | .stake i idx elem =>
    let cell := e.layout.typedCell (← elemType e i) (r i) (a idx)
    if e.layout.runStores.contains (← elemType e i) then
      return guarded (s!"vv_slots_change_one(&{r i}, {a idx}, false)") (e.layout.transfer (← elemType e i) (r elem) cell)
    return checkedCell false ((← slotFn i "has") ++ "(&" ++ r i ++ ", " ++ a idx ++ ")")
      (e.layout.transfer (← elemType e i) (r elem) cell ++ " " ++ (← slotFn i "vacate") ++ "(&" ++ r i ++ ", " ++ a idx ++ ");")
  | .srotate table first cut stop => do
    let elem := e.layout.ctype (← elemType e table)
    return cond ((← slotFn table "rotate") ++ s!"(&{r table}, {a first}, {a cut}, {a stop}, sizeof({elem}))") yes no
  | .smoveWithin table first stop dest => do
    let elem := e.layout.ctype (← elemType e table)
    return cond ((← slotFn table "move_within") ++ s!"(&{r table}, {a first}, {a stop}, {a dest}, sizeof({elem}))") yes no
  | .smove src fromIdx dst toIdx =>
    let t ← elemType e src
    let cell := e.layout.typedCell t
    let ok := (← slotFn src "has") ++ "(&" ++ r src ++ ", " ++ a fromIdx ++ ") && " ++ (← slotFn dst "vacant") ++ "(&" ++ r dst ++ ", " ++ a toIdx ++ ")"
    return guarded ok (e.layout.transfer t (cell (r dst) (a toIdx)) (cell (r src) (a fromIdx)) ++ " " ++
      (← slotFn dst "occupy") ++ "(&" ++ r dst ++ ", " ++ a toIdx ++ "); " ++ (← slotFn src "vacate") ++ "(&" ++ r src ++ ", " ++ a fromIdx ++ ");")
  | .hash .. | .hashRef .. | .equal .. | .compareKeys .. | .relateRefs .. => throw "native: key derivation was not lowered"
  | .call name _ args windows =>
    let callee ← lookupProc e.graph name
    e.invoke plans pc yes no callee name args windows (← e.callActuals name callee.decl.args args windows)

end Native
end Vive.Core
