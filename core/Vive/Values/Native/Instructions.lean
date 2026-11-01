import Vive.Values.ValueInputs
import Vive.NativeViews
import Vive.Std.Native
import Vive.Values.Native.CallOperands
import Vive.Values.CallEffects
import Vive.Values.Parallel.Site
import Vive.Values.Native.Operands
import Vive.Values.Native.Target
import Vive.Values.Native.FixedTripCalls
import Vive.Values.CByteIO
import Vive.Values.WindowBounds
import Vive.Values.RangeBounds
import Vive.Values.WordNarrow.Shift
import Vive.Values.Optimize.LiteralBranches
import Vive.Values.Optimize.WordProducts
import Vive.Values.Optimize.MaskedRotate
import Vive.Values.Optimize.RelativeIndices
import Vive.Values.Optimize.Compaction.Close

/-! Render individual checked instructions as C statements. -/
open Vive.C (Statement)

namespace Vive.Values
namespace Native

open Target (clangX86Speed)

def Emitter.byteFits (e : Emitter) (pc view : Nat) (index : Arg) (width : Nat) :=
  match index with
  | .lit i => e.fixedBytes.admits pc view (i.toNat+width)
  | .reg i => e.fixedBytes.admitsIndex pc view i width || e.remaining.admits pc view index width ||
      e.fixedGroups.any (·.admits pc view i width)

/-- A C string has static storage duration. Three octal digits per byte
    keep arbitrary data independent of source encoding and adjacent digits. -/
private def byteString (data : Array UInt8) : String :=
  "\"" ++ String.mk (data.toList.flatMap fun b =>
    let n := b.toNat
    ['\\', (n / 64).digitChar, (n / 8 % 8).digitChar, (n % 8).digitChar]) ++ "\""

def Emitter.byteLiteralDecl (e : Emitter) (i : Nat) (literal : ByteLiteral) : String :=
  "  vv_bytes " ++ e.place i ++ " = { (const uint8_t *)" ++ byteString literal.data ++
    ", " ++ toString literal.data.size ++ " };"

def Emitter.contents (e : Emitter) (i : Nat) : Result String := do
  if let .ref _ ← e.typeAt i then return "(*" ++ e.place i ++ ")"
  return e.place i

open Instructions

private abbrev cond := C.branch

def Instructions.finiteFmaTarget := clangX86Speed ++ " && defined(__FMA__)"

private def shortByteRange (view : String) (layout : ByteLayout) : Arg → Option String
  | .lit i => (layout.literalEnd? i).map fun stop => view ++ ".len < UINT64_C(" ++ toString stop ++ ")"
  | .reg _ =>
    if layout == .u8 then some ("offset >= " ++ view ++ ".len") else
    let width := toString layout.bytes
    some (view ++ ".len < " ++ width ++ " || offset > " ++ view ++ ".len - " ++ width)

def Instructions.binExpr (namePrefix : String) (op : Bin) (x y : String) := C.binary op x y namePrefix

private def signedHalf (x : String) :=
  "((int32_t)(((uint32_t)(" ++ x ++ ") & UINT32_C(65535)) ^ UINT32_C(32768)) - INT32_C(32768))"

private def elemType (e : Emitter) (i : Nat) : Result Ty := do
  match ← e.typeAt i with
  | .buf t | .slots t | .compact t | .ref (.buf t) | .ref (.slots t) | .slice t => return t
  | _ => throw "expected native element storage"

/-- A faulting callee settled every actual slot it received. A caller's
    other live owners, in checker-defined unwind order, are its responsibility. -/
private def Emitter.cleanup (e : Emitter) (pc : Nat) (passed : List Nat) : Result (List Nat) := do
  let some live := e.proc.unwind[pc]? | throw s!"missing checked unwind plan at {e.proc.decl.name}:{pc}"
  return live.filter fun i => !passed.contains i

def Emitter.cleanups (e : Emitter) (code : List (Instr × Nat)) : Result (List (List Nat)) := do
  let mut plans := []
  for (ins,pc) in code do
    if let some args := ins.faultArgs e.faulty then
      let plan ← e.cleanup pc args
      unless plans.contains plan do plans := plans ++ [plan]
  return plans

def Emitter.faultJump (e : Emitter) (plans : List (List Nat)) (pc : Nat) (args : List Nat) :
    Result Statement := do
  return .jump ("F" ++ toString (plans.idxOf (← e.cleanup pc args)))

/-- Group literals into lines. Only 64-bit entries need an unsigned suffix. -/
def Instructions.tableDeclaration (words : Array UInt64) (width : WordWidth) : String := Id.run do
  let mut rows := #[]
  let mut row := #[]
  let suffix := if width == .u64 then "ULL" else ""
  for w in words do
    row := row.push (toString w ++ suffix)
    if row.size == 24 then
      rows := rows.push ("    " ++ String.intercalate "," row.toList)
      row := #[]
  unless row.isEmpty do rows := rows.push ("    " ++ String.intercalate "," row.toList)
  return "static const uint" ++ toString width.bits ++ "_t table[] = {\n" ++
    String.intercalate ",\n" rows.toList ++ "\n  };"

private def scalarExpression (e : Emitter) (op : ScalarInstr) : String := Id.run do
  let r := e.place
  let load := fun (p : IEEE.Precision) i => "vv_ieee_" ++ p.spelling ++ "(" ++ r i ++ ")"
  let bits := fun (p : IEEE.Precision) value =>
    "vv_ieee_bits" ++ toString p.width ++ "(" ++ value ++ ")"
  let cast := fun (p : IEEE.Precision) value => (if p == .binary32 then "(float)" else "(double)") ++ value
  match op with
  | .octetOfWord a => return "(uint8_t)(" ++ e.arg a ++ ")"
  | .wordOfOctet i => return "(uint64_t)" ++ e.place i
  | .readOctet i => return "*" ++ e.place i
  | .fromBits _ a => return e.arg a
  | .ofWord p a => return bits p (cast p (e.arg a))
  | .bits _ i => return r i
  | .convert p q i => return bits q (cast q (load p i))
  | .neg p i => return r i ++ " ^ UINT64_C(" ++ toString (2^(p.width-1)) ++ ")"
  | .sqrt p i =>
    let fn := if p == .binary32 then "sqrtf(" else "sqrt("
    return bits p (fn ++ load p i ++ ")")
  | .binary p fn i j =>
    let token := match fn with | .add => " + " | .sub => " - " | .mul => " * " | .div => " / "
    return bits p (load p i ++ token ++ load p j)
  | .fma p i j k =>
    let fn := if p == .binary32 then "fmaf(" else "fma("
    return bits p (fn ++ String.intercalate ", " ([i,j,k].map (load p)) ++ ")")

private def Emitter.joinName (e : Emitter) (pc : Nat) : String :=
  procName e.layout.namePrefix e.names e.proc.decl.name ++ "_joined_" ++ toString pc

def Emitter.joinTrampoline (e : Emitter) (p : Checked) (s : Parallel.Site) : Result String := do
  let name := e.joinName s.gate
  let callee ← lookupProc p s.left.name
  let values := e.inputsByName[s.left.name]?.getD []
  let channel := p.procs.any fun q => q.code.any fun
    | .step (.protocol (.inl _)) .. => true
    | _ => false
  let fields := callee.decl.args.zipIdx.map fun (formal,j) =>
    let field := if values.contains j then " s" else " *s"
    let qual := if !values.contains j && formal.ty.isBorrowed && formal.live then "const " else ""
    "  " ++ qual ++ e.layout.ctype formal.ty ++ field ++ toString j ++ ";"
  let args := s.left.slots.zipIdx.map fun (_,j) => "frame->s" ++ toString j
  let invoke := procName e.layout.namePrefix e.names s.left.name ++ "(" ++ String.intercalate ", "
    ((if e.frames.banked s.left.name then ["frame->banks"] else []) ++ args) ++ ")"
  return String.intercalate "\n" (["typedef struct {"] ++ (if e.frames.banked s.left.name then ["  struct vive_row *const *banks;"] else []) ++ fields ++ (if channel then ["  struct vive_channel_observation channel;"] else []) ++ ["  bool ok;", "} " ++ name ++ "_frame;",
    "static void *" ++ name ++ "(void *arg) {", "  " ++ name ++ "_frame *frame = arg;",
    "  if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, NULL)) abort();",
    (if channel then "  vive_channel_local = frame->channel;\n" else "") ++ "  frame->ok = " ++ invoke ++ ";", "  return NULL;", "}"])

def Emitter.joined (e : Emitter) (p : Checked) (s : Parallel.Site) : Result Statement := do
  let name := e.joinName s.gate
  let channel := p.procs.any fun q => q.code.any fun
    | .step (.protocol (.inl _)) .. => true
    | _ => false
  let fields := String.intercalate ", " (e.bankActuals s.left.name s.left.slots ++ (← e.joinActuals p s.left) ++
    (if channel then ["vive_channel_local"] else []) ++ ["false"])
  let right := procName e.layout.namePrefix e.names s.right.name ++ "(" ++
    String.intercalate ", " (e.bankActuals s.right.name s.right.slots ++ (← e.joinActuals p s.right)) ++ ")"
  let total := e.proc.decl.body[s.gate]!.totalFork
  if total then
    let left := e.frames.silent[s.left.name]?
    let rhs := e.frames.silent[s.right.name]?
    if let some l := left then
      if let some r := rhs then return go (s.continuation l r)
      return cond right (s.continuation l true) (s.continuation l false)
    if let some r := rhs then
      let args := e.bankActuals s.left.name s.left.slots ++ (← e.joinActuals p s.left)
      let call := procName e.layout.namePrefix e.names s.left.name ++ "(" ++ String.intercalate ", " args ++ ")"
      let edge := cond "ok" (s.continuation true r) (s.continuation false r)
      if channel then
        return "{ struct vive_channel_observation saved = vive_channel_local; bool ok = " ++ call ++ "; vive_channel_local = saved; " ++ edge ++ " }"
      return cond call (s.continuation true r) (s.continuation false r)
  let mayWait := p.procs.any fun q => q.code.any fun
    | .step (.protocol (.inl (.recvWord true _))) .. | .step (.protocol (.inl (.sendWord true _))) ..
    | .step (.protocol (.inl (.channel (.send true _)))) .. | .step (.protocol (.inl (.channel (.recv true _)))) ..
    | .step (.protocol (.inr (.inl .poll))) .. => true
    | _ => false
  let failed := if !total then go s.unstarted else if mayWait then "_Exit(70);" else
    Statement.text ("{ " ++ name ++ "(&frame); " ++ (if channel then "vive_channel_local = frame.channel; " else "") ++ "thread_started = false; }")
  return Statement.join "\n" ["{", "  bool thread_started = true;", "  " ++ name ++ "_frame frame = { " ++ fields ++ " };", "  pthread_t thread;",
    "  if (pthread_create(&thread, NULL, " ++ name ++ ", &frame)) " ++ failed,
    "  bool right_ok = " ++ right ++ ";", "  if (thread_started && pthread_join(thread, NULL)) abort();",
    "  if (frame.ok) { " ++ cond "right_ok" s.both s.leftOnly ++ " }",
    "  " ++ cond "right_ok" s.rightOnly s.neither, "}"]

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
    s!"    (({available} && VV_DIRECT_ROTATE({width})) || high == 0 || __builtin_constant_p(shift))))) " ++ "{",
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

/-- A select that returns the lesser or greater of its two unsigned operands. -/
def Instructions.extremumSymbol? (cmp : Cmp) (x y yes no : Arg) : Option String :=
  if StoredWord.selectsMin cmp x y yes no then some "vv_word_min"
  else if StoredWord.selectsMin cmp x y no yes then some "vv_word_max"
  else none

def Instructions.emitOp (p : Checked) (e : Emitter) (plans : List (List Nat)) (pc : Nat) (op : Op) (yes no : Nat)
    (window : Option (Window.Plan e.proc)) (ranges : Range.Plan e.proc) (hot : Bool)
    (precheckedByte : Bool := false) (fitsBinary32 : Bool := false) (ownerInBounds := false) : Result Statement := do
  let r := e.place
  let a := e.arg
  let success := fun (stmt : String) => stmt ++ " " ++ go yes
  let guarded := fun test stmt => "if (!(" ++ test ++ ")) " ++ go no ++ " " ++ success stmt
  match op with
  | .scalar i instr =>
    let assign := r i ++ " = " ++ scalarExpression e instr ++ ";"
    if let .octetOfWord x := instr then return guarded (a x ++ " <= UINT8_MAX") assign
    if let .fromBits .binary32 x := instr then
      unless fitsBinary32 do return guarded (a x ++ " <= UINT32_MAX") assign
    return success assign
  | .set i x =>
    if e.discardedDivResults.contains i then return go yes
    return success (r i ++ " = " ++ a x ++ ";")
  | .countZeros side i x =>
    let expr := match x with
      | .lit v => a (.lit (side.count v))
      | .reg _ => (if side == .high then "vv_clz64(" else "vv_ctz64(") ++ a x ++ ")"
    return success (r i ++ " = " ++ expr ++ ";")
  | .bin f i x y =>
    if let some pair := WordProducts.followedBy? e.proc f i x y yes then
      return "{ const vv_product_words product = vv_word_product(" ++ a x ++ ", " ++ a y ++ "); " ++
        r pair.high ++ " = product.hi; " ++ r pair.low ++ " = product.lo; " ++ go pair.finish ++ " }"
    if let .mul := f then
      if e.signedProducts.admits pc x y then
        let wide := success (r i ++ " = " ++ binExpr e.layout.namePrefix f (a x) (a y) ++ ";")
        let signed := success (r i ++ " = (uint64_t)(int64_t)(" ++ signedHalf (a x) ++ " * " ++ signedHalf (a y) ++ ");")
        return .target clangX86Speed signed wide
    if let (.shr, .reg j, .lit k) := (f,x,y) then
      if let some rule := WordNarrow.shift? e.narrowWords j k then
        let expr := match rule with
          | .word32 n => "(uint32_t)(" ++ r j ++ ") >> " ++ toString n
          | .zero => "UINT64_C(0)"
        return success (r i ++ " = " ++ expr ++ ";")
    let scalar := success (r i ++ " = " ++ binExpr e.layout.namePrefix f (a x) (a y) ++ ";")
    if let some rotate := MaskedRotate.afterShift? e.proc f i x y yes then
      let fast := Statement.whenTarget
        "defined(__OPTIMIZE__) && (defined(__clang__) || (defined(__GNUC__) && !defined(__OPTIMIZE_SIZE__)))"
        (e.maskedRotate i x y rotate)
      return fast ++ "\n" ++ scalar
    return scalar
  | .divmod q rem x y =>
    if y == .lit 0 then return go no
    let writes := [(q, "n / d"), (rem, "n % d")].filterMap fun (dst, expr) =>
      if e.discardedDivResults.contains dst then none else some (r dst ++ " = " ++ expr ++ ";")
    if writes.isEmpty then return guarded (a y ++ " != 0") ""
    return "{ const uint64_t n = " ++ a x ++ ", d = " ++ a y ++ "; " ++
      guarded "d != 0" (String.intercalate " " writes) ++ " }"
  | .bank op =>
    match op with
    | .save i value => return success s!"vive_save({e.bank i}, {a value});"
    | .restore dst i => return cond s!"vive_restore({e.bank i}, &{r dst})" yes no
    | .clear _ => return go yes
    | .copy dst offset src start count =>
      return cond s!"vive_copy_cells({r dst}.data, {r dst}.len, {a offset}, {r src}.data, {r src}.len, {a start}, {a count}, false)" yes no
    | .views i body => return Statement.join " " (NativeViews.emitCells (r i ++ ".data") (r i ++ ".len") yes no body)
    | .cleanup =>
      let owners := e.proc.unwind[pc]!.filter fun i => e.proc.decl.slots[i]!.ty == .owner
      let drops := owners.map fun i => e.layout.drop .owner (r i)
      let forget := if e.banked then ((List.range e.proc.decl.slots.length).filter (fun i => !ValueInputs.retained e.proc.decl i && e.flow.saved i)).map fun i => s!"vive_forget_saved({e.bank i});" else []
      return success (String.intercalate " " (drops ++ forget))
    | _ => throw "expected a bank operation"
  | .choice => return cond "vive_branch" yes no
  | .protocol op =>
    match ← Vive.Std.Native.lower op r with
    | .test expr => return cond expr yes no
    | .step code ok => return Statement.join " " (code.map Statement.text ++ [go (if ok then yes else no)])
    | .system _ => throw "expected a library operation"
  | .joinStart => e.joined p (← Parallel.site e.proc pc)
  | .cmp f x y =>
    let test := C.compare f (a x) (a y)
    if let some choice := LiteralBranches.find? e.proc yes no then
      unless e.discardedDivResults.contains choice.onTrue.dst do
        let mask := LiteralBranches.mask choice.onTrue.value choice.onFalse.value
        return r choice.onTrue.dst ++ " = " ++ a (.lit choice.onFalse.value) ++
          " ^ ((UINT64_C(0) - (uint64_t)(" ++ test ++ ")) & " ++ a (.lit mask) ++ "); " ++ go choice.onTrue.finish
    return cond test yes no
  | .select f dst x y t v =>
    let symbol := if e.narrowWordExtrema then Instructions.extremumSymbol? f x y t v else none
    let value := match symbol with
      | some symbol => symbol ++ "(" ++ a x ++ ", " ++ a y ++ ")"
      | none => "vv_select(" ++ C.compare f (a x) (a y) ++ ", " ++ a t ++ ", " ++ a v ++ ")"
    return success (r dst ++ " = " ++ value ++ ";")
  | .lookup index t =>
    let i := r index
    return "{\n  " ++ tableDeclaration t.words t.width ++ "\n  " ++
      guarded (i ++ " < UINT64_C(" ++ toString t.words.size ++ ")") (i ++ " = table[" ++ i ++ "];") ++ "\n}"
  | .move src dst =>
    let exchange := if e.banked then s!"vive_swap_banks({e.bank src}, {e.bank dst}); " else ""
    return success (exchange ++ e.layout.transfer (← e.typeAt src) (r dst) (r src))
  | .drop i =>
    let type ← e.typeAt i
    return success (e.layout.drop type (r i))
  | .pack dst fields =>
    if e.recordFields.any (·.root == dst) then return go yes
    let assigns ← fields.zipIdx.mapM fun (i,f) => do
      return e.layout.transfer (← e.typeAt i) (r dst ++ ".f" ++ toString f) (r i)
    return success (if assigns.isEmpty then r dst ++ ".unused = 0;" else String.intercalate " " assigns)
  | .unpack src fields =>
    if e.recordFields.any (·.root == src) then return go yes
    let assigns ← fields.zipIdx.mapM fun (i,f) => do
      return e.layout.transfer (← e.typeAt i) (r i) (r src ++ ".f" ++ toString f)
    return success (String.intercalate " " assigns)
  | .alloc i n =>
    let allocate := s!"vv_owner_new(&{r i}, {a n})"
    if e.banked then return guarded (s!"vive_allocation_allowed({e.bank i}, {a n}) && {e.bank i}->next != UINT64_MAX && " ++ allocate) s!"vv_issue_owner({e.bank i}, &{r i});"
    return cond allocate yes no
  | .fromWords i words =>
    let initial := if words.isEmpty then "NULL" else
      "(const uint64_t[]){" ++ String.intercalate ", " (words.map a) ++ "}"
    let allocate := s!"vv_owner_from(&{r i}, {initial}, {words.length})"
    if e.banked then return guarded (s!"vive_allocation_allowed({e.bank i}, {words.length}) && {e.bank i}->next != UINT64_MAX && " ++ allocate) s!"vv_issue_owner({e.bank i}, &{r i});"
    return cond allocate yes no
  | .store i idx val =>
    let write := r i ++ ".data[" ++ a idx ++ "] = " ++ a val ++ ";"
    return if ownerInBounds || e.flow.bounded[pc]?.getD false || ranges.admits hot pc i idx || e.stores.any (·.admits pc i idx) then success write else guarded (a idx ++ " < " ++ r i ++ ".len") write
  | .load dst i idx | .byteLoad dst i idx .u8 =>
    let src ← e.contents i
    let read := r dst ++ " = " ++ src ++ ".data[" ++ a idx ++ "];"
    let bounded : Bool := match op with
      | .load .. => ownerInBounds || e.flow.bounded[pc]?.getD false || window.any (·.admits pc i idx) || ranges.admits hot pc i idx
      | _ => precheckedByte || ranges.admits hot pc i idx || e.byteFits pc i idx 1
    return if bounded then success read else guarded (a idx ++ " < " ++ src ++ ".len") read
  | .octetFind dst src needle reverse =>
    let view := r src
    let direction := if reverse then "true" else "false"
    return "{ size_t at = vv_octet_find(&" ++ view ++ ", " ++ r needle ++ ", " ++ direction ++ "); " ++
      guarded ("at != " ++ view ++ ".len") (r dst ++ " = at;") ++ " }"
  | .byteLoad dst i idx layout | .octetLoad dst i idx layout =>
    let src := r i
    let octets := match op with | .octetLoad .. => true | _ => false
    let address := if octets then "((const uint8_t *)" ++ src ++ ".data + offset)" else src ++ ".data + offset"
    let some short := shortByteRange src layout idx | return go no
    let guard := if !octets && (precheckedByte || e.byteFits pc i idx layout.bytes) then [] else ["  if (" ++ short ++ ") " ++ go no]
    return Statement.join "\n" <| (["{", "  const uint64_t offset = " ++ a idx ++ ";"] : List Statement) ++ guard ++
      (readElement layout address).map Statement.text ++ ["  " ++ success (r dst ++ " = value;"), "}"]
  | .byteStore i idx val .u8 =>
    let inside := precheckedByte || ranges.admits hot pc i idx || e.byteFits pc i idx 1
    let valueFits := e.storedWords.admits pc val .u8
    let tests := (if inside then [] else [a idx ++ " < " ++ r i ++ ".len"]) ++
      (if valueFits then [] else [a val ++ " <= UINT8_MAX"])
    let write := r i ++ ".data[" ++ a idx ++ "] = (uint8_t)" ++ a val ++ ";"
    return if tests.isEmpty then success write else guarded (String.intercalate " && " tests) write
  | .byteStore i idx val layout =>
    let dst := r i
    let some short := shortByteRange dst layout idx | return go no
    let tests := (if precheckedByte || e.byteFits pc i idx layout.bytes then [] else [short]) ++
      (if e.storedWords.admits pc val layout then [] else (oversizedElement layout).toList)
    let guards := if tests.isEmpty then [] else ["  if (" ++ String.intercalate " || " tests ++ ") " ++ go no]
    return Statement.join "\n" <| (["{", "  const uint64_t offset = " ++ a idx ++ ";",
      "  const uint64_t value = " ++ a val ++ ";"] : List Statement) ++ guards ++
      (writeElement layout (dst ++ ".data + offset")).map Statement.text ++ ["  " ++ go yes, "}"]
  | .openSpan dst i start count =>
    let src ← e.contents i
    return cond ("vv_span_open(&" ++ r dst ++ ", " ++ src ++ ".data, " ++ src ++ ".len, " ++
      a start ++ ", " ++ a count ++ ")") yes no
  | .openSlice dst src start count =>
    let store ← e.contents src
    let elem := e.layout.ctype (← elemType e dst)
    let source ← match ← e.typeAt src with
      | .compact _ | .ref (.compact _) => pure ("vv_compact_slice_open(&" ++ r dst ++ ", &" ++ store)
      | _ => pure ("vv_slice_open(&" ++ r dst ++ ", " ++ store ++ ".data, " ++ store ++ ".len")
    return cond (source ++ ", " ++ a start ++ ", " ++ a count ++ ", sizeof(" ++ elem ++ "))") yes no
  | .equalWordSlices dst left right =>
    return success (s!"{r dst} = vv_word_slices_equal(&{r left}, &{r right});")
  | .borrowLocal dst src => return success (r dst ++ " = &" ++ r src ++ ";")
  | .borrowField dst src f => return success (r dst ++ " = &" ++ r src ++ "->f" ++ toString f ++ ";")
  | .readRef dst src => return success (r dst ++ " = *" ++ r src ++ ";")
  | .borrowCell dst i idx =>
    let store ← e.contents i
    let test ← match ← e.typeAt i with
      | .buf _ | .ref (.buf _) | .slice _ => pure (a idx ++ " < " ++ store ++ ".len")
      | .slots _ | .ref (.slots _) => pure ("vv_slots_has(&" ++ store ++ ", " ++ a idx ++ ")")
      | _ => throw "expected element storage"
    let cell := e.layout.typedCell (← elemType e i) store (a idx) true
    return guarded test (r dst ++ " = &" ++ cell ++ ";")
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
  | .init i n | .reserve i n =>
    let args := "(&" ++ r i ++ ", " ++ a n
    if (← e.typeAt i) == .owner then
      let gate := if e.banked then s!"vive_allocation_allowed({e.bank i}, {a n}) && " else ""
      return cond (gate ++ "vv_owner_grow" ++ args ++ ")") yes no
    let elem ← elemType e i
    let operation := match op, ← e.typeAt i with
      | .init .., _ => "buffer_init" | _, .slots _ => "slots_reserve" | _, _ => "buffer_reserve"
    return cond (e.layout.storeFunction elem operation ++ args ++ e.layout.storeArgs elem ++ ")") yes no
  | .shrinkTo i floor =>
    let elem ← elemType e i
    let shrink := e.layout.storeFunction elem "buffer_shrink_to"
    return cond (shrink ++ "(&" ++ r i ++ ", " ++ a floor ++ e.layout.storeArgs elem ++ ")") yes no
  | .len dst i | .slen dst i =>
    let store ← e.contents i
    let length := match ← e.typeAt i with
      | .compact _ | .ref (.compact _) => "vv_compact_unread(&" ++ store ++ ")"
      | _ => store ++ ".len"
    return success (r dst ++ " = " ++ length ++ ";")
  | .sfind dst i start limit =>
    return success (r dst ++ " = vv_slots_find(&" ++ (← e.contents i) ++ ", " ++ a start ++ ", " ++ a limit ++ ");")
  | .smask dst i start =>
    return success (r dst ++ " = vv_slots_mask(&" ++ (← e.contents i) ++ ", " ++ a start ++ ");")
  | .capacity dst i | .scap dst i => return success (r dst ++ " = " ++ (← e.contents i) ++ ".cap;")
  | .put i elem =>
    let place := e.layout.typedCell (← elemType e i) (r i) (r i ++ ".len++")
    return guarded (r i ++ ".len < " ++ r i ++ ".cap") (e.layout.transfer (← elemType e i) place (r elem))
  | .take i elem =>
    let place := e.layout.typedCell (← elemType e i) (r i) ("--" ++ r i ++ ".len")
    return guarded (r i ++ ".len != 0") (e.layout.transfer (← elemType e i) (r elem) place)
  | .exchange i idx elem =>
    let t ← elemType e i
    let cell := e.layout.typedCell t (r i) (a idx)
    return guarded (a idx ++ " < " ++ r i ++ ".len")
      (← e.layout.exchange p t cell (r elem))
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
    return guarded test (← e.layout.exchange p t x y)
  | .reverseRange i first count =>
    let t ← elemType e i
    let cell := e.layout.typedCell t (r i)
    let exchange ← e.layout.exchange p t (cell "lo + k") (cell "lo + n - 1 - k")
    let blockStart := match t with
      | .word | .owner => "n < 2 ? 0 : vv_reverse_blocks(&" ++ cell "lo" ++ ", n, sizeof(" ++ e.layout.ctype t ++ "))"
      | _ => "0"
    let length := r i ++ ".len"
    return guarded (a first ++ " <= " ++ length ++ " && " ++ a count ++ " <= " ++ length ++ " - " ++ a first)
      ("{ size_t lo = " ++ a first ++ ", n = " ++ a count ++
       "; for (size_t k = " ++ blockStart ++ "; k < n / 2; ++k) { " ++ exchange ++ " } }")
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
  | .sinit i n =>
    let elem ← elemType e i
    return cond (e.layout.storeFunction elem "slots_init" ++ "(&" ++ r i ++ ", " ++ a n ++ e.layout.storeArgs elem ++ ")") yes no
  | .shas i idx =>
    return cond ("vv_slots_has(&" ++ (← e.contents i) ++ ", " ++ a idx ++ ")") yes no
  | .sput i idx elem =>
    let cell := e.layout.typedCell (← elemType e i) (r i) (a idx)
    return guarded ("vv_slots_vacant(&" ++ r i ++ ", " ++ a idx ++ ")")
      (e.layout.transfer (← elemType e i) cell (r elem) ++ " vv_slots_occupy(&" ++ r i ++ ", " ++ a idx ++ ");")
  | .stake i idx elem =>
    let cell := e.layout.typedCell (← elemType e i) (r i) (a idx)
    return guarded ("vv_slots_has(&" ++ r i ++ ", " ++ a idx ++ ")")
      (e.layout.transfer (← elemType e i) (r elem) cell ++ " vv_slots_vacate(&" ++ r i ++ ", " ++ a idx ++ ");")
  | .srotate table first cut stop => do
    let elem := e.layout.ctype (← elemType e table)
    return cond (s!"vv_slots_rotate(&{r table}, {a first}, {a cut}, {a stop}, sizeof({elem}))") yes no
  | .smoveWithin table first stop dest => do
    let elem := e.layout.ctype (← elemType e table)
    return cond (s!"vv_slots_move_within(&{r table}, {a first}, {a stop}, {a dest}, sizeof({elem}))") yes no
  | .smove src fromIdx dst toIdx =>
    let t ← elemType e src
    let cell := e.layout.typedCell t
    let ok := "vv_slots_has(&" ++ r src ++ ", " ++ a fromIdx ++ ") && vv_slots_vacant(&" ++ r dst ++ ", " ++ a toIdx ++ ")"
    return guarded ok (e.layout.transfer t (cell (r dst) (a toIdx)) (cell (r src) (a fromIdx)) ++ " " ++
      "vv_slots_occupy(&" ++ r dst ++ ", " ++ a toIdx ++ "); vv_slots_vacate(&" ++ r src ++ ", " ++ a fromIdx ++ ");")
  | .hash .. | .hashRef .. | .equal .. | .compareKeys .. | .relateRefs .. => throw "native: key derivation was not lowered"
  | .call name _ args windows =>
    let callee ← lookupProc p name
    let (actuals, guards) ← e.callActuals name callee.decl.args args windows
    let check : Statement := if guards.isEmpty then "" else "if (" ++ String.intercalate " || " guards.toList ++ ") " ++ go no ++ " "
    let target := procName e.layout.namePrefix e.names name ++ (if e.direct.contains pc then "_full" else "")
    let identity := args == List.range e.argumentCount
    let banks := if identity && e.frames.banked name then ["banks"] else e.bankActuals name args
    let arguments := "(" ++ String.intercalate ", " (banks ++ actuals.toList) ++ ")"
    let invocation := target ++ arguments
    if let some tail := e.frames.tails[(e.proc.decl.name,pc)]? then
      match tail with
      | .restart => return go 0
      | .sameABI => return "{\n#if defined(__clang__) && __has_attribute(musttail)\n__attribute__((musttail))\n#endif\nreturn " ++ invocation ++ "; }"
      | .direct => return "return " ++ invocation ++ ";"
    if e.finiteCaller.any (fun c => c.calls.lookup pc == some name) && !e.direct.contains pc then
      let selected := "vv_finite_inputs ? " ++ target ++ "_finite" ++ arguments ++ " : " ++ invocation
      return check ++ Statement.target finiteFmaTarget (cond selected yes no) (cond invocation yes no)
    let channel := callee.decl.capabilities.entry.1.2
    if !e.proc.decl.body[pc]!.tailCall && (channel.tx || channel.rx) then
      let fault : Statement ← if e.faulty.contains name then do
        pure (" if (status < 0) " ++ (← e.faultJump plans pc args)) else pure ""
      return check ++ "{ struct vive_channel_observation saved = vive_channel_local; int status = " ++
        invocation ++ "; vive_channel_local = saved;" ++ fault ++ " " ++ cond "status" yes no ++ " }"
    unless e.faulty.contains name do
      let call := cond invocation yes no
      if !e.direct.contains pc && (e.inlineCalls.contains pc || FixedTripCalls.selects e.proc callee args) then
        return check ++ Statement.target clangX86Speed ("[[clang::always_inline]] " ++ call) call
      return check ++ call
    return check ++ "{ int status = " ++ invocation ++ "; if (status < 0) " ++ (← e.faultJump plans pc args) ++
      " " ++ cond "status" yes no ++ " }"

end Native
end Vive.Values
