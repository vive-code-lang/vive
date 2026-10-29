import Vive.Values.Tabulate
import Vive.Values.CLayout
import Vive.Values.Native.Workers
import Vive.Values.Native.HostABI
import Vive.Values.Native.Target
import Vive.Values.Native.Statement
import Vive.Values.Foreign
import Vive.Values.PackedLane
import Vive.Values.CByteIO
import Vive.Values.BytePrefix
import Vive.Values.WindowBounds
import Vive.Values.RangeBounds
import Vive.Values.WordInputs.Select
import Vive.Values.RemainingPlan
import Vive.Values.FixedBytePlan
import Vive.Values.StoredWordPlan
import Vive.Values.Optimize.CountedAccess
import Vive.Values.SignedProductPlan
import Vive.Values.StripLoop
import Vive.Values.WordNarrow
import Vive.Values.Optimize.ShiftRuns
import Vive.Values.Optimize.ByteMoveRuns
import Vive.Values.Optimize.RepeatedStores
import Vive.Values.Optimize.IndexedFill
import Vive.Values.SlotUse
import Vive.Values.Optimize.LiteralBranches
import Vive.Values.Optimize.WordProducts
import Vive.Values.Optimize.MaskedRotate
import Vive.Values.Optimize.CounterCycles
import Vive.Values.Optimize.LoadRuns
import Vive.Values.CallBounds.Plan
import Vive.Values.CursorBounds
import Vive.Values.Optimize.Compaction.Close
import Vive.Values.Optimize.Compaction.Vacancy

/-! Emit a reachable specialization of checked Core values. There is no
container policy here: buffers provide checked storage, while calls, growth
calculations and element construction come from the compiled source. -/
namespace Vive.Values
namespace Native

open HostABI (cParameters)
open Target (clangX86Speed gccX86Speed)

private def lookupProc (p : Checked) (name : String) : Result CheckedProc := do
  let some proc := p.procs.find? (·.decl.name == name) | throw ("unknown value procedure: " ++ name)
  return proc

private def procName (namePrefix : String) (names : List String) (name : String) := namePrefix ++ "p_" ++ toString (names.idxOf name)

private def Emitter.byteFits (e : Emitter) (pc view : Nat) (index : Arg) (width : Nat) :=
  match index with
  | .lit i => e.fixedBytes.admits pc view (i.toNat+width)
  | .reg i => e.remaining.admits pc view index width || e.fixedGroups.any (·.admits pc view i width)

private def Emitter.typeAt (e : Emitter) (i : Nat) : Result Ty := do
  let some s := e.proc.decl.slots[i]? | throw s!"invalid native value slot {i}"
  return s.ty

private def Emitter.place (e : Emitter) (i : Nat) : String :=
  if e.valueInputs.contains i then "a" ++ toString i
  else if i < e.argumentCount then "(*a" ++ toString i ++ ")"
  else if let some (root, field) := e.recordFields.findSome? (fun p => (p.field? i).map (p.root, ·)) then
    "((*a" ++ toString root ++ ").f" ++ toString field ++ ")"
  else "s" ++ toString i

private def Emitter.arg (e : Emitter) : Arg → String
  | .lit w => "UINT64_C(" ++ toString w ++ ")"
  | .reg i => if e.lowWords.contains i then "((uint64_t)" ++ e.place i ++ ")" else e.place i

private def Emitter.contents (e : Emitter) (i : Nat) : Result String := do
  if let .ref _ ← e.typeAt i then return "(*" ++ e.place i ++ ")"
  return e.place i

private def label (pc : Nat) := "L" ++ toString pc
private def go (pc : Nat) := Statement.jump (label pc)
private def cond (test : String) (yes no : Nat) :=
  "if (" ++ test ++ ") " ++ go yes ++ " " ++ go no

private def shortByteRange (view : String) (layout : ByteLayout) : Arg → Option String
  | .lit i => (layout.literalEnd? i).map fun stop => view ++ ".len < UINT64_C(" ++ toString stop ++ ")"
  | .reg _ =>
    let width := toString layout.bytes
    some (view ++ ".len < " ++ width ++ " || offset > " ++ view ++ ".len - " ++ width)

private def signedName (namePrefix : String) (width : WordWidth) := namePrefix ++ "ashr" ++ toString width.bits

private def binExpr (namePrefix : String) (op : Bin) (x y : String) := match op with
  | .add => x ++ " + " ++ y | .sub => x ++ " - " ++ y | .mul => x ++ " * " ++ y
  | .mulHi => s!"vv_word_product({x}, {y}).hi"
  | .xor => x ++ " ^ " ++ y | .band => x ++ " & " ++ y | .bor => x ++ " | " ++ y
  | .shr => x ++ " >> (" ++ y ++ " & 63)" | .shl => x ++ " << (" ++ y ++ " & 63)"
  | .order => "(" ++ x ++ " >= " ++ y ++ ") + (" ++ x ++ " > " ++ y ++ ")"
  | .ashr width => s!"{signedName namePrefix width}({x}, {y})"

/-- GCC and Clang implement arithmetic right shift for negative signed integers.
    Other targets use the unsigned identity (bits xor sign) / 2^k - sign / 2^k. -/
private def signedHelper (namePrefix : String) (width : WordWidth) : String :=
  let bits := width.bits
  String.intercalate "\n" [
    "static inline uint64_t " ++ signedName namePrefix width ++ "(uint64_t raw, uint64_t amount) {",
    s!"  const unsigned k = (unsigned)(amount & {bits - 1});",
    s!"  const uint{bits}_t bits = (uint{bits}_t)raw;",
    "#if !defined(VV_SIGNED_PORTABLE) && (defined(__clang__) || defined(__GNUC__)) && ((-2 >> 1) == -1)",
    s!"  int{bits}_t value;",
    "  (memcpy)(&value, &bits, sizeof value);",
    "  return (uint64_t)(int64_t)(value >> k);",
    "#else",
    s!"  const uint64_t sign = UINT64_C({(2 ^ (bits - 1) : Nat)});",
    "  return (((uint64_t)bits ^ sign) >> k) - (sign >> k);",
    "#endif",
    "}"]

private def signedHalf (x : String) :=
  "((int32_t)(((uint32_t)(" ++ x ++ ") & UINT32_C(65535)) ^ UINT32_C(32768)) - INT32_C(32768))"

private def cmpExpr (op : Cmp) := match op with
  | .eq => " == " | .lt => " < " | .le => " <= "

private def elemType (e : Emitter) (i : Nat) : Result Ty := do
  match ← e.typeAt i with
  | .buf t | .slots t | .compact t | .ref (.buf t) | .ref (.slots t) | .slice t => return t
  | _ => throw "expected native element storage"

/-- A faulting callee settled every actual slot it received. A caller's
    other live owners, in checker-defined unwind order, are its responsibility. -/
private def Emitter.cleanup (e : Emitter) (pc : Nat) (passed : List Nat) : Result (List Nat) := do
  let some live := e.proc.unwind[pc]? | throw s!"missing checked unwind plan at {e.proc.decl.name}:{pc}"
  return live.filter fun i => !passed.contains i

private def Emitter.cleanups (e : Emitter) (code : List (Instr × Nat)) : Result (List (List Nat)) := do
  let mut plans := []
  for (ins,pc) in code do
    if let some args := ins.faultArgs e.faulty then
      let plan ← e.cleanup pc args
      unless plans.contains plan do plans := plans ++ [plan]
  return plans

private def Emitter.faultJump (e : Emitter) (plans : List (List Nat)) (pc : Nat) (args : List Nat) :
    Result Statement := do
  return .jump ("F" ++ toString (plans.idxOf (← e.cleanup pc args)))

/-- Group literals into lines. Only 64-bit entries need an unsigned suffix. -/
private def tableDeclaration (words : Array UInt64) (width : WordWidth) : String := Id.run do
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

private def Emitter.joinActuals (e : Emitter) (arm : Parallel.Arm) : List String :=
  let values := e.inputsByName[arm.name]?.getD []
  arm.slots.zipIdx.map fun (i, j) =>
    if values.contains j then e.place i else "&(" ++ e.place i ++ ")"

private def Emitter.joinTrampoline (e : Emitter) (s : Parallel.Site) : Result String := do
  let name := e.joinName s.gate
  let values := e.inputsByName[s.left.name]?.getD []
  let fields ← s.left.slots.zipIdx.mapM fun (i,j) => do
    let field := if values.contains j then " s" else " *s"
    return "  " ++ e.layout.ctype (← e.typeAt i) ++ field ++ toString j ++ ";"
  let args := s.left.slots.zipIdx.map fun (_,j) => "frame->s" ++ toString j
  let invoke := procName e.layout.namePrefix e.names s.left.name ++ "(" ++ String.intercalate ", " args ++ ")"
  return String.intercalate "\n" (["typedef struct {"] ++ fields ++ ["  bool ok;", "} " ++ name ++ "_frame;",
    "static void *" ++ name ++ "(void *arg) {", "  " ++ name ++ "_frame *frame = arg;",
    "  if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, NULL)) abort();",
    "  frame->ok = " ++ invoke ++ ";", "  return NULL;", "}"])

private def Emitter.joined (e : Emitter) (s : Parallel.Site) : Statement :=
  let name := e.joinName s.gate
  let fields := String.intercalate ", " (e.joinActuals s.left ++ ["false"])
  let right := procName e.layout.namePrefix e.names s.right.name ++ "(" ++
    String.intercalate ", " (e.joinActuals s.right) ++ ")"
  Statement.join "\n" ["{", "  " ++ name ++ "_frame frame = { " ++ fields ++ " };", "  pthread_t thread;",
    "  if (pthread_create(&thread, NULL, " ++ name ++ ", &frame)) " ++ go s.unstarted,
    "  bool right_ok = " ++ right ++ ";", "  if (pthread_join(thread, NULL)) abort();",
    "  if (frame.ok) { " ++ cond "right_ok" s.both s.leftOnly ++ " }",
    "  " ++ cond "right_ok" s.rightOnly s.neither, "}"]

/-- Keep observable intermediate words, including aliases with the result.
    The scalar path costs less when the shift count and the upper bits are unknown. -/
private def Emitter.maskedRotate (e : Emitter) (first : Nat) (x n : Arg)
    (run : MaskedRotate.Run) : Statement :=
  let width := run.width.bits
  let mask := s!"UINT32_C({2^width-1})"
  let r := e.place
  let (firstOp, secondOp) := if run.leftFirst then ("<<", ">>") else (">>", "<<")
  let rightShift := if run.leftFirst then s!"({width}u - incoming) & 63" else "incoming"
  let lines := ["{", "const uint64_t value = " ++ e.arg x ++ ", count = " ++ e.arg n ++ ";",
    "const unsigned incoming = (unsigned)count & 63;", s!"const unsigned shift = {rightShift};",
    s!"if (__builtin_constant_p(count) && (shift > {width} || __builtin_constant_p(value >> {width}))) " ++ "{",
    s!"{r first} = value {firstOp} incoming;", s!"{r run.complement} = UINT64_C({width}) - count;",
    s!"{r run.second} = value {secondOp} ({r run.complement} & 63);",
    s!"{r run.merged} = {r first} | {r run.second};",
    s!"if (shift <= {width}) " ++ "{",
    s!"  const uint32_t low = (uint32_t)value & {mask};",
    s!"  const unsigned k = shift & {width-1};",
    s!"  const uint32_t rotated = (low >> k) | (low << ((0u - k) & {width-1}));",
    s!"  {r run.result} = (rotated | (uint32_t)((value >> {width}) << ({width} - shift))) & {mask};",
    "} else " ++ s!"{r run.result} = (value >> shift) & {mask};"]
  Statement.text (String.intercalate "\n" lines ++ "\n") ++ go run.finish ++ " }\n}\n"

private def emitOp (p : Checked) (e : Emitter) (plans : List (List Nat)) (pc : Nat) (op : Op) (yes no : Nat)
    (window : Option (Window.Plan e.proc)) (ranges : Range.Plan e.proc) (hot : Bool)
    (precheckedByte : Bool := false) : Result Statement := do
  let r := e.place
  let a := e.arg
  let success := fun (stmt : String) => stmt ++ " " ++ go yes
  let guarded := fun test stmt => "if (!(" ++ test ++ ")) " ++ go no ++ " " ++ success stmt
  match op with
  | .scalar i instr =>
    let assign := r i ++ " = " ++ scalarExpression e instr ++ ";"
    if let .fromBits .binary32 x := instr then return guarded (a x ++ " <= UINT32_MAX") assign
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
  | .joinStart => return e.joined (← Parallel.site e.proc pc)
  | .cmp f x y =>
    let test := a x ++ cmpExpr f ++ a y
    if let some choice := LiteralBranches.find? e.proc yes no then
      unless e.discardedDivResults.contains choice.onTrue.dst do
        let mask := LiteralBranches.mask choice.onTrue.value choice.onFalse.value
        return r choice.onTrue.dst ++ " = " ++ a (.lit choice.onFalse.value) ++
          " ^ ((UINT64_C(0) - (uint64_t)(" ++ test ++ ")) & " ++ a (.lit mask) ++ "); " ++ go choice.onTrue.finish
    return cond test yes no
  | .select f dst x y t v => return success (r dst ++ " = vv_select(" ++ a x ++ cmpExpr f ++ a y ++
      ", " ++ a t ++ ", " ++ a v ++ ");")
  | .lookup index t =>
    let i := r index
    return "{\n  " ++ tableDeclaration t.words t.width ++ "\n  " ++
      guarded (i ++ " < UINT64_C(" ++ toString t.words.size ++ ")") (i ++ " = table[" ++ i ++ "];") ++ "\n}"
  | .move src dst => return success (e.layout.transfer (← e.typeAt src) (r dst) (r src))
  | .drop i => return success (e.layout.drop (← e.typeAt i) (r i))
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
  | .alloc i n => return cond ("vv_owner_new(&" ++ r i ++ ", " ++ a n ++ ")") yes no
  | .fromWords i words =>
    let initial := if words.isEmpty then "NULL" else
      "(const uint64_t[]){" ++ String.intercalate ", " (words.map a) ++ "}"
    return cond ("vv_owner_from(&" ++ r i ++ ", " ++ initial ++ ", " ++ toString words.length ++ ")") yes no
  | .store i idx val =>
    let write := r i ++ ".data[" ++ a idx ++ "] = " ++ a val ++ ";"
    return if ranges.admits hot pc i idx || e.stores.any (·.admits pc i idx) then success write else guarded (a idx ++ " < " ++ r i ++ ".len") write
  | .load dst i idx | .byteLoad dst i idx .u8 =>
    let src ← e.contents i
    let read := r dst ++ " = " ++ src ++ ".data[" ++ a idx ++ "];"
    let bounded : Bool := match op with
      | .load .. => window.any (·.admits pc i idx) || ranges.admits hot pc i idx
      | _ => precheckedByte || ranges.admits hot pc i idx || e.byteFits pc i idx 1
    return if bounded then success read else guarded (a idx ++ " < " ++ src ++ ".len") read
  | .byteLoad dst i idx layout =>
    let src := r i
    let some short := shortByteRange src layout idx | return go no
    let guard := if precheckedByte || e.byteFits pc i idx layout.bytes then [] else ["  if (" ++ short ++ ") " ++ go no]
    return Statement.join "\n" <| (["{", "  const uint64_t offset = " ++ a idx ++ ";"] : List Statement) ++ guard ++
      (readElement layout (src ++ ".data + offset")).map Statement.text ++ ["  " ++ success (r dst ++ " = value;"), "}"]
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
    if (← e.typeAt i) == .owner then return cond ("vv_owner_grow" ++ args ++ ")") yes no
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
    return guarded (a left ++ " < " ++ r i ++ ".len && " ++ a right ++ " < " ++ r i ++ ".len")
      (← e.layout.exchange p t x y)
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
  | .smove src fromIdx dst toIdx =>
    let t ← elemType e src
    let cell := e.layout.typedCell t
    let ok := "vv_slots_has(&" ++ r src ++ ", " ++ a fromIdx ++ ") && vv_slots_vacant(&" ++ r dst ++ ", " ++ a toIdx ++ ")"
    return guarded ok (e.layout.transfer t (cell (r dst) (a toIdx)) (cell (r src) (a fromIdx)) ++ " " ++
      "vv_slots_occupy(&" ++ r dst ++ ", " ++ a toIdx ++ "); vv_slots_vacate(&" ++ r src ++ ", " ++ a fromIdx ++ ");")
  | .hash .. | .hashRef .. | .equal .. | .compareKeys .. | .relateRefs .. => throw "native: key derivation was not lowered"
  | .call name _ args windows =>
    let callee ← lookupProc p name
    let valueInputs := e.inputsByName[name]?.getD []
    let mut actuals : Array String := #[]
    let mut guards : Array String := #[]
    for ((i, formal), pos) in (args.zip callee.decl.args).zipIdx do
      let parent := r i
      let address := if valueInputs.contains pos then "" else "&"
      if let some w := windows.find? (·.position == pos) then
        let start := a w.start
        let count := a w.count
        if w.needsBounds args windows then
          let test := match w.start, w.count with
            | .lit 0, _ => s!"{count} > {parent}.len"
            | .reg _, .lit _ => s!"{parent}.len < {count} || {start} > {parent}.len - {count}"
            | _, _ => s!"{start} > {parent}.len || {count} > {parent}.len - {start}"
          guards := guards.push test
        -- Empty windows keep the parent's pointer, including null or an extent
        -- ending at UINTPTR_MAX. Only nonempty ranges form an interior address.
        let data := s!"({count} ? {parent}.data + (size_t){start} : {parent}.data)"
        actuals := actuals.push (address ++ "(" ++ e.layout.ctype formal.ty ++ "){ " ++ data ++ ", (size_t)" ++ count ++ " }")
      else if (← e.typeAt i).reborrowsAs formal.ty then
        actuals := actuals.push (address ++ "(vv_bytes){ " ++ parent ++ ".data, " ++ parent ++ ".len }")
      else if formal.ty.isScalar && !valueInputs.contains pos && args.count i > 1 then
        -- Each read-only scalar actual gets a distinct C object at a restrict boundary.
        actuals := actuals.push ("&(" ++ e.layout.ctype formal.ty ++ "){ " ++ parent ++ " }")
      else actuals := actuals.push (address ++ parent)
    let check : Statement := if guards.isEmpty then "" else "if (" ++ String.intercalate " || " guards.toList ++ ") " ++ go no ++ " "
    let target := procName e.layout.namePrefix e.names name ++ (if e.direct.contains pc then "_full" else "")
    let invocation := target ++ "(" ++ String.intercalate ", " actuals.toList ++ ")"
    unless e.faulty.contains name do return check ++ cond invocation yes no
    return check ++ "{ int status = " ++ invocation ++ "; if (status < 0) " ++ (← e.faultJump plans pc args) ++
      " " ++ cond "status" yes no ++ " }"

private def Emitter.prototype (e : Emitter) (suffix : String := "") (outlined : Bool := false)
    (inlineRoot : Bool := false) : String :=
  let params := e.proc.decl.args.zipIdx.map fun (s,i) =>
    if e.valueInputs.contains i then
      (if s.ty.isByteView then "const " else "") ++ e.layout.ctype s.ty ++ " a" ++ toString i else
    (if s.ty.isBorrowed && s.live then "const " else "") ++ e.layout.ctype s.ty ++
      (if s.ty.isByteView then " *a" else " *restrict a") ++ toString i
  let qualifier := if outlined then "static __attribute__((noinline)) "
    else if !e.strips.isEmpty then "static\n#if " ++ gccX86Speed ++ "\n__attribute__((noinline,optimize(\"tree-loop-vectorize\",\"vect-cost-model=very-cheap\")))\n#else\ninline\n#endif\n"
    else if inlineRoot then "static inline\n#if (defined(__GNUC__) || defined(__clang__)) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)\n__attribute__((always_inline))\n#endif\n"
    else "static inline "
  qualifier ++ (if e.faulty.contains e.proc.decl.name then "int " else "bool ") ++ procName e.layout.namePrefix e.names e.proc.decl.name ++ suffix ++ "(" ++
    cParameters params ++ ")"

private def Emitter.tabulation (e : Emitter) (p : Checked) : Result (List String) := do
  let some spec := e.proc.decl.tabulate | return []
  let words ← tabulateWords p e.proc.decl.name spec.count spec.width.bits
  let slot := e.place 0
  return ["  " ++ tableDeclaration words spec.width,
    "  if (" ++ slot ++ " < UINT64_C(" ++ toString spec.count ++ ")) { " ++ slot ++ " = table[" ++ slot ++ "]; return true; }"]

/-- Definition locals cannot capture the external function being called. -/
private def foreignLocalPrefix (symbol : String) : String := Id.run do
  let mut stem := "vv_foreign_"
  while symbol.startsWith stem do stem := stem ++ "_"
  return stem

private def Emitter.foreignBody (e : Emitter) (symbol : String) : String := Id.run do
  let args := e.proc.decl.args.zipIdx
  let outputs := vacantParams args
  let stem := foreignLocalPrefix symbol
  let arg := fun (i : Nat) => stem ++ "arg" ++ toString i
  let out := fun (i : Nat) => stem ++ "out" ++ toString i
  let status := stem ++ "status"
  let params := args.map fun (s, i) => foreignObjectType (Foreign.param s) ++ " *restrict " ++ arg i
  let signature := "static inline bool " ++ procName e.layout.namePrefix e.names e.proc.decl.name ++ "(" ++
    cParameters params ++ ")"
  let temps := outputs.map fun (s, i) => "  " ++ foreignObjectType (Foreign.param s) ++ " " ++ out i ++ ";"
  let actuals := args.map fun (s, i) => if s.live then "*" ++ arg i else "&" ++ out i
  let copies := fun ok => (Foreign.exitWrites e.proc.decl outputs ok).map fun (_, i) =>
    "    *" ++ arg i ++ " = " ++ out i ++ ";"
  return signature ++ " {\n" ++ String.intercalate "\n"
    (["  /* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */"] ++ temps ++
     (if e.fpEnvironment then ["  vv_ieee_control " ++ stem ++ "env = vv_ieee_save();"] else []) ++
     ["  bool " ++ status ++ " = " ++ symbol ++ "(" ++ String.intercalate ", " actuals ++ ");"] ++
     (if e.fpEnvironment then ["  vv_ieee_restore(" ++ stem ++ "env);"] else []) ++
     ["  if (" ++ status ++ ") {"] ++ copies true ++ ["  } else {"] ++
     copies false ++ ["  }", "  return " ++ status ++ ";", "}"])

private def usesGeneratedSymbol (w : CallBounds.Worker) (base symbol : String) : Bool := Id.run do
  if symbol == base then return true
  if (Parallel.gates w.proc).any (fun pc =>
    let name := base ++ "_joined_" ++ toString pc
    symbol == name || symbol == name ++ "_frame") then return true
  if symbol == base ++ "_full" then return w.stores.isSome
  let fast := symbol == base ++ "_range"
  let fallback := symbol == base ++ "_checked"
  return (fast || fallback) && !w.ranges.guarded.isEmpty && (fast || Range.outlinesFallback w.ranges.guards)

/-- Check names after reachable specialization has fixed the generated symbols.
    Reused foreign symbols may vary their ordinary occupancy summary, but their
    C argument shapes must agree. -/
private def checkForeignSymbols (p : Checked) (namePrefix : String) (names : List String) (widths : List WordWidth)
    (exported : String) (workers : List CallBounds.Worker) (fpEnvironment : Bool) : Result (List (String × List Foreign.Param)) := do
  let generated := workers.zip (names.map (procName namePrefix names))
  let mut shapes : List (String × List Foreign.Param) := []
  for proc in p.procs do
    if let some symbol := proc.decl.foreignSymbol then
      if symbol.startsWith "pthread_" && p.procs.any (fun q => Parallel.hasGate q || q.decl.threadSafeForeign) then
        throw s!"foreign C symbol '{symbol}' conflicts with the concurrent POSIX runtime"
      if symbol == exported then
        throw s!"foreign C symbol '{symbol}' conflicts with the public export symbol"
      if fpEnvironment && fpRuntimeSymbol symbol then
        throw s!"foreign C symbol '{symbol}' conflicts with the scalar runtime"
      if ["vv_clz64","vv_ctz64","vv_slots_find","vv_slots_mask"].contains symbol ||
          widths.any (fun width => signedName namePrefix width == symbol) ||
          (symbol.startsWith namePrefix && generated.any fun (w, base) => usesGeneratedSymbol w base symbol) then
        throw s!"foreign C symbol '{symbol}' conflicts with a generated procedure symbol"
      let shape := proc.decl.args.map Foreign.param
      if let some prior := shapes.lookup symbol then
        unless prior == shape do
          throw s!"foreign C symbol '{symbol}' has incompatible foreign parameter types"
      else
        shapes := (symbol, shape) :: shapes
  return shapes.reverse

private def Emitter.fastLoads (e : Emitter) {failure : Nat} (group : LoadRuns.Group e.proc source failure pc)
    (fallback : Statement) : Result Statement := do
  let words ← e.contents source
  if let r :: _ := group.reads then
    let first := r.index.toNat
    if LoadRuns.consecutive r.dst first group.reads then
      let dst := e.place r.dst
      let last := "UINT64_C(" ++ toString (first + group.reads.length - 1) ++ ")"
      let begin := e.arg (.lit r.index)
      return "if (!(" ++ begin ++ " < " ++ words ++ ".len)) " ++ go failure ++
        " if (" ++ last ++ " < " ++ words ++ ".len) { " ++ dst ++ " = " ++ words ++
        ".data[" ++ last ++ "]; " ++ go group.finish ++ " } " ++ dst ++ " = " ++ words ++
        ".data[" ++ words ++ ".len - 1]; " ++ go failure
  let assignments := group.reads.map fun read =>
    e.place read.dst ++ " = " ++ words ++ ".data[" ++ e.arg (.lit read.index) ++ "];"
  let test := "UINT64_C(" ++ toString (LoadRuns.maximum group.reads) ++ ") < " ++ words ++ ".len"
  return "if (" ++ test ++ ") { " ++ Statement.join " " (assignments.map Statement.text ++ [go group.finish]) ++ " } " ++ fallback

private def fillBytes (dest value count : String) : String :=
  "(memset)(" ++ dest ++ ", (uint8_t)(" ++ value ++ "), (size_t)(" ++ count ++ "));"

/-- Lower the admitted stores together, retaining the scalar instructions for partial runs. -/
private def Emitter.repeatedStore (e : Emitter) (loop : RepeatedStores.Loop p head) (scalar : Statement) : Statement :=
  let view := e.place loop.view
  let index := e.place loop.index
  let count := e.place loop.count
  let width := toString loop.layout.bytes
  let packed := loop.layout.bytes == 3
  let address := view ++ ".data + start + " ++ width ++ "*i"
  let bounds := ["count != 0", "start <= " ++ view ++ ".len",
    "count <= (" ++ view ++ ".len - start) / " ++ width]
  let fits := if e.storedWords.admits head loop.value loop.layout then [] else
    (oversizedElement loop.layout).toList.map fun test => "!(" ++ test ++ ")"
  let header := "for (uint64_t i = 0; i < count; ++i) {"
  let scalarStores := [header] ++ writeElement loop.layout address ++ ["}"]
  let stores := if loop.layout == .u8 then
      ["#if " ++ gccX86Speed ++ " && defined(__SANITIZE_ADDRESS__)",
        fillBytes (view ++ ".data + start") "value" "count", "#else"] ++ scalarStores ++ ["#endif"]
    else if packed then
      ["uint8_t pattern[3];"] ++ writeElement loop.layout "pattern" ++
        [header, "    (memcpy)(" ++ address ++ ", pattern, sizeof pattern);", "}"]
    else scalarStores
  let fast := Statement.join "\n" <| (["{",
    "const uint64_t start = " ++ index ++ ", count = " ++ count ++ ", value = " ++ e.arg loop.value ++ ";",
    "if (" ++ String.intercalate " && " (bounds ++ fits) ++ ") {"] ++ stores).map Statement.text ++
    ([index ++ " = start + " ++ width ++ "*count;", count ++ " = 0;", go loop.finish, "}", "}"] : List Statement)
  (if packed then Statement.whenTarget clangX86Speed fast else fast) ++ "\n" ++ scalar

/-- Cover the complete nonempty interval once. A zero or partial span keeps
    the source guard and all its original successors. -/
private def Emitter.indexedFill (e : Emitter) (loop : IndexedFill.Loop p head) (scalar : Statement) : Statement :=
  let view := e.place loop.view
  let index := e.place loop.index
  let value := e.arg loop.value
  let tests := ["first < stop", "stop <= " ++ view ++ ".len"] ++
    (if e.storedWords.admits head loop.value .u8 then [] else [value ++ " <= UINT8_MAX"])
  Statement.join "\n" <| (["{", "const uint64_t first = " ++ index ++ ", stop = " ++ e.arg loop.bound ++ ";",
    "if (" ++ String.intercalate " && " tests ++ ") {",
    fillBytes (view ++ ".data + first") value "stop - first",
    index ++ " = stop;"].map Statement.text) ++ [go loop.finish, "}", "}", scalar]

private def Emitter.stripStatement (e : Emitter) (index : String) : StripLoop.Statement → String
  | .set d a => e.place d ++ " = " ++ e.arg a ++ ";"
  | .bin f d a b => e.place d ++ " = " ++ binExpr e.layout.namePrefix f (e.arg a) (e.arg b) ++ ";"
  | .read d v layout => String.intercalate "\n" (["{"] ++
      readElement layout (e.place v ++ ".data + " ++ index) ++ [e.place d ++ " = value;", "}"])

private def Emitter.strip (e : Emitter) (loop : StripLoop.Loop e.proc) (fallback : Statement) : Statement :=
  let index := e.place loop.counter
  let stride := e.arg (.lit loop.stride)
  let guards := ["first <= last", "last <= UINT64_MAX - " ++ stride] ++ loop.views.map fun v =>
    let len := e.place v ++ ".len"
    len ++ " >= " ++ stride ++ " && last <= " ++ len ++ " - " ++ stride
  let operations := String.intercalate "\n" (loop.body.map (e.stripStatement index))
  let fast := Statement.join "\n" ["{",
    "const uint64_t first = " ++ index ++ ", last = " ++ e.place loop.limit ++ ";",
    "if (" ++ String.intercalate " && " guards ++ ") {",
    "const uint64_t trips = (last - first) / " ++ stride ++ " + 1, full = trips - trips % 8;",
    "uint64_t j = 0;", "for (; j < full; j += 8) {", "#pragma GCC unroll 1", "for (unsigned lane = 0; lane < 8; ++lane) {",
    index ++ " = first + (j + lane) * " ++ stride ++ ";", operations, "}", "}", "for (; j < trips; ++j) {",
    index ++ " = first + j * " ++ stride ++ ";", operations, "}", index ++ " = first + trips * " ++ stride ++ ";",
    go loop.finish, "}", "}", .mark (label loop.header ++ "_scalar")]
  Statement.whenTarget gccX86Speed fast ++ "\n" ++ fallback

/-- A certified sequential scan can use a snapshot move only in the matching
    direction and only when every source and destination access will succeed.
    Other cases execute the original CFG, including its partial refusal state. -/
private def Emitter.byteMove (e : Emitter) (scan : ByteMoveRuns.Loop p head) (scalar : Statement) : Statement := Id.run do
  let view := e.place scan.data
  let src := e.place scan.src
  let dst := e.place scan.dst
  let left := e.place scan.left
  let value := e.place scan.value
  let (guards, firstSrc, firstDst, lastRead, change) := match scan.direction with
    | .forward =>
      ([s!"{dst} <= {src}", s!"{src} <= {view}.len", s!"{left} <= {view}.len - {src}"],
        src, dst, s!"{src} + {left} - 1", "+=")
    | .backward =>
      ([s!"{src} <= {dst}", s!"{dst} <= {view}.len", s!"{left} <= {src}"],
        s!"({src} - {left})", s!"({dst} - {left})", s!"{src} - {left}", "-=")
  let checks := String.intercalate " && " (s!"{left} != 0" :: guards)
  let work : List Statement := [s!"{value} = {view}.data[{lastRead}];",
    s!"memmove({view}.data + {firstDst}, {view}.data + {firstSrc}, (size_t){left});",
    s!"{src} {change} {left};", s!"{dst} {change} {left};", s!"{left} = 0;", go scan.finish]
  return "if (" ++ checks ++ ") { " ++ Statement.join " " work ++ " } " ++ scalar

/-- Leave the final pair to the checked CFG so the private scalar temporaries,
    both cursors and the result assignment reach their real continuation. -/
private def Emitter.swapPairPrefix (e : Emitter) (b : IdentityMap.Body) (scalar : Statement) : Statement :=
  let src := e.place b.source
  let dst := e.place b.dest
  let read := e.place b.read
  let written := e.place b.written
  let length := e.place b.length
  let tests := [s!"{read} == 0", s!"{written} == 0", s!"{length} > 2", s!"{length} % 2 == 0",
    s!"{length} == {src}.len", s!"{length} <= {dst}.len",
    s!"!vv_byte_ranges_overlap({src}.data, {length}, {dst}.data, {length})"]
  let steps := [s!"const size_t stop = (size_t){length} - 2;",
    s!"const uint8_t *restrict from = {src}.data;", s!"uint8_t *restrict to = {dst}.data;",
    "for (size_t pos = 0; pos < stop; pos += 2) {",
    "  uint16_t word;", "  (memcpy)(&word, from + pos, sizeof word);",
    "  word = (uint16_t)((word << 8) | (word >> 8));",
    "  (memcpy)(to + pos, &word, sizeof word);", "}",
    s!"{read} = stop;", s!"{written} = stop;"]
  Statement.text ("if (" ++ String.intercalate " && " tests ++ ") {\n" ++
    String.intercalate "\n" steps ++ "\n} ") ++ scalar

/-- The selector is constant across the map, but can change between calls. The
    original final element restores all private temporaries before the continuation. -/
private def Emitter.packedPrefix (e : Emitter) (b : IdentityMap.Body) (layout : ByteLayout)
    (scalar : Statement) : Statement :=
  let src := e.place b.source
  let dst := e.place b.dest
  let read := e.place b.read
  let written := e.place b.written
  let length := e.place b.length
  let selector := e.place (b.dest+1)
  let w := layout.bytes
  let guards := [s!"{read} == 0", s!"{written} == 0", s!"{length} > {w}", s!"{length} == {src}.len",
    s!"{length} % {w} == 0", s!"{length} / {w} <= {dst}.len", s!"({selector} & 7) == 0",
    s!"{selector} < {w*8}", s!"!vv_byte_ranges_overlap({src}.data, {length}, {dst}.data, {length} / {w})"]
  let byte := if layout.bigEndian then s!"{w-1} - ({selector} >> 3)" else s!"({selector} >> 3)"
  let steps := [s!"const size_t last = (size_t){length} / {w} - 1;",
    s!"const uint8_t *restrict lane = {src}.data + ({byte});", s!"uint8_t *restrict out = {dst}.data;",
    s!"for (size_t i = 0; i < last; ++i) out[i] = lane[i * {w}];",
    s!"{read} = last * {w};", s!"{written} = last;"]
  Statement.text ("\n#ifndef __OPTIMIZE_SIZE__\nif (" ++ String.intercalate " && " guards ++ ") {\n" ++
    String.intercalate "\n" steps ++ "\n}\n#endif\n") ++ scalar

private def countedLabel (head pc : Nat) := label pc ++ "_bounded_" ++ toString head
private def countedScalar (head : Nat) := label head ++ "_bounded_scalar"
private def countedSpeed := "defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"

private def Emitter.countedGate (e : Emitter) (loop : CountedAccess.Loop e.proc e.storedWords)
    (scalar : Statement) : Statement := Id.run do
  let count := "(" ++ e.arg loop.bound ++ " - " ++ e.place loop.control ++ ")"
  let active := e.place loop.control ++ " < " ++ e.arg loop.bound
  let checks := ((loop.fields.map (·.need)).eraseDups).flatMap fun need =>
    match need with
    | .extent view bytes => [e.place view ++ ".len >= UINT64_C(" ++ toString bytes ++ ")"]
    | .cursor view index stride =>
      let len := e.place view ++ ".len"
      let base := e.place index
      [base ++ " <= " ++ len, count ++ " <= (" ++ len ++ " - " ++ base ++ ") / UINT64_C(" ++ toString stride ++ ")"]
  return "if (" ++ String.intercalate " && " (active :: checks) ++ ") " ++
    Statement.jump (countedLabel loop.head loop.head) ++ "\n" ++ Statement.mark (countedScalar loop.head) ++ " " ++ scalar

private def Emitter.countedBody (e : Emitter) (p : Checked) (plans : List (List Nat))
    (window : Option (Window.Plan e.proc)) (ranges : Range.Plan e.proc) (hot : Bool)
    (loop : CountedAccess.Loop e.proc e.storedWords) : Result Statement := do
  let fast := countedLabel loop.head
  let test := "if (" ++ e.place loop.control ++ " < " ++ e.arg loop.bound ++ ") " ++
    Statement.jump (fast (loop.head+1)) ++ " " ++ go loop.finish
  let steps ← loop.body.mapM fun pc => do
    let stmt ← match e.proc.code[pc]! with
      | .jump dst => pure (Statement.jump (fast dst))
      | .step op yes no => do
        let step ← emitOp p e plans pc op yes no window ranges hot (loop.fields.any (·.pc == pc))
        pure (step.retarget (label yes) (fast yes))
      | _ => throw "unexpected terminal in a counted byte loop"
    return Statement.mark (fast pc) ++ " " ++ stmt
  return Statement.whenTarget countedSpeed (Statement.join "\n" ((Statement.mark (fast loop.head) ++ " " ++ test) :: steps))

private def Emitter.emitBody (e : Emitter) (p : Checked) (code : List (Instr × Nat))
    (plans : List (List Nat)) (window : Option (Window.Plan e.proc))
    (ranges : Range.Plan e.proc) (hot : Bool) (declaration : String) (entry : List String := []) : Result String := do
  let entry := entry.map Statement.text
  let entry := match BytePrefix.entry? e.proc with
    | none => entry
    | some fields =>
      let test := match byteExtent? fields.fields.need with
        | some extent => "if (" ++ e.place fields.source ++ ".len < UINT64_C(" ++ toString extent ++ ")) "
        | none => ""
      entry ++ ["  " ++ test ++ go fields.failure]
  let identity := IdentityMap.analyze p e.proc
  let packed := PackedLane.analyze p e.proc
  let cycles := CounterCycles.analyze e.proc
  let counted := (CountedAccess.select e.proc e.storedWords).filter fun loop =>
    loop.fields.any fun field =>
      !e.byteFits field.pc field.view field.index field.layout.bytes &&
      !(field.layout == .u8 && ranges.admits hot field.pc field.view field.index)
  let joined ← (Parallel.gates e.proc).mapM (Parallel.site e.proc)
  let mut body := #[]
  let mut next := 0
  for (ins,i) in code do
    if joined.any (fun s => s.inside i) then continue
    let stmt : Statement ← match ins with
      | .ret ok => pure (Statement.text (if ok then "return true;" else "return false;"))
      | .fault => e.faultJump plans i []
      | .jump pc =>
        if e.strips.any (fun l => l.finish-1 == i) then
          pure (.target gccX86Speed (.jump (label pc ++ "_scalar")) (go pc))
        else pure (go pc)
      | .step op yes no =>
        match cycles.rewrite? i op yes no with
        | some (.advance key) =>
          let index := e.place key.index
          let limit := e.arg key.limit
          pure (Statement.text s!"if ({index} < {limit}) {index} = {limit}; " ++ go key.finish)
        | some (.jump target) => pure (go target)
        | none => emitOp p e plans i op yes no window ranges hot
    let stmt := (e.strips.find? (·.header == i)).elim stmt fun loop => e.strip loop stmt
    let stmt := match ins with
      | .step (.cmp .lt (.reg _) _) .. | .step (.cmp .eq (.reg _) _) .. =>
        (IndexedFill.find? e.proc i).elim stmt fun loop => e.indexedFill loop stmt
      | _ => stmt
    let stmt := match packed with
      | some plan => if plan.head == i then e.packedPrefix plan.body plan.spec.input stmt else stmt
      | none => stmt
    let stmt := match identity with
      | some map => Id.run do
        let b := map.body
        if map.head != i then return stmt
        if map.action == .swapPair then return e.swapPairPrefix b stmt
        let src := e.place b.source
        let dst := e.place b.dest
        let index := e.place b.read
        let written := e.place b.written
        let length := e.place b.length
        let mut guards := [index ++ " == 0", written ++ " == 0", length ++ " == " ++ src ++ ".len"]
        let mut work : List Statement := []
        if b.dest != b.source then
          guards := guards ++ [length ++ " <= " ++ dst ++ ".len",
            s!"!vv_byte_ranges_overlap({src}.data, {src}.len, {dst}.data, {dst}.len)"]
          work := [s!"vv_copy_disjoint({dst}.data, {src}.data, {length});"]
        work := work ++ ([index ++ " = " ++ length ++ ";", written ++ " = " ++ length ++ ";", go b.finish] : List Statement)
        return "if (" ++ String.intercalate " && " guards ++ ") { " ++ Statement.join " " work ++ " } " ++ stmt
      | none => stmt
    let (text, after) ← match ins with
      | .step (.byteStore _ (.reg _) _ _) .. =>
        match RepeatedStores.find? e.proc i with
        | some loop => pure (e.repeatedStore loop stmt, next)
        | none => pure (stmt, next)
      | .step (.cmp .eq (.reg _) (.lit 0)) .. =>
        match ShiftRuns.find? e.proc i with
        | none =>
          match ByteMoveRuns.find? e.proc i with
          | some scan => pure (e.byteMove scan stmt, next)
          | none => pure (stmt, next)
        | some loop =>
          let word := e.place loop.word
          let acc := e.place loop.accumulator
          let count := "(UINT64_C(64) - vv_clz64(" ++ word ++ "))"
          let step := e.arg (.lit loop.increment)
          let counted := "if (" ++ word ++ " != 0) { " ++ acc ++ " += " ++ count ++ " * " ++ step ++ "; " ++
            word ++ " = 0; } " ++ go loop.finish
          -- GCC's x86 backend already recognizes the scalar recurrence. Keeping
          -- its input also preserves its branch layout for the enclosing code.
          let select := Statement.target "defined(__GNUC__) && !defined(__clang__) && defined(__x86_64__)" stmt counted
          pure (select, next)
      | .step (.load _ source (.lit _)) _ failure =>
        match if i < next then none else LoadRuns.atPC? e.proc source i failure with
        | some group => pure (← e.fastLoads group stmt, i + group.reads.length)
        | none => pure (stmt, next)
      | _ => pure (stmt, next)
    next := after
    let text := (counted.find? (fun l => l.finish-1 == i)).elim text fun l =>
      .target countedSpeed (text.retarget (label l.head) (countedScalar l.head)) text
    let text := (counted.find? (·.head == i)).elim text fun l =>
      .target countedSpeed (e.countedGate l text) text
    body := body.push (Statement.mark (label i) ++ " " ++ text)
  let exits ← plans.zipIdx.mapM fun (plan,i) => do
    let drops ← plan.mapM fun slot => do return e.layout.drop (← e.typeAt slot) (e.place slot)
    return Statement.mark ("F" ++ toString i) ++ " " ++ String.intercalate " " (drops ++ ["return -1;"])
  let locals := e.proc.decl.locals.zipIdx.filterMap fun (s,j) => do
    let i := e.argumentCount + j
    if e.discardedDivResults.contains i || e.recordFields.any (fun p => (p.field? i).isSome) then none else
      let ordinary := "  " ++ e.layout.ctype s.ty ++ " " ++ e.place i ++ ";"
      if e.lowWords.contains i then some ("#if " ++ gccX86Speed ++ "\n  uint32_t " ++ e.place i ++ ";\n#else\n" ++ ordinary ++ "\n#endif")
      else some ordinary
  let prelude := ((← e.tabulation p) ++ locals).map Statement.text
  let countedBodies ← counted.mapM (e.countedBody p plans window ranges hot)
  let lines := prelude ++ entry ++ ["  " ++ go 0] ++ body.toList ++ countedBodies ++ exits
  return declaration ++ " {\n" ++ Statement.renderLines lines ++ "\n}"

private def Emitter.emit (e : Emitter) (p : Checked) (prototype : String) : Result String := do
  if let some symbol := e.proc.decl.foreignSymbol then return e.foreignBody symbol
  let e := { e with discardedDivResults := SlotUse.discardedDivResults e.proc }
  let code ← e.proc.reachable
  let plans ← e.cleanups code
  let window := Window.select e.proc
  let plan := e.ranges
  let ordinary := {e with stores := none}
  if plan.guarded.isEmpty then return ← ordinary.emitBody p code plans window plan false prototype
  let fast ← ordinary.emitBody p code plans window plan true (e.prototype "_range")
  let guards := plan.guards
  let gate := String.intercalate " && " <| guards.map fun (owner,n) =>
    e.place n ++ " <= " ++ e.place owner ++ ".len"
  let call := fun (suffix : String) (values : List Nat) =>
    let args := (List.range e.argumentCount).map fun i =>
      (if values.contains i && !ordinary.valueInputs.contains i then "*a" else "a") ++ toString i
    procName e.layout.namePrefix e.names e.proc.decl.name ++ suffix ++ "(" ++ String.intercalate ", " args ++ ")"
  let dispatch := "  if (" ++ gate ++ ") return " ++ call "_range" [] ++ ";"
  if !Range.outlinesFallback guards then
    let body ← ordinary.emitBody p code plans window plan false prototype [dispatch]
    return String.intercalate "\n\n" [fast,body]
  let localWords := WordInputs.select e.proc
  let fallback := {ordinary with valueInputs := ordinary.valueInputs ++ localWords}
  let checked ← fallback.emitBody p code plans window plan false (fallback.prototype "_checked" true)
  let wrapper := prototype ++ " {\n" ++ dispatch ++ "\n  return " ++ call "_checked" localWords ++ ";\n}"
  let mut bodies := [fast,checked,wrapper]
  if e.stores.isSome then
    bodies := bodies ++ [← e.emitBody p code plans window plan true (e.prototype "_full")]
  return String.intercalate "\n\n" bodies

/-- Collect the symbol widths and fixed-read policy in the same pass over the
    specialized procedures. Dynamic-only span searches retain their usual ABI code. -/
private def exportUses (p : Checked) : Result (List WordWidth × Bool × Bool) := do
  let mut widths := #[]
  let mut fixedReads := false
  let mut fpEnvironment := false
  for proc in p.procs do
    let mut hasArithmetic := false
    for ins in proc.code do
      match ins with
      | .step (.bin (.ashr width) ..) .. =>
        unless widths.contains width do widths := widths.push width
      | .step (.load _ _ (.lit _)) .. => fixedReads := true
      | .step (.scalar _ op) .. => if op.arithmetic then hasArithmetic := true
      | _ => pure ()
    if hasArithmetic && !fpEnvironment then
      fpEnvironment := (← proc.reachable).any fun
        | (.step (.scalar _ op) .., _) => op.arithmetic
        | _ => false
  return (widths.toList, fixedReads, fpEnvironment)

private def emitWorkers (p : Checked) (layout : Layout) (names faulty : List String)
    (fpEnvironment : Bool) (workers : List CallBounds.Worker) (inputsByName : InputPlan)
    (inlineRoot : Option String := none) : Result (List String) := do
  let emitters := Emitter.plan p layout names faulty fpEnvironment workers inputsByName
  -- The specialization contains only this root and its dependencies. A call back
  -- to the root could recurse, which GCC cannot promise to inline.
  let selected := inlineRoot.filter fun root => !p.procs.any fun proc => proc.code.any fun
    | .step (.call name ..) .. => name == root
    | _ => false
  let prototype := fun (e : Emitter) => e.prototype (inlineRoot :=
    selected == some e.proc.decl.name && e.proc.decl.foreignSymbol.isNone)
  let declarations := emitters.flatMap fun e =>
    [prototype e ++ ";"] ++ (if e.stores.isSome then [e.prototype "_full" ++ ";"] else [])
  let definitions ← emitters.mapM fun e => do
    let sites ← (Parallel.gates e.proc).mapM (Parallel.site e.proc)
    let body ← e.emit p (prototype e)
    if sites.isEmpty then return body
    let helpers ← sites.mapM e.joinTrampoline
    return String.intercalate "\n\n" (helpers ++ [body])
  return String.intercalate "\n" declarations :: definitions

/-- Shared checked worker emission for the separately admitted owning profile.
    The wrapper supplies its distinct entry-status protocol. -/
def emitOwningWorker (p : Checked) (layout : Layout) (symbol wrapper : String) (inputsByName : InputPlan) : Result String := do
  unless (← p.faultingProcs).isEmpty do throw "owning worker rejects reachable Fault"
  if p.procs.any Parallel.hasGate then throw "owning export requires host cancellation custody for parallel workers"
  if p.procs.any (·.decl.foreignSymbol.isSome) then throw "owning worker rejects foreign leaves"
  let names := p.procs.map (·.decl.name)
  let (widths, _, fpEnvironment) ← exportUses p
  if fpEnvironment then
    throw "owning worker rejects reachable floating arithmetic requiring environment admission"
  let workers := CallBounds.plan p
  discard <| checkForeignSymbols p layout.namePrefix names widths symbol workers fpEnvironment
  let sections ← emitWorkers p layout names [] fpEnvironment workers inputsByName
  return String.intercalate "\n\n"
    (["#include \"own_layout.h\"" ++ (if fpEnvironment then "\n#include \"ieee.h\"" else "")] ++ widths.map (signedHelper layout.namePrefix) ++
     sections ++ [wrapper])

end Native

/-- C definition and reachable provider declarations from a single checked entry. -/
structure RenderedExport where
  symbol : String
  code : String
  providers : List (String × List Foreign.Param)
  fpEnvironment : Bool

/-- A length-delimited symbol makes private names distinct even for roots with a common prefix. -/
def embeddedPrefix (symbol : String) : String := s!"vv_local_{symbol.length}_{symbol}_"

inductive ExportPlacement where
  | external
  | embedded (inlineRoot : Bool)

private def renderSpecialized (p : Checked) (proc symbol : String) (trustedModules : List String)
    (placement : ExportPlacement) : Result RenderedExport := do
  checkForeignOrigins p trustedModules
  let (embedded, inlineRoot) := match placement with
    | .external => (false, none)
    | .embedded requested => (true, if requested then some proc else none)
  let decl ← Native.lookupProc p proc
  let names := p.procs.map (·.decl.name)
  let (widths, fixedReads, fpEnvironment) ← Native.exportUses p
  let workers := CallBounds.plan p
  let namePrefix := if embedded then embeddedPrefix symbol else "vv_"
  let providers ← Native.checkForeignSymbols p namePrefix names widths symbol workers fpEnvironment
  let faulty ← p.faultingProcs
  let layout ← Native.Layout.make p (p.procs.flatMap (·.decl.slots.map (·.ty)))
  let layout := { layout with namePrefix }
  let inputsByName := Native.inputPlan p
  let concurrent := p.procs.any fun q => Parallel.hasGate q || q.decl.threadSafeForeign
  let wrapper ← Native.HostABI.exportWrapper layout decl symbol (Native.procName namePrefix names proc)
    (faulty.contains proc) fixedReads fpEnvironment (inputsByName[proc]?.getD []) concurrent
  let types ← layout.emit p
  let sections ← Native.emitWorkers p layout names faulty fpEnvironment workers inputsByName inlineRoot
  let header := if embedded then [] else [Native.exportHeader fpEnvironment]
  let header := if concurrent then header ++ ["#include <pthread.h>"] else header
  let foreigns := if embedded then [] else providers.map fun (name, byValue) => Native.foreignPrototype name byValue
  let wrapper := (if embedded then "static inline " else "") ++ wrapper
  let code := String.intercalate "\n\n"
    (header ++ [types] ++ widths.map (Native.signedHelper namePrefix) ++
     (if foreigns.isEmpty then [] else [String.intercalate "\n" foreigns]) ++
     sections ++ [wrapper]) ++ "\n"
  return { symbol, code, providers, fpEnvironment }

/-- Render one checked root with its own foreign grants. Embedded roots give their
    wrapper internal linkage and qualify all file-scope private identifiers. -/
def renderExport (p : Checked) (proc symbol : String) (trustedModules : List String)
    (placement : ExportPlacement) : Result RenderedExport := do
  renderSpecialized (← lowerKeys p proc) proc symbol trustedModules placement

/-- Check a source once and retain that origin for its subsequent exports. -/
def prepareSourceExports (p : Program) (trusted : List String) :
    Result (String → String → ExportPlacement → Result RenderedExport) := do
  let lower ← prepareSourceLowering p
  return fun proc symbol placement => do
    renderSpecialized (← lower proc) proc symbol trusted placement

def emitExport (p : Checked) (proc symbol : String) (trustedModules : List String := []) : Result String := do
  return (← renderExport p proc symbol trustedModules .external).code

/-- Successful native export authorizes every foreign leaf in the reachable
    specialization by the leaf's own module identity. The host supplies the
    module identities for programmatic inputs and the foreign ABI itself. -/
theorem renderExport_foreign_origin {p specialized : Checked} {proc symbol : String} {placement : ExportPlacement} {unit : RenderedExport}
    {trusted : List String} (lowered : lowerKeys p proc = .ok specialized)
    (emitted : renderExport p proc symbol trusted placement = .ok unit) {leaf : CheckedProc}
    (reachable : leaf ∈ specialized.procs) {name : String} (binding : leaf.decl.foreignSymbol = some name) :
    leaf.decl.origin ∈ trusted := by
  cases grant : checkForeignOrigins specialized trusted with
  | error message =>
    unfold renderExport at emitted
    rw [lowered] at emitted
    change (checkForeignOrigins specialized trusted >>= _) = .ok unit at emitted
    rw [grant] at emitted
    cases emitted
  | ok value =>
    cases value
    exact (checkForeignOrigins_iff specialized trusted).mp grant leaf reachable name binding

theorem emitExport_foreign_origin {p specialized : Checked} {proc symbol code : String}
    {trusted : List String} (lowered : lowerKeys p proc = .ok specialized)
    (emitted : emitExport p proc symbol trusted = .ok code) {leaf : CheckedProc}
    (reachable : leaf ∈ specialized.procs) {name : String} (binding : leaf.decl.foreignSymbol = some name) :
    leaf.decl.origin ∈ trusted := by
  cases h : renderExport p proc symbol trusted .external with
  | error message =>
    unfold emitExport at emitted
    rw [h] at emitted
    change (Except.error message : Result String) = .ok code at emitted
    cases emitted
  | ok unit => exact renderExport_foreign_origin lowered h reachable binding

end Vive.Values
