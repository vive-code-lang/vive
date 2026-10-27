import Vive.Values.Run
import Vive.Values.CLayout
import Vive.Values.Foreign
import Vive.Values.IdentityMap
import Vive.Values.CByteIO
import Vive.Values.BytePrefix
import Vive.Values.ByteRanges
import Vive.Values.WindowBounds
import Vive.Values.RangeBounds
import Vive.Values.WordInputs
import Vive.Values.RemainingPlan
import Vive.Values.FixedBytePlan
import Vive.Values.StoredWordPlan
import Vive.Values.SignedProductPlan
import Vive.Values.LowWordPlan
import Vive.Values.StripLoop
import Vive.Values.WordNarrow
import Vive.Values.Optimize.ShiftRuns
import Vive.Values.Optimize.ByteMoveRuns
import Vive.Values.Optimize.RepeatedStores
import Vive.Values.Optimize.LoadRuns
import Vive.Values.CallBounds
import Vive.Values.CursorBounds
import Vive.Values.Optimize.Compaction.Close
import Vive.Values.Optimize.Compaction.Vacancy

/-! Emit a reachable specialization of checked Core values. There is no
container policy here: buffers provide checked storage, while calls, growth
calculations and element construction come from the compiled source. -/
namespace Vive.Values
namespace Native

private def lookupProc (p : Checked) (name : String) : Result CheckedProc := do
  let some proc := p.procs.find? (·.decl.name == name) | throw ("unknown value procedure: " ++ name)
  return proc

private structure Emitter where
  layout : Layout
  names : List String
  faulty : List String
  fpEnvironment : Bool := false
  proc : CheckedProc
  valueWords : List Nat := []
  narrowWords : List Nat := []
  lowWords : List Nat := []
  strips : List (StripLoop.Loop proc) := []
  remaining : Remaining.Plan proc := []
  fixedBytes : FixedBytes.Plan proc := []
  storedWords : StoredWord.Plan proc := []
  signedProducts : SignedProduct.Plan proc := none
  direct : List Nat := []
  ranges : Range.Plan proc
  stores : Option (Conserved.Plan proc) := none
  cursors : CursorBounds.Plan proc := []
  vacancies : CursorVacancy.Plan proc := []

private def procName (namePrefix : String) (names : List String) (name : String) := namePrefix ++ "p_" ++ toString (names.idxOf name)

private def Emitter.byteFits (e : Emitter) (pc view : Nat) (index : Arg) (width : Nat) :=
  match index with
  | .lit i => e.fixedBytes.admits pc view (i.toNat+width)
  | .reg _ => e.remaining.admits pc view index width

private def Emitter.typeAt (e : Emitter) (i : Nat) : Result Ty := do
  let some s := e.proc.decl.slots[i]? | throw s!"invalid native value slot {i}"
  return s.ty

private def Emitter.place (e : Emitter) (i : Nat) : String :=
  if e.valueWords.contains i then "a" ++ toString i
  else if i < e.proc.decl.args.length then "(*a" ++ toString i ++ ")" else "s" ++ toString i

private def Emitter.arg (e : Emitter) : Arg → String
  | .lit w => "UINT64_C(" ++ toString w ++ ")"
  | .reg i => if e.lowWords.contains i then "((uint64_t)" ++ e.place i ++ ")" else e.place i

private def Emitter.contents (e : Emitter) (i : Nat) : Result String := do
  if let .ref _ ← e.typeAt i then return "(*" ++ e.place i ++ ")"
  return e.place i

private def label (pc : Nat) := "L" ++ toString pc
private def go (pc : Nat) := "goto " ++ label pc ++ ";"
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

private def clangX86Speed :=
  "defined(__clang__) && defined(__x86_64__) && UINTPTR_MAX == UINT64_MAX && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"

private def gccX86Speed :=
  "defined(__GNUC__) && !defined(__clang__) && defined(__x86_64__) && UINTPTR_MAX == UINT64_MAX && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"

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
    Result String := do
  return "goto F" ++ toString (plans.idxOf (← e.cleanup pc args)) ++ ";"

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
  | .binary p fn i j =>
    let token := match fn with | .add => " + " | .sub => " - " | .mul => " * " | .div => " / "
    return bits p (load p i ++ token ++ load p j)
  | .fma p i j k =>
    let fn := if p == .binary32 then "fmaf(" else "fma("
    return bits p (fn ++ String.intercalate ", " ([i,j,k].map (load p)) ++ ")")

private def emitOp (p : Checked) (e : Emitter) (plans : List (List Nat)) (pc : Nat) (op : Op) (yes no : Nat)
    (window : Option (Window.Plan e.proc)) (ranges : Range.Plan e.proc) (hot : Bool) : Result String := do
  let r := e.place
  let a := e.arg
  let success := fun stmt => stmt ++ " " ++ go yes
  let guarded := fun test stmt => "if (!(" ++ test ++ ")) " ++ go no ++ " " ++ success stmt
  match op with
  | .scalar i instr =>
    let assign := r i ++ " = " ++ scalarExpression e instr ++ ";"
    if let .fromBits .binary32 x := instr then return guarded (a x ++ " <= UINT32_MAX") assign
    return success assign
  | .set i x => return success (r i ++ " = " ++ a x ++ ";")
  | .countZeros side i x =>
    let expr := match x with
      | .lit v => a (.lit (side.count v))
      | .reg _ => (if side == .high then "vv_clz64(" else "vv_ctz64(") ++ a x ++ ")"
    return success (r i ++ " = " ++ expr ++ ";")
  | .bin f i x y =>
    if let .mul := f then
      if e.signedProducts.admits pc x y then
        let wide := success (r i ++ " = " ++ binExpr e.layout.namePrefix f (a x) (a y) ++ ";")
        let signed := success (r i ++ " = (uint64_t)(int64_t)(" ++ signedHalf (a x) ++ " * " ++ signedHalf (a y) ++ ");")
        return "\n#if " ++ clangX86Speed ++ "\n" ++ signed ++ "\n#else\n" ++ wide ++ "\n#endif"
    if let (.shr, .reg j, .lit k) := (f,x,y) then
      if let some rule := WordNarrow.shift? e.narrowWords j k then
        let expr := match rule with
          | .word32 n => "(uint32_t)(" ++ r j ++ ") >> " ++ toString n
          | .zero => "UINT64_C(0)"
        return success (r i ++ " = " ++ expr ++ ";")
    return success (r i ++ " = " ++ binExpr e.layout.namePrefix f (a x) (a y) ++ ";")
  | .divmod q rem x y =>
    return "{ const uint64_t n = " ++ a x ++ ", d = " ++ a y ++ "; " ++
      guarded "d != 0" (r q ++ " = n / d; " ++ r rem ++ " = n % d;") ++ " }"
  | .cmp f x y => return cond (a x ++ cmpExpr f ++ a y) yes no
  | .select f dst x y t v => return success (r dst ++ " = vv_select(" ++ a x ++ cmpExpr f ++ a y ++
      ", " ++ a t ++ ", " ++ a v ++ ");")
  | .lookup index t =>
    let i := r index
    return "{\n  " ++ tableDeclaration t.words t.width ++ "\n  " ++
      guarded (i ++ " < UINT64_C(" ++ toString t.words.size ++ ")") (i ++ " = table[" ++ i ++ "];") ++ "\n}"
  | .move src dst => return success (e.layout.transfer (← e.typeAt src) (r dst) (r src))
  | .drop i => return success (e.layout.drop (← e.typeAt i) (r i))
  | .pack dst fields =>
    let assigns ← fields.zipIdx.mapM fun (i,f) => do
      return e.layout.transfer (← e.typeAt i) (r dst ++ ".f" ++ toString f) (r i)
    return success (if assigns.isEmpty then r dst ++ ".unused = 0;" else String.intercalate " " assigns)
  | .unpack src fields =>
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
      | _ => ranges.admits hot pc i idx || e.byteFits pc i idx 1
    return if bounded then success read else guarded (a idx ++ " < " ++ src ++ ".len") read
  | .byteLoad dst i idx layout =>
    let src := r i
    let some short := shortByteRange src layout idx | return go no
    let guard := if e.byteFits pc i idx layout.bytes then [] else ["  if (" ++ short ++ ") " ++ go no]
    return String.intercalate "\n" <| ["{", "  const uint64_t offset = " ++ a idx ++ ";"] ++ guard ++
      readElement layout (src ++ ".data + offset") ++ ["  " ++ success (r dst ++ " = value;"), "}"]
  | .byteStore i idx val .u8 =>
    let inside := ranges.admits hot pc i idx || e.byteFits pc i idx 1
    let valueFits := e.storedWords.admits pc val .u8
    let tests := (if inside then [] else [a idx ++ " < " ++ r i ++ ".len"]) ++
      (if valueFits then [] else [a val ++ " <= UINT8_MAX"])
    let write := r i ++ ".data[" ++ a idx ++ "] = (uint8_t)" ++ a val ++ ";"
    return if tests.isEmpty then success write else guarded (String.intercalate " && " tests) write
  | .byteStore i idx val layout =>
    let dst := r i
    let some short := shortByteRange dst layout idx | return go no
    let tests := (if e.byteFits pc i idx layout.bytes then [] else [short]) ++
      (if e.storedWords.admits pc val layout then [] else (oversizedElement layout).toList)
    let guards := if tests.isEmpty then [] else ["  if (" ++ String.intercalate " || " tests ++ ") " ++ go no]
    return String.intercalate "\n" <| ["{", "  const uint64_t offset = " ++ a idx ++ ";",
      "  const uint64_t value = " ++ a val ++ ";"] ++ guards ++
      writeElement layout (dst ++ ".data + offset") ++ ["  " ++ go yes, "}"]
  | .openSpan dst i start count =>
    let src ← e.contents i
    return cond ("vv_span_open(&" ++ r dst ++ ", " ++ src ++ ".data, " ++ src ++ ".len, " ++
      a start ++ ", " ++ a count ++ ")") yes no
  | .openSlice dst src start count =>
    let store ← e.contents src
    let elem := e.layout.ctype (← elemType e dst)
    return cond ("vv_slice_open(&" ++ r dst ++ ", " ++ store ++ ".data, " ++ store ++ ".len, " ++
      a start ++ ", " ++ a count ++ ", sizeof(" ++ elem ++ "))") yes no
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
  | .len dst i | .slen dst i => return success (r dst ++ " = " ++ (← e.contents i) ++ ".len;")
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
    let mut actuals : Array String := #[]
    let mut guards : Array String := #[]
    for ((i, formal), pos) in (args.zip callee.decl.args).zipIdx do
      let parent := r i
      if let some w := windows.find? (·.position == pos) then
        let start := a w.start
        let count := a w.count
        if w.needsBounds args windows then
          let test := if w.start == .lit 0 then s!"{count} > {parent}.len" else
            s!"{start} > {parent}.len || {count} > {parent}.len - {start}"
          guards := guards.push test
        -- Empty windows keep the parent's pointer, including null or an extent
        -- ending at UINTPTR_MAX. Only nonempty ranges form an interior address.
        let data := s!"({count} ? {parent}.data + (size_t){start} : {parent}.data)"
        actuals := actuals.push ("&(" ++ e.layout.ctype formal.ty ++ "){ " ++ data ++ ", (size_t)" ++ count ++ " }")
      else if (← e.typeAt i).reborrowsAs formal.ty then
        actuals := actuals.push ("&(vv_bytes){ " ++ parent ++ ".data, " ++ parent ++ ".len }")
      else if formal.ty.isScalar && args.count i > 1 then
        -- Each read-only scalar actual gets a distinct C object at a restrict boundary.
        actuals := actuals.push ("&(" ++ e.layout.ctype formal.ty ++ "){ " ++ parent ++ " }")
      else actuals := actuals.push ("&" ++ parent)
    let check := if guards.isEmpty then "" else "if (" ++ String.intercalate " || " guards.toList ++ ") " ++ go no ++ " "
    let target := procName e.layout.namePrefix e.names name ++ (if e.direct.contains pc then "_full" else "")
    let invocation := target ++ "(" ++ String.intercalate ", " actuals.toList ++ ")"
    unless e.faulty.contains name do return check ++ cond invocation yes no
    return check ++ "{ int status = " ++ invocation ++ "; if (status < 0) " ++ (← e.faultJump plans pc args) ++
      " " ++ cond "status" yes no ++ " }"

private def cParameters (parameters : List String) : String :=
  if parameters.isEmpty then "void" else String.intercalate ", " parameters

private def Emitter.prototype (e : Emitter) (suffix : String := "") (outlined : Bool := false) : String :=
  let params := e.proc.decl.args.zipIdx.map fun (s,i) =>
    if e.valueWords.contains i then "uint64_t a" ++ toString i else
    (if s.ty.isBorrowed && s.live then "const " else "") ++ e.layout.ctype s.ty ++
      (if s.ty.isByteView then " *a" else " *restrict a") ++ toString i
  let qualifier := if outlined then "static __attribute__((noinline)) " else if e.strips.isEmpty then "static inline "
    else "static\n#if " ++ gccX86Speed ++ "\n__attribute__((noinline,optimize(\"tree-loop-vectorize\",\"vect-cost-model=very-cheap\")))\n#else\ninline\n#endif\n"
  qualifier ++ (if e.faulty.contains e.proc.decl.name then "int " else "bool ") ++ procName e.layout.namePrefix e.names e.proc.decl.name ++ suffix ++ "(" ++
    cParameters params ++ ")"

private def Emitter.tabulation (e : Emitter) (p : Checked) : Result (List String) := do
  let some spec := e.proc.decl.tabulate | return []
  let words ← tabulateWords p e.proc.decl.name spec.count spec.width.bits
  return ["  " ++ tableDeclaration words spec.width,
    "  if (*a0 < UINT64_C(" ++ toString spec.count ++ ")) { *a0 = table[*a0]; return true; }"]

def exportHeader (ieee : Bool) : String :=
  "#include \"values.h\"\n#include <string.h>" ++ (if ieee then "\n#include \"ieee.h\"" else "")

private def foreignParams (byValue : List Bool) : String :=
  cParameters (byValue.map fun input => if input then "uint64_t" else "uint64_t *")

def foreignPrototype (symbol : String) (byValue : List Bool) : String :=
  s!"extern bool {symbol}({foreignParams byValue});"

def foreignTypeCheck (symbol : String) (byValue : List Bool) : String :=
  s!"_Static_assert(_Generic(&{symbol}, bool (*)({foreignParams byValue}): 1, default: 0), \"incompatible Vive provider {symbol}\");"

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
  let params := args.map fun (_, i) => "uint64_t *restrict " ++ arg i
  let signature := "static inline bool " ++ procName e.layout.namePrefix e.names e.proc.decl.name ++ "(" ++
    cParameters params ++ ")"
  let temps := outputs.map fun (_, i) => "  uint64_t " ++ out i ++ ";"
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
  if symbol == base ++ "_full" then return w.stores.isSome
  let fast := symbol == base ++ "_range"
  let fallback := symbol == base ++ "_checked"
  return (fast || fallback) && !w.ranges.guarded.isEmpty && (fast || Range.outlinesFallback w.ranges.guards)

/-- Check names after reachable specialization has fixed the generated symbols.
    Reused foreign symbols may vary their ordinary occupancy summary, but their
    C argument shapes must agree. -/
private def checkForeignSymbols (p : Checked) (namePrefix : String) (names : List String) (widths : List WordWidth)
    (exported : String) (workers : List CallBounds.Worker) (fpEnvironment : Bool) : Result (List (String × List Bool)) := do
  let generated := workers.zip (names.map (procName namePrefix names))
  let mut shapes : List (String × List Bool) := []
  for proc in p.procs do
    if let some symbol := proc.decl.foreignSymbol then
      if symbol == exported then
        throw s!"foreign C symbol '{symbol}' conflicts with the public export symbol"
      if fpEnvironment && (symbol.startsWith "vv_ieee_" || ["fma","fmaf"].contains symbol) then
        throw s!"foreign C symbol '{symbol}' conflicts with the scalar runtime"
      if ["vv_clz64","vv_ctz64","vv_slots_find","vv_slots_mask"].contains symbol ||
          widths.any (fun width => signedName namePrefix width == symbol) ||
          generated.any (fun (w, base) => usesGeneratedSymbol w base symbol) then
        throw s!"foreign C symbol '{symbol}' conflicts with a generated procedure symbol"
      let shape := proc.decl.args.map (·.live)
      if let some prior := shapes.lookup symbol then
        unless prior == shape do
          throw s!"foreign C symbol '{symbol}' has incompatible word/pointer ABI declarations"
      else
        shapes := (symbol, shape) :: shapes
  return shapes.reverse

private def Emitter.fastLoads (e : Emitter) {failure : Nat} (group : LoadRuns.Group e.proc source failure pc)
    (fallback : String) : Result String := do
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
  return "if (" ++ test ++ ") { " ++ String.intercalate " " (assignments ++ [go group.finish]) ++ " } " ++ fallback

/-- On a complete run each store succeeds. Let the host compiler vectorize
    the counted stores, retaining the original instructions for partial runs. -/
private def Emitter.repeatedStore (e : Emitter) (loop : RepeatedStores.Loop p head) (scalar : String) : String :=
  let view := e.place loop.view
  let index := e.place loop.index
  let count := e.place loop.count
  let width := toString loop.layout.bytes
  let bounds := ["count != 0", "start <= " ++ view ++ ".len",
    "count <= (" ++ view ++ ".len - start) / " ++ width]
  let fits := if e.storedWords.admits head loop.value loop.layout then [] else
    (oversizedElement loop.layout).toList.map fun test => "!(" ++ test ++ ")"
  String.intercalate "\n" <|
    ["{", "const uint64_t start = " ++ index ++ ", count = " ++ count ++ ", value = " ++ e.arg loop.value ++ ";",
     "if (" ++ String.intercalate " && " (bounds ++ fits) ++ ") {",
     "for (uint64_t i = 0; i < count; ++i) {"] ++
    writeElement loop.layout (view ++ ".data + start + " ++ width ++ "*i") ++
    ["}", index ++ " = start + " ++ width ++ "*count;", count ++ " = 0;", go loop.finish, "}", "}", scalar]

private def Emitter.stripStatement (e : Emitter) (index : String) : StripLoop.Statement → String
  | .set d a => e.place d ++ " = " ++ e.arg a ++ ";"
  | .bin f d a b => e.place d ++ " = " ++ binExpr e.layout.namePrefix f (e.arg a) (e.arg b) ++ ";"
  | .read d v layout => String.intercalate "\n" (["{"] ++
      readElement layout (e.place v ++ ".data + " ++ index) ++ [e.place d ++ " = value;", "}"])

private def Emitter.strip (e : Emitter) (loop : StripLoop.Loop e.proc) (fallback : String) : String :=
  let index := e.place loop.counter
  let stride := e.arg (.lit loop.stride)
  let guards := ["first <= last", "last <= UINT64_MAX - " ++ stride] ++ loop.views.map fun v =>
    let len := e.place v ++ ".len"
    len ++ " >= " ++ stride ++ " && last <= " ++ len ++ " - " ++ stride
  let operations := String.intercalate "\n" (loop.body.map (e.stripStatement index))
  String.intercalate "\n" ["", "#if " ++ gccX86Speed, "{",
    "const uint64_t first = " ++ index ++ ", last = " ++ e.place loop.limit ++ ";",
    "if (" ++ String.intercalate " && " guards ++ ") {",
    "const uint64_t trips = (last - first) / " ++ stride ++ " + 1, full = trips - trips % 8;",
    "uint64_t j = 0;", "for (; j < full; j += 8) {", "#pragma GCC unroll 1", "for (unsigned lane = 0; lane < 8; ++lane) {",
    index ++ " = first + (j + lane) * " ++ stride ++ ";", operations, "}", "}", "for (; j < trips; ++j) {",
    index ++ " = first + j * " ++ stride ++ ";", operations, "}", index ++ " = first + trips * " ++ stride ++ ";",
    go loop.finish, "}", "}", label loop.header ++ "_scalar:", "#endif", fallback]

/-- A certified sequential scan can use a snapshot move only in the matching
    direction and only when every source and destination access will succeed.
    Other cases execute the original CFG, including its partial refusal state. -/
private def Emitter.byteMove (e : Emitter) (scan : ByteMoveRuns.Loop p head) (scalar : String) : String := Id.run do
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
  let work := [s!"{value} = {view}.data[{lastRead}];",
    s!"memmove({view}.data + {firstDst}, {view}.data + {firstSrc}, (size_t){left});",
    s!"{src} {change} {left};", s!"{dst} {change} {left};", s!"{left} = 0;", go scan.finish]
  return "if (" ++ checks ++ ") { " ++ String.intercalate " " work ++ " } " ++ scalar

private def Emitter.emitBody (e : Emitter) (p : Checked) (code : List (Instr × Nat))
    (plans : List (List Nat)) (window : Option (Window.Plan e.proc))
    (ranges : Range.Plan e.proc) (hot : Bool) (declaration : String) (entry : List String := []) : Result String := do
  let locals := e.proc.decl.locals.zipIdx.map fun (s,j) =>
    let i := e.proc.decl.args.length + j
    let ordinary := "  " ++ e.layout.ctype s.ty ++ " " ++ e.place i ++ ";"
    if e.lowWords.contains i then "#if " ++ gccX86Speed ++ "\n  uint32_t " ++ e.place i ++ ";\n#else\n" ++ ordinary ++ "\n#endif"
    else ordinary
  let entry := match BytePrefix.entry? e.proc with
    | none => entry
    | some fields =>
      let test := match byteExtent? fields.fields.need with
        | some extent => "if (" ++ e.place fields.source ++ ".len < UINT64_C(" ++ toString extent ++ ")) "
        | none => ""
      entry ++ ["  " ++ test ++ go fields.failure]
  let identity := IdentityMap.analyze p e.proc
  let mut body := #[]
  let mut next := 0
  for (ins,i) in code do
    let stmt ← match ins with
      | .ret ok => pure (if ok then "return true;" else "return false;")
      | .fault => e.faultJump plans i []
      | .jump pc =>
        if e.strips.any (fun l => l.finish-1 == i) then
          pure ("\n#if " ++ gccX86Speed ++ "\ngoto " ++ label pc ++ "_scalar;\n#else\n" ++ go pc ++ "\n#endif")
        else pure (go pc)
      | .step op yes no => emitOp p e plans i op yes no window ranges hot
    let stmt := (e.strips.find? (·.header == i)).elim stmt fun loop => e.strip loop stmt
    let stmt := match identity with
      | some map => Id.run do
        let b := map.body
        if map.head != i then return stmt
        let src := e.place b.source
        let dst := e.place b.dest
        let index := e.place b.read
        let written := e.place b.written
        let length := e.place b.length
        let mut guards := [index ++ " == 0", written ++ " == 0", length ++ " == " ++ src ++ ".len"]
        let mut work := []
        if b.dest != b.source then
          guards := guards ++ [length ++ " <= " ++ dst ++ ".len",
            s!"!vv_byte_ranges_overlap({src}.data, {src}.len, {dst}.data, {dst}.len)"]
          work := [s!"vv_copy_disjoint({dst}.data, {src}.data, {length});"]
        work := work ++ [index ++ " = " ++ length ++ ";", written ++ " = " ++ length ++ ";", go b.finish]
        return "if (" ++ String.intercalate " && " guards ++ ") { " ++ String.intercalate " " work ++ " } " ++ stmt
      | none => stmt
    let (text, after) ← match ins with
      | .step (.byteStore ..) .. =>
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
          let select := "\n#if defined(__GNUC__) && !defined(__clang__) && defined(__x86_64__)\n" ++ stmt ++
            "\n#else\n" ++ counted ++ "\n#endif"
          pure (select, next)
      | .step (.load _ source (.lit _)) _ failure =>
        match if i < next then none else LoadRuns.atPC? e.proc source i failure with
        | some group => pure (← e.fastLoads group stmt, i + group.reads.length)
        | none => pure (stmt, next)
      | _ => pure (stmt, next)
    next := after
    body := body.push (label i ++ ": " ++ text)
  let exits ← plans.zipIdx.mapM fun (plan,i) => do
    let drops ← plan.mapM fun slot => do return e.layout.drop (← e.typeAt slot) (e.place slot)
    return "F" ++ toString i ++ ": " ++ String.intercalate " " (drops ++ ["return -1;"])
  return declaration ++ " {\n" ++ String.intercalate "\n"
    ((← e.tabulation p) ++ locals ++ entry ++ ["  goto L0;"] ++ body.toList ++ exits) ++ "\n}"

private def Emitter.emit (e : Emitter) (p : Checked) : Result String := do
  if let some symbol := e.proc.decl.foreignSymbol then return e.foreignBody symbol
  let code ← e.proc.reachable
  let plans ← e.cleanups code
  let window := Window.select e.proc
  let plan := e.ranges
  let ordinary := {e with stores := none}
  if plan.guarded.isEmpty then return ← ordinary.emitBody p code plans window plan false e.prototype
  let fast ← ordinary.emitBody p code plans window plan true (e.prototype "_range")
  let guards := plan.guards
  let gate := String.intercalate " && " <| guards.map fun (owner,n) =>
    e.place n ++ " <= " ++ e.place owner ++ ".len"
  let call := fun (suffix : String) (values : List Nat) =>
    let args := (List.range e.proc.decl.args.length).map fun i =>
      (if values.contains i then "*a" else "a") ++ toString i
    procName e.layout.namePrefix e.names e.proc.decl.name ++ suffix ++ "(" ++ String.intercalate ", " args ++ ")"
  let dispatch := "  if (" ++ gate ++ ") return " ++ call "_range" [] ++ ";"
  if !Range.outlinesFallback guards then
    let body ← ordinary.emitBody p code plans window plan false e.prototype [dispatch]
    return String.intercalate "\n\n" [fast,body]
  let fallback := {ordinary with valueWords := WordInputs.select e.proc}
  let checked ← fallback.emitBody p code plans window plan false (fallback.prototype "_checked" true)
  let wrapper := e.prototype ++ " {\n" ++ dispatch ++ "\n  return " ++ call "_checked" fallback.valueWords ++ ";\n}"
  let mut bodies := [fast,checked,wrapper]
  if e.stores.isSome then
    bodies := bodies ++ [← e.emitBody p code plans window plan true (e.prototype "_full")]
  return String.intercalate "\n\n" bodies

private def isSymbol (s : String) : Bool :=
  s.startsWith "vive_" && s.length > 5 && s.toList.all fun c =>
    ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'

private def hostParam (s : Slot) (i : Nat) : List String :=
  let n := toString i
  if !s.live then [] else if s.ty == .span then ["const uint64_t *p" ++ n, "size_t n" ++ n]
  else if s.ty.isByteView then
    [(if s.ty == .bytes then "const " else "") ++ "uint8_t *p" ++ n, "size_t n" ++ n]
  else ["uint64_t x" ++ n]

/-- The caller owns the supplied storage. Each result is a writable word,
    so it must be disjoint from every other result and every nonempty view. -/
private def guardHostRanges (views : List (Slot × Nat)) (results : List String)
    (fixedReads : Bool) (minimum : Option (LoadRuns.EntryMinimum proc)) : List String := Id.run do
  if views.isEmpty && results.length == 1 then return []
  let wordRange := fun n => n ++ ", sizeof *" ++ n
  let invalid := fun r => "!vv_byte_range_valid(" ++ r ++ ")"
  let overlaps := fun a b => "vv_byte_ranges_overlap(" ++ a ++ ", " ++ b ++ ")"
  let reject := fun test => "  if (" ++ test ++ ") return false;"
  let resultRows := ByteRanges.guardRows (fun _ => true) results
  let guards := resultRows.flatMap fun (n, rest) =>
    reject (invalid (wordRange n)) :: rest.map (fun b => reject (overlaps (wordRange n) (wordRange b)))
  let spanSizes := views.flatMap fun (s, i) =>
    if s.ty != .span then [] else
      let n := toString i
      let (helper, bound) := match minimum.filter (·.source == i) with
        | some m => ("vv_word_span_required", ", UINT64_C(" ++ toString (LoadRuns.maximum m.group.reads) ++ ")")
        | none => ("vv_word_span_size", "")
      ["  size_t b" ++ n ++ ";", reject ("!" ++ helper ++ "(p" ++ n ++ ", n" ++ n ++ bound ++ ", &b" ++ n ++ ")")]
  let rows := ByteRanges.guardRows (fun (s, _) => s.ty == .mutbytes) views
  let viewRange := fun (s : Slot) i => "p" ++ toString i ++ ", " ++
    (if s.ty == .span then "b" else "n") ++ toString i
  let viewGuards := fun (outRanges : List String) => Id.run do
    let checks := spanSizes ++ rows.flatMap fun ((s, i), partners) =>
      let r := viewRange s i
      let bounds := invalid r :: outRanges.map (overlaps r)
      reject (String.intercalate " || " bounds) :: partners.map (fun (t, j) => reject (overlaps r (viewRange t j)))
    if fixedReads && minimum.isNone then
      if let [(arg, i)] := views then
        if arg.ty == .span then
          return ["  if (n" ++ toString i ++ ") {"] ++ checks.map ("  " ++ ·) ++ ["  }"]
    return checks
  let separate := guards ++ viewGuards (results.map wordRange)
  let [_] := views | return separate
  if results.length < 3 then return separate
  let some bytes := byteExtent? (8 * results.length) | return separate
  let contiguous := fun (first : String) (rest : List String) =>
    String.intercalate " && " <| rest.zipIdx.map fun (ptr, i) =>
      s!"(uintptr_t){ptr} == (uintptr_t){first} + UINT64_C({8 * (i+1)})"
  let first :: rest := results | return separate
  let last :: prior := results.reverse | return separate
  let group := s!"result_group, UINT64_C({bytes})"
  return ["#if " ++ clangX86Speed,
          "  const uint64_t *result_group = NULL;",
          s!"  if ({contiguous first rest}) result_group = {first};",
          s!"  else if ({contiguous last prior}) result_group = {last};",
          "  if (vv_byte_range_valid(" ++ group ++ ")) {"] ++
    (viewGuards [group]).map ("  " ++ ·) ++ ["  } else", "#endif", "  {"] ++
    separate.map ("  " ++ ·) ++ ["  }"]

private def exportWrapper (layout : Layout) (proc : CheckedProc) (symbol target : String) (mayFault fixedReads fpEnvironment : Bool) : Result String := do
  let entry := proc.decl
  unless isSymbol symbol do throw "export symbol must be an ASCII C identifier starting with 'vive_'"
  let outputs ← entry.hostEntryResults
  let single := outputs.length == 1
  let results := outputs.zipIdx.map fun (_,i) => if single then "result" else "result" ++ toString i
  let args := entry.args.zipIdx
  let inputs := args.flatMap fun (s,i) => hostParam s i
  let views := args.filter fun (s,_) => s.ty.isHostView
  let descriptors := views.map fun (s,i) =>
    let n := toString i
    "  " ++ layout.ctype s.ty ++
      " x" ++ n ++ " = { p" ++ n ++ ", n" ++ n ++ " };"
  let passed := args.map fun (_,i) => "&x" ++ toString i
  let invocation := target ++ "(" ++ String.intercalate ", " passed ++ ")"
  let failed := if mayFault then invocation ++ " != 1" else "!" ++ invocation
  let locals := outputs.map fun (_,i) => "  uint64_t x" ++ toString i ++ ";"
  let stores := (outputs.zip results).map fun ((_,i), n) => "  *" ++ n ++ " = x" ++ toString i ++ ";"
  return "bool " ++ symbol ++ "(" ++ cParameters (inputs ++ results.map ("uint64_t *" ++ ·)) ++ ") {\n" ++
    String.intercalate "\n" ((if fpEnvironment then ["  if (!vv_ieee_admitted()) return false;"] else []) ++ guardHostRanges views results fixedReads (if fixedReads then LoadRuns.entryMinimum? proc else none) ++ descriptors ++ locals) ++ "\n" ++
    "  if (" ++ failed ++ ") return false;\n" ++
    String.intercalate "\n" stores ++ "\n  return true;\n}"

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

/-- Shared checked worker emission for the separately admitted owning profile.
    The wrapper supplies its distinct entry-status protocol. -/
def emitOwningWorker (p : Checked) (layout : Layout) (symbol wrapper : String) : Result String := do
  unless (← p.faultingProcs).isEmpty do throw "owning worker rejects reachable Fault"
  if p.procs.any (·.decl.foreignSymbol.isSome) then throw "owning worker rejects foreign leaves"
  let names := p.procs.map (·.decl.name)
  let (widths, _, fpEnvironment) ← exportUses p
  if fpEnvironment then
    throw "owning worker rejects reachable floating arithmetic requiring environment admission"
  let workers := CallBounds.plan p
  discard <| checkForeignSymbols p layout.namePrefix names widths symbol workers fpEnvironment
  let direct := CallBounds.directCalls workers
  let emitters := workers.map fun w =>
    let low := LowWord.select w.proc
    ({ layout, names, faulty := [], fpEnvironment, proc := w.proc, remaining := Remaining.analyze w.proc,
       fixedBytes := FixedBytes.analyze w.proc, storedWords := StoredWord.analyze w.proc,
       signedProducts := SignedProduct.analyze w.proc, ranges := w.ranges, stores := w.stores,
       narrowWords := if Reference.incomingArity p w.proc then WordNarrow.select p w.proc else [],
       lowWords := low, strips := StripLoop.select w.proc low,
       direct := direct.getD w.proc.decl.name [],
       cursors := if Reference.incomingArity p w.proc then CursorBounds.select w.proc else [],
       vacancies := CursorVacancy.select w.proc } : Emitter)
  let declarations := emitters.flatMap fun e =>
    [e.prototype ++ ";"] ++ (if e.stores.isSome then [e.prototype "_full" ++ ";"] else [])
  let definitions ← emitters.mapM (·.emit p)
  return String.intercalate "\n\n"
    (["#include \"own_layout.h\"" ++ (if fpEnvironment then "\n#include \"ieee.h\"" else "")] ++ widths.map (signedHelper layout.namePrefix) ++
     [String.intercalate "\n" declarations] ++ definitions ++ [wrapper])

end Native

/-- C definition and reachable provider declarations from a single checked entry. -/
structure RenderedExport where
  symbol : String
  code : String
  providers : List (String × List Bool)
  fpEnvironment : Bool

/-- A length-delimited symbol makes private names distinct even for roots with a common prefix. -/
def embeddedPrefix (symbol : String) : String := s!"vv_local_{symbol.length}_{symbol}_"

/-- Render one checked root with its own foreign grants. Embedded roots give their
    wrapper internal linkage and qualify all file-scope private identifiers. -/
def renderExport (p : Checked) (proc symbol : String) (trustedModules : List String)
    (embedded : Bool) : Result RenderedExport := do
  let p ← lowerKeys p proc
  checkForeignOrigins p trustedModules
  let decl ← Native.lookupProc p proc
  let names := p.procs.map (·.decl.name)
  let (widths, fixedReads, fpEnvironment) ← Native.exportUses p
  let workers := CallBounds.plan p
  let namePrefix := if embedded then embeddedPrefix symbol else "vv_"
  let providers ← Native.checkForeignSymbols p namePrefix names widths symbol workers fpEnvironment
  let faulty ← p.faultingProcs
  let layout ← Native.Layout.make p (p.procs.flatMap (·.decl.slots.map (·.ty)))
  let layout := { layout with namePrefix }
  let wrapper ← Native.exportWrapper layout decl symbol (Native.procName namePrefix names proc)
    (faulty.contains proc) fixedReads fpEnvironment
  let direct := CallBounds.directCalls workers
  let emitters := workers.map fun w =>
    let arity := Reference.incomingArity p w.proc
    let low := LowWord.select w.proc
    ({ layout, names, faulty, fpEnvironment, proc := w.proc, remaining := Remaining.analyze w.proc, fixedBytes := FixedBytes.analyze w.proc, storedWords := StoredWord.analyze w.proc,
       signedProducts := SignedProduct.analyze w.proc,
       ranges := w.ranges, stores := w.stores,
       direct := direct.getD w.proc.decl.name [],
       narrowWords := if arity then WordNarrow.select p w.proc else [],
       lowWords := low, strips := StripLoop.select w.proc low,
       cursors := if arity then CursorBounds.select w.proc else [],
       vacancies := CursorVacancy.select w.proc } : Native.Emitter)
  let types ← layout.emit p
  let declarations := emitters.flatMap fun e =>
    [e.prototype ++ ";"] ++ (if e.stores.isSome then [e.prototype "_full" ++ ";"] else [])
  let definitions ← emitters.mapM (·.emit p)
  let header := if embedded then [] else [Native.exportHeader fpEnvironment]
  let foreigns := if embedded then [] else providers.map fun (name, byValue) => Native.foreignPrototype name byValue
  let wrapper := (if embedded then "static inline " else "") ++ wrapper
  let code := String.intercalate "\n\n"
    (header ++ [types] ++ widths.map (Native.signedHelper namePrefix) ++
     (if foreigns.isEmpty then [] else [String.intercalate "\n" foreigns]) ++
     [String.intercalate "\n" declarations] ++ definitions ++ [wrapper]) ++ "\n"
  return { symbol, code, providers, fpEnvironment }

def emitExport (p : Checked) (proc symbol : String) (trustedModules : List String := []) : Result String := do
  return (← renderExport p proc symbol trustedModules false).code

/-- Successful native export authorizes every foreign leaf in the reachable
    specialization by the leaf's own module identity. The host supplies the
    module identities for programmatic inputs and the foreign ABI itself. -/
theorem renderExport_foreign_origin {p specialized : Checked} {proc symbol : String} {embedded : Bool} {unit : RenderedExport}
    {trusted : List String} (lowered : lowerKeys p proc = .ok specialized)
    (emitted : renderExport p proc symbol trusted embedded = .ok unit) {leaf : CheckedProc}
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
  cases h : renderExport p proc symbol trusted false with
  | error message =>
    unfold emitExport at emitted
    rw [h] at emitted
    change (Except.error message : Result String) = .ok code at emitted
    cases emitted
  | ok unit => exact renderExport_foreign_origin lowered h reachable binding

end Vive.Values
