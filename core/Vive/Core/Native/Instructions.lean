import Vive.Core.Native.Instructions.Calls
import Vive.Core.Native.Instructions.Storage
import Vive.Core.Native.Instructions.Words
import Vive.Core.Native.Scan
import Vive.Core.Native.Scalar
import Vive.Core.Native.ObjectAccess
import Vive.Core.ValueInputs
import Vive.NativeViews
import Vive.Std.Native
import Vive.Core.Native.LoopStorage
import Vive.Core.Native.Target
import Vive.Core.Native.GuardedAccess
import Vive.Core.Optimize.Compaction.Close

/-! Render individual checked instructions as C statements. -/
open Vive.C (Statement go)

namespace Vive.Core.Native
open Instructions

/-- C guarantees at least 65535 for SIZE_MAX. A larger literal offset
    can exceed the target's largest array. Convert it to size_t in the
    runtime helper after the logical bounds check. -/
def Instructions.wordIndex (offset : Arg) (spelling : String) :=
  match offset with
  | .lit n => if n.toNat < 65535 / 8 then spelling else s!"vv_word_index({spelling})"
  | .reg _ => spelling

def Instructions.defaultIndex (n : Nat) :=
  wordIndex (.lit n.toUInt64) s!"UINT64_C({n})"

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

def byteTableName (pc : Nat) : String := "vv_rows" ++ toString pc

/-- Keep the original operand, fitted cursor and address proof together. -/
def Instructions.index (e : Emitter) (pc : Nat) (op : Op) (arg : Arg) (body : Optimizer.Body)
    (gate : Option (GuardedAccess e.proc e.elisions.descriptors)) : ByteAccess.Index :=
  let resolved := GuardedAccess.resolve e.toProcedure pc op body gate
  ⟨arg,resolved.2.getD (e.arg arg),resolved.1⟩

private def AccessBounds.check (bounds : AccessBounds) (edges : Edges) (test stmt : String) : Statement :=
  match bounds.test? test with
  | none => edges.success stmt
  | some test => edges.guarded test stmt

def Instructions.emitOp (e : Emitter) (plans : List (List Nat)) (pc : Nat) (op : Op) (yes no : Nat)
    (body : Optimizer.Body) (gate : Option (GuardedAccess e.proc e.elisions.descriptors) := none)
    (fitsBinary32 := false) (fittedWindow := false) (arithmetic : Instructions.Arithmetic := .scalar)
    (writeView? : Option String := none) : Result Statement := do
  let r := fun i => e.place i
  let a := fun x => e.arg x
  let edges : Edges := ⟨yes,no⟩
  let address := fun idx => index e pc op idx body gate
  match op with
  | .boolEq x y => return edges.branch (s!"{r x} == {r y}")
  | .object access => Object.render e pc access yes no
  | .host h =>
    match h with
    | .field dst src record member index =>
      let ty ← e.typeAt dst
      let expr := e.layout.viewABI.readField e.layout.hostViews (r src) record member index ty
      return edges.assign (r dst) expr
    | .shareBytes dst src =>
      let extent := match (← e.typeAt src).referent with
        | .array count _ => LoanExtent.fixed count none
        | _ => .slice
      Object.render e pc (.lend dst src extent .octet) yes no
    | .table dst _ rows =>
      if (e.tableSize? dst).isSome then return edges.success (ByteTable.init (r dst) (rows.map e.place))
      let name := byteTableName pc
      let stores := rows.zipIdx.map fun (src,i) => s!"{name}[{i}] = {r src}; "
      return edges.success (String.join stores ++ r dst ++ " = VV_LITERAL(vv_slice){" ++ name ++ ", " ++ toString rows.length ++ "};")
    | .get dst src idx =>
      let i := address idx
      let view := r src
      let cell ← match ← e.typeAt src with
        | .slice .bytes =>
          pure (if (e.tableSize? src).isSome then ByteTable.element view i.expression
            else e.layout.typedCell .bytes view i.expression true)
        | .host (.slice elem) =>
          pure (e.layout.viewABI.element e.layout.namePrefix e.layout.hostViews view i.expression elem)
        | _ => throw "expected a host slice"
      return i.bounds.check edges s!"{i.expression} < {view}.len" s!"{r dst} = {cell};"
    | .textEq x y =>
      return edges.branch (e.layout.viewABI.textEq (r x) (r y))
  | .scalar i instr =>
    if let .integer fn x y := instr then
      if let some plan := Integer.checkedPlan? fn then return plan.render (a x) (a y) (r i) (go no) ++ go yes
    let expression := match instr with
      | .sqrt p src => squareRoot p (orderedValue (e.place src)) (e.domainRoots.get.contains pc)
      | _ => checkedScalar e.place e.arg instr (fun src => e.layout.tag e.slots[src]!.ty.referent) e.labels
    let rhs := if instr.arithmetic then checkedResult e.admittedFP expression else expression
    let assign := r i ++ " = " ++ rhs ++ ";"
    if let .octetOfWord x := instr then return edges.guarded (a x ++ " <= UINT8_MAX") assign
    if let .fromBits .binary32 x := instr then
      unless fitsBinary32 do return edges.guarded (a x ++ " <= UINT32_MAX") assign
    return edges.success assign
  | .set i x => return e.setWord edges i x
  | .countZeros side i x => return e.countZeros pc edges side i x
  | .bin f i x y => return e.wordBinary pc edges f i x y arithmetic
  | .divmod q rem x y => return e.divide pc edges q rem x y arithmetic
  | .clear _ | .endLoans _ | .returnOctets .. => return go yes
  | .lendOctets dst src => Object.render e pc (.lend dst src (.buffer (.scalar .octet)) .octet) yes no
  | .bank op =>
    match op with
    | .save i value => return edges.success s!"vive_save({e.bank i}, {a value});"
    | .restore dst i => return edges.branch s!"vive_restore({e.bank i}, &{r dst})"
    | .copy dst offset src start count =>
      return edges.branch s!"vive_copy_cells({r dst}.data, {r dst}.len, {a offset}, {r src}.data, {r src}.len, {a start}, {a count}, false)"
    | .views i body => return Statement.join " " (NativeViews.emitCells (r i ++ ".data") (r i ++ ".len") yes no body)
    | .cleanup =>
      let owners := (e.proc.unwindAt (pc)).filter fun i => e.slots[i]!.ty == .owner
      let drops := owners.map fun i => e.disposeValue .owner (r i)
      let forget := if e.banked then ((e.frames.saved.getD e.proc.decl.name []).filter (fun i => !ValueInputs.retained e.proc.decl i)).map fun i => s!"vive_forget_saved({e.bank i});" else []
      return edges.success (String.intercalate " " (drops ++ forget))
  | .choice => return edges.branch "vive_branch"
  | .protocol op =>
    match ← Vive.Std.Native.lower op e.place with
    | .test expr => return edges.branch expr
    | .step code ok => return Statement.join " " (code.map Statement.text ++ [go (if ok then yes else no)])
  | .joinStart => e.joined (← Parallel.site e.proc pc)
  | .cmp f x y => return e.wordComparison pc edges f x y
  | .select f dst x y t v => return e.wordSelect pc edges f dst x y t v
  | .lookup index t => return e.lookupWord edges index t
  | .move src dst =>
    let ty ← e.typeAt src
    return edges.success ((e.placeMove ty src dst).render e.layout)
  | .drop i =>
    let type ← e.typeAt i
    return edges.success (e.disposeValue type (r i))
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
    return if injecting then edges.success (e.layout.setTag ty.referent tag place ++ body)
      else match e.caseDecisions[pc]?.join with
        | some true => edges.success body
        | some false => go no
        | none => edges.guarded (active ++ " == " ++ toString tag) body
  | .openWindow ⟨dst,src,start,count,series⟩ =>
    let (outside,child) := e.byteWindow (← e.typeAt dst) (r src) start count series fittedWindow
    let assign := r dst ++ " = " ++ child ++ ";"
    return if fittedWindow then edges.success assign else edges.guarded ("!(" ++ outside ++ ")") assign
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
    let stores := edges.success (if assigns.isEmpty then r dst ++ ".unused = 0;" else String.intercalate " " assigns)
    -- An unoptimized compound literal can require another record on the stack.
    return init?.elim stores (fun init => Statement.target Target.speed init stores)
  | .unpack src fields =>
    if e.recordFields.contains src then return go yes
    let ty ← e.typeAt src
    let assigns ← fields.zipIdx.mapM fun (i,f) => do
      let member := if ty matches .array .. then s!".data[{f}]" else "." ++ e.layout.field ty f
      return e.layout.transfer (← e.typeAt i) (r i) (r src ++ member)
    return edges.success (String.intercalate " " assigns)
  | .alloc i n =>
    let defaults := e.freshOwners[pc]?
    let allocation := if defaults.isSome then "vv_owner_overwrite" else "vv_owner_new"
    let allocate := s!"{allocation}(&{r i}, {a n})"
    let zeros := (defaults.getD []).map fun (lo,hi) =>
      if hi == lo+1 then s!"{r i}.data[{defaultIndex lo}] = 0;"
      else s!"(memset)({r i}.data + {defaultIndex lo}, 0, {defaultIndex (hi-lo)} * sizeof(uint64_t));"
    return e.allocateOwner edges i (a n) allocate zeros
  | .fromWords i words =>
    let initial := if words.isEmpty then "NULL" else
      "(const uint64_t[]){" ++ String.intercalate ", " (words.map e.arg) ++ "}"
    let allocate := s!"vv_owner_from(&{r i}, {initial}, {words.length})"
    return e.allocateOwner edges i (toString words.length) allocate
  | .store dst idx val =>
    let i := address idx
    let store := r dst
    let write := s!"{store}.data[{wordIndex idx i.expression}] = {a val};"
    return i.bounds.check edges s!"{i.expression} < {store}.len" write
  | .load dst src idx =>
    let i := address idx
    let store ← e.contents src
    let (test,read) := e.storageLoad pc op s!"{i.expression} < {store}.len"
      (r dst) s!"{store}.data[{wordIndex idx i.expression}]"
    return i.bounds.check edges test read
  | .octetFind dst src needle reverse =>
    let view := r src
    let k := if reverse then Scan.Kernel.rfind else .find
    let args := "VV_LITERAL(vv_bytes){" ++ view ++ ".data, " ++ view ++ ".len}, " ++
      (if reverse then "" else "0, ") ++ r needle ++ ", &at"
    return "{ uint64_t at; " ++ edges.guarded (k.symbol e.toModule ++ "(" ++ args ++ ") && at != " ++ view ++ ".len")
      (r dst ++ " = at;") ++ " }"
  | .byteLoad dst i idx layout | .octetLoad dst i idx layout =>
    let octets := match op with | .octetLoad .. => true | _ => false
    let src ← if !octets && layout == .u8 then e.contents i else pure (r i)
    return ByteAccess.read (r dst) src (address idx) (e.toProcedure.readField pc layout) octets yes no
  | .byteStore i idx val layout =>
    return ByteAccess.write (writeView?.getD (r i)) (address idx) layout (a val) (e.storedWords.admits pc val layout) yes no
  | .openSpan dst i start count =>
    let src ← e.contents i
    return edges.branch ("vv_span_open(&" ++ r dst ++ ", " ++ src ++ ".data, " ++ src ++ ".len, " ++
      a start ++ ", " ++ a count ++ ")")
  | .openSlice dst src start count =>
    let s ← e.indexedStore src
    let source := match s.ty.referent with
      | .compact _ => s!"vv_compact_slice_open(&{r dst}, &{s.place}"
      | _ => s!"vv_slice_open(&{r dst}, {s.place}.data, {storageLength s.ty s.place}"
    return edges.branch s!"{source}, {a start}, {a count}, {s.elementSize})"
  | .equalViews dst left right =>
    if left == right then return edges.success (s!"{r dst} = 1;")
    if (← e.typeAt left).isByteView then
      let x := r left
      let y := r right
      return edges.success (s!"{r dst} = {x}.len == {y}.len && (!{x}.len || memcmp({x}.data, {y}.data, {x}.len) == 0);")
    let size := (← e.indexedStore left).elementSize
    return edges.assign (r dst) s!"vv_slices_equal(&{r left}, &{r right}, {size})"
  | .borrow dst src path => return edges.success (r dst ++ " = &" ++ placeExpression (r src) path (e.labels src) ++ ";")
  | .borrowCell dst i idx => e.borrowCell pc edges dst i idx gate
  | .compactOpen dst src start =>
    return edges.guarded (a start ++ " <= " ++ r src ++ ".len")
      (r dst ++ " = (vv_compact){.storage = " ++ r src ++ ", .kept = " ++ a start ++
        ", .read = " ++ a start ++ "};")
  | .compactClose dst src =>
    let c := r src
    if CursorClose.admits e.proc pc src then
      return edges.success (r dst ++ " = " ++ c ++ ".storage; " ++ r dst ++ ".len = " ++ c ++ ".kept;")
    let contiguous := c ++ ".kept == " ++ c ++ ".read || " ++ c ++ ".read == " ++ c ++ ".storage.len"
    return edges.guarded contiguous (r dst ++ " = " ++ c ++ ".storage; " ++ r dst ++ ".len -= " ++
      c ++ ".read - " ++ c ++ ".kept;")
  | .compactNext i dst | .compactNextBack i dst =>
    let s ← e.indexedStore i
    let front := op matches .compactNext ..
    let pos := if front then s.place ++ ".read++" else "--" ++ s.place ++ ".storage.len"
    let transfer := s.transfer (r dst) (s.cell pos)
    if front && e.cursors.admits pc i then return edges.success transfer
    return edges.guarded s!"{s.place}.read < {s.place}.storage.len" transfer
  | .compactKeep i src =>
    let s ← e.indexedStore i
    let transfer := s.transfer (s.cell (s.place ++ ".kept++")) (r src)
    if e.vacancies.admits pc i then return edges.success transfer
    return edges.guarded s!"{s.place}.kept < {s.place}.read" transfer
  | .compactLast dst i =>
    let s ← e.indexedStore i
    let cell := s.cell (s.place ++ ".kept - 1")
    return edges.guarded (s.place ++ ".kept != 0") s!"{r dst} = &{cell};"
  | .cellStorage dst src narrow =>
    if narrow then
      return edges.guarded (r src ++ ".len == 1 && " ++ r src ++ ".cap == 1")
        (r dst ++ ".data = " ++ r src ++ ".data;")
    return edges.success (r dst ++ " = (vv_buffer){" ++ r src ++ ".data, 1, 1};")
  | .cellNew i item =>
    let elem ← e.typeAt item
    let alloc := e.layout.storeCall elem "buffer_init" "storage" "1"
    let value := if e.zeroConstructions.get.contains pc && (e.layout.hostBinding elem).isNone then
      "VV_ZERO(" ++ e.layout.ctype elem ++ ")"
    else r item
    let put := e.layout.transfer elem (e.layout.typedCell elem "storage" "0") value
    return "{ vv_buffer storage; " ++ edges.guarded alloc (put ++ " " ++ r i ++ ".data = storage.data;") ++ " }"
  | .cellTake i item =>
    let elem ← e.typeAt item
    let get := e.layout.transfer elem (r item) (e.layout.typedCell elem (r i) "0")
    return edges.success (get ++ " " ++ e.layout.cellFree elem (r i ++ ".data"))
  | .exchangeField i idx field item =>
    let s ← e.indexedStore i
    let pos := a idx
    let member := s.cell pos ++ "." ++ e.layout.field s.elem field
    return edges.guarded (s.slotCall "has" [pos]) (← e.layout.exchange e.graph (← e.typeAt item) member (r item))
  | .init i n | .sinit i n | .reserve i n => e.reserveStore edges op i n
  | .shrinkTo i floor =>
    let s ← e.indexedStore i
    return edges.branch (e.layout.storeCall s.elem "buffer_shrink_to" s.place (a floor))
  | .len dst i | .slen dst i =>
    let ty ← e.typeAt i
    return edges.assign (r dst) (storageLength ty (e.storagePlace i ty))
  | .capacity dst i | .scap dst i => return edges.assign (r dst) ((← e.contents i) ++ ".cap")
  | .put i elem => e.bufferPut pc edges i elem
  | .take i elem =>
    let s ← e.indexedStore i
    let place := s.cell ("--" ++ s.place ++ ".len")
    return edges.guarded (s.place ++ ".len != 0") (s.transfer (r elem) place)
  | .exchange i idx elem => e.exchangeCell pc edges i idx elem
  | .swap i left right => e.swapCells pc edges i left right
  | .reverseRange i first count =>
    let s ← e.indexedStore i
    let exchange ← e.layout.exchange e.graph s.elem (s.cell "lo + k") (s.cell "lo + n - 1 - k")
    let length := s.place ++ ".len"
    return edges.guarded (a first ++ " <= " ++ length ++ " && " ++ a count ++ " <= " ++ length ++ " - " ++ a first)
      ("{ size_t lo = " ++ a first ++ ", n = " ++ a count ++
       "; for (size_t k = 0; k < n / 2; ++k) { " ++ exchange ++ " } }")
  | .copyWithin i first stop dest =>
    return edges.branch ((← e.indexedStore i).bulk "copy_within" [a first,a stop,a dest])
  | .extendWithin i first stop =>
    return edges.branch ((← e.indexedStore i).bulk "extend_within" [a first,a stop])
  | .copyFromSlice i first stop src =>
    return edges.branch ((← e.indexedStore i).bulk "copy_from_slice" [a first,a stop,"&" ++ r src])
  | .appendSlice i src =>
    return edges.branch ((← e.indexedStore i).bulk "append_slice" ["&" ++ r src])
  | .releaseEmpty i =>
    let free ← match ← e.typeAt i with
      | .buf elem => pure (e.layout.storeFree elem false ("&" ++ r i))
      | .slots elem => pure (e.layout.storeFree elem true ("&" ++ r i))
      | _ => throw "expected native element storage"
    return edges.guarded (r i ++ ".len == 0") free
  | .destination d => e.destination edges d
  | .shas i idx =>
    if let some ok := e.knownCell pc false then return go (if ok then yes else no)
    return edges.branch ((← e.indexedStore i).slotCall "has" [a idx])
  | .sfind dst i start limit =>
    return edges.assign (r dst) ((← e.indexedStore i).slotCall "find" [a start,a limit])
  | .smask dst i start =>
    return edges.assign (r dst) ((← e.indexedStore i).slotCall "mask" [a start])
  | .sput i idx elem => e.slotPut pc edges i idx elem
  | .stake i idx elem => e.slotTake pc edges i idx elem
  | .srotate i first cut stop =>
    return edges.branch ((← e.indexedStore i).bulk "rotate" [a first,a cut,a stop])
  | .smoveWithin i first stop dest =>
    return edges.branch ((← e.indexedStore i).bulk "move_within" [a first,a stop,a dest])
  | .smove src x dst y => e.slotMove edges src x dst y
  | .hash .. | .hashRef .. | .equal .. | .compareKeys .. | .relateRefs .. => throw "native: key derivation was not lowered"
  | .call name _ args windows =>
    let callee ← lookupProc e.graph name
    e.invoke plans pc yes no callee name args windows (← e.callActuals name callee.decl.args args windows)

end Vive.Core.Native
