import Vive.Core.Native.Instructions.Calls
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
import Vive.Core.Optimize.RelativeIndices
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

/-- Capacity zero creates only a descriptor. Even with a custom allocator
    the runtime neither visits a resident nor requests storage. -/
def Instructions.emptyStore? : Op → Option Nat
  | .init dst (.lit 0) | .sinit dst (.lit 0) => some dst
  | _ => none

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
  let slotFn := fun i op => do return e.layout.slotFunction (← elemType e i) op
  let r := fun i => e.place i
  let a := fun x => e.arg x
  let edges : Edges := ⟨yes,no⟩
  let knownCell := fun dense => e.knownCells.get[pc]?.join.bind (ElementCheck.Claim.decision dense)
  let checkedCell := fun dense test stmt =>
    match knownCell dense with
    | some true => edges.success stmt
    | some false => go no
    | none => edges.guarded test stmt
  let address := fun idx => index e pc op idx body gate
  match op with
  | .boolEq x y => return edges.branch (s!"{r x} == {r y}")
  | .object access => Object.render e pc access yes no
  | .host h =>
    match h with
    | .field dst src record member _ =>
      let ty ← e.typeAt dst
      let expr := e.layout.viewABI.readField e.layout.hostViews (r src) record member ty
      return edges.success (s!"{r dst} = {expr};")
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
    if e.banked then
      let test := s!"vive_allocation_allowed({e.bank i}, {a n}) && {e.bank i}->next != UINT64_MAX && " ++ allocate
      return edges.guarded test (String.intercalate " " (zeros ++ [s!"vv_issue_owner({e.bank i}, &{r i});"]))
    if zeros.isEmpty then return edges.branch allocate
    return edges.guarded allocate (String.intercalate " " zeros)
  | .fromWords i words =>
    let initial := if words.isEmpty then "NULL" else
      "(const uint64_t[]){" ++ String.intercalate ", " (words.map e.arg) ++ "}"
    let allocate := s!"vv_owner_from(&{r i}, {initial}, {words.length})"
    if e.banked then return edges.guarded (s!"vive_allocation_allowed({e.bank i}, {words.length}) && {e.bank i}->next != UINT64_MAX && " ++ allocate) s!"vv_issue_owner({e.bank i}, &{r i});"
    return edges.branch allocate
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
    let store ← e.contents src
    let elem := e.layout.ctype (← elemType e dst)
    let source ← match ← e.typeAt src with
      | .array n _ | .ref (.array n _) => pure ("vv_slice_open(&" ++ r dst ++ ", " ++ store ++ ".data, " ++ toString n)
      | .compact _ | .ref (.compact _) => pure ("vv_compact_slice_open(&" ++ r dst ++ ", &" ++ store)
      | _ => pure ("vv_slice_open(&" ++ r dst ++ ", " ++ store ++ ".data, " ++ store ++ ".len")
    return edges.branch (source ++ ", " ++ a start ++ ", " ++ a count ++ ", sizeof(" ++ elem ++ "))")
  | .equalViews dst left right =>
    if left == right then return edges.success (s!"{r dst} = 1;")
    if (← e.typeAt left).isByteView then
      let x := r left
      let y := r right
      return edges.success (s!"{r dst} = {x}.len == {y}.len && (!{x}.len || memcmp({x}.data, {y}.data, {x}.len) == 0);")
    let elem := e.layout.ctype (← elemType e left)
    return edges.success (s!"{r dst} = vv_slices_equal(&{r left}, &{r right}, sizeof({elem}));")
  | .borrow dst src path => return edges.success (r dst ++ " = &" ++ placeExpression (r src) path (e.labels src) ++ ";")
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
    if Optimizer.Access.scalarSlice type && GuardedAccess.lends e.proc pc i idx gate then return edges.success bind
    return checkedCell dense test bind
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
  | .compactNext i dst =>
    let c := r i
    let cell := e.layout.typedCell (← elemType e i) (c ++ ".storage") (c ++ ".read++")
    let transfer := e.layout.transfer (← elemType e i) (r dst) cell
    if e.cursors.admits pc i then return edges.success transfer
    return edges.guarded (c ++ ".read < " ++ c ++ ".storage.len") transfer
  | .compactNextBack i dst =>
    let c := r i
    let cell := e.layout.typedCell (← elemType e i) (c ++ ".storage") ("--" ++ c ++ ".storage.len")
    return edges.guarded (c ++ ".read < " ++ c ++ ".storage.len") (e.layout.transfer (← elemType e i) (r dst) cell)
  | .compactKeep i src =>
    let c := r i
    let cell := e.layout.typedCell (← elemType e i) (c ++ ".storage") (c ++ ".kept++")
    let transfer := e.layout.transfer (← elemType e i) cell (r src)
    if e.vacancies.admits pc i then return edges.success transfer
    return edges.guarded (c ++ ".kept < " ++ c ++ ".read") transfer
  | .compactLast dst i =>
    let c := r i
    let cell := e.layout.typedCell (← elemType e i) (c ++ ".storage") (c ++ ".kept - 1")
    return edges.guarded (c ++ ".kept != 0") (r dst ++ " = &" ++ cell ++ ";")
  | .cellStorage dst src narrow =>
    if narrow then
      return edges.guarded (r src ++ ".len == 1 && " ++ r src ++ ".cap == 1")
        (r dst ++ ".data = " ++ r src ++ ".data;")
    return edges.success (r dst ++ " = (vv_buffer){" ++ r src ++ ".data, 1, 1};")
  | .cellNew i item =>
    let elem ← e.typeAt item
    let alloc := e.layout.storeFunction elem "buffer_init" ++ "(&storage, 1" ++ e.layout.storeArgs elem ++ ")"
    let value := if e.zeroConstructions.get.contains pc && (e.layout.hostBinding elem).isNone then
      "VV_ZERO(" ++ e.layout.ctype elem ++ ")"
    else r item
    let put := e.layout.transfer elem (e.layout.typedCell elem "storage" "0") value
    return "{ vv_buffer storage; " ++ edges.guarded alloc (put ++ " " ++ r i ++ ".data = storage.data;") ++ " }"
  | .cellTake i item =>
    let elem ← e.typeAt item
    let get := e.layout.transfer elem (r item) (e.layout.typedCell elem (r i) "0")
    return edges.success (get ++ " " ++ e.layout.cellFree elem (r i ++ ".data"))
  | .exchangeField i index field item =>
    let elem ← elemType e i
    let slot := e.layout.typedCell elem (r i) (a index)
    let test := (← slotFn i "has") ++ "(&" ++ r i ++ ", " ++ a index ++ ")"
    return edges.guarded test (← e.layout.exchange e.graph (← e.typeAt item) (slot ++ "." ++ e.layout.field elem field) (r item))
  | .init i n | .sinit i n | .reserve i n =>
    let ty ← e.typeAt i
    let args := "(&" ++ r i ++ ", " ++ a n
    if ty == .owner then
      let gate := if e.banked then s!"vive_allocation_allowed({e.bank i}, {a n}) && " else ""
      return edges.branch (gate ++ "vv_owner_grow" ++ args ++ ")")
    if (Instructions.emptyStore? op).isSome then
      return edges.success s!"{r i} = VV_ZERO({e.layout.ctype ty});"
    let elem ← elemType e i
    let operation := match op, ty with
      | .init .., _ => "buffer_init"
      | .sinit .., _ => if e.layout.runStores.contains elem then "slots_init_runs" else "slots_init"
      | _, .slots _ => if e.layout.runStores.contains elem then "slots_reserve_runs" else "slots_reserve"
      | _, _ => "buffer_reserve"
    return edges.branch (e.layout.storeFunction elem operation ++ args ++ e.layout.storeArgs elem ++ ")")
  | .shrinkTo i floor =>
    let elem ← elemType e i
    let shrink := e.layout.storeFunction elem "buffer_shrink_to"
    return edges.branch (shrink ++ "(&" ++ r i ++ ", " ++ a floor ++ e.layout.storeArgs elem ++ ")")
  | .len dst i | .slen dst i =>
    let store ← e.contents i
    let length := match ← e.typeAt i with
      | .array n _ | .ref (.array n _) => toString n
      | .compact _ | .ref (.compact _) => "vv_compact_unread(&" ++ store ++ ")"
      | _ => store ++ ".len"
    return edges.success (r dst ++ " = " ++ length ++ ";")
  | .sfind dst i start limit =>
    return edges.success (r dst ++ " = " ++ (← slotFn i "find") ++ "(&" ++ (← e.contents i) ++ ", " ++ a start ++ ", " ++ a limit ++ ");")
  | .smask dst i start =>
    return edges.success (r dst ++ " = " ++ (← slotFn i "mask") ++ "(&" ++ (← e.contents i) ++ ", " ++ a start ++ ");")
  | .capacity dst i | .scap dst i => return edges.success (r dst ++ " = " ++ (← e.contents i) ++ ".cap;")
  | .put i elem =>
    let t ← elemType e i
    let place := e.layout.typedCell t (r i) (r i ++ ".len++")
    let store := (snapshotWrite? e t place (r elem) false).getD (e.layout.transfer t place (r elem))
    let check := edges.guarded (r i ++ ".len < " ++ r i ++ ".cap")
    if t matches .named .. | .array .. then
      if let some (.input src) := e.proc.graph.valueAt? pc elem then
        if (e.zeroInputs.get[e.proc.decl.name]?).any (·.contains src) &&
            (ObjectShape.byteLayoutOf e.graph.records t).toOption.any Prod.snd then
          let init := s!"{place} = VV_ZERO({e.layout.ctype t});"
          return Statement.target Target.speed (check init) (check store)
    return check store
  | .take i elem =>
    let place := e.layout.typedCell (← elemType e i) (r i) ("--" ++ r i ++ ".len")
    return edges.guarded (r i ++ ".len != 0") (e.layout.transfer (← elemType e i) (r elem) place)
  | .exchange i idx elem =>
    let t ← elemType e i
    let ty ← e.typeAt i
    let storage := if ty matches .arrayPrefix .. then r i ++ ".f0" else r i
    let cell := e.layout.typedCell t storage (a idx)
    let length := match ty with | .array n _ => toString n | _ => r i ++ ".len"
    let unchanged := if t matches .named .. then e.unchangedFields.get.getD pc {} else {}
    let condition := a idx ++ " < " ++ length
    if e.writtenPrefixes.get.contains pc then
      return edges.guarded condition (e.layout.transfer t cell (r elem))
    if unchanged.isEmpty then
      if let some value := snapshotWrite? e t cell (r elem) true then return edges.guarded condition value
    return edges.guarded condition (← e.layout.exchange e.graph t cell (r elem) unchanged)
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
    return edges.guarded test (← e.layout.exchange e.graph t x y)
  | .reverseRange i first count =>
    let t ← elemType e i
    let cell := e.layout.typedCell t (r i)
    let exchange ← e.layout.exchange e.graph t (cell "lo + k") (cell "lo + n - 1 - k")
    let length := r i ++ ".len"
    return edges.guarded (a first ++ " <= " ++ length ++ " && " ++ a count ++ " <= " ++ length ++ " - " ++ a first)
      ("{ size_t lo = " ++ a first ++ ", n = " ++ a count ++
       "; for (size_t k = 0; k < n / 2; ++k) { " ++ exchange ++ " } }")
  | .copyWithin i first stop dest =>
    let elem := e.layout.ctype (← elemType e i)
    return edges.branch (s!"vv_buffer_copy_within(&{r i}, {a first}, {a stop}, {a dest}, sizeof({elem}))")
  | .extendWithin i first stop =>
    let elem := e.layout.ctype (← elemType e i)
    return edges.branch (s!"vv_buffer_extend_within(&{r i}, {a first}, {a stop}, sizeof({elem}))")
  | .copyFromSlice i first stop src =>
    let elem := e.layout.ctype (← elemType e i)
    return edges.branch (s!"vv_buffer_copy_from_slice(&{r i}, {a first}, {a stop}, &{r src}, sizeof({elem}))")
  | .appendSlice i src =>
    let elem := e.layout.ctype (← elemType e i)
    return edges.branch (s!"vv_buffer_append_slice(&{r i}, &{r src}, sizeof({elem}))")
  | .releaseEmpty i =>
    let free ← match ← e.typeAt i with
      | .buf elem => pure (e.layout.storeFree elem false ("&" ++ r i))
      | .slots elem => pure (e.layout.storeFree elem true ("&" ++ r i))
      | _ => throw "expected native element storage"
    return edges.guarded (r i ++ ".len == 0") free
  | .destination (.prepare dst n) =>
    let elem ← elemType e dst
    return edges.branch (e.layout.storeFunction elem "slots_init" ++ "(&" ++ r dst ++ ", " ++ a n ++ e.layout.storeArgs elem ++ ")")
  | .destination (.claim ticket view index) =>
    return edges.branch s!"vv_destination_claim({r view}, {a index}, &{r ticket})"
  | .destination (.fill view ticket item) =>
    let elem ← elemType e view
    let dst := e.layout.typedCell elem (← e.contents view) (r ticket)
    return edges.success (e.layout.transfer elem dst (r item))
  | .destination (.cancel view ticket) =>
    return edges.success s!"vv_destination_cancel({r view}, {r ticket});"
  | .destination (.finish dst pool) =>
    return edges.success s!"{r dst} = vv_destinations_finish({r pool});"
  | .shas i idx =>
    if let some ok := knownCell false then return go (if ok then yes else no)
    return edges.branch ((← slotFn i "has") ++ "(&" ++ (← e.contents i) ++ ", " ++ a idx ++ ")")
  | .sput i idx elem =>
    let t ← elemType e i
    let cell := e.layout.typedCell t (r i) (a idx)
    let write := e.layout.transfer t cell (r elem)
    if e.layout.runStores.contains t then
      return edges.guarded (s!"vv_slots_change_one(&{r i}, {a idx}, true)") write
    let occupy := (← slotFn i "occupy") ++ "(&" ++ r i ++ ", " ++ a idx ++ ");"
    if let some v := e.restores.get[pc]?.join then
      let retained ← restoreCell e v t cell elem
      return edges.success (if retained.isEmpty then occupy else retained ++ " " ++ occupy)
    return edges.guarded ((← slotFn i "vacant") ++ "(&" ++ r i ++ ", " ++ a idx ++ ")") (write ++ " " ++ occupy)
  | .stake i idx elem =>
    let cell := e.layout.typedCell (← elemType e i) (r i) (a idx)
    if e.layout.runStores.contains (← elemType e i) then
      return edges.guarded (s!"vv_slots_change_one(&{r i}, {a idx}, false)") (e.layout.transfer (← elemType e i) (r elem) cell)
    return checkedCell false ((← slotFn i "has") ++ "(&" ++ r i ++ ", " ++ a idx ++ ")")
      (e.layout.transfer (← elemType e i) (r elem) cell ++ " " ++ (← slotFn i "vacate") ++ "(&" ++ r i ++ ", " ++ a idx ++ ");")
  | .srotate table first cut stop => do
    let elem := e.layout.ctype (← elemType e table)
    return edges.branch ((← slotFn table "rotate") ++ s!"(&{r table}, {a first}, {a cut}, {a stop}, sizeof({elem}))")
  | .smoveWithin table first stop dest => do
    let elem := e.layout.ctype (← elemType e table)
    return edges.branch ((← slotFn table "move_within") ++ s!"(&{r table}, {a first}, {a stop}, {a dest}, sizeof({elem}))")
  | .smove src fromIdx dst toIdx =>
    let t ← elemType e src
    let cell := e.layout.typedCell t
    let ok := (← slotFn src "has") ++ "(&" ++ r src ++ ", " ++ a fromIdx ++ ") && " ++ (← slotFn dst "vacant") ++ "(&" ++ r dst ++ ", " ++ a toIdx ++ ")"
    return edges.guarded ok (e.layout.transfer t (cell (r dst) (a toIdx)) (cell (r src) (a fromIdx)) ++ " " ++
      (← slotFn dst "occupy") ++ "(&" ++ r dst ++ ", " ++ a toIdx ++ "); " ++ (← slotFn src "vacate") ++ "(&" ++ r src ++ ", " ++ a fromIdx ++ ");")
  | .hash .. | .hashRef .. | .equal .. | .compareKeys .. | .relateRefs .. => throw "native: key derivation was not lowered"
  | .call name _ args windows =>
    let callee ← lookupProc e.graph name
    e.invoke plans pc yes no callee name args windows (← e.callActuals name callee.decl.args args windows)

end Vive.Core.Native
