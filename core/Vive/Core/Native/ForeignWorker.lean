import Vive.C.Statement.Render
import Vive.IEEE.Formula.Render
import Vive.Core.Native.Operands
import Vive.Core.Foreign
import Vive.Core.Foreign.Recovery
import Vive.Core.Native.Integer
import Vive.Core.Foreign.SlotEffects
import Vive.Core.Native.CSignatures
import Vive.Core.Native.Callback
import Vive.Core.Foreign
import Vive.Core.Native.HostABI.Ranges

/-! Render trusted foreign providers with the selected native worker calling convention. -/
namespace Vive.Core.Native

private def pointerType (base : String) (ro : Bool) :=
  (if ro then "const " else "") ++ base ++ " *"

private def nativeValueType : Ty → String
  | .fp p => (IEEE.InputKind.fp p).cType
  | t => objectName t

/-- Pair the native type with its operand so named and addressed calls
    use the same conversions. A byte count, if needed, follows the data. -/
private def inputValue (param : Foreign.Param) (hint : Foreign.CInput) (value : String) : String × String :=
  match hint with
  | .fnptr name => (name, "((" ++ name ++ ")(uintptr_t)" ++ value ++ ")")
  | .ptr base ro | .data base ro =>
    let ptr := pointerType base ro
    let address := if param == .wordIn then "(uintptr_t)" ++ value else value
    (ptr, "((" ++ ptr ++ ")" ++ address ++ ")")
  | _ =>
    let ty := match param with
      | .objectIn t => nativeValueType t
      | _ => (foreignArguments param).head!
    (ty,value)

private def objectType (ty : Foreign.CType) (native : Unit → String) : String :=
  match ty with
  | .pointer base ro => pointerType base ro
  | .scalar name => name
  | .native => native ()

private def functionType (fn : Foreign.CType) (mode : Foreign.CResult)
    (result : Option Ty) (endType : String) (params : Array String) : String :=
  let ret := objectType fn fun _ => match mode with
    | .value => nativeValueType result.get!
    | .endAt _ => endType
    | .void => "void"
    | _ => "int"
  ret ++ " (*)(" ++ HostABI.cParameters params.toList ++ ")"

private def storeValue (ty : Ty) (dst temp expr : String) : List String :=
  match ty with
  | .fp p =>
    [s!"  {(IEEE.InputKind.fp p).cType} {temp} = {expr};", s!"  memcpy(&{dst}, &{temp}, sizeof({dst}));"]
  | _ => [s!"  {dst} = {expr};"]

/-- Evaluate the provider once and normalize its result before ordinary exit publication. -/
private def nativeReturn (mode : Foreign.CResult) (call status endPtr : String)
    (out : Option (Ty × String)) (header := false) : List String :=
  let verdict := fun expr => s!"  bool {status} = {expr};"
  let assign := fun expr => out.toList.map fun (_,dst) => s!"  {dst} = {expr};"
  let result := status ++ "_result"
  match mode with
  | .void => [s!"  {call};", verdict "true"]
  | .zero => [verdict s!"({call}) == 0"]
  | .nonzero => [verdict s!"({call}) != 0"]
  | .endAt _ => [verdict s!"({call}) == (const void *){endPtr}"]
  | .value | .threadLocal | .globalCell =>
    let data := out.toList.flatMap fun (ty,dst) => storeValue ty dst result call
    data ++ [verdict "true"]
  | .nonnull | .nullable =>
    if mode == .nonnull && !header then
      [s!"  const void *{result} = {call};"] ++ assign ("(uintptr_t)" ++ result) ++ [verdict (result ++ " != NULL")]
    else
      -- A member or address may name a function pointer, which cannot implicitly convert to void* in C++.
      assign s!"(uintptr_t)({call})" ++ [verdict (if mode == .nonnull then out.get!.2 ++ " != 0" else "true")]
  | .nonnegative =>
    [s!"  int64_t {result} = {call};"] ++ assign result ++ [verdict (result ++ " >= 0")]

/-- No provider call or new allocation. A grant supplies the backing and
    lifetime, and the same range rule as at host entry checks the descriptor. -/
private def checkAddress (ty source : String) : String :=
  s!"  if (!vv_element_range_valid((const void *)(uintptr_t){source}, 1, sizeof({ty}), alignof({ty}))) return false;"

/-- Pass the sole result slot directly to the constructor. -/
private def Emitter.constructAt (e : Emitter) : Result (Ty × List String) := do
  let some (target,[]) := e.proc.decl.callback | throw "expected a concrete region producer"
  let d := e.graph.proceduresByName[target]!.decl
  Foreign.checkProducer e.proc.decl d [] e.graph.records
  let item := d.args[1]!.ty
  let arg := e.formal 1
  let byValue := (e.inputs.getD target []).contains 0
  let seed := if byValue == e.supplied.val.contains 1 then arg else if byValue then "*" ++ arg else "&" ++ arg
  let dest := s!"({e.layout.ctype item} *)(uintptr_t){e.place 0}"
  let banked := e.frames.banked target
  let args := if banked then ["frame",seed,dest] else [seed,dest]
  let call := e.toModule.symbol target ++ "(" ++ String.intercalate ", " args ++ ")"
  let setup := if banked then [
    "  struct vive_row row = {0};",
    "  vive_init_private(&row, 1);",
    "  struct vive_row *frame[] = {" ++ e.bank 1 ++ ", &row};"] else []
  let release := if banked then ["  vive_dispose(&row, 1);"] else []
  return (item, setup ++ [s!"  int status = {call};"] ++ release ++ ["  if (status <= 0) return status;"])

private def Emitter.initializeBody (e : Emitter) (prototype : String) : Result String := do
  let (t,write) ← if e.proc.decl.callback.isSome then e.constructAt else do
    let t ← e.typeAt 1
    let ty := e.layout.ctype t
    pure (t, [s!"  {ty} *base = ({ty} *)(uintptr_t){e.place 0};",
              "  " ++ e.layout.transfer t "(*base)" (e.place 1)])
  let ty := e.layout.ctype t
  let drop := e.toModule.symbol e.proc.decl.name ++ "_dispose"
  let fn := C.function s!"static void {drop}(void *p)" [
    .text "  (void)p;", .text ("  " ++ e.layout.drop t s!"(*({ty} *)p)")]
  let body := [checkAddress ty (e.place 0)] ++ write ++ [s!"  {e.place 2} = (uintptr_t)&{drop}; return true;"]
  return fn ++ C.function prototype (body.map (.text ·))

private def Emitter.lendObject (e : Emitter) (prototype src : String) (result : Nat) (t : Ty) : String :=
  C.function prototype [
    .text (checkAddress (e.layout.ctype t) src),
    .text s!"  {e.place result} = ({e.layout.ctype (.ref t)})(uintptr_t){src}; return true;"]

private def resetField (l : Layout) (place : String) (n : Int) : List Foreign.PlaceStep → String
  | [] => place ++ " = " ++ Integer.constant n ++ ";"
  | .field t i :: path => resetField l (place ++ "." ++ l.field t i) n path
  | .each count :: path =>
    let i := "j" ++ toString path.length
    s!"for (size_t {i}=0; {i} < {count}; ++{i}) " ++ resetField l (place ++ ".data[" ++ i ++ "]") n path

/-- Forward an ordinary frame, lending the actual stationary storage at
    each changed position. The region grant supplies valid exclusive addresses. -/
private def Emitter.editBody (e : Emitter) (prototype : String) : Result String := do
  let some (target,[]) := e.proc.decl.callback | throw "expected a concrete region edit worker"
  let unwind := e.faulty.contains target
  let d := e.graph.proceduresByName[target]!.decl
  Foreign.checkEditWorker e.proc.decl d []
  let inputs := Std.HashSet.ofList (e.inputs.getD target [])
  let banked := e.frames.banked target
  let mut args := #[]
  let mut banks := #[]
  let mut fresh := 0
  let mut reset := #[]
  for (s,i) in d.args.zipIdx do
    if e.slots[i]!.ty != s.ty then
      let ptr := s!"({e.layout.ctype s.ty} *)(uintptr_t){e.place i}"
      args := args.push (if inputs.contains i then "*" ++ ptr else ptr)
      if unwind then
        let writes ← Foreign.emptyWrites e.graph.records s.ty
        reset := reset.push s!"memset({ptr}, 0, sizeof({e.layout.ctype s.ty}));"
        for (path,n) in writes do reset := reset.push (resetField e.layout ("(*" ++ ptr ++ ")") n path)
      if banked then
        banks := banks.push s!"&rows[{fresh}]"
        fresh := fresh + 1
    else
      let v := e.formal i
      let arg := if inputs.contains i == e.supplied.val.contains i then v
        else if inputs.contains i then "*" ++ v else "&" ++ v
      args := args.push arg
      if banked then banks := banks.push (e.bank i)
  if banked then args := #["frame"] ++ args
  let call := e.toModule.symbol target ++ "(" ++ String.intercalate ", " args.toList ++ ")"
  if !banked && !unwind then return C.function prototype [.text s!"  return {call};"]
  let setup := if banked then [
    s!"  struct vive_row rows[{fresh}] = " ++ "{0};",
    s!"  vive_init_private(rows, {fresh});",
    "  struct vive_row *frame[] = {" ++ String.intercalate ", " banks.toList ++ "};"] else []
  let dispose := if banked then [s!"  vive_dispose(rows, {fresh});"] else []
  let recover := if unwind then ["  if (status < 0) { " ++ String.intercalate " " reset.toList ++ " }"] else []
  let body := setup ++ [s!"  int status = {call};"] ++ recover ++ dispose ++ ["  return status;"]
  return C.function prototype (body.map (.text ·))

def Emitter.regionBody (e : Emitter) (prototype address extent : String) : Result String := do
  if address == "edit" && extent == "-" then return ← e.editBody prototype
  if (address == "initialize" || address == "construct") && extent == "-" then return ← e.initializeBody prototype
  if address == "location" && extent == "-" then
    if e.proc.decl.args.length == 3 then
      return e.lendObject prototype (e.place 1) 2 (← e.typeAt 2).referent
    let src := e.place 0 ++ if (← e.typeAt 0).isByteView then ".data" else ""
    return C.function prototype [.text s!"  {e.place 1} = (uintptr_t){src}; return true;"]
  if address == "layout" && extent == "-" then
    let .ref (.buf t) ← e.typeAt 0 | throw "missing buffer in layout declaration"
    let ty := e.layout.ctype t
    return C.function prototype [
      .text s!"  {e.place 1} = sizeof({ty}); {e.place 2} = alignof({ty}); return true;"]
  let (base,size) ← Foreign.regionFields e.proc.decl e.graph.records address extent
  let owner := e.place 0 ++ if (← e.typeAt 0) matches .ref _ then "->" else "."
  let view ← e.typeAt 1
  if let .ref t := view then
    return e.lendObject prototype (owner ++ (e.labels 0).field base) 1 t
  let (pointer, invalid) := match view with
    | .slice elem | .view true elem =>
      (pointerType (e.layout.ctype elem) (!view.isExclusiveView), HostABI.invalidElements e.layout elem "base" "size")
    | _ => ("uint8_t *", "!vv_byte_range_valid(base, size)")
  let data := if view.isTypedView then "(uint8_t *)base" else "base"
  return C.function prototype [
    .text s!"  {pointer}base = ({pointer})(uintptr_t){owner}{(e.labels 0).field base};",
    .text s!"  size_t size = {owner}{(e.labels 0).field size};",
    .text s!"  if ({invalid}) return false;",
    .text s!"  {e.place 1}.data = {data}; {e.place 1}.len = size; return true;"]

/-- Split workers share a single cell in their linked image. Its name
    belongs to the granting source module, even when the worker is inlined. -/
private def cellName (mode : Foreign.CResult) (origin name : String) :=
  "vv_" ++ mode.spelling ++ "_" ++ Identifier.sequence [origin,name]

private def cellDeclaration (mode : Foreign.CResult) (cell : String) :=
  let storage := if mode == .threadLocal then
    ["#ifdef __cplusplus", "thread_local", "#else", "_Thread_local", "#endif"] else []
  String.intercalate "\n" ([s!"#ifndef VV_DEFINED_{cell}", s!"#define VV_DEFINED_{cell}"] ++ storage ++
    [s!"__attribute__((weak,visibility(\"hidden\"))) uint64_t {cell} = 0;", "#endif", ""])

private def Emitter.callbackPointer (e : Emitter) (prototype base out : String) : String := Id.run do
  let target := e.proc.decl.callback.get!.1
  let name := e.toModule.symbol e.proc.decl.name ++ "_callback"
  let arg := if (e.inputs.getD target []).contains 0 then "value" else "&value"
  let banks := e.frames.banked target
  let setup := if banks then ["  struct vive_row rows[1] = {0};",
                              "  vive_init_private(rows, 1);",
                              "  struct vive_row *banks[] = {&rows[0]};"] else []
  let finish := if banks then e.frames.dispose target "rows" 0 1 else []
  let args := if banks then "banks, " ++ arg else arg
  return String.intercalate "\n" <| [
    "static void " ++ name ++ "(" ++ base ++ " *ptr) {",
    "  uint64_t value = (uintptr_t)ptr;"] ++ setup ++ [
    "  (void)" ++ e.toModule.symbol target ++ "(" ++ args ++ ");"] ++ finish ++ [
    "}", prototype ++ " {", "  *" ++ out ++ " = (uintptr_t)&" ++ name ++ ";", "  return true;", "}"]

def Emitter.foreignBody (e : Emitter) (prototype symbol : String) (records : List Record) : String := Id.run do
  let args := e.proc.decl.args.zipIdx
  let outputs := vacantParams args
  let stem := providerBinder e.proc.decl symbol
  let arg := fun (i : Nat) => stem ++ toString i
  if let some base := Foreign.callbackBase? e.proc.decl then
    return e.callbackPointer prototype base (arg 0)
  let out := fun (i : Nat) => stem ++ "out" ++ toString i
  let status := stem ++ "status"
  let cb := (e.proc.decl.callback.map fun (name,_) =>
    e.callbackAdapter name stem arg).getD {}
  let indirect := e.proc.decl.nativeLeaf matches some (.indirect _)
  let receiver := if e.valueInputs.contains 0 then arg 0 else "(*" ++ arg 0 ++ ")"
  let callee := if indirect then receiver ++ "->vtable->call_" ++ symbol else symbol
  let shape := fun (s : Slot) =>
    if indirect then Foreign.tableParam records (s.ty,s.methodMode)
    else if Foreign.editsInput e.proc.decl s then Foreign.methodParam (s.ty, .edit)
    else Foreign.param s (Foreign.recordOutput? records e.proc.decl s)
  let lends := if indirect then e.proc.decl.args.toArray.map (Foreign.editsOwner records) else #[]
  let stores := if indirect then args.filter (fun (_,i) => lends[i]!) else []
  let loan := fun i => arg i ++ "_loan"
  let loans := stores.map fun (s,i) =>
    let ty := if Foreign.isStore s.ty then HostABI.stateLoan s.ty else HostABI.Snapshot.loan s.ty
    let drop := if Foreign.isStore s.ty then "" else ", " ++ e.layout.dropName s.ty
    "  " ++ ty ++ " " ++ loan i ++ " = {" ++ arg i ++ ", NULL" ++ drop ++ "};"
  let reading := fun i => arg i ++ "_reader"
  let readers := args.filterMap fun (s,i) =>
    if let .ownerRead t := shape s then some (t,i) else none
  let domain := fun t => HostABI.Snapshot.readerDomain e.layout t (e.layout.dropName t ++ "_domain")
  -- Guarded and ordinary entries share the same domain address when
  -- they lend a resident to the same bound host callback.
  let domains := (readers.map Prod.fst).eraseDups.map fun t =>
    let (tag, defns) := domain t
    if defns.isEmpty then "" else
      let guard_ := "VV_DECL_" ++ tag
      String.intercalate "\n" (["#ifndef " ++ guard_, "#define " ++ guard_] ++ defns ++ ["#endif",""])
  let borrows := readers.map fun (t,i) =>
    let address := if e.valueInputs.contains i then arg i else "*" ++ arg i
    "  const " ++ HostABI.Snapshot.reader t ++ " " ++ reading i ++
      " = {" ++ address ++ ", &" ++ (domain t).1 ++ "};"
  -- The method owns every input transfer even on refusal or a nested
  -- fault. Reentry and fault cleanup follow the loans for edited arguments.
  let taken := fun i => arg i ++ "_take"
  let transfers := if !indirect then [] else args.filterMap fun (s,i) =>
    if !Foreign.takesOwner records (s.ty,s.methodMode) then none else
    let address := if e.valueInputs.contains i then "&" ++ arg i else arg i
    some ("  struct " ++ HostABI.transferName s.ty ++ " " ++ taken i ++
      " = {" ++ address ++ ", " ++ e.layout.dropName s.ty ++ "};")
  let failed := fun (s : Slot) i =>
    if Foreign.isStore s.ty then s!"({loan i}.bound && {loan i}.bound->failed)"
    else s!"(!{loan i}.drop || ({loan i}.bound && !{loan i}.bound->drop))"
  -- The host transfers each initialized result even if the table refuses.
  -- On rejection use each carrier's own disposer, including a foreign one.
  let fresh := outputs.filter fun (s,_) => shape s matches .ownerOut _
  let carrier := fun (t : Ty) i => if t matches .buf _ then out i ++ ".state" else out i
  let value := fun (t : Ty) i => carrier t i ++
    match t with | .buf _ => ".buffer" | .slots _ => ".slots" | _ => ".value"
  let discardOwners := fresh.reverse.map fun (s,i) =>
    let x := carrier s.ty i
    e.protectDrop s.ty <| if Foreign.isStore s.ty then s!"    {HostABI.stateCarrier s.ty}_dispose(&{x});"
    else s!"    if ({x}.drop) {x}.drop(&{x}.value);"
  -- A nested fault settled its stores. Settle the remaining actuals before
  -- reporting the fault, even if the provider returned ordinary success.
  let fault := match stores with
    | [] => []
    | [(s,i)] => if fresh.isEmpty then ["  if " ++ failed s i ++ " return -1;"] else
        ["  if " ++ failed s i ++ " {"] ++ discardOwners ++ ["    return -1;", "  }"]
    | _ =>
      let any := String.intercalate " || " (stores.map fun (s,i) => failed s i)
      let settle := stores.map fun (s,i) =>
        "    if (!" ++ failed s i ++ ") " ++ e.disposeValue s.ty ("*" ++ arg i)
      ["  if (" ++ any ++ ") {"] ++ discardOwners ++ settle ++ ["    return -1;", "  }"]
  let temps := outputs.map fun (s, i) =>
    let count := if s.ty matches .slice _ then " size_t " ++ out i ++ "_len;" else ""
    let parameter := shape s
    let ty := foreignObjectType parameter symbol i records
    let name := out i
    let decl := "  " ++ ty ++ " " ++ name
    match parameter with
    | .ownerOut t =>
      -- A vacant record has no readable fields. Avoid zeroing its whole payload.
      if Foreign.isStore t then decl ++ " = VV_ZERO(" ++ ty ++ ");"
      else decl ++ "; " ++ name ++ ".drop = NULL;"
    | .objectOut (.ref _) =>
      if (Foreign.privateCarrier? records (s.ty, .output)).isSome then decl ++ " = {NULL, NULL};"
      else decl ++ ";"
    | _ => decl ++ ";" ++ count
  let actual := fun ((s, i) : Slot × Nat) =>
    if i == 0 && indirect then [receiver ++ "->state"]
    else if i == 0 && !cb.arguments.isEmpty then cb.arguments
    else if i < e.proc.decl.callbackWidth && !cb.arguments.isEmpty then []
    else
      let view := arg i ++ (if e.valueInputs.contains i then "." else "->")
      let data := view ++ "data"
      let len := view ++ "len"
      match shape s with
      | .readBytes | .writeBytes => [data,len]
      | .objectSlice t => [s!"(const {objectName t} *){data}",len]
      | .objectOut (.slice _) => ["&" ++ out i,"&" ++ out i ++ "_len"]
      -- Empty byte-backed windows need not have an aligned base.
      | .objectView t => [s!"{len} ? ({objectName t} *){data} : NULL",len]
      | .ownerRead _ => [reading i]
      | .ownerIn _ => [taken i]
      | .objectEdit _ => [if lends[i]?.getD false then "&" ++ loan i else arg i]
      | _ => [if !s.live then "&" ++ out i else if e.valueInputs.contains i then arg i else "*" ++ arg i]
  let invoke := fun target operands => target ++ "(" ++ String.intercalate ", " operands ++ ")"
  let input := fun (s : Slot) (i : Nat) (expr : String) =>
    if shape s matches .objectIn (.fp _) then
      let value := arg i ++ "_fp"
      let src := if e.valueInputs.contains i then "&" ++ arg i else arg i
      (value, some s!"  {nativeValueType s.ty} {value}; memcpy(&{value}, {src}, sizeof({value}));")
    else (expr, none)
  let (call,results) : List String × List String := match e.proc.decl.cCall? with
    | none => (["  bool " ++ status ++ " = " ++ invoke callee (args.flatMap actual) ++ ";"],[])
    | some abi => Id.run do
      let parameters := (abi.arguments? (args.filter (·.1.live))).get!
      let mut setup := #[]
      let mut operands : Array (String × String) := #[]
      let mut pointers : Array String := #[]
      let mut endType := ""
      let mut endPtr := ""
      for parameter in parameters do
        if let .cell ty seed member := parameter then
          let place := stem ++ "ptr" ++ toString pointers.size
          let base := objectType ty (fun _ => unreachable!)
          let ptr := ty matches .pointer ..
          let mut init := ""
          if let some (s,i) := seed then
            let (expr,line) := input s i (actual (s,i)).head!
            if let some text := line then setup := setup.push text
            init := " = " ++ (if ptr then "(" ++ base ++ ")(uintptr_t)" else "") ++ expr
          setup := setup.push s!"  {base} {place}{init};"
          operands := operands.push (pointerType base false, "&" ++ place)
          let result := match member with
            | some field => "(uintptr_t)" ++ place ++ "." ++ field
            | none => (if ptr then "(uintptr_t)" else "") ++ place
          pointers := pointers.push result
        let .input hint (s,i) := parameter | continue
        if hint matches .address _ then continue
        let view := actual (s,i)
        let (value,line) := input s i view.head!
        if let some text := line then setup := setup.push text
        let (ty,expr) := inputValue (shape s) hint value
        operands := operands.push (ty,expr)
        if abi.result == .endAt s.name then
          endType := ty
          endPtr := s!"({view[1]!} ? {view[0]!} + {view[1]!} : {view[0]!})"
        if let .lenptr base := hint then
          let count := arg i ++ "_size"
          -- Use a native object of the declared type. The provider cannot
          -- resize the borrowed descriptor or alias a differently typed word.
          let check := s!"(({base})-1 > 0 && ({base})-1 == SIZE_MAX, \"C length must have the range of size_t\");"
          setup := setup ++ #["#ifdef __cplusplus", "  static_assert" ++ check, "#else",
            "  _Static_assert" ++ check, "#endif", s!"  {base} {count} = {view[1]!};"]
          operands := operands.push (pointerType base false, "&" ++ count)
          pointers := pointers.push count
        else if s.ty.isWindow && !(hint matches .data ..) then
          operands := operands.push ("size_t",view[1]!)
      let (returns, slots) := outputs.splitAt (outputs.length - pointers.size)
      let dst := returns.head?.map fun (s,i) => (s.ty,out i)
      -- A refusing provider may leave fresh pointers uninitialized.
      let writes := (slots.zip pointers.toList).flatMap fun ((s,i),n) =>
        storeValue s.ty (out i) (out i ++ "_value") n
      let mut target := callee
      if let some fn := abi.function? then
        let signature := functionType fn abi.result (dst.map Prod.fst) endType (operands.map Prod.fst)
        setup := setup.push ("  if (!" ++ receiver ++ ") return false;")
        target := "((" ++ signature ++ ")(uintptr_t)" ++ receiver ++ ")"
      if abi.result.isCell then
        let cell := cellName abi.result e.proc.decl.origin symbol
        if abi.result == .globalCell then
          let expr := match operands[0]? with
            | none => s!"__atomic_load_n(&{cell}, __ATOMIC_ACQUIRE)"
            | some (_,v) => s!"__atomic_exchange_n(&{cell}, {v}, __ATOMIC_ACQ_REL)"
          return (nativeReturn abi.result expr status endPtr dst, [])
        let exchange := operands.toList.map fun (_,v) => s!"  {cell} = {v};"
        return (nativeReturn abi.result cell status endPtr dst ++ exchange, [])
      let read := Foreign.HeaderRead.parse? symbol
      let expr ← match read with
        | some (.member, name) => do
          let (ty, ptr) := operands[0]!
          let base := status ++ "_base"
          setup := setup ++ #["  " ++ ty ++ base ++ " = " ++ ptr ++ ";", "  if (!" ++ base ++ ") return false;"]
          pure (base ++ "->" ++ name)
        | some (.constant, name) => pure name
        | some (.address, name) => pure ("&(" ++ name ++ ")")
        | some (.size, name) => pure ("sizeof(" ++ name ++ ")")
        | some (.alignment, name) => pure ("alignof(" ++ name ++ ")")
        | some (.defined, name) => do
          let flag := status ++ "_defined"
          setup := setup ++ #["#ifdef " ++ name, "  const int " ++ flag ++ " = 1;",
            "#else", "  const int " ++ flag ++ " = 0;", "#endif"]
          pure flag
        | none => pure (invoke target (operands.toList.map Prod.snd))
      return (setup.toList ++ nativeReturn abi.result expr status endPtr dst read.isSome, writes)
  -- Admit every handle before publishing any result. Its resident layout
  -- belongs to the package, and nested edits may have disabled it.
  let handles := outputs.filterMap fun (s,i) =>
    (Foreign.receiverHandle? records (s.ty,s.methodMode)).map (·,i)
  let owned := handles.filterMap fun (t,_) => if Foreign.isStore t then none else some t
  let edited := stores.filterMap fun (s,_) => if Foreign.isStore s.ty then none else some s.ty
  let types := (owned ++ edited ++ readers.map Prod.fst).eraseDups
  let declarations := String.join (types.map (HostABI.Snapshot.state e.layout · true) ++ domains)
  let badLoans := handles.map fun (t,i) =>
    let x := out i
    if Foreign.isStore t then s!"!{x} || {HostABI.refusedState e.layout t x}"
    else HostABI.Snapshot.refusedReader e.layout t x
  let badOwners := fresh.map fun (s,i) =>
    let x := carrier s.ty i
    let retired := if Foreign.isStore s.ty then x ++ ".failed || " else ""
    retired ++ s!"{x}.drop != {e.layout.dropName s.ty}"
  let admit := if fresh.isEmpty then badLoans.map fun invalid => s!"  if ({invalid}) return false;" else []
  let accept := if fresh.isEmpty then [] else
    let invalid := String.intercalate " || " (badOwners ++ badLoans)
    [s!"  if ({status} && ({invalid})) {status} = false;"]
  let copies := fun ok => (Foreign.exitWrites e.proc.decl outputs ok).flatMap fun (s, i) =>
    match shape s with
    | .objectOut (.slice _) => [s!"  {arg i}->data = {out i}; {arg i}->len = {out i}_len;"]
    | .ownerOut t => [s!"  *{arg i} = {value t i};"]
    | .objectOut (.ref t) =>
      let address := if Foreign.isStore t then HostABI.storageAddress t (out i)
        else if owned.contains t then out i ++ ".value" else out i
      [s!"  *{arg i} = {address};"]
    | .recordOut fields => fields.zipIdx.map fun (name,n) =>
      s!"  {arg i}->{e.layout.field s.ty n} = {out i}.{foreignField name n};"
    | _ => ["  *" ++ arg i ++ " = " ++ out i ++ ";"]
  let success := admit ++ results ++ copies true
  let refusal := discardOwners ++ (copies false).map ("  " ++ ·)
  let finish :=
    if success.isEmpty && refusal.isEmpty then [s!"  return {status};"] else
    let guard_ := if refusal.isEmpty then [s!"  if (!{status}) return false;"] else
      ["  if (!" ++ status ++ ") {"] ++ refusal ++ ["    return false;", "  }"]
    guard_ ++ success ++ ["  return true;"]
  let cell := match e.proc.decl.cCall? with
    | some abi => if abi.result.isCell then
        cellDeclaration abi.result (cellName abi.result e.proc.decl.origin symbol) else ""
    | none => ""
  return cell ++ declarations ++ cb.definition ++ prototype ++ " {\n" ++ String.intercalate "\n"
    (["  /* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */"] ++ temps ++
     (if e.fpEnvironment then ["  vv_ieee_control " ++ stem ++ "env = vv_ieee_save();"] else []) ++
     cb.setup ++ loans ++ borrows ++ transfers ++ call ++
     (if e.fpEnvironment then ["  vv_ieee_restore(" ++ stem ++ "env);"] else []) ++
     cb.fault ++ fault ++ accept ++ finish ++ ["}"])

end Vive.Core.Native
