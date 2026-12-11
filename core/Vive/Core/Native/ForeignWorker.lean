import Vive.C.Statement.Render
import Vive.Core.Native.Operands
import Vive.Core.Foreign
import Vive.Core.Foreign.Recovery
import Vive.Core.Native.Integer
import Vive.Core.Native.ForeignCall
import Vive.Core.Native.Callback
import Vive.Core.Native.HostABI.Ranges

/-! Render trusted foreign providers with the selected native worker calling convention. -/
namespace Vive.Core.Native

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

private def Emitter.initializeBody (e : Emitter) (prototype : String) (t : Ty) (write : List String) : String :=
  let ty := e.layout.ctype t
  let drop := e.toModule.symbol e.proc.decl.name ++ "_dispose"
  let fn := C.function s!"static void {drop}(void *p)" [
    .text "  (void)p;", .text ("  " ++ e.layout.drop t s!"(*({ty} *)p)")]
  let body := [checkAddress ty (e.place 0)] ++ write ++ [s!"  {e.place 2} = (uintptr_t)&{drop}; return true;"]
  fn ++ C.function prototype (body.map (.text ·))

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

private def Emitter.lendBody (e : Emitter) (prototype address extent : String) : Result String := do
  let (base,size) ← Foreign.regionFields e.proc.decl e.graph.records address extent
  let owner := e.place 0 ++ if (← e.typeAt 0) matches .ref _ then "->" else "."
  let view ← e.typeAt 1
  if let .ref t := view then
    return e.lendObject prototype (owner ++ (e.labels 0).field base) 1 t
  let (pointer, invalid) := match view with
    | .slice elem | .view true elem =>
      (ForeignCall.pointerType (e.layout.ctype elem) (!view.isExclusiveView), HostABI.invalidElements e.layout elem "base" "size")
    | _ => ("uint8_t *", "!vv_byte_range_valid(base, size)")
  let data := if view.isTypedView then "(uint8_t *)base" else "base"
  return C.function prototype [
    .text s!"  {pointer}base = ({pointer})(uintptr_t){owner}{(e.labels 0).field base};",
    .text s!"  size_t size = {owner}{(e.labels 0).field size};",
    .text s!"  if ({invalid}) return false;",
    .text s!"  {e.place 1}.data = {data}; {e.place 1}.len = size; return true;"]

def Emitter.regionBody (e : Emitter) (prototype : String) : RegionOp → Result String
  | .lend address extent => e.lendBody prototype address extent
  | .edit => e.editBody prototype
  | .construct => do
    let (t,write) ← e.constructAt
    return e.initializeBody prototype t write
  | .initialize => do
    let t ← e.typeAt 1
    let ty := e.layout.ctype t
    return e.initializeBody prototype t [
      s!"  {ty} *base = ({ty} *)(uintptr_t){e.place 0};",
      "  " ++ e.layout.transfer t "(*base)" (e.place 1)]
  | .location => do
    if e.proc.decl.args.length == 3 then
      return e.lendObject prototype (e.place 1) 2 (← e.typeAt 2).referent
    let src := e.place 0 ++ if (← e.typeAt 0).isByteView then ".data" else ""
    return C.function prototype [.text s!"  {e.place 1} = (uintptr_t){src}; return true;"]
  | .layout => do
    let .ref (.buf t) ← e.typeAt 0 | throw "missing buffer in layout declaration"
    let ty := e.layout.ctype t
    return C.function prototype [
      .text s!"  {e.place 1} = sizeof({ty}); {e.place 2} = alignof({ty}); return true;"]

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
  let actual := fun (s : Slot) (i : Nat) (role : Foreign.Param) =>
    if i == 0 && indirect then [receiver ++ "->state"]
    else if i == 0 && !cb.arguments.isEmpty then cb.arguments
    else if i < e.proc.decl.callbackWidth && !cb.arguments.isEmpty then []
    else
      let view := arg i ++ (if e.valueInputs.contains i then "." else "->")
      let data := view ++ "data"
      let len := view ++ "len"
      match role with
      | .readBytes | .writeBytes => [data,len]
      | .objectSlice t => [s!"(const {objectName t} *){data}",len]
      | .objectOut (.slice _) => ["&" ++ out i,"&" ++ out i ++ "_len"]
      -- Empty byte-backed windows need not have an aligned base.
      | .objectView t => [s!"{len} ? ({objectName t} *){data} : NULL",len]
      | .ownerRead _ => [reading i]
      | .ownerIn _ => [taken i]
      | .objectEdit _ => [if lends[i]?.getD false then "&" ++ loan i else arg i]
      | _ => [if !s.live then "&" ++ out i else if e.valueInputs.contains i then arg i else "*" ++ arg i]
  let provider : ForeignCall.Emission := match e.proc.decl.cCall? with
    | none =>
      let operands := args.flatMap fun (s,i) => actual s i (shape s)
      {call := ["  bool " ++ status ++ " = " ++ ForeignCall.invoke callee operands ++ ";"]}
    | some abi => Id.run do
      let inputs : List ForeignCall.Operand := args.filterMap fun (s,i) => do
        guard s.live
        let role := shape s
        return {slot := s, role, place := arg i, byValue := e.valueInputs.contains i, actuals := actual s i role}
      let destinations := outputs.map fun (s,i) => (s.ty, out i)
      let .ok frame := abi.frame inputs destinations | unreachable!
      return ForeignCall.render abi.result frame e.proc.decl.origin symbol stem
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
  let success := admit ++ provider.publish ++ copies true
  let refusal := discardOwners ++ (copies false).map ("  " ++ ·)
  let finish :=
    if success.isEmpty && refusal.isEmpty then [s!"  return {status};"] else
    let guard_ := if refusal.isEmpty then [s!"  if (!{status}) return false;"] else
      ["  if (!" ++ status ++ ") {"] ++ refusal ++ ["    return false;", "  }"]
    guard_ ++ success ++ ["  return true;"]
  return provider.declarations ++ declarations ++ cb.definition ++ prototype ++ " {\n" ++ String.intercalate "\n"
    (["  /* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */"] ++ temps ++
     (if e.fpEnvironment then ["  vv_ieee_control " ++ stem ++ "env = vv_ieee_save();"] else []) ++
     cb.setup ++ loans ++ borrows ++ transfers ++ provider.call ++
     (if e.fpEnvironment then ["  vv_ieee_restore(" ++ stem ++ "env);"] else []) ++
     cb.fault ++ fault ++ accept ++ finish ++ ["}"])

end Vive.Core.Native
