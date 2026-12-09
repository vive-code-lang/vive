import Vive.Core.Native.Operands
import Vive.Core.Foreign.SlotEffects
import Vive.Core.Native.CSignatures
import Vive.Core.Native.Callback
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
private def nativeReturn (mode : Foreign.CResult) (call status endPtr : String) (out : Option (Ty × String)) : List String :=
  let verdict := fun expr => s!"  bool {status} = {expr};"
  let assign := fun expr => out.toList.map fun (_,dst) => s!"  {dst} = {expr};"
  let result := status ++ "_result"
  match mode with
  | .void => [s!"  {call};", verdict "true"]
  | .zero => [verdict s!"({call}) == 0"]
  | .nonzero => [verdict s!"({call}) != 0"]
  | .endAt _ => [verdict s!"({call}) == (const void *){endPtr}"]
  | .value =>
    let data := out.toList.flatMap fun (ty,dst) => storeValue ty dst result call
    data ++ [verdict "true"]
  | .nullable => assign s!"(uintptr_t)({call})" ++ [verdict "true"]
  | .nonnull =>
    [s!"  const void *{result} = {call};"] ++ assign ("(uintptr_t)" ++ result) ++ [verdict (result ++ " != NULL")]
  | .nonnegative =>
    [s!"  int64_t {result} = {call};"] ++ assign result ++ [verdict (result ++ " >= 0")]

/-- No provider call or new allocation. A grant supplies the backing and
    lifetime, and the same range rule as at host entry checks the descriptor. -/
def Emitter.regionBody (e : Emitter) (prototype address extent : String) : Result String := do
  let (base,size) ← Foreign.regionFields e.proc.decl e.graph.records address extent
  let owner := e.place 0 ++ if (← e.typeAt 0) matches .ref _ then "->" else "."
  let view ← e.typeAt 1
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

def Emitter.foreignBody (e : Emitter) (prototype symbol : String) (records : List Record) : String := Id.run do
  let args := e.proc.decl.args.zipIdx
  let outputs := vacantParams args
  let stem := providerBinder e.proc.decl symbol
  let arg := fun (i : Nat) => stem ++ toString i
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
    if Foreign.isStore s.ty then s!"    {HostABI.stateCarrier s.ty}_dispose(&{x});"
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
        "    if (!" ++ failed s i ++ ") " ++ e.layout.drop s.ty ("*" ++ arg i)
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
        if let .cell ty seed := parameter then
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
          pointers := pointers.push ((if ptr then "(uintptr_t)" else "") ++ place)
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
      let expr := invoke target (operands.toList.map Prod.snd)
      return (setup.toList ++ nativeReturn abi.result expr status endPtr dst, writes)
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
  return declarations ++ cb.definition ++ prototype ++ " {\n" ++ String.intercalate "\n"
    (["  /* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */"] ++ temps ++
     (if e.fpEnvironment then ["  vv_ieee_control " ++ stem ++ "env = vv_ieee_save();"] else []) ++
     cb.setup ++ loans ++ borrows ++ transfers ++ call ++
     (if e.fpEnvironment then ["  vv_ieee_restore(" ++ stem ++ "env);"] else []) ++
     cb.fault ++ fault ++ accept ++ finish ++ ["}"])

end Vive.Core.Native
