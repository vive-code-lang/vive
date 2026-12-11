-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Foreign.Declaration
import Vive.Core.Native.CSignatures
import Vive.IEEE.Formula.Render

/-! Marshal a checked C call using the worker's operand spellings. -/
namespace Vive.Core.Native.ForeignCall

def pointerType (base : String) (ro : Bool) :=
  (if ro then "const " else "") ++ base ++ " *"

private def nativeValueType : Ty → String
  | .fp p => p.cType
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
    [s!"  {p.cType} {temp} = {expr};", s!"  memcpy(&{dst}, &{temp}, sizeof({dst}));"]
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

/-- Split workers share a single cell in their linked image. Its name
    belongs to the granting source module, even when the worker is inlined. -/
private def cellName (mode : Foreign.CResult) (origin name : String) :=
  "vv_" ++ mode.spelling ++ "_" ++ Identifier.sequence [origin,name]

private def cellDeclaration (mode : Foreign.CResult) (cell : String) :=
  let storage := if mode == .threadLocal then
    ["#ifdef __cplusplus", "thread_local", "#else", "_Thread_local", "#endif"] else []
  String.intercalate "\n" ([s!"#ifndef VV_DEFINED_{cell}", s!"#define VV_DEFINED_{cell}"] ++ storage ++
    [s!"__attribute__((weak,visibility(\"hidden\"))) uint64_t {cell} = 0;", "#endif", ""])

def invoke (target : String) (operands : List String) :=
  target ++ "(" ++ String.intercalate ", " operands ++ ")"

/-- The native worker supplies one value or a pointer and count. Scalar
    floating inputs still hold their integer bit representation here. -/
structure Operand where
  slot : Slot
  role : Foreign.Param
  place : String
  byValue : Bool
  actuals : List String

private def Operand.read (x : Operand) : String × Option String :=
  if x.role matches .objectIn (.fp _) then
    let value := x.place ++ "_fp"
    let src := if x.byValue then "&" ++ x.place else x.place
    (value, some s!"  {nativeValueType x.slot.ty} {value}; memcpy(&{value}, {src}, sizeof({value}));")
  else (x.actuals.head!, none)

/-- A refusing provider may leave output cells uninitialized. The worker
    executes `publish` only after the provider has reported success. -/
structure Emission where
  declarations : String := ""
  call : List String
  publish : List String := []
  deriving Inhabited

def render (mode : Foreign.CResult) (frame : Foreign.CFrame Operand (Ty × String))
    (origin symbol stem : String) : Emission := Id.run do
  let status := stem ++ "status"
  let mut setup := #[]
  let mut operands : Array (String × String) := #[]
  let store := fun ((ty,dst) : Ty × String) expr => storeValue ty dst (dst ++ "_value") expr
  let mut writes : Array (List String) := #[]
  let mut address := none
  let mut endType := ""
  let mut endPtr := ""
  for parameter in frame.arguments do
    if let .cell ty seed dst member := parameter then
      let place := stem ++ "ptr" ++ toString writes.size
      let base := objectType ty (fun _ => unreachable!)
      let ptr := ty matches .pointer ..
      let mut init := ""
      if let some x := seed then
        let (expr,line) := x.read
        if let some text := line then setup := setup.push text
        init := " = " ++ (if ptr then "(" ++ base ++ ")(uintptr_t)" else "") ++ expr
      setup := setup.push s!"  {base} {place}{init};"
      operands := operands.push (pointerType base false, "&" ++ place)
      let result := match member with
        | some field => "(uintptr_t)" ++ place ++ "." ++ field
        | none => (if ptr then "(uintptr_t)" else "") ++ place
      writes := writes.push (store dst result)
    let some (hint,x) := parameter.input? | continue
    if let .address fn := hint then
      address := some (fn, if x.byValue then x.place else "(*" ++ x.place ++ ")")
      continue
    let view := x.actuals
    let (value,line) := x.read
    if let some text := line then setup := setup.push text
    let (ty,expr) := inputValue x.role hint value
    operands := operands.push (ty,expr)
    if mode == .endAt x.slot.name then
      endType := ty
      endPtr := s!"({view[1]!} ? {view[0]!} + {view[1]!} : {view[0]!})"
    if let .length base _ dst := parameter then
      let count := x.place ++ "_size"
      -- Use a native object of the declared type. The provider cannot
      -- resize the borrowed descriptor or alias a differently typed word.
      let check := s!"(({base})-1 > 0 && ({base})-1 == SIZE_MAX, \"C length must have the range of size_t\");"
      setup := setup ++ #["#ifdef __cplusplus", "  static_assert" ++ check, "#else",
        "  _Static_assert" ++ check, "#endif", s!"  {base} {count} = {view[1]!};"]
      operands := operands.push (pointerType base false, "&" ++ count)
      writes := writes.push (store dst count)
    else if x.slot.ty.isWindow && !(hint matches .data ..) then
      operands := operands.push ("size_t",view[1]!)
  let dst := frame.result
  let mut target := symbol
  if let some (fn, receiver) := address then
    let signature := functionType fn mode (dst.map Prod.fst) endType (operands.map Prod.fst)
    setup := setup.push ("  if (!" ++ receiver ++ ") return false;")
    target := "((" ++ signature ++ ")(uintptr_t)" ++ receiver ++ ")"
  if mode.isCell then
    let cell := cellName mode origin symbol
    let declarations := cellDeclaration mode cell
    if mode == .globalCell then
      let expr := match operands[0]? with
        | none => s!"__atomic_load_n(&{cell}, __ATOMIC_ACQUIRE)"
        | some (_,v) => s!"__atomic_exchange_n(&{cell}, {v}, __ATOMIC_ACQ_REL)"
      return {declarations, call := nativeReturn mode expr status endPtr dst}
    let exchange := operands.toList.map fun (_,v) => s!"  {cell} = {v};"
    return {declarations, call := nativeReturn mode cell status endPtr dst ++ exchange}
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
  return {call := setup.toList ++ nativeReturn mode expr status endPtr dst read.isSome, publish := writes.toList.flatten}

end Vive.Core.Native.ForeignCall
