import Vive.Values.CKeys
import Vive.Values.Instantiation

/-! Emit a reachable specialization of checked Core values. There is no
container policy here: buffers provide checked storage, while calls, growth
calculations and element construction come from the compiled source. -/
namespace Vive.Values
namespace Native

private structure Spec where
  name : String
  types : List Ty
  deriving BEq, Inhabited

private def lookupProc (p : Checked) (name : String) : Result CheckedProc := do
  let some proc := p.procs.find? (·.decl.name == name) | throw ("unknown value procedure: " ++ name)
  return proc

/-- The source checker has already ruled out growing recursive type arguments.
    Memoization now suffices for ordinary recursion, including finite swaps. -/
private partial def discover (p : Checked) (s : Spec) (seen : List Spec) : Result (List Spec) := do
  if seen.contains s then return seen
  let proc ← lookupProc p s.name
  let bindings := proc.decl.params.zip s.types
  (← proc.reachable).foldlM (fun done_ (ins,_) => do
    if let .step (.call name types _) _ _ := ins then
      discover p ⟨name, types.map (·.subst bindings)⟩ done_
    else pure done_) (seen ++ [s])

/-- Only procedures that can transitively fault need a third native return
    status. Ordinary collection operations retain their boolean call ABI. -/
private def faultingProcs (p : Checked) (specs : List Spec) : Result (List String) := do
  let names := (specs.map (·.name)).eraseDups
  let mut faulty := []
  let mut calls : List (String × String) := []
  for name in names do
    for (ins,_) in ← (← lookupProc p name).reachable do
      match ins with
      | .fault => faulty := name :: faulty
      | .step (.call callee ..) _ _ => calls := (name,callee) :: calls
      | _ => pure ()
  for _ in names do
    let previous := faulty.length
    for (caller, callee) in calls do
      if faulty.contains callee && !faulty.contains caller then faulty := caller :: faulty
    if previous == faulty.length then break
  return faulty

private structure Emitter where
  layout : Layout
  specs : List Spec
  faulty : List String
  self_ : Spec
  proc : CheckedProc

private def Emitter.bindings (e : Emitter) := e.proc.decl.params.zip e.self_.types

private def procName (specs : List Spec) (s : Spec) := "vv_p_" ++ toString (specs.idxOf s)

private def Emitter.typeAt (e : Emitter) (i : Nat) : Result Ty := do
  let some s := e.proc.decl.slots[i]? | throw s!"invalid native value slot {i}"
  return s.ty.subst e.bindings

private def Emitter.place (e : Emitter) (i : Nat) : String :=
  if i < e.proc.decl.args.length then "(*a" ++ toString i ++ ")" else "s" ++ toString i

private def Emitter.arg (e : Emitter) : Arg → String
  | .lit w => "UINT64_C(" ++ toString w ++ ")"
  | .reg i => e.place i

private def label (pc : Nat) := "L" ++ toString pc
private def go (pc : Nat) := "goto " ++ label pc ++ ";"
private def cond (test : String) (yes no : Nat) :=
  "if (" ++ test ++ ") " ++ go yes ++ " " ++ go no

private def binExpr (op : Bin) (x y : String) := match op with
  | .add => x ++ " + " ++ y | .sub => x ++ " - " ++ y | .mul => x ++ " * " ++ y
  | .xor => x ++ " ^ " ++ y | .shr => x ++ " >> (" ++ y ++ " & 63)" | .band => x ++ " & " ++ y

private def cmpExpr (op : Cmp) := match op with
  | .eq => " == " | .lt => " < " | .le => " <= "

private def elemType (e : Emitter) (i : Nat) : Result Ty := do
  match ← e.typeAt i with
  | .buf t | .slots t => return t
  | _ => throw "expected native element storage"

/-- A faulting callee settled every actual slot it received. A caller's
    other live owners, in checker-defined unwind order, are its responsibility. -/
private def Emitter.cleanup (e : Emitter) (pc : Nat) (passed : List Nat) : Result (List Nat) := do
  let some live := e.proc.unwind[pc]? | throw s!"missing checked unwind plan at {e.proc.decl.name}:{pc}"
  return ← live.filterM fun i => do return !passed.contains i && (← e.typeAt i) != .word

private def Emitter.cleanups (e : Emitter) (code : List (Instr × Nat)) : Result (List (List Nat)) := do
  let mut plans := []
  for (ins,pc) in code do
    let passed : Option (List Nat) := match ins with
      | .fault => some []
      | .step (.call name _ args) _ _ => if e.faulty.contains name then some args else none
      | _ => none
    if let some args := passed then
      let plan ← e.cleanup pc args
      unless plans.contains plan do plans := plans ++ [plan]
  return plans

private def Emitter.faultJump (e : Emitter) (plans : List (List Nat)) (pc : Nat) (args : List Nat) :
    Result String := do
  return "goto F" ++ toString (plans.idxOf (← e.cleanup pc args)) ++ ";"

private def emitOp (e : Emitter) (plans : List (List Nat)) (pc : Nat) (op : Op) (yes no : Nat) : Result String := do
  let r := e.place
  let a := e.arg
  let success := fun stmt => stmt ++ " " ++ go yes
  let guarded := fun test stmt => "if (!(" ++ test ++ ")) " ++ go no ++ " " ++ success stmt
  match op with
  | .set i x => return success (r i ++ " = " ++ a x ++ ";")
  | .bin f i x y => return success (r i ++ " = " ++ binExpr f (a x) (a y) ++ ";")
  | .cmp f x y => return cond (a x ++ cmpExpr f ++ a y) yes no
  | .move src dst => return success (r dst ++ " = " ++ r src ++ ";")
  | .drop i => return success (e.layout.drop (← e.typeAt i) (r i))
  | .pack dst fields =>
    let assigns := fields.zipIdx.map fun (i,f) => r dst ++ ".f" ++ toString f ++ " = " ++ r i ++ ";"
    return success (if assigns.isEmpty then r dst ++ ".unused = 0;" else String.intercalate " " assigns)
  | .unpack src fields =>
    let assigns := fields.zipIdx.map fun (i,f) => r i ++ " = " ++ r src ++ ".f" ++ toString f ++ ";"
    return success (String.intercalate " " assigns)
  | .alloc i n => return cond ("vv_owner_new(&" ++ r i ++ ", " ++ a n ++ ")") yes no
  | .fromWords i words =>
    let initial := if words.isEmpty then "NULL" else
      "(const uint64_t[]){" ++ String.intercalate ", " (words.map a) ++ "}"
    return cond ("vv_owner_from(&" ++ r i ++ ", " ++ initial ++ ", " ++ toString words.length ++ ")") yes no
  | .store i idx val =>
    return guarded (a idx ++ " < " ++ r i ++ ".len")
      (r i ++ ".data[" ++ a idx ++ "] = " ++ a val ++ ";")
  | .load dst i idx =>
    return guarded (a idx ++ " < " ++ r i ++ ".len")
      (r dst ++ " = " ++ r i ++ ".data[" ++ a idx ++ "];")
  | .init i n | .reserve i n =>
    let f := match op with | .init .. => "vv_buffer_init" | _ => "vv_buffer_reserve"
    return cond (f ++ "(&" ++ r i ++ ", " ++ a n ++ ", sizeof(" ++ e.layout.ctype (← elemType e i) ++ "))") yes no
  | .len dst i | .slen dst i => return success (r dst ++ " = " ++ r i ++ ".len;")
  | .capacity dst i | .scap dst i => return success (r dst ++ " = " ++ r i ++ ".cap;")
  | .put i elem =>
    let place := e.layout.typedCell (← elemType e i) (r i) (r i ++ ".len++")
    return guarded (r i ++ ".len < " ++ r i ++ ".cap") (place ++ " = " ++ r elem ++ ";")
  | .take i elem =>
    let place := e.layout.typedCell (← elemType e i) (r i) ("--" ++ r i ++ ".len")
    return guarded (r i ++ ".len != 0") (r elem ++ " = " ++ place ++ ";")
  | .sinit i n =>
    return cond ("vv_slots_init(&" ++ r i ++ ", " ++ a n ++ ", sizeof(" ++ e.layout.ctype (← elemType e i) ++ "))") yes no
  | .shas i idx =>
    return cond ("vv_slots_has(&" ++ r i ++ ", " ++ a idx ++ ")") yes no
  | .sput i idx elem =>
    let cell := e.layout.typedCell (← elemType e i) (r i) (a idx)
    return guarded ("vv_slots_vacant(&" ++ r i ++ ", " ++ a idx ++ ")")
      (cell ++ " = " ++ r elem ++ "; vv_slots_occupy(&" ++ r i ++ ", " ++ a idx ++ ");")
  | .stake i idx elem =>
    let cell := e.layout.typedCell (← elemType e i) (r i) (a idx)
    return guarded ("vv_slots_has(&" ++ r i ++ ", " ++ a idx ++ ")")
      (r elem ++ " = " ++ cell ++ "; vv_slots_vacate(&" ++ r i ++ ", " ++ a idx ++ ");")
  | .smove src fromIdx dst toIdx =>
    let t ← elemType e src
    let cell := e.layout.typedCell t
    let ok := "vv_slots_has(&" ++ r src ++ ", " ++ a fromIdx ++ ") && vv_slots_vacant(&" ++ r dst ++ ", " ++ a toIdx ++ ")"
    return guarded ok (cell (r dst) (a toIdx) ++ " = " ++ cell (r src) (a fromIdx) ++ "; " ++
      "vv_slots_occupy(&" ++ r dst ++ ", " ++ a toIdx ++ "); vv_slots_vacate(&" ++ r src ++ ", " ++ a fromIdx ++ ");")
  | .seqAt i idx key =>
    let t ← elemType e i
    let cell := e.layout.typedCell t (r i) (a idx)
    return cond ("vv_slots_has(&" ++ r i ++ ", " ++ a idx ++ ") && " ++ e.layout.equal t cell (r key)) yes no
  | .hash dst key => return success (r dst ++ " = " ++ e.layout.hash (← e.typeAt key) (r key) ++ ";")
  | .equal x y => return cond (e.layout.equal (← e.typeAt x) (r x) (r y)) yes no
  | .call name types args =>
    let target := procName e.specs ⟨name,types.map (·.subst e.bindings)⟩
    let invocation := target ++ "(" ++ String.intercalate ", " (args.map (fun i => "&" ++ r i)) ++ ")"
    unless e.faulty.contains name do return cond invocation yes no
    return "{ int status = " ++ invocation ++ "; if (status < 0) " ++ (← e.faultJump plans pc args) ++
      " " ++ cond "status" yes no ++ " }"

private def Emitter.keyTypes (e : Emitter) : Result (List Ty) := do
  let mut keys := []
  for (ins,_) in ← e.proc.reachable do
    if let .step op _ _ := ins then
      match op with
      | .hash _ key | .equal key _ | .seqAt _ _ key => keys := (← e.typeAt key) :: keys
      | _ => pure ()
  return keys

private def Emitter.prototype (e : Emitter) : String :=
  let params := e.proc.decl.args.zipIdx.map fun (s,i) =>
    e.layout.ctype (s.ty.subst e.bindings) ++ " *restrict a" ++ toString i
  "static inline " ++ (if e.faulty.contains e.self_.name then "int " else "bool ") ++ procName e.specs e.self_ ++ "(" ++
    (if params.isEmpty then "void" else String.intercalate ", " params) ++ ")"

private def Emitter.emit (e : Emitter) : Result String := do
  let locals := e.proc.decl.locals.zipIdx.map fun (s,j) =>
    "  " ++ e.layout.ctype (s.ty.subst e.bindings) ++ " " ++ e.place (e.proc.decl.args.length + j) ++ ";"
  let code ← e.proc.reachable
  let plans ← e.cleanups code
  let body ← code.mapM fun (ins,i) => do
    let stmt ← match ins with
      | .ret ok => pure (if ok then "return true;" else "return false;")
      | .fault => e.faultJump plans i []
      | .jump pc => pure (go pc)
      | .step op yes no => emitOp e plans i op yes no
    pure (label i ++ ": " ++ stmt)
  let exits ← plans.zipIdx.mapM fun (plan,i) => do
    let drops ← plan.mapM fun slot => do return e.layout.drop (← e.typeAt slot) (e.place slot)
    return "F" ++ toString i ++ ": " ++ String.intercalate " " (drops ++ ["return -1;"])
  return e.prototype ++ " {\n" ++ String.intercalate "\n" (locals ++ ["  goto L0;"] ++ body ++ exits) ++ "\n}"

private def isSymbol (s : String) : Bool :=
  s.startsWith "vive_" && s.length > 5 && s.toList.all fun c =>
    ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'

private def exportWrapper (entry : Proc) (symbol target : String) (mayFault : Bool) : Result String := do
  unless isSymbol symbol do throw "export symbol must be an ASCII C identifier starting with 'vive_'"
  let out ← entry.wordEntryResult
  let args := entry.args.zipIdx
  let inputs := args.filterMap fun (s,i) => if s.live then some ("uint64_t x" ++ toString i) else none
  let passed := args.map fun (_,i) => "&x" ++ toString i
  let invocation := target ++ "(" ++ String.intercalate ", " passed ++ ")"
  let failed := if mayFault then invocation ++ " != 1" else "!" ++ invocation
  return "bool " ++ symbol ++ "(" ++ String.intercalate ", " (inputs ++ ["uint64_t *result"]) ++ ") {\n" ++
    "  uint64_t x" ++ toString out ++ ";\n" ++
    "  if (" ++ failed ++ ") return false;\n" ++
    "  *result = x" ++ toString out ++ ";\n  return true;\n}"

end Native

/-- Emit one scalar FFI entry. A failed invocation never writes the output. -/
def emitExport (p : Checked) (proc symbol : String) : Result String := do
  let start : Native.Spec := ⟨proc, []⟩
  let decl ← Native.lookupProc p proc
  let specs ← Native.discover p start []
  let faulty ← Native.faultingProcs p specs
  let wrapper ← Native.exportWrapper decl.decl symbol "vv_p_0" (faulty.contains proc)
  let slots ← specs.mapM fun s => do
    let body ← Native.lookupProc p s.name
    return body.decl.slots.map fun field => field.ty.subst (body.decl.params.zip s.types)
  let layout ← Native.Layout.make p slots.flatten
  let emitters ← specs.mapM fun s => do
    return ({ layout, specs, faulty, self_ := s, proc := ← Native.lookupProc p s.name } : Native.Emitter)
  let types ← layout.emit p
  let keys ← layout.emitKeys p (← emitters.mapM (·.keyTypes)).flatten
  let definitions ← emitters.mapM (·.emit)
  return String.intercalate "\n\n"
    (["#include \"values.h\"\n#include <string.h>", types, keys, String.intercalate "\n" (emitters.map (·.prototype ++ ";"))] ++
     definitions ++ [wrapper]) ++ "\n"

end Vive.Values
