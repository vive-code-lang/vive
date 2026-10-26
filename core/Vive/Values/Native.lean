import Vive.Values.CLayout

/-! Emit a reachable specialization of checked Core values. There is no
container policy here: buffers provide checked storage, while calls, growth
calculations and element construction come from the compiled source. -/
namespace Vive.Values
namespace Native

private structure Spec where
  name : String
  arg : Option Ty
  deriving BEq, Inhabited

private def lookupProc (p : Checked) (name : String) : Result CheckedProc := do
  let some proc := p.procs.find? (·.decl.name == name) | throw ("unknown value procedure: " ++ name)
  return proc

private def Ty.usesParam : Ty → Bool
  | .var _ => true | .buf t => Ty.usesParam t | _ => false

private partial def visitPC (code : Array Instr) (seen : List Nat) (pc : Nat) :
    Result (List Nat) := do
  if seen.contains pc then return seen
  let some ins := code[pc]? | throw s!"invalid value branch target {pc}"
  let seen := pc :: seen
  match ins with
  | .ret _ => return seen
  | .jump target => visitPC code seen target
  | .step op yes no =>
    let seen ← visitPC code seen yes
    if op.mayFail then visitPC code seen no else pure seen

private def instructions (p : CheckedProc) : Result (List (Instr × Nat)) := do
  let live ← visitPC p.code [] 0
  return p.code.toList.zipIdx.filter fun (_,i) => live.contains i

/-- Memoization closes ordinary and same-specialization recursion. A chain
which forwards T through buffer<T> and revisits the same procedure with a
different type grows forever; a call that selects a concrete type breaks
that chain, and can legitimately reach a second finite specialization. -/
private partial def discover (p : Checked) (s : Spec) (path seen : List Spec) :
    Result (List Spec) := do
  if seen.contains s then return seen
  if path.any (·.name == s.name) then
    throw ("unbounded native type specialization in " ++ s.name)
  let proc ← lookupProc p s.name
  if proc.decl.param.isSome != s.arg.isSome then
    throw ("wrong number of native type arguments to " ++ s.name)
  let seen := seen ++ [s]
  let code ← instructions proc
  code.foldlM (fun done_ (ins,_) => do
    if let .step (.call name ta _) _ _ := ins then
      let nextPath := if ta.any Ty.usesParam then s :: path else []
      discover p ⟨name, ta.map (·.subst s.arg)⟩ nextPath done_
    else pure done_) seen

private structure Emitter where
  layout : Layout
  specs : List Spec
  self_ : Spec
  proc : CheckedProc

private def procName (specs : List Spec) (s : Spec) := "vv_p_" ++ toString (specs.idxOf s)

private def Emitter.typeAt (e : Emitter) (i : Nat) : Result Ty := do
  let some s := e.proc.decl.slots[i]? | throw s!"invalid native value slot {i}"
  return s.ty.subst e.self_.arg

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
  | .xor => x ++ " ^ " ++ y | .shr => x ++ " >> (" ++ y ++ " & 63)"

private def cmpExpr (op : Cmp) := match op with
  | .eq => " == " | .lt => " < " | .le => " <= "

private def elemType (e : Emitter) (i : Nat) : Result String := do
  let .buf t ← e.typeAt i | throw "expected native buffer"
  return e.layout.ctype t

private def emitOp (e : Emitter) (op : Op) (yes no : Nat) : Result String := do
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
  | .store i idx val =>
    return guarded (a idx ++ " < " ++ r i ++ ".len")
      (r i ++ ".data[" ++ a idx ++ "] = " ++ a val ++ ";")
  | .load dst i idx =>
    return guarded (a idx ++ " < " ++ r i ++ ".len")
      (r dst ++ " = " ++ r i ++ ".data[" ++ a idx ++ "];")
  | .init i n | .reserve i n =>
    let f := match op with | .init .. => "vv_buffer_init" | _ => "vv_buffer_reserve"
    return cond (f ++ "(&" ++ r i ++ ", " ++ a n ++ ", sizeof(" ++ (← elemType e i) ++ "))") yes no
  | .len dst i => return success (r dst ++ " = " ++ r i ++ ".len;")
  | .capacity dst i => return success (r dst ++ " = " ++ r i ++ ".cap;")
  | .put i elem =>
    let place := "((" ++ (← elemType e i) ++ " *)" ++ r i ++ ".data)[" ++ r i ++ ".len++]"
    return guarded (r i ++ ".len < " ++ r i ++ ".cap") (place ++ " = " ++ r elem ++ ";")
  | .take i elem =>
    let place := "((" ++ (← elemType e i) ++ " *)" ++ r i ++ ".data)[--" ++ r i ++ ".len]"
    return guarded (r i ++ ".len != 0") (r elem ++ " = " ++ place ++ ";")
  | .call name ty args =>
    let target := procName e.specs ⟨name,ty.map (·.subst e.self_.arg)⟩
    return cond (target ++ "(" ++ String.intercalate ", " (args.map (fun i => "&" ++ r i)) ++ ")") yes no

private def Emitter.prototype (e : Emitter) : String :=
  let params := e.proc.decl.args.zipIdx.map fun (s,i) =>
    e.layout.ctype (s.ty.subst e.self_.arg) ++ " *restrict a" ++ toString i
  "static inline bool " ++ procName e.specs e.self_ ++ "(" ++
    (if params.isEmpty then "void" else String.intercalate ", " params) ++ ")"

private def Emitter.emit (e : Emitter) : Result String := do
  let locals := e.proc.decl.locals.zipIdx.map fun (s,j) =>
    "  " ++ e.layout.ctype (s.ty.subst e.self_.arg) ++ " " ++ e.place (e.proc.decl.args.length + j) ++ ";"
  let code ← instructions e.proc
  let body ← code.mapM fun (ins,i) => do
    let stmt ← match ins with
      | .ret ok => pure (if ok then "return true;" else "return false;")
      | .jump pc => pure (go pc)
      | .step op yes no => emitOp e op yes no
    pure (label i ++ ": " ++ stmt)
  return e.prototype ++ " {\n" ++ String.intercalate "\n" (locals ++ ["  goto L0;"] ++ body) ++ "\n}"

private def isSymbol (s : String) : Bool :=
  s.startsWith "vive_" && s.length > 5 && s.toList.all fun c =>
    ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'

private def exportWrapper (entry : Proc) (symbol target : String) : Result String := do
  unless isSymbol symbol do throw "export symbol must be an ASCII C identifier starting with 'vive_'"
  let out ← entry.wordEntryResult
  let args := entry.args.zipIdx
  let inputs := args.filterMap fun (s,i) => if s.live then some ("uint64_t x" ++ toString i) else none
  let passed := args.map fun (_,i) => "&x" ++ toString i
  return "bool " ++ symbol ++ "(" ++ String.intercalate ", " (inputs ++ ["uint64_t *result"]) ++ ") {\n" ++
    "  uint64_t x" ++ toString out ++ ";\n" ++
    "  if (!" ++ target ++ "(" ++ String.intercalate ", " passed ++ ")) return false;\n" ++
    "  *result = x" ++ toString out ++ ";\n  return true;\n}"

end Native

/-- Emit one scalar FFI entry. A failed invocation never writes the output. -/
def emitExport (p : Checked) (proc symbol : String) : Result String := do
  let start : Native.Spec := ⟨proc, none⟩
  let decl ← Native.lookupProc p proc
  let wrapper ← Native.exportWrapper decl.decl symbol "vv_p_0"
  let specs ← Native.discover p start [] []
  let slots ← specs.mapM fun s => do
    let body ← Native.lookupProc p s.name
    return body.decl.slots.map fun field => field.ty.subst s.arg
  let layout ← Native.Layout.make p slots.flatten
  let emitters ← specs.mapM fun s => do
    return ({ layout, specs, self_ := s, proc := ← Native.lookupProc p s.name } : Native.Emitter)
  let types ← layout.emit p
  let definitions ← emitters.mapM (·.emit)
  return String.intercalate "\n\n"
    (["#include \"values.h\"", types, String.intercalate "\n" (emitters.map (·.prototype ++ ";"))] ++
     definitions ++ [wrapper]) ++ "\n"

end Vive.Values
