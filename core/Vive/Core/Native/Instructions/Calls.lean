-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.CallOperands
import Vive.Core.Cleanup.Order
import Vive.Core.Native.Mask
import Vive.Core.Check.Refusals
import Vive.Core.CallEffects.Faults
import Vive.Core.Parallel.Site
import Vive.Core.Native.Target

/-! Emit worker invocations, fault exits and parallel joins. -/
namespace Vive.Core.Native
open Vive.C (Statement go)

/-- Distinct control scopes can require different exits even for identical live slots. -/
structure FaultPlan where
  slots : List Nat
  scopes : List (List Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev FaultPlans := List FaultPlan

def Emitter.faultPlan (e : Emitter) (pc : Nat) (slots : List Nat) : FaultPlan :=
  let scopes := if (slots matches _::_::_) && e.fpEnvironment && e.effectfulDrops.isSome then
      -- An earlier singleton can own a field also named by a later
      -- registration. First occurrence wins for both order and scope.
      let groups := e.proc.priorityGroupsAt pc
      if groups.any (fun group => group matches _::_::_) then groups else []
    else []
  ⟨slots, scopes⟩

/-- A faulting callee settled every actual slot it received. A caller's
    other live owners, in checker-defined unwind order, are its responsibility. -/
def Emitter.cleanup (e : Emitter) (pc : Nat) (passed : List Nat) : Result FaultPlan := do
  let some live := e.proc.unwindAt? pc | throw s!"missing checked unwind plan at {e.proc.decl.name}:{pc}"
  let kept := live.filter fun i => !passed.contains i
  return e.faultPlan pc <| if kept matches _::_::_ then Cleanup.prioritize (e.proc.prioritiesAt pc) kept else kept

def Emitter.cleanups (e : Emitter) (code : List (Instr × Nat)) : Result FaultPlans :=
  code.foldlM add []
where
  add (plans : FaultPlans) (site : Instr × Nat) : Result FaultPlans := do
    let some args := site.1.faultArgs e.faulty | return plans
    let plan ← e.cleanup site.2 args
    return if plans.contains plan then plans else plans ++ [plan]

/-- Adjacent surviving fields of the same logical owner share one host effect scope. -/
def faultGroups [BEq α] (homeOf : Nat → α) (plan : List Nat) : List (α × List Nat) :=
  plan.foldr add []
where
  add (slot : Nat) (groups : List (α × List Nat)) :=
    let home := homeOf slot
    match groups with
    | (parent,fields)::rest =>
      if parent == home then (home,slot::fields)::rest else (home,[slot])::groups
    | [] => [(home,[slot])]

def Emitter.faultHomes (e : Emitter) : Thunk (Array Nat) :=
  Thunk.mk fun _ => Slot.indexHomes e.slots id fun homes parent _ => homes[parent]!

/-- Explicit scopes take precedence over implicit field homes. -/
def FaultPlan.homeOf (plan : FaultPlan) (homes : Thunk (Array Nat)) : Nat → Nat ⊕ Nat :=
  let index := plan.scopes.zipIdx.foldr (fun (fields,k) m =>
    fields.foldl (fun t i => t.insert i k) m) ({} : Std.HashMap Nat Nat)
  fun i => match index[i]? with
    | some k => .inr k
    | none => .inl homes.get[i]!

def Emitter.faultDrops (e : Emitter) (homes : Thunk (Array Nat)) (plan : FaultPlan) : Result (List String) :=
  if e.fpEnvironment && e.effectfulDrops.isSome &&
      (!plan.scopes.isEmpty || plan.slots.any (fun i => e.slots[i]!.placeHome.isSome)) then
    (faultGroups (plan.homeOf homes) plan.slots).mapM fun (_,fields) => do
      let bodies ← fields.mapM fun i => do return e.layout.drop (← e.typeAt i) (e.place i)
      let body := String.intercalate " " bodies
      let some i := fields.find? (fun i => e.effectfulDrops.any (· e.slots[i]!.ty)) | return body
      return e.protectDrop (← e.typeAt i) body
  else
    plan.slots.mapM fun i => do return e.disposeValue (← e.typeAt i) (e.place i)

def Emitter.faultExits (e : Emitter) (plans : FaultPlans) : Result (List Statement) :=
  let homes := e.faultHomes
  plans.zipIdx.mapM fun (plan,i) => do
    let drops ← e.faultDrops homes plan
    return Statement.mark ("F" ++ toString i) ++ " " ++ String.intercalate " " (drops ++ ["return -1;"])

def Emitter.faultJump (e : Emitter) (plans : FaultPlans) (pc : Nat) (args : List Nat) :
    Result Statement := do
  return .jump ("F" ++ toString (plans.idxOf (← e.cleanup pc args)))

/-- With no body, only a sealed worker's published exit can rule out refusal.
    This affects the reply, never the caller's window preflight or fault cleanup. -/
def refusalTarget (d : Proc) (yes no : Nat) :=
  if d.fixedExit #[] then yes else no

/-- A cold move can change residents and their live flags without changing
    the store descriptor. Keep the caller's descriptor out of the cold
    worker so the hot path can retain its length and capacity in registers.
    Scalar companions cannot publish a loan into the temporary. -/
private def Emitter.coldStore (e : Emitter) (d : Proc) (args : List Nat) (actuals : Array String) :
    Array String := Id.run do
  let [((store,parent),i)] := (d.args.zip args).zipIdx.filter (fun x => !x.1.1.ty.isScalar) | return actuals
  unless store.live && (store.ty matches .slots ..) && (e.effects.summary d.name).during.stableExtent i do
    return actuals
  let s := e.place parent
  let fields := String.intercalate ", " ([".data", ".used", ".len", ".cap"].map (s ++ ·))
  return actuals.set! i ("vv_arg_address(VV_LITERAL(vv_slots){ " ++ fields ++ " })")

def Emitter.invoke (e : Emitter) (plans : FaultPlans) (pc yes no : Nat) (callee : CheckedProc)
    (name : String) (args : List Nat) (windows : List CallWindow) (operands : Array String × Array String) : Result Statement := do
  let (actuals,guards) := operands
  let check : Statement := if guards.isEmpty then "" else "if (" ++ String.intercalate " || " guards.toList ++ ") " ++ go no ++ " "
  if let some row := e.rowImage? name then
    if let [key,dst] := args then
      if e.borrowedRows.get.contains dst then
        let index := e.place key
        let miss := refusalTarget callee.decl yes no
        let test := s!"if ((uint64_t){index} >= UINT64_C({row.count})) "
        let select := s!" {e.rowName dst} = &{row.symbol name}[{index}]; "
        return check ++ test ++ go miss ++ select ++ go yes
  let direct := e.toFrame.usesDirect pc name args windows
  let prepared := (e.bound.atCall[pc]?).filter fun _ => match e.proc.code[pc]? with
    | some (.step (.call callee _ values original) ..) => callee == name && args == values &&
        windows.map (·.position) == original.map (·.position)
    | _ => false
  let target := e.toModule.symbol name ++ (if prepared.isSome then "_bound" else if direct then "_full" else "")
  let banks := e.bankActuals name args
  let actuals := if callee.decl.cold && prepared.isNone && e.ordinaryCall pc then
    e.coldStore callee.decl args actuals else actuals
  let arguments := "(" ++ String.intercalate ", " (prepared.toList ++ banks ++ actuals.toList) ++ ")"
  let invocation := target ++ arguments
  if let some tail := e.frames.tails[(e.proc.decl.name,pc)]? then
    match tail with
    | .restart => return go 0
    | .sameABI => return "{\n#if defined(__clang__) && __has_attribute(musttail)\n__attribute__((musttail))\n#endif\nreturn " ++ invocation ++ "; }"
    | .direct => return "return " ++ invocation ++ ";"
  if e.finiteCaller.any (fun c => c.calls.lookup pc == some name) && !direct then
    let selected := "vv_finite_inputs ? " ++ target ++ "_finite" ++ arguments ++ " : " ++ invocation
    return check ++ Statement.target Target.finiteFma (C.branch selected yes no) (C.branch invocation yes no)
  let no := refusalTarget callee.decl yes no
  let channel := callee.decl.capabilities.entry.ends
  let observe := !e.proc.decl.body[pc]!.tailCall && (channel.tx || channel.rx)
  let signed := e.faulty.contains name
  unless observe || signed do return check ++ C.branch invocation yes no
  let save := if observe then "struct vive_channel_observation saved = vive_channel_local; " else ""
  let restore := if observe then "vive_channel_local = saved; " else ""
  let reply ← if signed then do
    -- Success takes one branch even when refusal and fault need different cleanup.
    let bad ← e.faultJump plans pc args
    pure ("if (status > 0) " ++ go yes ++ " if (status < 0) " ++ bad ++ " " ++ go no)
  else pure (C.branch "status" yes no)
  return check ++ "{ " ++ save ++ "int status = " ++ invocation ++ "; " ++ restore ++ reply ++ " }"

private def Emitter.joinName (e : Emitter) (pc : Nat) : String :=
  e.toModule.symbol e.proc.decl.name ++ "_joined_" ++ toString pc

def Frames.forkCount (frames : Frames) (s : Parallel.Site) : Nat :=
  frames.forkLocals s.left.name + frames.forkLocals s.right.name

/-- The first arm to enter claims the pair's entire range. Both arms wait
    for that claim before calling a worker, including an arm with no locals
    that might itself call another procedure. A refused launch claims nothing. -/
def Emitter.forkCall (e : Emitter) (s : Parallel.Site) (right : Bool)
    (pair : String) (args : List String) : String :=
  let arm := if right then s.right else s.left
  let symbol := e.toModule.symbol arm.name
  let call := fun target params => target ++ "(" ++ String.intercalate ", " params ++ ")"
  if e.frames.forkCount s == 0 then call symbol args else
    let claim := "vv_rt_pair_first(&" ++ pair ++ ")"
    if e.frames.forkLocals arm.name == 0 then "(" ++ claim ++ ", " ++ call symbol args ++ ")" else
      let first := if right then claim ++ " + " ++ toString (e.frames.forkLocals s.left.name) else claim
      call (symbol ++ "_reserved") (first :: args)

def trampoline (channel : Bool) (call : String) : Mask.Region where
  prepare := if channel then ["  vive_channel_local = frame->channel;"] else []
  invoke := "  frame->ok = " ++ call ++ ";"
  publish := if channel then ["  frame->channel = vive_channel_local;"] else []

def Emitter.joinTrampoline (e : Emitter) (s : Parallel.Site) : Result String := do
  let name := e.joinName s.gate
  let callee ← lookupProc e.graph s.right.name
  let values := e.inputs[s.right.name]?.getD []
  let channel := e.frames.channel
  let fields := callee.decl.args.zipIdx.map fun (formal,j) =>
    let field := if values.contains j then " s" else " *s"
    let qual := if !values.contains j && formal.ty.isBorrowed && formal.live then "const " else ""
    "  " ++ qual ++ e.layout.ctype formal.ty ++ field ++ toString j ++ ";"
  let args := s.right.slots.zipIdx.map fun (_,j) => "frame->s" ++ toString j
  let invoke := e.forkCall s true "frame->pair" ((if e.frames.banked s.right.name then ["frame->banks"] else []) ++ args)
  let pair := if e.frames.forkCount s == 0 then [] else ["  struct vive_bank_pair pair;"]
  let head := String.intercalate "\n" (["typedef struct {"] ++ (if e.frames.banked s.right.name then ["  struct vive_row *const *banks;"] else []) ++ fields ++ (if channel then ["  struct vive_channel_observation channel;"] else []) ++ pair ++ ["  bool ok;", "} " ++ name ++ "_frame;",
    "static void *" ++ name ++ "(void *arg) {", "  " ++ name ++ "_frame *frame = arg;"])
  return head ++ "\n" ++ Mask.render (Mask.child (trampoline channel invoke)) ++ "\n}"

def Emitter.joined (e : Emitter) (s : Parallel.Site) : Result Statement := do
  let name := e.joinName s.gate
  let channel := e.frames.channel
  let actuals := fun (arm : Parallel.Arm) => do
    return e.bankActuals arm.name arm.slots ++ (← e.joinActuals arm)
  let left := e.forkCall s false "frame.pair" (← actuals s.left)
  let rightArgs ← actuals s.right
  let right := e.forkCall s true "frame.pair" rightArgs
  let total := e.proc.decl.body[s.gate]!.totalFork
  let lhs := e.frames.silent[s.left.name]?
  let rhs := e.frames.silent[s.right.name]?
  -- A silent tail chain can still consume private identities. Execute it
  -- directly alongside its peer when the service observes the sequence.
  let direct := total && (lhs.isSome || rhs.isSome)
  if direct && !(e.frames.reportBanks && (e.frames.banked s.left.name || e.frames.banked s.right.name)) then
    if let some l := lhs then
      if let some r := rhs then return go (s.continuation l r)
      return C.branch right (s.continuation l true) (s.continuation l false)
    if let some r := rhs then
      let edge := C.branch "ok" (s.continuation true r) (s.continuation false r)
      if channel then
        return "{ struct vive_channel_observation saved = vive_channel_local; bool ok = " ++ left ++ "; vive_channel_local = saved; " ++ edge ++ " }"
      return C.branch left (s.continuation true r) (s.continuation false r)
  let count := e.frames.forkCount s
  let pair := if count == 0 then [] else ["{" ++ toString count ++ ", 0}"]
  let fields := String.intercalate ", " (rightArgs ++ (if channel then ["vive_channel_local"] else []) ++ pair ++ ["false"])
  let start := "pthread_create(&thread, NULL, " ++ name ++ ", &frame)"
  let join := "if (pthread_join(thread, NULL)) abort();" ++ (if channel then " vive_channel_local = frame.channel;" else "")
  -- Independence is transitive and local to these two concrete workers.
  -- A threadsafe provider can still wait for a sibling.
  let serial := total && !e.frames.interacting.contains s.left.name &&
    !e.frames.interacting.contains s.right.name
  let failed : Statement := if total then "_Exit(70);" else go s.unstarted
  let dispatch : Statement := if serial then "bool started = !" ++ start ++ ";"
    else "if (" ++ start ++ ") " ++ failed
  let fallback := (if channel then "vive_channel_local = frame.channel; " else "") ++ "frame.ok = " ++ right ++ ";"
  let finish := if direct then fallback else if serial then "if (started) { " ++ join ++ " } else { " ++ fallback ++ " }" else join
  let thread : List Statement := if direct then [] else ["  pthread_t thread;", "  " ++ dispatch]
  let frame : List Statement := ["{", "  " ++ name ++ "_frame frame = { " ++ fields ++ " };"]
  let result : List Statement := ["  bool left_ok = " ++ left ++ ";", "  " ++ finish,
    "  if (left_ok) { " ++ C.branch "frame.ok" s.both s.leftOnly ++ " }",
    "  " ++ C.branch "frame.ok" s.rightOnly s.neither, "}"]
  return Statement.join "\n" (frame ++ thread ++ result)

end Vive.Core.Native
