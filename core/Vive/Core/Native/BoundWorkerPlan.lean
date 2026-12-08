-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.CallOperands
import Vive.Core.Native.WorkerPrototype

/-! Find repeated calls whose operands can be transported through a chain
    of adapters in a single frame. Package planning proposes positions using
    the checked graph. Recheck them using the selected native storage plan. -/
namespace Vive.Core.Native.BoundWorker

abbrev Positions := List Nat
abbrev Frames := Std.HashMap String Positions

/-- Price the inter-unit direct ABI, which passes each position as one
    scalar, reference or slot pointer. A multi-word view is one pointer
    to its descriptor. Above eight carriers, both the six-register SysV
    and eight-register AArch64 integer conventions use the stack.
    Internal calls inherit the host's cancellation scope. -/
private def stackArguments (arity : Nat) := arity - 8

def eligible (worker : LinkedWorker) (arity : Nat) :=
  stackArguments arity > 0 && !worker.mayFault && !worker.banks && !inheritedControls worker

structure Caller where
  proc : CheckedProc
  values : Std.HashSet Nat
  edit? : Option ResidentCall
  arity : Nat := proc.decl.args.length
  stable : Nat → Bool := fun _ => true
  accepts : Nat → Bool := fun _ => true
  slots : Thunk (Array Slot) := Thunk.mk fun _ => proc.decl.slots.toArray
  forwards : Thunk Bool := Thunk.mk fun _ => edit?.isSome || (CallPlacement.forwardTarget? proc true).isSome
  views : Thunk (Std.HashSet Nat) := callViews proc
  loops : Thunk (Nat → Bool) := Thunk.mk fun _ =>
    let info := Loops.discover proc
    fun pc => !info.regions.isEmpty && info.directOwners[pc]! < info.regions.size

/-- The address of a slot, or the supplied bits of a retained formal. -/
structure Source where
  slot : Nat
  value : Bool
  deriving Inhabited, Ord

def Source.expression (s : Source) (e : Emitter) :=
  if s.value then e.place s.slot else "&" ++ e.place s.slot

def Source.usable (src : Source) (arg : Argument) (caller : Caller) (through : Bool) :=
  let input := arg.slot < caller.arity && caller.values.contains arg.slot == src.value
  let plain := if src.value then arg.passing matches .value else arg.passing matches .address
  plain && (!(through || src.value) || (caller.stable arg.slot && input))

def Source.pass? (src : Source) (arg : Argument) (caller : Caller) (through : Bool) : Option Source :=
  if src.usable arg caller through then some ⟨arg.slot,src.value⟩ else none

def Source.forward? (src : Source) (actual : Nat → Option Argument) (caller : Caller) (through : Bool) : Option Source :=
  (actual src.slot).bind fun arg => src.pass? arg caller through

abbrev Fields := Array (Option Source)

def Fields.lookup (fields : Fields) (i : Nat) := fields[i]?.join

def Fields.positions (fields : Fields) := fields.toList.zipIdx.filterMap fun (s,i) => s.map (fun _ => i)

def Fields.choose? (fields : Fields) (positions : Positions) :=
  positions.mapM (fields.lookup ·)

def Fields.forward (fields : Fields) (actual : Nat → Option Argument) (caller : Caller) (through : Bool) : Fields :=
  fields.map fun p => p.bind fun s => s.forward? actual caller through

def Source.linked (retained : Std.HashSet Nat) (slot : Slot) (i : Nat) : Source :=
  ⟨i,rawValue (retained.contains i) slot⟩

def Fields.initial (worker : LinkedWorker) (caller : Caller) : Fields :=
  let retained := Std.HashSet.ofList worker.retained
  caller.proc.decl.args.toArray.mapIdx fun i slot =>
    let arg := Source.linked retained slot i
    if arg.value == caller.values.contains i then some arg else none

def Caller.actuals (caller callee : Caller) (pc? : Option Nat) : Option (Nat → Option Argument) := do
  if let some edit := caller.edit? then
    -- The resident itself is selected afresh at each invocation.
    let state := (edit.stateArgs.zip callee.proc.decl.args.tail).zipIdx.map fun ((i,s),j) =>
      Argument.mk i s.ty (if callee.values.contains (j+1) then .value else .address)
    let state := state.toArray
    return fun i => if i == 0 then none else state[i-1]?
  let pc ← pc?
  guard (caller.accepts pc)
  let some (.step (.call _ _ args windows) ..) := caller.proc.code[pc]? | none
  let projected := Std.HashSet.ofList (windows.map (·.position))
  let repeated := repeatedSlots args
  let args := args.toArray
  return fun pos => do
    guard (!projected.contains pos)
    let i ← args[pos]?
    let actual ← caller.slots.get[i]?
    let formal ← callee.slots.get[pos]?
    return wholeArgument caller.views (callee.values.contains pos) repeated i formal actual.ty

abbrev Via := List (String × Option Nat)

def Via.extend (steps : Via) (name : String) (pc : Option Nat) (through : Bool) :=
  if through then (name,pc) :: steps else steps

/-- Proof carried by each selected route. Every retained field originates
    at the linked signature and follows the checked operand plan at each hop. -/
inductive Plan (worker : LinkedWorker) (first : Caller) : Caller → Fields → Via → Prop where
  | leaf : Plan worker first first (Fields.initial worker first) [(first.proc.decl.name,none)]
  | hop (prior : Plan worker first inner fields via) (outer : Caller) (pc : Option Nat) (through : Bool)
      (edge : outer.actuals inner pc = some args) :
      Plan worker first outer (fields.forward args outer through) (via.extend outer.proc.decl.name pc through)

structure Route where
  worker : LinkedWorker
  first : Caller
  here : Caller
  fields : Fields
  via : Via
  checked : Plan worker first here fields via

private def Route.start (w : LinkedWorker) (c : Caller) : Route :=
  ⟨w,c,c,Fields.initial w c,[(c.proc.decl.name,none)],.leaf⟩

private def Route.extend (r : Route) (c : Caller) (pc : Option Nat) (through : Bool)
    {args : Nat → Option Argument} (edge : c.actuals r.here pc = some args) : Route :=
  ⟨r.worker,r.first,c,r.fields.forward args c through,r.via.extend c.proc.decl.name pc through,.hop r.checked c pc through edge⟩

/-- Price a wide frame at the first reuse. A scalar costs a load even
    when passed by address. A compound slot keeps its original storage
    and the worker can defer the pointer read until it needs the slot. -/
private def Route.pays (r : Route) : Bool :=
  let arity := r.fields.size
  let captured := r.fields.countP Option.isSome
  let remaining := arity - captured + 1
  if remaining <= 6 then true else
    let saved := stackArguments arity - stackArguments remaining
    let loads := r.fields.countP fun field =>
      field.any fun src => rawValue true r.here.slots.get[src.slot]!
    2 * (saved - loads) > captured

/-- Forwarding may drop eager fields. Prune only when even the best
    subset cannot amortize setup across two calls. -/
private def Route.viable (r : Route) : Bool :=
  r.fields.countP Option.isSome > 2

structure Site where
  pc : Nat
  route : Route

def Site.caller (s : Site) := s.route.here.proc.decl.name

private abbrev Incoming := Std.HashMap String (List (Caller × Option Nat))

private def Caller.indexCalls (calls : Incoming) (caller : Caller) : Incoming := Id.run do
  let insert := fun (calls : Incoming) name pc => calls.insert name ((caller,pc) :: calls.getD name [])
  if let some edit := caller.edit? then return insert calls edit.target none
  let mut calls := calls
  for h : pc in [:caller.proc.code.size] do
    if let .step (.call target ..) .. := caller.proc.code[pc] then
      calls := insert calls target (some pc)
  return calls

/-- Walk backwards only through single-call adapters. Stop at a loop that
    can prepare the fields in its enclosing activation. Each forwarding
    procedure has one target and therefore one route. -/
def sites (callers : List Caller) (targets : String → Option LinkedWorker) : List Site := Id.run do
  let mut pending := callers.filterMap fun c => (targets c.proc.decl.name).map fun w => Route.start w c
  if pending.isEmpty then return []
  let active := callers.filter (fun c => (targets c.proc.decl.name).isNone)
  let calls := active.foldl Caller.indexCalls {}
  let mut found := []
  while true do
    let route :: rest := pending | break
    pending := rest
    for (caller,pc?) in calls.getD route.here.proc.decl.name [] do
      match edge : caller.actuals route.here pc? with
      | none => continue
      | some _ =>
        if let some pc := pc? then
          let outer := route.extend caller (some pc) false edge
          if outer.pays && caller.loops.get pc then found := Site.mk pc outer :: found
        if caller.forwards.get then
          let next := route.extend caller pc? true edge
          if next.viable then pending := next :: pending
  return found

end Vive.Core.Native.BoundWorker
