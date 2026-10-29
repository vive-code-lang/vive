import Vive.Values.Instantiation
import Vive.Values.KeyProcedures

/-! Discover concrete instances and determine when their checked source bodies can be reused. -/
namespace Vive.Values.KeyLower

def procedure (p : Checked) (name : String) : Result CheckedProc :=
  (p.findProc? name).elim (.error s!"unknown procedure '{name}'") .ok

private def instancesWith (p : Checked) (callees : CheckedProc → List (String × Ty) → Result (List ProcInstance))
    (entry : String) : Result (List ProcInstance) :=
  (ProcInstance.mk entry []).reachableFrom fun at_ => do
    let proc ← procedure p at_.name
    p.selectCallees (← callees proc (proc.decl.params.zip at_.types))

def instances (p : Checked) (entry : String) : Result (List ProcInstance) :=
  instancesWith p CheckedProc.calleesAt entry

def keyOperand? : Instr → Option (Keys.Kind × Nat)
  | .step (.hashRef _ key) .. => some (.hashRef, key)
  | .step (.hash _ key) .. => some (.hash, key)
  | .step (.equal key _) .. => some (.equal, key)
  | .step (.compareKeys _ key _) .. => some (.compare, key)
  | .step (.relateRefs relation _ key _) .. => some (.ofRef relation, key)
  | _ => none

private def concreteWith (p : Checked) (discover : String → Result (List ProcInstance))
    (entry : String) : Result (List ProcInstance) := do
  let root ← procedure p entry
  unless root.decl.params.isEmpty do throw "execution requires a concrete entry procedure"
  discover entry

def concreteInstances (p : Checked) (entry : String) : Result (List ProcInstance) :=
  concreteWith p (instances p) entry

private def sourceGraphWith (p : Checked) (allReachable : CheckedProc → Result Bool)
    (all : List ProcInstance) : Result (Option Checked) := do
  let mut reversed := []
  for inst in all do
    if !inst.types.isEmpty then return none
    let proc ← procedure p inst.name
    let d := proc.decl
    if !p.methods.isEmpty && proc.code.any (fun
        | .step (.call name ..) .. => (p.methods.lookup name).isSome
        | _ => false) then return none
    if !d.params.isEmpty || d.byteMap.isSome || d.tabulate.isSome ||
        !d.valueInputs.isEmpty || proc.code.any (fun ins => (keyOperand? ins).isSome) then
      return none
    reversed := proc :: reversed
  let procs := reversed.reverse
  for proc in procs do
    unless ← allReachable proc do return none
  return some {p with procs}

def sourceGraph? (p : Checked) (all : List ProcInstance) : Result (Option Checked) :=
  sourceGraphWith p CheckedProc.allReachable all

/-- Share each source body's reachable calls and coverage across the entries of a batch. -/
def withSourceGraphs (p : Checked) (finish : (String → Result (List ProcInstance)) →
    (List ProcInstance → Result (Option Checked)) → α) : α :=
  let bodies := p.procs.foldr (init := ({} : Std.HashMap String (Thunk (Result ReachableCalls)))) fun proc known =>
    known.insert proc.decl.name (Thunk.mk fun _ => proc.reachableCalls)
  let body := fun (proc : CheckedProc) => match bodies[proc.decl.name]? with
    | some result => result.get
    | none => proc.reachableCalls
  let instances := instancesWith p fun proc bindings => do
    return ProcInstance.atSites (← body proc).sites bindings
  finish (concreteWith p instances) (sourceGraphWith p fun proc => do return (← body proc).allReachable)

end Vive.Values.KeyLower
