-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.RefusalEvidence

/-! Resolve lexical duties, move taking operands together and settle an exit in stack order. -/
namespace Vive.Surface.Ownership.Check

/-- Share typed call identities across modules. A requested single-owner
    inspection also follows transitive producers through recursive calls. -/
structure Context where
  types : TypeEnv
  byName : Std.HashMap String CheckedFunction
  authored : Std.HashSet String
  produces : Std.HashSet String
  terminals : Std.HashSet String
  diagnosticProviders : Option (Std.HashMap String Provider.CallPlan)
  deriving Inhabited

structure Walk extends Context where
  path : String
  fn : FunctionDecl
  result : Ty
  checked : Option CheckedFunction := none
  expected : List Duty := []
  loops : Option (List Duty) := none
  selected : Bool := false
  residentAcquire : Option (Prod Nat Nat) := none
  refusal : Option RefusalSite := none
  residents : List ResidentSite := []
  /-- Lexical residents and borrowed parameters both retain the original binding. -/
  anchors : SiteMap (Nat × Nat) := {}
  deriving Inhabited

structure Local where
  token : Token
  type : Ty
  deriving Inhabited

abbrev Locals := Std.HashMap String Local
abbrev CheckM := StateT FunctionPlan (Except String)

/-- A checked occurrence names its original binder, even inside a
    shadowing pattern or loop. Only raw analysis needs a lexical table. -/
def localAt? (c : Walk) (ls : Locals) (t : Token) : Option Local :=
  match c.checked with
  | none => ls[t.text]?
  | some f => do
    let key := t.toSite.key
    return ⟨← f.origins[key]?, ← f.bindings[key]?⟩

def declareLocal (c : Walk) (ls : Locals) (n : Token) (ty : Ty) : Locals :=
  if c.checked.isSome then ls else ls.insert n.text ⟨n,ty⟩

def problem (c : Walk) (s : Site) (message : String) (code := "S_RESOURCE") : CheckM α :=
  liftM <| failAt c.path s code message

def hasPending (c : Walk) (live : List Duty) : Bool :=
  live.any fun d => !d.retained && c.types.isPending d.ty

private def takeDuty (c : Walk) (s : Site) (live : List Duty) (identity : DutyId)
    (target : Option (Token × String × String) := none) : CheckM (List Duty) := do
  let some atName := live.find? (fun d => d.identity == identity)
    | problem c s "owner is unavailable or already consumed"
  if c.residents.any (fun loan => identity == .inl loan.parent) then
    problem c s "the parent cannot be edited or taken while its resident is live"
  if atName.retained then problem c s "a retained input cannot be consumed"
  let some top := live.find? (!·.retained)
    | problem c s "owner is unavailable or already consumed"
  if top.identity != identity then
    let message := "consume the innermost live owner first"
    let details := do
      let refusal ← c.refusal
      let (invocation,callee,formal) ← target
      let checked ← c.checked
      let binding ← checked.origins[s.key]?
      guard (atName.identity == .inl binding.toSite.key)
      let plan ← c.diagnosticProviders.bind (·[callee]?)
      guard (c.types.finalizer? atName.ty == some callee)
      RefusalEvidence.explain c.path checked.decl.name.text refusal s invocation formal plan c.types live atName top
    if let some d := details then
      liftM <| (failAt c.path s "S_RESOURCE" message : Except String Unit).mapError (Operations.Diagnostics.withDetails · d)
    else problem c s message
  return live.erase atName

def takeNamed (c : Walk) (ls : Locals) (live : List Duty) (e : Expr) : CheckM (List Duty) := do
  let .name t := e | problem c e.site "move requires a named owner"
  let some v := localAt? c ls t | problem c t.toSite "owner is unavailable or already consumed"
  takeDuty c t.toSite live (.inl v.token.toSite.key)

/-- All arguments are evaluated before the call. Recheck the resolved
    duty at that point: a later argument may have already consumed it. -/
private def ownerActual (c : Walk) (ls : Locals) (live : List Duty)
    (actual : Expr) (temp : Option OperandTemp) (mode : ParamMode) : CheckM DutyId := do
  if let some operand := temp then return .inr operand.identity
  let .name name := actual | problem c actual.site "an owner argument must name its binding"
  let some binding := localAt? c ls name | problem c actual.site "owner is unavailable or already consumed"
  let id : DutyId := .inl binding.token.toSite.key
  let some duty := live.find? (·.identity == id) | problem c actual.site "owner is unavailable or already consumed"
  if let .borrowed access := duty.custody then
    if access == .view && mode != .view then
      problem c actual.site "a view resource cannot be passed for edit or take"
    if mode == .take then problem c actual.site "a retained input cannot be consumed"
  return id

/-- All taking operands transfer together. The caller can remove a prefix
    from its cleanup stack in either formal order. -/
def transfer (c : Walk) (ls : Locals) (live : List Duty) (types : Array Ty)
    (modes : Array ParamMode) (args : Array Expr) (operands : Array (Option OperandTemp))
    (target : Option (Token × String × String) := none) :
    CheckM (List Duty) := do
  let mut seen : List DutyId := []
  let mut moved : List (DutyId × Site) := []
  for ty in types, mode in modes, arg in args, temporary in operands do
    unless c.types.isLinear ty && !c.types.residents.contains ty.spelling do continue
    let id ← ownerActual c ls live arg temporary mode
    if seen.contains id then problem c arg.site "owner arguments must be distinct"
    seen := id :: seen
    if mode == .take then moved := (id,arg.site) :: moved
    else if mode != .edit && mode != .view then
      problem c arg.site "owner inputs require an explicit view, edit or take mode"
  let mut after := live
  for d in live do
    if let some site := moved.lookup d.identity then
      after ← takeDuty c site after d.identity target
  return after

/-- Propagation and explicit Err returns settle the same marked owners.
    Partition in stack order, keeping borrowed inputs on both exits. -/
def checkExit (c : Walk) (s : Site) (live : List Duty) (failure : Bool)
    (message : String) : CheckM Unit := do
  if sameState live c.expected then return
  let (retained,owed) := live.partition (·.retained)
  unless failure && sameState retained c.expected && owed.all (·.policy.isSome) do
    problem c s message
  modify fun p => {p with failures := p.failures.insert s.key ⟨owed.toArray⟩}

def propagateExit (c : Walk) (s : Site) (live : List Duty) : CheckM Unit :=
  checkExit c s live true "propagation can abandon a live owner; finalize explicitly first"

end Vive.Surface.Ownership.Check
