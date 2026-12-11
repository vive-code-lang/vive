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

/-- The stack is authoritative for both cleanup and inspection. Reuse
    lookups while checking an unchanged stack, even across branch arms. -/
structure Live where
  stack : List Duty
  older : Thunk (SiteMap Duty)
  pending : Thunk Bool

def Live.ofStack (types : TypeEnv) (stack : List Duty) : Live :=
  match stack with
  | [] => ⟨[], Thunk.pure {}, Thunk.pure false⟩
  | _ :: tail =>
    { stack
      older := Thunk.mk fun _ => tail.foldl (fun names d =>
        match d.identity with
        | .inl key => names.insertIfNew key d
        | .inr _ => names) {}
      pending := Thunk.mk fun _ => stack.any fun d => !d.retained && types.isPending d.ty }

/-- The usual finalizer takes the innermost owner without building an index. -/
def Live.named? (live : Live) (key : Nat × Nat) : Option Duty := do
  let top ← live.stack.head?
  if top.identity == .inl key then return top
  live.older.get[key]?

def Live.same (a b : Live) := sameState a.stack b.stack

structure Walk extends Context where
  path : String
  fn : FunctionDecl
  result : Ty
  checked : Option CheckedFunction := none
  expected : List Duty := []
  loops : Option Live := none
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

private def blocked (c : Walk) (s : Site) (live : List Duty) (atName top : Duty)
    (target : Option (Token × String × String)) : CheckM Unit := do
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

/-- Taking operands transfer together in cleanup order. Keep borrowed
    inputs in place. The first skipped owner blocks any older take. -/
private def consume (c : Walk) (live : Live) (count : Nat) (move : DutyId → Option Site)
    (target : Option (Token × String × String)) : CheckM Live := do
  if count == 0 then return live
  return .ofStack c.types (← walk [] none live.stack count)
where
  walk (kept : List Duty) (held : Option Duty) : List Duty → Nat → CheckM (List Duty)
    | rest, 0 => return kept.reverse ++ rest
    | [], _ => return kept.reverse
    | d :: rest, n+1 => do
      let key := d.identity
      let some site := move key
        | walk (d :: kept) (if d.retained then held else held <|> some d) rest (n+1)
      if c.residents.any (fun loan => key == .inl loan.parent) then
        problem c site "the parent cannot be edited or taken while its resident is live"
      if d.retained then problem c site "a retained input cannot be consumed"
      if let some top := held then blocked c site (kept.reverse ++ d :: rest) d top target
      walk kept held rest n

private def namedDuty (c : Walk) (ls : Locals) (live : Live) (t : Token) : CheckM Duty := do
  let some duty := (localAt? c ls t).bind (fun v => live.named? v.token.toSite.key)
    | problem c t.toSite "owner is unavailable or already consumed"
  return duty

def takeNamed (c : Walk) (ls : Locals) (live : Live) (e : Expr) : CheckM Live := do
  let .name t := e | problem c e.site "move requires a named owner"
  let key := (← namedDuty c ls live t).identity
  consume c live 1 (fun id => if id == key then some t.toSite else none) none

/-- Nonresident linear operands carry a transfer or a borrow. An expression
    producer already has a temporary on the evaluation stack. -/
structure OwnerOperand where
  actual : Expr
  mode : ParamMode
  temporary : Option OperandTemp

/-- All arguments are evaluated before the call. Recheck the resolved
    duty at that point: a later argument may have already consumed it. -/
private def ownerActual (c : Walk) (ls : Locals) (live : Live)
    (input : OwnerOperand) : CheckM DutyId := do
  let ⟨actual,mode,temp⟩ := input
  if let some operand := temp then return .inr operand.identity
  let .name name := actual | problem c actual.site "an owner argument must name its binding"
  let duty ← namedDuty c ls live name
  if let .borrowed access := duty.custody then
    if access == .view && mode != .view then
      problem c actual.site "a view resource cannot be passed for edit or take"
    if mode == .take then problem c actual.site "a retained input cannot be consumed"
  return duty.identity

local instance : Hashable DutyId := ⟨Sum.elim hash hash⟩

/-- All taking operands transfer together. The caller can remove a prefix
    from its cleanup stack in either formal order. -/
def transfer (c : Walk) (ls : Locals) (live : Live) (operands : Array OwnerOperand)
    (target : Option (Token × String × String) := none) : CheckM Live := do
  let mut inputs : Std.HashMap DutyId (Option Site) := {}
  let mut count := 0
  for input in operands do
    let key ← ownerActual c ls live input
    if inputs.contains key then problem c input.actual.site "owner arguments must be distinct"
    match input.mode with
    | .take =>
      count := count + 1
      inputs := inputs.insert key (some input.actual.site)
    | .edit | .view => inputs := inputs.insert key none
    | .value => problem c input.actual.site "owner inputs require an explicit view, edit or take mode"
  consume c live count (fun id => inputs.getD id none) target

/-- Propagation and explicit Err returns settle the same marked owners.
    Partition in stack order, keeping borrowed inputs on both exits. -/
def checkExit (c : Walk) (s : Site) (live : Live) (failure : Bool)
    (message : String) : CheckM Unit := do
  if sameState live.stack c.expected then return
  let (retained,owed) := live.stack.partition (·.retained)
  unless failure && sameState retained c.expected && owed.all (·.policy.isSome) do
    problem c s message
  modify fun p => {p with failures := p.failures.insert s.key ⟨owed.toArray⟩}

def propagateExit (c : Walk) (s : Site) (live : Live) : CheckM Unit :=
  checkExit c s live true "propagation can abandon a live owner; finalize explicitly first"

end Vive.Surface.Ownership.Check
