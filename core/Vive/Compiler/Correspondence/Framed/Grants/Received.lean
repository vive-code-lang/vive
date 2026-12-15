-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Core.Result.Attach
import Vive.Compiler.Correspondence.Framed.Grants.Requests
import Vive.Compiler.Correspondence.Framed.IndexedSyntax
import Vive.Surface.Syntax.Equality
import Vive.Compiler.Correspondence.PostedActions

/-! A window can borrow a result from a call or an earlier cut.
    Recover its producer and the value held through invocation. -/
namespace Vive.Compiler.Correspondence.Framed.Grants
open Core

def storedFields (p : Frame.Order.Program) (receipt : ResultPlace) (fields : List String) :=
  (Address.storagePath p.script (receipt.place,fields)).2

/-- The observed producer occupies a position between the operand's
    markers. Its physical frame fills this vacant argument on success. -/
structure Received (e : Surface.Expr) (i : NamedInput) (p : Frame.Order.Program) (q : CheckedProc) (stop slot : Nat) (path : Core.PlacePath) where
  receipt : ResultPlace
  recorded : i.grant?.bind Grant.producer? = some receipt
  fields : List String
  authored : producer? (parent e) = some (receipt.target,fields)
  call : Invocation
  invoked : Invocation.between p.script receipt.first receipt.last = .ok call
  ordered : ∃ a b, Capture.lookup p.script i.first = .ok a ∧ Capture.lookup p.script i.ready = .ok b ∧
    a ≤ call.pc ∧ call.pc < b ∧ b ≤ stop
  proc : Proc
  resolved : p.script.scope.resolve p.script.frame.origin call.name = .ok proc
  result_ : ∃ f, proc.args[receipt.position]? = some f ∧ f.live = false ∧ f.name ∈ proc.yes
  owner : Nat
  supplies : call.args[receipt.position]? = some owner
  addressed : Capture.operand p.script receipt.place = .ok (.reg owner)
  selected : FieldLoan.locate p owner (storedFields p receipt fields) = .ok (slot,path)
  symbol : String
  step : ∃ y n, p.read call.pc = some (.step (.call symbol [] call.args call.windows) y n) ∧ (n ≤ call.pc ∨ stop < n)
  increasing : Frame.Order.Increasing p call.pc stop
  kept : (Frame.Lifetime.mk (.reg slot) (.reg slot) call.pc stop).Retained p q

def received (e : Surface.Expr) (i : NamedInput) (p : Frame.Order.Program) (q : CheckedProc) (stop slot : Nat) (path : Core.PlacePath) :
    Result (Received e i p q stop slot path) := do
  let some ⟨r,seen⟩ := (i.grant?.bind Grant.producer?).attach | throw "missing grant result"
  let some (_,fields) := producer? (parent e) | throw "missing grant producer"
  let ⟨a,first⟩ ← Result.attach (Capture.lookup p.script i.first)
  let ⟨b,last⟩ ← Result.attach (Capture.lookup p.script i.ready)
  let ⟨call,hit⟩ ← Result.attach (Invocation.between p.script r.first r.last)
  let ⟨proc,found⟩ ← Result.attach (p.script.scope.resolve p.script.frame.origin call.name)
  let some ⟨f,formal⟩ := proc.args[r.position]?.attach | throw "missing grant result formal"
  let some ⟨owner,supplies⟩ := call.args[r.position]?.attach | throw "missing grant result place"
  let ⟨arg,key⟩ ← Result.attach (Capture.operand p.script r.place)
  let ⟨dest,route⟩ ← Result.attach (FieldLoan.locate p owner (storedFields p r fields))
  if ok : producer? (parent e) = some (r.target,fields) ∧
      (a ≤ call.pc ∧ call.pc < b ∧ b ≤ stop) ∧ (f.live = false ∧ f.name ∈ proc.yes) ∧
      arg = .reg owner ∧ dest = (slot,path) then
    let ⟨source,order,result_,arg_,dest_⟩ := ok
    let some (.step (.call symbol ..) y n) := p.read call.pc | throw "missing producer operation"
    let op := Op.call symbol [] call.args call.windows
    let lifetime := Frame.Lifetime.mk (.reg slot) (.reg slot) call.pc stop
    if flow : p.read call.pc = some (.step op y n) ∧ (n ≤ call.pc ∨ stop < n) ∧
        Frame.Order.Increasing p call.pc stop ∧ lifetime.Retained p q then
      let ⟨step,edge,inc,kept⟩ := flow
      return ⟨r,seen,fields,source,call,hit,⟨a,b,first,last,order⟩,proc,found,
        ⟨f,formal,result_⟩,owner,supplies,arg_ ▸ key,dest_ ▸ route,symbol,⟨y,n,step,edge⟩,inc,kept⟩
    throw "grant result changes before its use"
  throw "different result for sequence grant"

open Reference
open Frame.Order.Serial (Entry Visit Issued)
variable {p : Frame.Order.Program} {worker : Entry σ} {policy : RunPolicy} {oracle : Provider.Oracle σ} {now : Visit σ}

/-- The value supplied to the outer grant came from the actual
    successful producer in the same activation. -/
def Received.Delivered (r : Received e i p worker.proc stop slot path) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (now : Visit σ) (raw : Reference.Value) :=
  ∃ (a : Frame.Order.Serial.Action σ) (y n : Nat), Issued a p policy oracle worker r.call.pc stop (.call r.symbol [] r.call.args r.call.windows) y n ∧
    a.ok = true ∧ Visit.Before p.graph policy oracle a.prior now ∧ FieldLoan.Follows p a.slots r.owner (storedFields p r.receipt r.fields) raw

theorem Received.delivered (r : Received e i p worker.proc stop slot path)
    (at_ : now.here p policy oracle worker stop) (got : readPlace now.slots slot path = .ok raw) :
    r.Delivered policy oracle now raw := by
  obtain ⟨y,n,op,edge⟩ := r.step
  obtain ⟨_,_,_,_,_,low,high⟩ := r.ordered
  obtain ⟨a,issued,rest⟩ := at_.previous r.increasing op (Nat.lt_of_lt_of_le low high) (Nat.le_refl stop)
  refine ⟨a,y,n,issued,issued.accepted edge,rest.before issued,(FieldLoan.Follows.read r.selected).mpr ?_⟩
  rw [Custody.read_select,rest.retained r.kept] at got
  rwa [Custody.read_select]

/-- A spelling or column read opens its own literal window. A declared
    procedure called nameof supplies a producer receipt instead. -/
def literalSource (e : Surface.Expr) (grant : Grant) : Bool :=
  match (Surface.Frame.fieldPath e).1 with
  | .index (.name _) .. | .index (.field (.name _) _) .. => grant.indices.isEmpty
  | .call {text := "nameof",..} _ => grant.producer?.isNone
  | _ => false

def listSize? : Surface.Expr → Option Nat
  | .call {text := "[]",..} args => some args.size
  | _ => none

private def byteMember? (p : Frame.Order.Program) (q : CheckedProc) (dst src : Nat)
    (fields : List String) : Option (List String) := do
  guard (Check.slotAt q.decl dst).ty.isByteView
  let .view _ elem := (Check.slotAt q.decl src).ty | none
  return (← octetsAt? p q.decl.layoutSite elem fields).1

/-- A complete indexed member ends with a projection. A nested cut
    instead uses the opening just before its outer coordinates. -/
def openingForm (p : Frame.Order.Program) (q : CheckedProc) (e : Surface.Expr) (i : NamedInput) (op : Op) :=
  match fullMember? e i, op with
  | none, .pack _ items | none, .host (.table _ _ items) =>
    listSize? (parent e) == some items.length
  | some fields, .object (.project _ _ _ pr) => pr.path == fields
  | none, .object (.project dst src _ pr) =>
    Surface.Frame.clipped (parent e) || (memberFields? e).any fun fields =>
      fields == pr.path || byteMember? p q dst src fields == some pr.path
  | none, .host (.get ..) => (parent e matches .index ..)
  | none, .openWindow _ | none, .object (.reborrow ..) =>
    Surface.Frame.clipped (parent e) || i.grant?.any (literalSource (parent e))
  | none, .object (.view _ _ _ _ ⟨_,.toBytes⟩) | none, .host (.shareBytes ..) =>
    Surface.Frame.clipped (parent e) || (parent e matches .field ..)
  | none, _ => Surface.Frame.clipped (parent e)
  | _, _ => false

/-- A window worker can use the descriptor and return it to the same slot. -/
abbrev Held (p : Frame.Order.Program) (q : CheckedProc) (slot pc stop : Nat) :=
  (Frame.Lifetime.mk (.reg slot) (.reg slot) pc stop).Retained p q ∨
    Frame.Order.Throughout p q pc stop (Iteration.Cells.retains p.graph slot)

private def hold (positions : Frame.Order.Positions p q) (slot pc stop : Nat) : Result (PLift (Held p q slot pc stop)) := do
  if h : (Frame.Lifetime.mk (.reg slot) (.reg slot) pc stop).Retained p q then return ⟨.inl h⟩
  let all ← Frame.Order.throughout positions pc stop (Iteration.Cells.retains p.graph slot)
  return ⟨.inr all.down⟩

def assignmentSlot? : Op → Option Nat
  | .set dst _ | .scalar dst _ => some dst
  | op => openedSlot? op

/-- At a later use, `observed` recovers the successful assignment and
    the value it left in this slot. -/
structure Assignment (p : Frame.Order.Program) (q : CheckedProc) (stop slot : Nat) where
  pc : Nat
  op : Op
  destination : assignmentSlot? op = some slot
  before : pc < stop
  step : ∃ n, p.read pc = some (.step op (pc+1) n) ∧ (op.canTakeFailure = false ∨ n ≤ pc ∨ stop < n)
  increasing : Frame.Order.Increasing p pc stop
  kept : Held p q slot pc stop

private def assigned (sites : Frame.Order.Positions p q) (pc stop slot : Nat) :
    Result {a : Assignment p q stop slot // a.pc = pc} := do
  let some ⟨.step op yes n,step⟩ := (p.read pc).attach | throw "missing window assignment"
  if valid : assignmentSlot? op = some slot ∧ pc < stop ∧ yes = pc+1 ∧
      (op.canTakeFailure = false ∨ n ≤ pc ∨ stop < n) ∧ Frame.Order.Increasing p pc stop then
    let ⟨dest,before,next,edge,order⟩ := valid
    let held ← hold sites slot pc stop
    return ⟨⟨pc,op,dest,before,⟨n,next ▸ step,edge⟩,order,held.down⟩,rfl⟩
  throw "unstable window assignment"

private def earlier (sites : Frame.Order.Positions p q) (stop dst : Nat) :
    Result (Assignment p q stop dst) := do
  for k in [:stop] do
    let pc := stop-(k+1)
    let some (.step op ..) := p.read pc | continue
    if assignmentSlot? op == some dst then return (← assigned sites pc stop dst).val
  throw "missing indexed window assignment"

namespace Projection

def word? : Op → Option Arg
  | .set _ src => some src
  | .scalar _ (.integer op src _) => if op.transfersToWord true then some src else none
  | _ => none

inductive Position (p : Frame.Order.Program) (q : CheckedProc) (src : Arg) : Nat → Arg → Prop
  | same : Position p q src pc src
  | saved (a : Assignment p q pc dst) : word? a.op = some prev →
      Position p q src a.pc prev → Position p q src pc (.reg dst)

private def position (sites : Frame.Order.Positions p q) (src : Arg) (pc : Nat) (ix : Arg) :
    Result (PLift (Position p q src pc ix)) := do
  if same : ix = src then return ⟨same.symm ▸ .same⟩
  match ix with
  | .reg dst =>
    let a ← earlier sites pc dst
    let some ⟨prev,copy⟩ := (word? a.op).attach | throw "different window subscript"
    let from_ ← position sites src a.pc prev
    return ⟨.saved a copy from_.down⟩
  | .lit _ => throw "different window subscript"
termination_by pc
decreasing_by exact a.before

def coordinate? (scope : PlaceScope) : Surface.Expr → Option String
  | .name n => some (scope.names.place n.text)
  | .literal _ n => some (toString n)
  | _ => none

def Subscript (scope : PlaceScope) (p : Frame.Order.Program) (q : CheckedProc) (pc : Nat)
    (index : Surface.Expr) (ix : Arg) :=
  ∀ key, coordinate? scope index = some key →
    ∃ src, Capture.operand p.script key = .ok src ∧ Position p q src pc ix

private def subscript (sites : Frame.Order.Positions p q) (scope : PlaceScope) (pc : Nat)
    (index : Surface.Expr) (ix : Arg) : Result (PLift (Subscript scope p q pc index ix)) := do
  match h : coordinate? scope index with
  | none => return ⟨fun _ ok => by rw [h] at ok; cases ok⟩
  | some key =>
    match hit : Capture.operand p.script key with
    | .error e => throw e
    | .ok src =>
      let found ← position sites src pc ix
      return ⟨fun _ ok => by
        cases Option.some.inj (h.symm.trans ok)
        exact ⟨src,hit,found.down⟩⟩

def Backing (scope : PlaceScope) (p : Frame.Order.Program) (q : CheckedProc) :
    Framed.PlacePath → Nat → Nat → Prop
  | root@(.root ..), _,slot => (Capture.operand p.script (scope.names.place root.receiver)).toOption = some (.reg slot)
  | .index base _ index fields,pc,dst =>
    ∃ a : Assignment p q pc dst, ∃ src ix pr, a.op = .object (.project dst src ix pr) ∧
      pr.path = fields.reverse.map Surface.Token.text ∧ Subscript scope p q a.pc index ix ∧
      Backing scope p q base a.pc src

private def backing (sites : Frame.Order.Positions p q) (scope : PlaceScope) (path : Framed.PlacePath)
    (pc dst : Nat) : Result (PLift (Backing scope p q path pc dst)) := match path with
  | .root n fs opened =>
    if h : (Capture.operand p.script (scope.names.place (Framed.PlacePath.root n fs opened).receiver)).toOption = some (.reg dst)
      then .ok ⟨h⟩ else .error "different indexed window parent"
  | .index base _ index fields => do
    let a ← earlier sites pc dst
    match hit : a.op with
    | .object (.project out src ix pr) =>
      if member : pr.path = fields.reverse.map Surface.Token.text then
        let dest : out = dst := Option.some.inj (by simpa only [hit,assignmentSlot?,openedSlot?] using a.destination)
        let key ← subscript sites scope a.pc index ix
        let rest ← backing sites scope base a.pc src
        return ⟨a,src,ix,pr,(by rw [dest] at hit; exact hit),member,key.down,rest.down⟩
      throw "different indexed window member"
    | _ => throw "missing indexed window projection"

def written? (op : Op) (e : Surface.Expr) : Option (Nat × Arg × Framed.PlacePath × Surface.Expr) := do
  let .object (.project _ src ix _) := op | none
  let .index base _ index _ ← Framed.PlacePath.parse (parent e) | none
  return (src,ix,base,index)

/-- The final opening checks the member and its layout. Trace the
    preceding array projections and their named or literal subscripts. -/
def Located (scope : PlaceScope) (p : Frame.Order.Program) (q : CheckedProc)
    (pc : Nat) (op : Op) (e : Surface.Expr) :=
  ∀ src ix base index, written? op e = some (src,ix,base,index) →
    Subscript scope p q pc index ix ∧ Backing scope p q base pc src

private def check (sites : Frame.Order.Positions p q) (scope : PlaceScope)
    (pc : Nat) (op : Op) (e : Surface.Expr) : Result (PLift (Located scope p q pc op e)) := do
  match hit : written? op e with
  | none => return ⟨fun _ _ _ _ ok => by rw [hit] at ok; cases ok⟩
  | some (src,ix,base,index) =>
    let key ← subscript sites scope pc index ix
    let rest ← backing sites scope base pc src
    return ⟨fun _ _ _ _ ok => by
      cases Option.some.inj (hit.symm.trans ok)
      exact ⟨key.down,rest.down⟩⟩

end Projection

structure Opened (scope : PlaceScope) (e : Surface.Expr) (i : NamedInput) (p : Frame.Order.Program) (q : CheckedProc)
    (stop slot : Nat) (path : Core.PlacePath) extends Assignment p q stop slot where
  at_ : i.opening? p.script = some pc
  form : openingForm p q e i op
  selected : Projection.Located scope p q pc op e
  dst : openedSlot? op = some slot
  bare : path = {}

def opened (scope : PlaceScope) (e : Surface.Expr) (i : NamedInput) (positions : Frame.Order.Positions p q)
    (stop slot : Nat) (path : Core.PlacePath) :
    Result (Opened scope e i p q stop slot path) := do
  let some ⟨pc,at_⟩ := (i.opening? p.script).attach | throw "missing receiver opening"
  let ⟨a,eq⟩ ← assigned positions pc stop slot
  if valid : openingForm p q e i a.op ∧ openedSlot? a.op = some slot ∧ path = {} then
    let ok ← Projection.check positions scope a.pc a.op e
    return ⟨a,eq.symm ▸ at_,valid.1,ok.down,valid.2.1,valid.2.2⟩
  throw "different window receiver"

def Opened.Delivered (r : Opened scope e i p worker.proc stop slot path) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (now : Visit σ) (raw : Reference.Value) :=
  ∃ (a : Frame.Order.Serial.Action σ) (n : Nat), Issued a p policy oracle worker r.pc stop r.op (r.pc+1) n ∧
    a.ok = true ∧ Visit.Before p.graph policy oracle a.prior now ∧ readPlace a.slots slot {} = .ok raw

/-- A total opening may share both continuation labels. The primitive still succeeds. -/
private theorem total (step : Frame.Order.Performs g dec policy s op e ok t)
    (opened : assignmentSlot? op = some slot) (sure : op.canTakeFailure = false) : ok = true := by
  cases step with
  | primitive ran => exact (Reference.runOp_outcome ran).resolve_right (by simp [sure])
  | denied can => cases Provider.mayDeny can <;> cases opened
  | scheduled observation => cases observation <;> cases opened
  | declined _ | returned _ => cases opened

theorem Assignment.observed (r : Assignment p worker.proc stop slot)
    (at_ : now.here p policy oracle worker stop) :
    ∃ a n, Issued a p policy oracle worker r.pc stop r.op (r.pc+1) n ∧
      a.ok = true ∧ Visit.Before p.graph policy oracle a.prior now ∧ liveAt now.slots slot = liveAt a.slots slot := by
  obtain ⟨n,op,edge⟩ := r.step
  obtain ⟨a,issued,rest⟩ := at_.previous r.increasing op r.before (Nat.le_refl stop)
  have ok := edge.elim (total issued.source r.destination) issued.accepted
  refine ⟨a,n,issued,ok,rest.before issued,?_⟩
  rcases r.kept with keep|workers
  · exact rest.retained keep
  refine rest.carries workers (fun s _ => liveAt s slot = liveAt a.slots slot) rfl ?_
  intro _ _ _ _ _ _ _ _ _ safe run _ prior
  exact (Iteration.Cells.retained_value safe run).trans prior

theorem Opened.delivered (r : Opened scope e i p worker.proc stop slot path)
    (at_ : now.here p policy oracle worker stop) (got : readPlace now.slots slot path = .ok raw) :
    r.Delivered policy oracle now raw := by
  obtain ⟨a,n,issued,ok,before,held⟩ := r.toAssignment.observed at_
  refine ⟨a,n,issued,ok,before,?_⟩
  rw [r.bare,Custody.read_select,held] at got
  rwa [Custody.read_select]

end Vive.Compiler.Correspondence.Framed.Grants
