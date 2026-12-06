-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Requests
import Vive.Compiler.Correspondence.Framed.Indexed.Parents.Agreement
import Vive.Compiler.Correspondence.PostedActions

/-! Relate a window on a call result to the fresh result position
    of the invocation read during this operand. -/
namespace Vive.Compiler.Correspondence.Framed.Grants
open Core

def producer? : Surface.Expr → Option (Surface.Token × List String)
  | .call t _ => some (t,[])
  | .propagate _ call => producer? call
  | .field root key => (producer? root).map fun (t,fields) => (t,fields ++ [key.text])
  | _ => none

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
  selected : FieldLoan.locate p owner fields = .ok (slot,path)
  symbol : String
  step : ∃ y n, p.read call.pc = some (.step (.call symbol [] call.args call.windows) y n) ∧ (n ≤ call.pc ∨ stop < n)
  increasing : Frame.Order.Increasing p call.pc stop
  kept : (Frame.Lifetime.mk (.reg slot) (.reg slot) call.pc stop).Retained p q

def received (e : Surface.Expr) (i : NamedInput) (p : Frame.Order.Program) (q : CheckedProc) (stop slot : Nat) (path : Core.PlacePath) :
    Result (Received e i p q stop slot path) := do
  let some ⟨r,seen⟩ := (i.grant?.bind Grant.producer?).attach | throw "missing grant result"
  let some (_,fields) := producer? (parent e) | throw "missing grant producer"
  let ⟨a,first⟩ ← Capture.checked (Capture.lookup p.script i.first)
  let ⟨b,last⟩ ← Capture.checked (Capture.lookup p.script i.ready)
  let ⟨call,hit⟩ ← Capture.checked (Invocation.between p.script r.first r.last)
  let ⟨proc,found⟩ ← Capture.checked (p.script.scope.resolve p.script.frame.origin call.name)
  let some ⟨f,formal⟩ := proc.args[r.position]?.attach | throw "missing grant result formal"
  let some ⟨owner,supplies⟩ := call.args[r.position]?.attach | throw "missing grant result place"
  let ⟨arg,key⟩ ← Capture.checked (Capture.operand p.script r.place)
  let ⟨dest,route⟩ ← Capture.checked (FieldLoan.locate p owner fields)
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
open Frame.Order.Serial (Entry Visit Issued Action)
variable {p : Frame.Order.Program} {worker : Entry σ} {policy : RunPolicy} {oracle : Provider.Oracle σ} {now : Visit σ}

/-- The value supplied to the outer grant came from the actual
    successful producer in the same activation. -/
def Received.Delivered (r : Received e i p worker.proc stop slot path) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (now : Visit σ) (raw : Reference.Value) :=
  ∃ (a : Action σ) (y n : Nat), Issued a p policy oracle worker r.call.pc stop (.call r.symbol [] r.call.args r.call.windows) y n ∧
    a.ok = true ∧ Visit.Before p.graph policy oracle a.prior now ∧ FieldLoan.Follows p a.slots r.owner r.fields raw

theorem Received.delivered (r : Received e i p worker.proc stop slot path)
    (at_ : now.here p policy oracle worker stop) (got : readPlace now.slots slot path = .ok raw) :
    r.Delivered policy oracle now raw := by
  obtain ⟨y,n,op,edge⟩ := r.step
  obtain ⟨_,_,_,_,_,low,high⟩ := r.ordered
  obtain ⟨a,issued,rest⟩ := at_.previous r.increasing op (Nat.lt_of_lt_of_le low high) (Nat.le_refl stop)
  refine ⟨a,y,n,issued,issued.accepted edge,rest.before issued,(FieldLoan.Follows.read r.selected).mpr ?_⟩
  rw [Custody.read_select,rest.retained r.kept] at got
  rwa [Custody.read_select]

end Vive.Compiler.Correspondence.Framed.Grants
