-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Core.Typing.Inference
import Vive.Core.Typing.Nominals.Edges
import Vive.Core.CallFrame.Model

/-! The declaration reader infers grants, permissions, shared inputs and
    faults at active sites, then validates the resulting annotations. -/
namespace Vive.Core.Typing

namespace Contracts
open Analysis.Reachable

def Scan.close [BEq α] [Hashable α] (roots : List α) (next : α → List α) :
    Except Failure (Std.HashSet α) :=
  (extendFromRoots roots (fun x => .ok (next x)) {}).mapError (Certification.Failure.mk "" none)

open Scan

def roots (p : Checked) (n : Notes) (start : Env → List α)
    (site : Env → Notes → CheckedProc → Nat → Instr → List α) :=
  let get := environments p n.plan
  p.procs.flatMap fun q =>
    let g := get.val q.decl
    start g ++ if !body q then [] else
      Analysis.Indexed.flatMapArray q.code fun pc ins =>
        if n.active q.decl.name pc then site g n q pc ins else []

def guarded (g : Env) : List Input :=
  let slots := g.caller.args.toArray
  (ScalarInputs.readPositions g.caller).flatMap fun i =>
    if slots[i]?.any (·.ty.isScalar) then [(g.caller.name,i)] else []

def Scan.repeatAt (_ : Env) (_ : Notes) (_ : CheckedProc) (_ : Nat) := repeated

/-- A missing structural rule fails the query. A justified leaf has no children. -/
@[inline] def Scan.checkedChildren (rs : List Record) (v : Permit) : Result (List Permit) :=
  match v.1.children rs v.2 with
  | none => .error ""
  | some ts => .ok (ts.map (v.1,·))

def Scan.children (rs : List Record) (v : Permit) :=
  (checkedChildren rs v).toOption.getD []

def Scan.edges (active : Nat → Bool) (pc : Nat) : Instr → List (Nat × Input)
  | .step (.call name _ args _) .. => if active pc then args.mapIdx fun j i => (i,(name,j)) else []
  | _ => []

/-- Group each worker's active forwarding edges by the actual slot. -/
def Scan.callIndex (p : Checked) (active : String → Nat → Bool) :=
  p.indexByName fun q => deferredIndex fun _ =>
    Analysis.groupRows (Analysis.Indexed.flatMapArray q.code (edges (active q.decl.name))) id

def Scan.forwarded (calls : Std.HashMap String (Thunk (Std.HashMap Nat (List Input)))) (key : Input) :=
  (calls[key.1]?.bind fun sites => sites.get[key.2]?).getD []

def collect (p : Checked) (n : Notes) : Except Failure Notes := do
  let permissions ← close (roots p n declaredUses needs) (children p.records)
  let shared ← close (roots p n guarded repeatAt) (forwarded (callIndex p n.active))
  return {n with permissions,shared}

end Contracts

namespace Faults

abbrev Set := Std.HashSet String
abbrev Scan.Cause := String × Option String

open Scan

def Scan.start (g : Env) : List Cause :=
  (if g.caller.nativeFault then [(g.caller.name,none)] else []) ++
    g.caller.callback.toList.map (fun cb => (g.caller.name,some cb.1))

def Scan.site (g : Env) (_ : Notes) (_ : CheckedProc) (_ : Nat) (ins : Instr) : List Cause :=
  match ins with
  | .step (.call name ..) .. => [(g.caller.name,some name)]
  | _ => if (ins.faultArgsWith (fun _ _ => false)).isSome then [(g.caller.name,none)] else []

def Scan.seeds (xs : List Cause) := xs.filterMap fun (n,d) => if d.isNone then some n else none
def Scan.edges (xs : List Cause) := xs.filterMap fun (n,d) => d.map (n,·)

def Scan.solve (causes : List Cause) := Dependents.members (edges causes) (seeds causes)

def collect (p : Checked) (n : Notes) := solve (Contracts.roots p n start site)

end Faults

/-- Discover obligations only at reachable sites, propagating possible
    faults to named callers and alias restrictions to forwarded inputs. -/
def contracts (p : Checked) (plan : CallFrame.Plan) (frames : Frames) : Except Failure Notes :=
  Contracts.collect p {plan,frames,faulty := Faults.collect p {plan,frames}}

def certifyWith (p : Checked) (root : String) (plan : CallFrame.Plan) :=
  if Nominals.admits p.records then inferWith p root plan (contracts p plan)
  else .error ⟨root,none,"growing recursive type argument"⟩

def certify (p : Checked) (root : String) : CheckResult p root :=
  certifyWith p root (CallFrame.infer p)

end Vive.Core.Typing
