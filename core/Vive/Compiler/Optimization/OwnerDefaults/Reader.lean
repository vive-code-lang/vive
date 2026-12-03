-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Ranges
import Vive.Core.Reference.Visibility
import Vive.Analysis.Reachable

/-! Follow the unique holder of an omitted word through physical
    instructions. A literal overwrite ends that word's obligation.
    At a publication every cell has to be initialized. -/
namespace Vive.Compiler.Optimization.OwnerDefaults
open Core Reference

structure Caller where
  name : String
  args : List Nat
  yes : Nat
  no : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

structure Site where
  name : String
  pc : Nat
  owner : Nat
  stack : List Caller := []
  deriving DecidableEq, Repr, Inhabited, Hashable

def Site.goto (p : Site) (pc : Nat) := {p with pc}
def Site.visible (p : Site) (i : Nat) := i != p.owner

inductive Action where
  | pass (next : List Site)
  | read (index : Nat) (next : Site)
  | write (index : Nat) (next : Site)
  deriving Repr, Inhabited

def resume (s : Site) (ok : Bool) : Option Site := do
  let c :: rest := s.stack | none
  let actual ← c.args[s.owner]?
  return ⟨c.name,if ok then c.yes else c.no,actual,rest⟩

def child (graph : Checked) (point : Site) (name : String) (args : List Nat) (yes no : Nat) : Option Site := do
  let f ← graph.findProc? name
  guard (f.decl.nativeLeaf.isNone && f.decl.linkageOrigin.isNone && !f.decl.isMethod)
  guard (point.name != name && !point.stack.any (·.name == name))
  guard (args.count point.owner == 1)
  return ⟨name,0,args.idxOf point.owner,⟨point.name,args,yes,no⟩ :: point.stack⟩

def operation (g : Checked) (words : Nat) (p : Site) (op : Op) (y n : Nat) : Option Action :=
  let next := p.goto
  let plain := fun _ =>
    if Visibility.exposed p.visible op then some (.pass [next y,next n]) else none
  match op with
  | .drop i => if i == p.owner then some (.pass []) else plain ()
  | .move src dst => if src == p.owner then some (.pass [{p with pc := y,owner := dst}]) else plain ()
  | .len dst src =>
    if src != p.owner then plain () else some (.pass (if dst == src then [] else [next y]))
  | .load _ src (.lit i) =>
    if src != p.owner then plain () else
    if words ≤ i.toNat then some (.pass [next n]) else some (.read i.toNat (next y))
  | .store dst (.lit i) _ =>
    if dst != p.owner then plain () else
    if words ≤ i.toNat then some (.pass [next n]) else some (.write i.toNat (next y))
  | .store dst _ _ => if dst == p.owner then some (.pass [next y,next n]) else plain ()
  | .call name _ args ws =>
    if args.contains p.owner then
      (child g p name args y n).map fun dest => .pass (if ws.isEmpty then [dest] else [dest,next n])
    else plain ()
  | _ => plain ()

def action (g : Checked) (words : Nat) (p : Site) : Option Action := do
  let q ← g.findProc? p.name
  match ← q.code[p.pc]? with
  | .jump pc => return .pass [p.goto pc]
  | .ret ok => return .pass [← resume p ok]
  | .fault => return .pass []
  | .step op y n => operation g words p op y n

abbrev Segment := Site × Interval

def Action.regions (interval : Interval) : Action → Result (List Segment)
  | .pass next => .ok (next.map (·,interval))
  | .read i next => if Includes interval i then .error "load before initialization" else .ok [(next,interval)]
  | .write i next => .ok ((remove interval (i,i+1)).map (next,·))

def edges (g : Checked) (words : Nat) (v : Segment) : Result (List Segment) :=
  match action g words v.1 with
  | none => .error s!"{v.1.name}:{v.1.pc} may expose the owner"
  | some a => a.regions v.2

def start (p : Site) (words : Nat) (ranges : Initialization.ZeroRanges) :=
  (omitted words ranges).map (p,·)

def review (g : Checked) (p : Site) (words : Nat) (ranges : Initialization.ZeroRanges) : Result (List Segment) := do
  unless ranges.all (fun r => r.1 < r.2 && r.2 ≤ words) do throw "default store exceeds allocation"
  Analysis.Reachable.reachableFromRoots (start p words ranges) (edges g words)

end Vive.Compiler.Optimization.OwnerDefaults
