-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Schedule
import Vive.Core.Optimize.Elision.Address
import Vive.Core.Optimize.IndexedAccess
import Vive.Core.SlotTable

namespace Vive.Core.Loops.Affine

deriving instance DecidableEq for Term, Index, Address, Access

namespace Point


/-- The ordered instruction sequence shared by the rectangle checker and
    renderer. The column binding follows any row-dependent setup. -/
inductive Code where
  | done
  | bind (axis home : Nat) (rest : Code)
  | site (pc : Nat) (rest : Code)
  | axis (axis : Nat) (body rest : Code)
  deriving Inhabited

def code : List Action → Code
  | [] => .done
  | .site pc :: rest => .site pc (code rest)
  | .repeatAxis i body :: rest => .axis i (code body) (code rest)
termination_by xs => sizeOf xs

def columnAxis (stage : Stage) := if stage.row.isSome then 1 else 0

def program (stage : Stage) : Code :=
  let body := if stage.actions.isEmpty then stage.body.foldr Code.site .done else code stage.actions
  let cols := stage.beforeColumn.foldr Code.site (.bind (columnAxis stage) stage.column body)
  match stage.row with
  | some i => .bind 0 i cols
  | none => cols

inductive Event where
  | bind (home : Nat)
  | site (pc : Nat)

def Code.events (stage : Stage) : Code → List Event
  | .done => []
  | .bind _ i tail => .bind i :: tail.events stage
  | .site pc tail => .site pc :: tail.events stage
  | .axis i body tail => .bind stage.dimensions[i]!.home :: body.events stage ++ tail.events stage

/-- Both the global write set and the local address replay use this
    exact instruction order, including each ordered inner axis. -/
def programs (r : Region) := r.stages.toList.map fun stage => (stage,program stage)

private def eventsOf (stages : List (Stage × Code)) :=
  stages.flatMap fun (stage,block) => block.events stage

def events (r : Region) := eventsOf (programs r)

def writes? (p : CheckedProc) : Event → Option (List Nat)
  | .bind i => some [i]
  | .site pc => do
    let .step op .. ← p.code[pc]? | none
    -- With opaque calls the success footprint covers both exits.
    Optimizer.Elision.writes .opaque op true

def changed? (p : CheckedProc) (es : List Event) : Option (Std.HashSet Nat) :=
  (es.mapM (writes? p)).map fun ds => .ofList ds.flatten

/-- Read each assignment once, before replacing its destination. Untouched
    parameters need no table entry. A recorded `none` hides an old value. -/
structure Env where
  parameter : Nat → Option Index
  locals : Std.HashMap Nat (Option Index) := {}

def initial (r : Region) (changed : Std.HashSet Nat) : Env :=
  { parameter := fun i => if changed.contains i then none else some <|
      (r.constants.lookup i).elim {base := some i} (fun k => {offset := k.toNat}) }

def Env.get (env : Env) (i : Nat) : Option Index :=
  match env.locals[i]? with
  | some value => value
  | none => env.parameter i

def Env.read (env : Env) : Arg → Option Index
  | .lit w => some {offset := w.toNat}
  | .reg i => env.get i

def Env.write (env : Env) (i : Nat) (value : Option Index) : Env :=
  {env with locals := env.locals.insert i value}

def Env.put (env : Env) (i : Nat) (value : Index) : Env := env.write i (some value)

def Env.clear (env : Env) (homes : List Nat) : Env :=
  homes.foldl (fun e i => e.write i none) env

def Env.forget (env : Env) (changed : Std.HashSet Nat) : Env := env.clear changed.toList

def result? (env : Env) : Op → Option (Nat × Index)
  | .set d x => do return (d,← env.read x)
  | .bin fn d x y => do return (d,← Index.binary? fn (← env.read x) (← env.read y))
  | _ => none

def advance (width : Nat) (env : Env) (op : Op) (changed : List Nat) : Env :=
  let result := result? env op
  let next := env.clear changed
  match result with
  | some (d,idx) => if d < width then Env.put next d idx else next
  | none => next

/-- Reconstruct the address from the actual operation and the assignments
    leading to it. Only a matching entry test can admit that access. -/
def covered (stage : Stage) (env : Env) (op : Op) : Bool :=
  match Optimizer.Access.ofOp op with
  | none => true
  | some a => (env.read a.index).any fun idx =>
    let r : Relation := ⟨a.owner,idx,a.width,op matches .store .. | .byteStore ..⟩
    (r.project? stage.dimensions stage.row.isSome).any fun field =>
      stage.accesses.any (fun f => decide (f = field)) && field.view == a.owner

def validLimit (global : Std.HashSet Nat) (d : Dimension) :=
  d.maximum.any fun k => 0 < k && k < UInt64.size && match d.limit with
    | .lit w => decide (w.toNat ≤ k)
    | .reg home => !global.contains home

/-- The first and every later iteration use only values the entire inner
    loop preserves. Its final counter write also invalidates the old value. -/
def check (p : CheckedProc) (stage : Stage) (global : Std.HashSet Nat) (env : Env) (block : Code) : Bool :=
  run p.decl.slots.length env block
where
  run (width : Nat) (env : Env) : Code → Bool
    | .done => true
    | .bind axis home rest =>
      axis ≤ columnAxis stage && home < width && run width (env.put home (.coordinate axis)) rest
    | .site pc rest =>
      match p.code[pc]?,writes? p (.site pc) with
      | some (.step op ..),some ws =>
        covered stage env op && run width (advance width env op ws) rest
      | _,_ => false
    | .axis axis body rest =>
      let dim := stage.dimensions[axis]!
      let prior := .bind dim.home :: body.events stage
      (changed? p prior).any fun inner =>
        let kept := env.forget inner
        columnAxis stage < axis && axis < stage.dimensions.size && dim.home < width &&
          validLimit global dim && run width (kept.put dim.home (.coordinate axis)) body &&
          run width kept rest

private def qualifiesAt (p : CheckedProc) (r : Region) (width : Nat) : Bool :=
  let stages := programs r
  (changed? p (eventsOf stages)).any fun global =>
    stages.all fun (stage,block) =>
      stage.accesses.all (fun a => !global.contains a.view && (stage.row.isSome || a.address.row == 0)) &&
      stage.dimensions.all (fun d => d.maximum.all (· > 0)) &&
      check.run p stage global width (initial r global) block

def qualifies (p : CheckedProc) (r : Region) : Bool :=
  qualifiesAt p r p.decl.slots.length

end Point

structure Approved (p : CheckedProc) extends Plan p where
  checked : Point.qualifies p toRegion

instance : Coe (Approved p) (Plan p) := ⟨Approved.toPlan⟩

def Plan.approve? (a : Plan p) (table : SlotTable p) : Option (Approved p) :=
  if h : Point.qualifiesAt p a.toRegion table.val.size then
    some ⟨a, by simpa [Point.qualifies,table.property] using h⟩
  else none

end Vive.Core.Loops.Affine
