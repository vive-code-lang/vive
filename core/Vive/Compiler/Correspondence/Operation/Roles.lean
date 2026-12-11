-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Compiler.Correspondence.Operation.Contract

/-!
# Applying an operation to its lexical frame

The provider's formal order determines the actual inputs. The root
always denotes the original root name. Anchored formals identify a
place of the exact nominal type under that root. After either outcome
the actual roles receive the corresponding returned values. An
unpassed role retains its value and occupancy.
-/
namespace Vive.Compiler.Correspondence.Operation
open Core Marked
open Surface.Operations (Signature Role)

structure Shape where
  ty : String
  anchor : Option String
  deriving Repr, DecidableEq

def shape (root : String) (r : Role) : Shape := ⟨r.coreType,r.anchor.map fun _ => root⟩

structure Cell where
  shape : Shape
  live : Bool
  value : Atom
  deriving DecidableEq

def Cell.word (v : Atom) : Cell := ⟨⟨"word",none⟩,true,v⟩
def Cell.empty (k : Shape) : Cell := ⟨k,false,.vacant⟩

structure State where
  names : List String := []
  read : String → Option Cell := fun _ => none

def State.get (s : State) (name : String) (k : Shape) := (s.read name).getD (.empty k)
def State.active (s : State) := s.names.filter (fun n => (s.read n).any (·.live))

def State.set (s : State) (name : String) (c : Cell) : State :=
  ⟨if s.names.contains name then s.names else name :: s.names,
   fun n => if n == name then some c else s.read n⟩

def State.erase (s : State) (name : String) :=
  match s.read name with
  | some v => s.set name (.empty v.shape)
  | none => s

def State.require (s : State) (name : String) : Result Cell :=
  match s.read name with
  | none => throw s!"missing operation role '{name}'"
  | some r => if r.live then pure r else throw s!"vacant operation role '{name}'"

def State.start (f : Signature) : State :=
  Analysis.Indexed.foldlArray f.roles {} fun s i r =>
    s.set r.name ⟨shape f.root r,r.entry,.input i⟩

structure Wire where
  role : Role
  position : Nat
  actual : String
  cell : Cell

def Wire.argument (w : Wire) : Binding := ⟨w.position,w.cell.value⟩

def Wire.reply (w : Wire) (i : Nat) (b : Bool) : Cell :=
  ⟨w.cell.shape,w.role.live b,.reply i w.position⟩

def wires (f : Signature) (root : String) (s : State) (ns : List String) :=
  (f.roles.toList.zip ns).zipIdx.map fun ((r,n),i) =>
    Wire.mk r i n (s.get n (shape root r))

def Connected (f : Signature) (root : String) (s : State) (ns : List String) :=
  ns.length = f.roles.size ∧ ns.Nodup ∧ ∀ w ∈ wires f root s ns,
    w.cell.shape = shape root w.role ∧ w.cell.live = w.role.entry ∧
      (w.role.name = f.root → w.actual = root)

instance (f : Signature) (root : String) (s : State) (ns : List String) : Decidable (Connected f root s ns) := by
  unfold Connected
  infer_instance

structure Dispatch (c : Client) (p : Checked) where
  target : String
  callee : Selected c p target
  before : State
  names : List String
  valid : Connected callee.sig c.frame.root before names

def dispatch (site : String) (callee : Selected c p site) (s : State) (args : List String) : Result (Dispatch c p) :=
  if ready : Connected callee.sig c.frame.root s args then pure ⟨site,callee,s,args,ready⟩
  else throw s!"invalid operation roles at '{site}'"

def Dispatch.wired (d : Dispatch c p) := wires d.callee.sig c.frame.root d.before d.names

def Dispatch.args (d : Dispatch c p) := d.wired.map Wire.argument

def Dispatch.after (d : Dispatch c p) (i : Nat) (ok : Bool) : State where
  names := (d.before.names ++ d.names).eraseDups
  read := fun n =>
    match d.wired.find? (·.actual == n) with
    | none => d.before.read n
    | some w => some (w.reply i ok)

def Dispatch.shared (d : Dispatch c p) := d.wired.all (fun w => w.role.ok == w.role.err)

/-- The two edges of a shared continuation have the same symbolic
frame. Its reply positions denote the values of the edge taken. -/
theorem Dispatch.sharedFrame (d : Dispatch c p) (policy : d.shared) :
    d.after i true = d.after i false := by
  unfold after
  congr 1
  funext n
  cases eq : d.wired.find? (·.actual == n) with
  | none => rfl
  | some w =>
    have same := eq_of_beq (List.all_eq_true.mp policy _ (List.mem_of_find?_eq_some eq))
    simp [Wire.reply,Surface.Operations.Role.live,same]

theorem Dispatch.exactRoot (d : Dispatch c p) (wire : w ∈ d.wired) (held : w.role.name = d.callee.sig.root) :
    w.actual = c.frame.root := (d.valid.2.2 w wire).2.2 held

theorem Dispatch.anchored (d : Dispatch c p) (wire : w ∈ d.wired) (held : w.role.anchor = some name) :
    w.cell.shape.anchor = some c.frame.root ∧ w.cell.live = w.role.entry := by
  obtain ⟨same,present,_⟩ := d.valid.2.2 w wire
  exact ⟨by simp [same,shape,held],present⟩

theorem Dispatch.ambient (d : Dispatch c p) (other : d.wired.find? (·.actual == name) = none) :
    (d.after i edge).read name = d.before.read name := by simp [after,other]

theorem Dispatch.returned (d : Dispatch c p) (allotted : d.wired.find? (·.actual == name) = some w)
    (atReply : env.calls[i]? = some r) :
    ∃ result, (d.after i r.ok).read name = some result ∧ result.shape = w.cell.shape ∧
      result.live = w.role.live r.ok ∧ result.value.value env = r.returned[w.position]! :=
  ⟨w.reply i r.ok,by simp [after,allotted],rfl,rfl,by simp [Wire.reply,Atom.value,atReply]⟩

theorem Dispatch.receives (d : Dispatch c p) (accepted : Fits env d.args actuals) (wire : w ∈ d.wired) :
    actuals[w.position]! = w.cell.value.value env :=
  accepted w.argument (List.mem_map.mpr ⟨w,wire,rfl⟩)

end Vive.Compiler.Correspondence.Operation
