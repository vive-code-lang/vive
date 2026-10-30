import Vive.Values.RangeFacts
import Vive.Values.Foreign
import Vive.Values.SlotUse

namespace Vive.Values.ScalarInputs

/-- Storage constructors and shared reads write only their destination.
    A derived comparator receives both references and its result. -/
def written (ok : Bool) : Op → Option (List Nat)
  -- Dispatch chooses an edge. The worker calls account for their own writes.
  | .joinStart => some []
  | .init dst _ | .sinit dst _ | .readRef dst _ | .borrowField dst .. | .openSlice dst .. => some [dst]
  | .relateRefs _ dst a b => some [a,b,dst]
  | op => Range.writtenSlots ok op

/-- The success footprint covers writes on either return edge. Unknown writes
    or passing the slot to another call prevent this certificate. -/
def untouched (i : Nat) (op : Op) := Range.preservesSlot i op

def keeps (i : Nat) : Instr → Bool
  | .step op .. => untouched i op
  | _ => true

def eligible (callee : CheckedProc) (i : Nat) : Bool :=
  if callee.decl.foreignSymbol.isSome then Foreign.retainedInput callee.decl i
  else if callee.decl.isMethod then
    (callee.decl.args[i]?).any (fun s => callee.decl.valueInputs.contains s.name)
  else (callee.decl.args[i]?).any (fun s => s.live && s.ty.isScalar)

def readOnly (callee : CheckedProc) (i : Nat) : Bool :=
  eligible callee i && callee.code.all (keeps i)

abbrev Formal := String × Nat

def primitiveKeeps (i : Nat) (op : Op) : Bool :=
  match written true op with
  | some changed => !changed.contains i
  | none => SlotUse.disjoint i op

def permits (formals : List Formal) (i : Nat) : Instr → Bool
  | .step (.call name _ args windows) .. => args.zipIdx.all fun (a,j) =>
      a != i || (formals.contains (name,j) && !windows.any (·.position == j))
  | .step op .. => primitiveKeeps i op
  | _ => true

def validates (p : Checked) (formals : List Formal) (key : Formal) : Bool :=
  (p.findProc? key.1).any fun proc =>
    eligible proc key.2 && proc.code.all (permits formals key.2)

private def specializations (p : Checked) (name : String) : List (List Ty × String) :=
  match p.methods.lookup name with
  | some b => if b.hasDefault then b.targets else []
  | none => []

/-- Only visit parameters reached by forwarding this actual. Every queued
    parameter is distinct. The program's formal count bounds the search
    even for mutually recursive procedures. -/
private def collect (p : Checked) : Nat → List Formal → List Formal → List Formal
  | 0, _, seen | _ + 1, [], seen => seen
  | fuel + 1, key :: todo, seen =>
    let seen := key :: seen
    let enqueue := fun (todo : List Formal) (child : Formal) =>
      if seen.contains child || todo.contains child then todo else child :: todo
    let todo := (specializations p key.1).foldl (fun rest entry => enqueue rest (entry.2,key.2)) todo
    let pending := (p.findProc? key.1).elim todo fun proc =>
      proc.code.foldl (init := todo) fun todo instr => match instr with
        | .step (.call name _ args _) .. =>
          args.zipIdx.foldl (init := todo) fun todo (a,j) =>
            if a == key.2 then enqueue todo (name,j) else todo
        | _ => todo
    collect p fuel pending seen

def forwardingPlan (p : Checked) (key : Formal) :=
  collect p (p.procs.foldl (fun n proc => n + proc.decl.args.length) 0) [key] []

def preserves (p : Checked) (callee : CheckedProc) (i : Nat) : Bool :=
  ((specializations p callee.decl.name).isEmpty && readOnly callee i) || Id.run do
    let key := (callee.decl.name,i)
    let formals := forwardingPlan p key
    return formals.contains key && formals.all (validates p formals)

/-- A call can keep this actual in its caller. Local footprints also cover shared descriptors. -/
def retainsFormal (p : Checked) (callee : CheckedProc) (i : Nat) : Bool :=
  ((!callee.decl.isMethod && (specializations p callee.decl.name).isEmpty) && callee.code.all (keeps i)) ||
    (eligible callee i && preserves p callee i)

end Vive.Values.ScalarInputs
