-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Routing
import Vive.Core.Reference.Typing.VariantLayout
import Vive.Core.IR.RecordForms.Check
import Vive.Core.Optimize.Variants
import Vive.C.Resources.Registry

/-! Products and tagged payloads within byte workers.
    Each C type, field ordinal and empty destructor comes from the unit. -/
namespace Vive.Core.Native.ViewC.Group.Compound
open Reference FrameOccupancy FrameOccupancy.Composition
open C.Views (Worker aggregate? field?)
variable {p : Checked} {texts : List String}

private def members (reg : C.Resources.Registry) (names : List (Ty × String))
    (ts : List Ty) (fields : List String) :=
  ts.length == fields.length && Analysis.Zipped.all ts fields fun t field =>
    match t with
    | .named .. => names.lookup t == some (reg.original field)
    | .boolean => field == "bool"
    | .word => field == "uint64_t"
    | .integer d => d.storage.rep == IntDomain.word.rep && field == "uint64_t"
    | _ => false

private def shape (reg : C.Resources.Registry) (names : List (Ty × String))
    (rs : List Record) (t : Ty) (layout : C.Resources.Layout) :=
  let fits := members reg names
  match Composition.layout rs t, layout with
  | .product ts, .product fields => fits ts fields
  | .choice arms, .tagged tag fields =>
    let payloads := arms.filter (fun ts : List Ty => !ts.isEmpty)
    tag == "uint8_t" && arms.length ≤ 256 && payloads.length == fields.length &&
      Analysis.Zipped.all payloads fields fits
  | _,_ => false

def empty (reg : C.Resources.Registry) (w : Worker) (symbol : String) (arg : C.Scalar.Place) :=
  (reg.find? symbol).any fun (drop_,_) => drop_.body.isEmpty &&
    ((aggregate? w.vars arg).bind (w.vars[·]?)).bind (·.alias) == some drop_.pointee

/-- A slot and every nominal member must name the same C declaration
    across calls, including local aliases of public records. -/
def linked (reg : C.Resources.Registry) (all : List (Member p texts)) :=
  let canonical := fun (v : C.Views.Variable) => v.alias.map reg.original
  let slots := all.flatMap fun f =>
    (f.proc.decl.slots.zip f.worker.vars).filter (·.2.mode.kind == .aggregate)
  let names := slots.filterMap fun (src,v) => (canonical v).map (src.ty,·)
  slots.all (fun (src,v) =>
    names.lookup src.ty == canonical v &&
      (v.alias.bind reg.types.lookup).any (shape reg names p.records src.ty)) &&
  all.all fun f => f.worker.blocks.all fun (_,b) => match b with
    | .compound (.clean key arg _) => empty reg f.worker key arg
    | _ => true

def declared (defs : List String) (all : List (Member p texts)) :=
  all.all (fun f => C.Views.Loans.declared defs f.worker) &&
    (!all.any (fun f => f.worker.vars.any (·.mode.kind == .aggregate)) ||
      linked (C.Resources.read defs) all)

abbrev forms (rs : List Record) := RecordForms rs ∧ Typed.WordTags rs
instance : Decidable (forms rs) := by unfold forms RecordForms Typed.WordTags; infer_instance

def shapeAt (f : Member p texts) (i : Nat) := Composition.layout p.records (Check.slotAt f.proc.decl i).ty

def field (l : Composition.Layout) := l matches .word | .product _ | .choice _

def payload (l : Composition.Layout) (tag first count : Nat) :=
  match l with
  | .choice ts => ts[tag]?.map List.length = some count ∧ (count = 0 ∨ first = (ts.take tag).flatten.length)
  | _ => False

instance : Decidable (payload l tag first count) := by unfold payload; split <;> infer_instance

abbrev places (w : Worker) (r : C.Scalar.Fields) (i : Nat) (xs : List Nat) :=
  aggregate? w.vars r.base = some i ∧ C.Views.Compound.keys w.vars r = some xs

abbrev fixed (f : Member p texts) (pc : Nat) :=
  (Optimizer.Variants.decisions p.records f.proc)[pc]?.join = some true

def test (f : Member p texts) (pc y n : Nat) : Op → C.Views.Compound → Prop
  | .pack i xs,.move r false =>
    places f.worker r i xs ∧ r.next = C.label y ∧ r.pack ∧ r.tag = none ∧ r.first = 0 ∧
      ∀ j ∈ xs, field (shapeAt f j)
  | .inject i tag xs,.move r true =>
    places f.worker r i xs ∧ r.next = C.label y ∧ r.pack ∧ r.tag = some tag ∧
      payload (shapeAt f i) tag r.first xs.length ∧ ∀ j ∈ xs, field (shapeAt f j)
  | .caseOf i tag xs false,.move r true =>
    places f.worker r i xs ∧ r.next = C.label y ∧ r.pack = false ∧
      payload (shapeAt f i) tag r.first xs.length ∧ tag < 256 ∧
      ((r.tag = some tag ∧ r.miss = some (C.label n)) ∨ (r.tag = none ∧ fixed f pc))
  | .scalar d (.project i ⟨false,path⟩),.move r false =>
    -- Core records the last field first. The C path starts at the root.
    (C.Views.Compound.locate f.worker.vars r.base []).map (fun (j,ks) => (j,r.first::ks.reverse)) = some (i,path) ∧
    C.Views.Compound.keys f.worker.vars r = some [d] ∧ r.next = C.label y ∧ r.pack = false ∧ r.tag = none
  | .scalar d (.copy i),.copy dst src next =>
    field? f.worker.vars dst = some d ∧ field? f.worker.vars src = some i ∧
      next = C.label y ∧ field (shapeAt f i)
  | .scalar d (.tag i false),.copy dst (.field src "tag") next =>
    field? f.worker.vars dst = some d ∧ aggregate? f.worker.vars src = some i ∧
      next = C.label y ∧ (shapeAt f i matches .choice _) ∧ C.Views.word? f.worker.vars dst = some d
  | .drop i,.clean _ arg next => aggregate? f.worker.vars arg = some i ∧ next = C.label y
  | _,_ => False

instance : Decidable (test f pc y n op u) := by unfold test; split <;> infer_instance

end Vive.Core.Native.ViewC.Group.Compound
