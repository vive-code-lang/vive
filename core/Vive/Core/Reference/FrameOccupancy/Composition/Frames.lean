-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Contract
import Vive.Core.Reference.FrameOccupancy.Guard
import Vive.Core.Check.Live
import Vive.Core.Check.SlotNames

/-! Frame facts at program points and across ordinary calls. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check

private def Basis.actual (actuals : Facts) : Basis → Option (List Basis)
  | .root i => actuals[i]!.root
  | .payload i => actuals[i]!.payload

def Fact.subst (actuals : Facts) : Fact → Fact
  | .input j _ => actuals[j]!
  | .loan needs shape => Fact.relate (Basis.collect (Basis.actual actuals) needs) shape
  | other => other

/-- Read every substituted origin from the pre-call frame. Apply physical
    return writes in declaration order, even if actual arguments repeat. -/
def resume (a : Facts) (xs : List Nat) (out : Facts) : Facts :=
  let input := gatherArgs a xs
  xs.zipIdx.foldl (fun f (i,j) => f.set! i (out[j]!.subst input)) (clear a xs)

def Fits (records : List Record) (d : Proc) (actuals : Facts) : Prop :=
  actuals.size = d.args.length ∧ ∀ i : Fin d.args.length,
    actuals[i.val]!.present = some d.args[i].live ∧
    (d.args[i].live = true → d.args[i].ty.isByteView = true → actuals[i.val]! = .bytes) ∧
    (d.args[i].live = true → actuals[i.val]!.fits (layout records d.args[i].ty))

private instance (d : Proc) (a : Facts) : Decidable (Fits records d a) := by unfold Fits; infer_instance

def initial (records : List Record) (d : Proc) (s : Live) : Facts :=
  Array.ofFn fun i : Fin s.size => match s[i].present with
    | none => .unknown
    | some false => .vacant
    | some true => if i.val < d.args.length then
        let ty := d.args[i.val]!.ty
        let shape := layout records ty
        match ty with
        | .ref _ | .slice _ => .input i shape
        | .named .. => .loan [.payload i] shape
        | _ => Fact.store shape
      else match d.locals[i.val-d.args.length]!.byteSource with
        | some (.input j) => Fact.store (layout records d.args[j]!.ty)
        | _ => .bytes

/-- Byte-view grants use the separate descriptor and backing rules.
    A product or variant can carry a typed loan. -/
def carries (d : Proc) (s : Slot) (j : Nat) : Bool :=
  (s.ty matches .named ..) && (d.args[j]?.any fun arg => arg.ty matches .ref _ | .slice _)

/-- An initially live unscoped reference is returned unchanged. An exact
    reference result denotes a projection from its declared entry argument. -/
def occupied (records : List Record) (d : Proc) (slot : Slot) (i : Nat) (root : Option Nat) : Fact :=
  if slot.ty matches .ref _ | .slice _ then
    match root with
    | some j => .loan (bases records d j) (layout records slot.ty)
    | none => if slot.live then .input i (layout records slot.ty) else Fact.store (layout records slot.ty)
  else if slot.ty.isByteView then .bytes
  else match root with
    | some j => if carries d slot j && !plain records (layout records slot.ty) then
        .loan (bases records d j) (layout records slot.ty)
      else Fact.store (layout records slot.ty)
    | none => Fact.store (layout records slot.ty)

private def incomingLoan (a : Slot) := a.live && (a.ty matches .ref _ | .slice _)

/-- A borrowed local can name another local. Follow the whole chain to
    an unchanged incoming shared descriptor. A plain value may be
    anchored to the input without storing a projection of it. -/
private def original (records : List Record) (read : Ordinals d) (s : Live) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, i => match s[i]!.origin? with
    | some next =>
      if plain records (layout records (read.val i).ty) then none
      else original records read s fuel next
    | none => do
      let a ← d.args[i]?
      guard (incomingLoan a)
      return i

def observed (records : List Record) (d : Proc) (s : Live)
    (read : Ordinals d := .ofArray d d.slots.toArray rfl) : Facts :=
  let hasRoot := d.args.any incomingLoan
  Array.ofFn fun i : Fin s.size => match s[i].present with
    | none => if s[i] matches .partitioned .. then .vacant else .possible (layout records (read.val i).ty)
    | some false => .vacant
    -- A loan rooted in a temporary retains its shape without claiming
    -- a projection from an immutable entry argument.
    | some true => occupied records d (read.val i) i
        (if hasRoot then s[i].origin?.bind (original records read s s.size) else none)

def result (records : List Record) (d : Proc) (ok : Bool) (i : Nat) (arg : Slot) : Fact :=
  if d.liveOnExit ok arg then occupied records d arg i (arg.exactRoot?.bind fun name => (slotIndex d name).toOption)
  else .vacant

def localOutput (records : List Record) (s : Slot) : Fact :=
  let optional := Fact.possible (layout records s.ty)
  if (s.canForget || s.byteSource.isSome) && Ownership.disposable records optional then optional else .vacant

def outputs (records : List Record) (d : Proc) (ok : Bool) : Facts :=
  Array.ofFn (fun i : Fin d.args.length => result records d ok i d.args[i]) ++
    d.locals.toArray.map (localOutput records)

def Outputs (records : List Record) (d : Proc) (args : Slots) (ok : Bool) (slots : Slots) :=
  Matches records args (outputs records d ok) slots

def Supply (records : List Record) (d : Proc) (args : Slots) (ok : Bool) (slots : Slots) : Prop :=
  Inputs records d args → Outputs records d args ok slots

abbrev Rows := Array (Option Live)
def state (rows : Rows) (i : Nat) : Live := rows[i]?.join.getD #[]
def factsAt (records : List Record) (d : Proc) (rows : Rows) (i : Nat) := observed records d (state rows i)

end Vive.Core.Reference.FrameOccupancy.Composition
