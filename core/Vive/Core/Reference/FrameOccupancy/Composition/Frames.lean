-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Contract
import Vive.Core.Reference.FrameOccupancy.Guard
import Vive.Core.Check.Live
import Vive.Core.Check.SlotNames
import Vive.Core.IR.ExitMasks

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
  Analysis.Indexed.foldl xs (clear a xs) fun f j i => f.set! i (out[j]!.subst input)

def Fits (records : List Record) (d : Proc) (actuals : Facts) : Prop :=
  actuals.size = d.args.length ∧ ∀ i : Fin d.args.length,
    actuals[i.val]!.present = some d.args[i].live ∧
    (d.args[i].live = true → d.args[i].ty.isByteView = true → actuals[i.val]! = .bytes) ∧
    (d.args[i].live = true → actuals[i.val]!.fits (layout records d.args[i].ty))

private instance (d : Proc) (a : Facts) : Decidable (Fits records d a) := by
  let slots := d.args.toArray
  have atSlot (i : Fin d.args.length) : d.args[i] = slots[i.val]! := by simp [slots]
  unfold Fits
  simp only [atSlot]
  rw [show d.args.length = slots.size by simp [slots]]
  infer_instance

def initial (records : List Record) (d : Proc) (s : Live) : Facts :=
  let args := d.args.toArray
  let locals := d.locals.toArray
  s.mapIdx fun i held => match held.present with
    | none => .unknown
    | some false => .vacant
    | some true => if i < args.size then
        let ty := args[i]!.ty
        let shape := layout records ty
        match ty with
        | .ref _ | .slice _ => .input i shape
        | .named .. => .loan [.payload i] shape
        | _ => Fact.store shape
      else match locals[i-args.size]!.byteSource with
        | some (.input j) => Fact.store (layout records args[j]!.ty)
        | _ => .bytes

/-- Byte-view grants use the separate descriptor and backing rules.
    A product or variant can carry a typed loan. -/
def carries (d : Proc) (s : Slot) (j : Nat) : Bool :=
  (s.ty matches .named ..) && (d.args[j]?.any fun arg => arg.ty matches .ref _ | .slice _)

/-- An initially live unscoped reference is returned unchanged. An exact
    reference result denotes a projection from its declared entry argument. -/
def occupied (records : List Record) (d : Proc) (slot : Slot) (i : Nat) (root : Option Nat) : Fact :=
  let shape := layout records slot.ty
  let shared := slot.ty matches .ref _ | .slice _
  match root with
  | none => if shared && slot.live then .input i shape else Fact.store shape
  | some j =>
    if shared || (carries d slot j && !plain records shape) then .loan (bases records d j) shape
    else Fact.store shape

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

@[inline] def observedWith (records : List Record) (d : Proc) (read : Ordinals d)
    (full : Nat → Option Nat → Fact) (hasRoot : Bool) (s : Live) : Facts :=
  s.mapIdx fun i held => match held.present with
    | none => if held matches .partitioned .. then .vacant else .possible (layout records (read.val i).ty)
    | some false => .vacant
    -- A loan rooted in a temporary retains its shape without claiming
    -- a projection from an immutable entry argument.
    | some true => full i
        (if hasRoot then held.origin?.bind (original records read s s.size) else none)

def observed (records : List Record) (d : Proc) (s : Live)
    (read : Ordinals d := .ofArray d d.slots.toArray rfl) : Facts :=
  observedWith records d read (fun i => occupied records d (read.val i) i) (d.args.any incomingLoan) s

def result (records : List Record) (d : Proc) (i : Nat) (arg : Slot) (live : Bool) : Fact :=
  if live then occupied records d arg i (arg.exactRoot?.bind fun name => (slotIndex d name).toOption)
  else .vacant

def localOutput (records : List Record) (s : Slot) : Fact :=
  let optional := Fact.possible (layout records s.ty)
  if (s.canForget || s.byteSource.isSome) && Ownership.disposable records optional then optional else .vacant

def outputs (records : List Record) (d : Proc) (ok : Bool) : Facts :=
  let args := d.args.toArray
  d.withExitMask ok args.size fun kept =>
    args.mapIdx (fun i arg => result records d i arg (kept arg.name)) ++
      d.locals.toArray.map (localOutput records)

def Outputs (records : List Record) (d : Proc) (args : Slots) (ok : Bool) (slots : Slots) :=
  Matches records args (outputs records d ok) slots

def Supply (records : List Record) (d : Proc) (args : Slots) (ok : Bool) (slots : Slots) : Prop :=
  Inputs records d args → Outputs records d args ok slots

abbrev Rows := Array (Option Live)
def state (rows : Rows) (i : Nat) : Live := rows[i]?.join.getD #[]
def factsAt (records : List Record) (d : Proc) (rows : Rows) (i : Nat) := observed records d (state rows i)

@[inline] private def memo (n : Nat) (read : Nat → α) : { cached : Nat → α // cached = read } :=
  let table := Array.ofFn fun i : Fin n => Thunk.mk fun _ => read i
  ⟨fun i => if h : i < table.size then table[i].get else read i, by
    funext i
    split <;> simp [table,Thunk.get]⟩

/-- Reuse the facts about occupied slots unless a loan has a specific
    incoming root. Sequential scans can discard each row after use. -/
@[inline] def indexedFacts (records : List Record) (d : Proc) (rows : Rows) (read : Ordinals d) :
    { facts : Nat → Facts // facts = factsAt records d rows } :=
  let hasRoot := d.args.any incomingLoan
  let full i := occupied records d (read.val i) i
  let live := memo d.slotCount fun i => full i none
  let cached (i : Nat) (root : Option Nat) := if root.isNone then live.val i else full i root
  have same : cached = full := by
    funext i root
    cases root <;> simp [cached,live.property]
  ⟨fun i => observedWith records d read cached hasRoot (state rows i), by
    funext i
    simp [same,full,factsAt,observed,hasRoot,Ordinals.eq_direct]⟩

/-- A successor can have many incoming edges. Build its frame once. -/
def snapshot (records : List Record) (d : Proc) (rows : Rows) (read : Ordinals d) :
    { facts : Nat → Facts // facts = factsAt records d rows } :=
  let atPC := indexedFacts records d rows read
  let table := memo rows.size atPC.val
  ⟨table.val,table.property.trans atPC.property⟩

end Vive.Core.Reference.FrameOccupancy.Composition
