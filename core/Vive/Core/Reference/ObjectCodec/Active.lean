-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Memory
import Vive.Core.Reference.ObjectCodec.Typed
import Vive.Core.Typing.Operands
import Vive.Core.Reference.ByteOrigin

namespace Vive.Core.Reference.ObjectCodec
open FrameOccupancy.Composition (Certificate Inputs Failure)
open Interleaving hiding Failure
open ByteOrigin (Spans stride)
variable {p : Checked} {q : CheckedProc} {f : Machine.Frame} {m : Memory} {s : ObjectShape}
local instance : ByteOrigin.Measure := ByteOrigin.Measure.bytes

def encoded : Instr → Bool
  | .step (.object (.read ..)) .. | .step (.object (.write ..)) .. | .step (.object (.project ..)) .. => true
  | _ => false

def types (p : Checked) (q : CheckedProc) := Typing.env p q.decl default

def format (p : Checked) (q : CheckedProc) : Instr → Bool
  | .step (.object (.read _ _ _ s)) .. => aligned s
  | .step (.object (.project d a idx pr)) .. => aligned pr.parent && decide (Typing.Object (types p q) (.project d a idx pr))
  | .step (.object (.write _ _ src s)) .. =>
    aligned s && concrete s && ObjectShape.describes p.records s (Check.slotAt q.decl src).ty
  | _ => true

/-- The input check inspects only the layouts and declared source
    types in the lowered instructions. -/
def formats (p : Checked) := p.procs.all (fun q => q.code.all (format p q))

def checkFormats (p : Checked) : Except Failure (PLift (formats p = true)) := do
  if h : formats p then return ⟨h⟩
  for q in p.procs do
    for pc in [:q.code.size] do
      unless format p q q.code[pc]! do
        throw ⟨q.decl.name, some pc, "object codec has an invalid layout or an unresolved source type"⟩
  throw ⟨"", none, "missing object codec layout"⟩

structure Plan (p : Checked) : Prop where
  views : ByteOrigin.PhysicalPlan p
  layouts : formats p

def certify (p : Checked) : Except Failure (PLift (Plan p)) := do
  let views ← ByteOrigin.certifyPhysical p
  let layouts ← checkFormats p
  return ⟨⟨views.down, layouts.down⟩⟩

structure Current (p : Checked) (f : Machine.Frame) (m : Memory) : Prop where
  backed : Spans p f m
  layout : ∀ {op}, f.proc.code[f.pc]? = some op → format p f.proc op

theorem Plan.current (plan : Plan p) (covered : Spans p f m) : Current p f m := by
  refine ⟨covered, fun {op} ins => ?_⟩
  obtain ⟨i, rfl⟩ := Array.getElem?_eq_some_iff.mp ins
  exact Array.all_eq_true.mp (List.all_eq_true.mp plan.layouts _ covered.registered) _ i

theorem Plan.serial (plan : Plan p) (cert : Certificate src p name hosted) (found : p.findProc? name = some q)
    (typed : Inputs p.records q.decl args) (init : ByteOrigin.Backing p args m (stride p q))
    (packed : (OctetLifetime.store m).Packed) (host : ByteOrigin.Replies p oracle)
    (ran : Provider.Prefix p policy oracle q args m before f ks n final) : Current p f n :=
  plan.current (plan.views.spans cert found typed init packed host ran)

theorem Plan.worker (plan : Plan p) (state : ByteOrigin.Snapshot p q args m task n) (at_ : Hosted.focus path task = some a) :
    Current p a.frame n := plan.current (state.spans at_)

theorem Current.read (here : Current p f m) (site : f.proc.code[f.pc]? = some (.step (.object (.read dst src idx s)) y n))
    (view : readByteView f.slots src = .ok v) (index : readArg f.slots idx = .ok i) :
    runOp policy f.slots m (.object (.read dst src idx s)) = .ok out ↔
      Reading s m v i.toNat f.slots (fun x => f.slots.set! dst (some x)) out :=
  reading (here.layout site)
    (here.backed.region site (.head _) view (beq_iff_eq.mp (here.backed.body.dimensions site rfl))) view index

theorem Current.declared (here : Current p f m) (site : f.proc.code[f.pc]? = some (.step (.object (.project dst src idx pr)) y n)) :
    aligned pr.parent ∧ Typing.Object (types p f.proc) (.project dst src idx pr) := by
  simpa only [format, Bool.and_eq_true, decide_eq_true_eq] using here.layout site

theorem Current.parentRegion (here : Current p f m) (site : f.proc.code[f.pc]? = some (.step (.object (.project dst src idx pr)) y n))
    (view : readByteView f.slots src = .ok v) : valid m (Objects.scale v pr.parent.layout.size) := by
  obtain ⟨both, _⟩ := Bool.and_eq_true_iff.mp (here.backed.body.dimensions site rfl)
  have width : stride p f.proc src = pr.parent.layout.size := beq_iff_eq.mp (Bool.and_eq_true_iff.mp both).1
  exact here.backed.region site (.head _) view width

theorem Current.project (here : Current p f m) (site : f.proc.code[f.pc]? = some (.step (.object (.project dst src idx pr)) y n))
    (view : readByteView f.slots src = .ok v) (index : readArg f.slots idx = .ok i) :
    runOp policy f.slots m (.object (.project dst src idx pr)) = .ok out ↔
      Reading pr.parent m v i.toNat f.slots (fun _ => f.slots.set! dst (some (.byteView (projection pr v i.toNat)))) out :=
  projecting (here.declared site).1 (here.parentRegion site view) view index

section
variable {dst src y n : Nat} {idx : Arg} {v : ByteView} {i : UInt64} {item : Value}
variable (here : Current p f m) (site : f.proc.code[f.pc]? = some (.step (.object (.write dst idx src s)) y n))
variable (view : readByteView f.slots dst = .ok v) (index : readArg f.slots idx = .ok i) (get : liveAt f.slots src = .ok item)
include here site

private theorem Current.formats : aligned s ∧ concrete s ∧ ObjectShape.describes p.records s (Check.slotAt f.proc.decl src).ty := by
  have h := here.layout site
  simpa only [format, Bool.and_eq_true, and_assoc] using h

include view in
theorem Current.occupied : valid m (Objects.scale v s.layout.size) := by
  have check := (Bool.and_eq_true_iff.mp (here.backed.body.dimensions site rfl)).1
  exact here.backed.region site (.tail _ (.head _)) view (beq_iff_eq.mp check)

include get in
theorem Current.source : Writable s item :=
  writable (here.formats site).2.1 (here.formats site).2.2 (here.backed.typed src item (FrameOccupancy.Composition.source_slot get))

include view index get

theorem Current.write : runOp policy f.slots m (.object (.write dst idx src s)) = .ok out ↔
    Writing s m v i.toNat f.slots item out :=
  writing (here.formats site).1 (here.occupied site view) view index get (here.source site get)

/-- Reloading an in-range store applies precisely the logical
    normalization of the original value, irrespective of padding. -/
theorem Current.reload (fit : i.toNat < v.length ∧ v.external) (sent : runOp policy f.slots m (.object (.write dst idx src s)) = .ok out) :
    readObject s out.mem.regions[v.region]! (address s v i.toNat) = normalize s item :=
  ((here.write site view index get).mp sent).reload fit (here.occupied site view).1

/-- Reloading yields the original value exactly when it is
    representable in its declared scalar domains. -/
theorem Current.roundtrip (fit : i.toNat < v.length ∧ v.external) (sent : runOp policy f.slots m (.object (.write dst idx src s)) = .ok out) :
    readObject s out.mem.regions[v.region]! (address s v i.toNat) = some item ↔ Representable s item := by
  rw [here.reload site view index get fit sent]
  exact normalized_iff (here.formats site).1 (here.source site get)

theorem Current.exact (all : every full s) (fit : i.toNat < v.length ∧ v.external)
    (sent : runOp policy f.slots m (.object (.write dst idx src s)) = .ok out) :
    readObject s out.mem.regions[v.region]! (address s v i.toNat) = some item :=
  (here.roundtrip site view index get fit sent).mpr
    (unrestricted all (here.formats site).2.2 (here.backed.typed src item (FrameOccupancy.Composition.source_slot get)))
end

end Vive.Core.Reference.ObjectCodec
