-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Bridge.Arms
import Vive.Core.Reference.Interleaving.Instructions
import Vive.Core.Reference.Interleaving.Layouts

/-! Recognize serial calls whose only shared effects are byte reads
    and writes. Existing formals keep their descriptors. New windows
    and returned descriptors can only narrow the supplied authority. -/
namespace Vive.Core.Reference.Locality
open Interleaving FrameOccupancy.Composition

def access (q : CheckedProc) (i : Nat) (write : Bool) : Bool :=
  q.decl.slots[i]?.any fun x => x.ty.isByteView && (!write || x.ty.isExclusiveView)

def forwards (q child : CheckedProc) (xs : List Nat) :=
  Analysis.Indexed.all child.decl.slots (fun j slot => !slot.ty.isByteView ||
    xs[j]?.all (fun i => access q i slot.ty.isExclusiveView))

def accepts (p : Checked) (q : CheckedProc) (i : Nat) (slot : Slot) (ins : Instr) : Bool :=
  match ins with
  | .step (.openWindow w) .. => i != w.dst || access q w.source slot.ty.isExclusiveView
  | .step (.object (.reborrow d a)) .. => i != d || access q a slot.ty.isExclusiveView
  | .step (.endLoans ..) .. | .step (.drop ..) .. | .step (.clear ..) .. => true
  | .step (.call name _ xs _) .. => Schedule.preserves p q.decl i ins || (p.findProc? name).any
      (fun c => Analysis.Indexed.all xs fun j dest => dest != i || access c j slot.ty.isExclusiveView)
  | _ => Schedule.preserves p q.decl i ins

def inert : Layout → Bool
  | .word | .octet | .fp _ | .bytes | .text | .span | .reference _ | .slice _ => true
  | _ => false

theorem unused (shape : Shaped records ty value) (kind : inert ty) : release value m = m := by
  cases shape <;> first | contradiction | rw [release.eq_def]

def discardable (records : List Record) : Layout → Bool
  | .choice tags => tags.all (fun ts => ts.all (fun t => inert (layout records t)))
  | .product ts => ts.all (fun t => inert (layout records t))
  | k => inert k

def allowed (p : Checked) (q : CheckedProc) : Op → Bool
  | .call name _ args windows => windows.all (fun w => w.stride ≤ 1) && (p.findProc? name).any fun c => forwards q c args
  | .byteLoad _ src .. => access q src false
  | .byteStore dst .. => access q dst true
  | .equalViews _ a b => access q a false && access q b false
  | .drop i => discardable p.records (layout p.records (Check.slotAt q.decl i).ty)
  | .joinStart | .object (.reborrow ..) => true
  | op => Bridge.Arms.plain op

def instruction (p : Checked) (q : CheckedProc) : Instr → Bool
  | .step op .. => allowed p q op
  | _ => true

def supports (p : Checked) := p.procs.all fun q =>
  q.decl.locals.all (·.byteSource.isNone) && q.code.all (instruction p q) &&
  Analysis.Indexed.all q.decl.args (fun i s => !Schedule.incoming s || q.code.all (Schedule.preserves p q.decl i)) &&
  Analysis.Indexed.all q.decl.slots (fun i s => !s.ty.isByteView || q.code.all (accepts p q i s))

end Vive.Core.Reference.Locality
