-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Parents.Reply

/-! Each reached marked lookup in the retained source consumes its
    original enclosing value. The property holds on all prefixes of
    the serial provider machine, including inside nested workers. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Frame.Order.Serial (Entry Stack Visit Joint)

namespace Indexed.Parents

def Watching (pool : List Producer) (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (ks : List Machine.Continuation) (v : Visit σ) (i : Nat) (x : Cells.Query) :=
  ∃ l, Cells.Prepared x p worker.proc l ∧
    (x.snapshot → l.index.first ≤ i → i ≤ l.pc →
      ∃ raw, liveAt v.slots l.src = .ok raw ∧ Earlier pool p policy oracle worker x.owner l.index.first l.src v raw) ∧
    (Capture.lookup p.script x.coordinate.ready = .ok i → ∃ a, Lookup pool p policy oracle worker ks v x l a)

structure Observations (prog : Framed.Program) (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (ks : List Machine.Continuation) (v : Visit σ) (i : Nat) : Prop where
  cells : ∀ x ∈ prog.lookups.toList, Watching (producers prog) p policy oracle worker ks v i x
  fields : ∀ x ∈ prog.fieldReads.toList, Capture.lookup p.script x.ready = .ok i →
    ∃ f run item, Published (producers prog) p policy oracle worker ks v x f run item

theorem CheckedInputs.observations {σ : Type} {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}
    {root worker : Entry σ} {v : Visit σ} (ok : CheckedInputs prog p worker.proc)
    (lookup : ∀ x ∈ prog.lookups.toList, x.Valid p worker.proc)
    (types : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks)
    (now : v.here p policy oracle worker i) : Observations prog p policy oracle worker ks v i := by
  constructor
  · intro x member
    have valid := lookup x member
    obtain ⟨l,prepared,_⟩ := lookup x member
    have parent := ok.cell member prepared
    refine ⟨l,prepared,fun needed => parent.during needed types saved now,?_⟩
    intro key
    obtain ⟨other,k,read⟩ := valid.read types saved now now.reached key
    cases prepared.unique k
    exact parent.lookup types saved read
  · intro x member key
    exact (ok.field member).read (by simpa [producers] using member) types saved now key

end Indexed.Parents

theorem Body.Properties.serial_enclosing {f : Machine.Frame} {b : Body s ctx g f.proc} (claims : b.Properties)
    (program : readProgram s f.proc.decl.origin = .ok prog)
    (typed : Indexed.Typed g policy oracle ⟨root,args,mem,state⟩)
    (prefix_ : Provider.Prefix g policy oracle root args mem state f ks current host) :
    ∃ i entry before issued events,
      Stack g policy oracle ⟨root,args,mem,state⟩ ⟨f.proc,entry,before,issued⟩ ks ∧
      Joint (Frame.Expansion.source b) policy oracle ⟨f.proc,entry,before,issued⟩ i f.pc f.slots events current host ∧
      Indexed.Parents.Observations prog (Frame.Expansion.source b) policy oracle
        ⟨f.proc,entry,before,issued⟩ ks ⟨f.pc,f.slots,events,current,host⟩ i := by
  have width := (typed _ _ _ _ prefix_).width
  obtain ⟨entry,before,issued,events,i,saved,now⟩ := b.ordered.joint_prefix width prefix_
  exact ⟨i,entry,before,issued,events,saved,now,(claims.enclosing prog program).observations (claims.lookup prog program) typed saved now⟩

end Vive.Compiler.Correspondence.Framed
