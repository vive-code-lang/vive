-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested.Meaning
import Vive.Compiler.Correspondence.Framed.Publications

/-! Nested resident assignments in the serial provider machine. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Frame.Order.Serial (Stack Visit Joint)

theorem Body.Properties.serial_nested {f : Machine.Frame} {b : Body s ctx g f.proc} (claims : b.Properties)
    (program : readProgram s f.proc.decl.origin = .ok prog)
    (typed : Indexed.Typed g policy oracle ⟨root,args,mem,state⟩)
    (prefix_ : Provider.Prefix g policy oracle root args mem state f ks current host) :
    ∃ i entry before issued events,
      Stack g policy oracle ⟨root,args,mem,state⟩ ⟨f.proc,entry,before,issued⟩ ks ∧
      Joint (Frame.Expansion.source b) policy oracle ⟨f.proc,entry,before,issued⟩ i f.pc f.slots events current host ∧
      ∀ w ∈ prog.stores.toList, Indexed.Edits.Nested.Composite w → Capture.lookup b.script w.rhsReady = .ok i →
        ∃ a d c, Indexed.Prepared w (Frame.Expansion.source b) f.proc a ∧
          Indexed.Edits.Nested.CheckedPlan w (Frame.Expansion.source b) f.proc a d ∧
          Indexed.Edits.Nested.Performed (Frame.Expansion.source b) policy oracle ⟨f.proc,entry,before,issued⟩ ks
            ⟨f.pc,f.slots,events,current,host⟩ a d c := by
  have width := (typed _ _ _ _ prefix_).width
  obtain ⟨entry,before,issued,events,i,saved,now⟩ := b.ordered.joint_prefix width prefix_
  refine ⟨i,entry,before,issued,events,saved,now,?_⟩
  intro w member composite key
  obtain ⟨a,ready,_,_,check,_⟩ := claims.stores prog program w member
  obtain ⟨d,place⟩ := check composite
  cases Except.ok.inj (key.symm.trans ready.2.2.1)
  let at_ := Visit.mk f.pc f.slots events current host
  obtain ⟨c,reply⟩ := place.run (v:=at_) ready typed saved now
  exact ⟨a,d,c,ready,place,reply⟩

end Vive.Compiler.Correspondence.Framed

