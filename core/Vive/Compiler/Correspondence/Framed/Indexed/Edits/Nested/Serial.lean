-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested.Meaning
import Vive.Compiler.Correspondence.Framed.Publications

/-! Nested resident assignments in the serial provider machine. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference

theorem Body.Properties.serial_nested {f : Machine.Frame} {b : Body s ctx g f.proc} (claims : b.Properties)
    (program : readProgram s f.proc.decl.origin = .ok prog)
    (typed : Indexed.Typed g policy oracle ⟨root,args,mem,state⟩)
    (prefix_ : Provider.Prefix g policy oracle root args mem state f ks current host) :
    b.AtPrefix prefix_ fun p entry visit i =>
      ∀ w ∈ prog.stores.toList, Indexed.Edits.Nested.Composite w → Capture.lookup b.script w.rhsReady = .ok i →
        ∃ a d c, Indexed.Prepared w p f.proc a ∧
          Indexed.Edits.Nested.CheckedPlan w p f.proc a d ∧
          Indexed.Edits.Nested.Performed p policy oracle entry ks visit a d c :=
  b.observe typed prefix_ fun saved now w member composite key => by
    obtain ⟨a,ready,_,_,check,_⟩ := claims.stores prog program w member
    obtain ⟨d,place⟩ := check composite
    cases Except.ok.inj (key.symm.trans ready.2.2.1)
    obtain ⟨c,reply⟩ := place.run ready typed saved now
    exact ⟨a,d,c,ready,place,reply⟩

end Vive.Compiler.Correspondence.Framed

