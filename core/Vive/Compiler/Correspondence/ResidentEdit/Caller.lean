-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Typed

/-! Replace a physical call to a resident adapter by its public
    behavior. Restoring the public prefix reconstructs exactly the
    caller that would resume with the complete private return frame. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core Reference FrameOccupancy

variable {k : Kind} {n : Nat} {f : Machine.Frame} {oracle : Provider.Oracle σ}

theorem Worker.invocation (w : Worker k n p q) (x : Input) (kind : x.owner.kind = k) (valid : x.owner.Well)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts args []) yes no))
    (prep : prepareCall f.slots args [] = .ok (some (x.args n,[])))
    (found : p.findProc? name = some q) (ordinary : q.decl.nativeLeaf = none)
    (cert : Composition.Certificate source p name hosted) (inputs : Composition.Inputs p.records q.decl (x.args n))
    (supply : Provider.Supplies p oracle (Composition.Supply p.records)) :
    Provider.Execution p x.policy oracle f stack x.mem host result mem final ↔
      ∃ reply mid observed, w.behavior x kind valid oracle host reply mid observed ∧
        Provider.Continues p x.policy oracle (Provider.save f args [] yes no) stack reply mid observed result mem final := by
  exact PublicInvocation.invoke (fun _ _ _ => w.correct x kind valid cert found inputs supply) site prep found ordinary

/-- At a reached source caller, the enclosing graph's certificate
    supplies the wrapper's own frame and argument typing. -/
theorem Worker.atCall {entry : String} (w : Worker k n p q) (x : Input) (kind : x.owner.kind = k) (valid : x.owner.Well)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts args []) yes no))
    (prep : prepareCall f.slots args [] = .ok (some (x.args n,[])))
    (found : p.findProc? name = some q) (ordinary : q.decl.nativeLeaf = none)
    (cert : Composition.Certificate source p entry hosted) (resolved : p.findProc? entry = some root)
    (inputs : Composition.Inputs p.records root.decl initial) (supply : Provider.Supplies p oracle (Composition.Supply p.records))
    (at_ : Provider.Current p x.policy (Composition.Supply p.records) root (entrySlots root initial) f stack) :
    Provider.Execution p x.policy oracle f stack x.mem host result mem final ↔
      ∃ reply mid observed, w.behavior x kind valid oracle host reply mid observed ∧
        Provider.Continues p x.policy oracle (Provider.save f args [] yes no) stack reply mid observed result mem final := by
  have local_ : Machine.findProc p name = .ok q := by rw [Machine.findProc,found]
  obtain ⟨child⟩ := cert.forChild resolved inputs at_ site found (by simp [ordinary])
  have supplied_ := cert.called resolved inputs at_ site local_ prep
  exact w.invocation x kind valid site prep found ordinary child supplied_.typed supply

end Vive.Compiler.Correspondence.ResidentEdit

