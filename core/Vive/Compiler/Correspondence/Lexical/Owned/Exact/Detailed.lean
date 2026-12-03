-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Details

/-!
# Constructing the physical response tree

The tree preserves each nested worker and every intermediate state.
Its projection to direct replies is the raw caller history.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

namespace Detailed
variable {g : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ} {pc : Nat} {q : CheckedProc}

theorem history (run : Detailed g policy oracle q pc s m h ok out n k tree) :
    History g policy oracle q pc s m h tree.replies ok out n k := by
  obtain ⟨_,body,detail⟩ := run
  rw [detail.replies]
  exact body

theorem ret (fetch : q.code[pc]? = some (.ret ok)) : Detailed g policy oracle q pc s m h ok s m h .done :=
  ⟨_,_,.ret fetch⟩

theorem jump (fetch : q.code[pc]? = some (.jump dst)) (tail : Detailed g policy oracle q dst s m h ok out n k tree) :
    Detailed g policy oracle q pc s m h ok out n k tree := by
  obtain ⟨_,_,path⟩ := tail
  exact ⟨_,_,.jump fetch path⟩

theorem operation (fetch : q.code[pc]? = some (.step op y z)) (ran : runOp policy s m op = .ok e)
    (tail : Detailed g policy oracle q (if e.ok then y else z) e.slots e.mem h ok out n k tree) :
    Detailed g policy oracle q pc s m h ok out n k (.primitives (effects q op s e) e.mem h tree) := by
  obtain ⟨_,_,path⟩ := tail
  exact ⟨_,_,.op fetch ran path⟩

theorem invoke (fetch : q.code[pc]? = some (.step (.call name ts args ws) y z))
    (prep : prepareCall s args ws = .ok (some (actual,parents))) (found : Machine.findProc g name = .ok sub)
    (local_ : sub.decl.nativeLeaf.isSome = false)
    (child : Detailed g policy oracle sub 0 (entrySlots sub actual) m h bit response middle state body)
    (tail : Detailed g policy oracle q (if bit then y else z) (restoreArgs (moveArgs s args) args (restoreParents parents response))
      middle state ok out n k tree) :
    Detailed g policy oracle q pc s m h ok out n k (.response (answer name actual bit response) body middle state tree) := by
  obtain ⟨_,_,a⟩ := child
  obtain ⟨_,_,b⟩ := tail
  exact ⟨_,_,.call fetch prep found local_ a b⟩

theorem native (fetch : q.code[pc]? = some (.step (.call name ts args ws) y z))
    (prep : prepareCall s args ws = .ok (some (actual,parents))) (found : Machine.findProc g name = .ok sub)
    (leaf : sub.decl.nativeLeaf = some f) (reply : oracle f actual m h e state)
    (tail : Detailed g policy oracle q (if e.ok then y else z) (restoreArgs (moveArgs s args) args (restoreParents parents e.slots))
      e.mem state ok out n k tree) :
    Detailed g policy oracle q pc s m h ok out n k (.response (answer name actual e.ok e.slots) .external e.mem state tree) := by
  obtain ⟨_,_,path⟩ := tail
  exact ⟨_,_,.native fetch prep found leaf reply path⟩

end Detailed

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
