-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Tree

/-!
# The call tree of a physical invocation

This relation follows the caller instructions and the same local
calls or native replies as a recorded physical history. The tree
keeps each worker reply at its current state and recursively records
local invocations. Its direct replies recover that history.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

variable {g : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ}

inductive Details {g : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ} :
    ∀ {q pc s m h trace point n k}, Observes g policy oracle q pc s m h trace point n k → Tree σ → Prop where
  | ret (site) : Details (.ret site) .done
  | jump (site) (later : Details tail tree) : Details (.jump site tail) tree
  | op {q : CheckedProc} {pc : Nat} (site : q.code[pc]? = some (.step op y n)) (ran : runOp policy s m op = .ok e)
      {tail : Observes g policy oracle q (if e.ok then y else n) e.slots e.mem h calls point later state}
      (more : Details tail tree) : Details (.op site ran tail) (.primitives (effects q op s e) e.mem h tree)
  | denied (site) (pre) (later : Details tail tree) : Details (.denied site pre tail) tree
  | call {q : CheckedProc} {pc : Nat} (site : q.code[pc]? = some (.step (.call name types args ws) y z)) (pre) (target) (local_)
      {child : History g policy oracle worker 0 (entrySlots worker actual) m h nested ok out after_ state}
      {tail : Observes g policy oracle q (if ok then y else z) (restoreArgs (moveArgs s args) args (restoreParents parents out))
        after_ state calls point n k}
      (first : Details child body) (later : Details tail tree) :
      Details (.call site pre target local_ child tail) (.response (answer name actual ok out) body after_ state tree)
  | native {q : CheckedProc} {pc : Nat} (site : q.code[pc]? = some (.step (.call name types args ws) y z)) (pre) (target) (leaf)
      (reply : oracle external_ actual m h out state)
      {tail : Observes g policy oracle q (if out.ok then y else z) (restoreArgs (moveArgs s args) args (restoreParents parents out.slots))
        out.mem state calls point n k}
      (later : Details tail tree) :
      Details (.native site pre target leaf reply tail) (.response (answer name actual out.ok out.slots) .external out.mem state tree)

theorem Details.observation {seen : Observes g policy oracle q pc s m h calls point n k} (_d : Details seen tree) :
    Observes g policy oracle q pc s m h calls point n k := seen

theorem Details.replies {seen : Observes g policy oracle q pc s m h calls point n k} (detail : Details seen tree) :
    tree.replies = calls := by
  induction detail with
  | ret => rfl
  | jump _ _ ih | denied _ _ _ ih => exact ih
  | op _ _ _ ih => rw [Tree.replies_primitives,ih]
  | call _ _ _ _ _ _ _ ih | native _ _ _ _ _ _ ih => exact congrArg (List.cons _) ih

private theorem returned {q : CheckedProc} (seen : Observes g policy oracle q pc s m h trace point n k)
    (done : point = .returned ok out) : ∃ tree, Details seen tree := by
  induction seen generalizing ok out with
  | request | item | text | release => contradiction
  | ret site => exact ⟨_,.ret site⟩
  | jump site _ ih =>
    obtain ⟨_,later⟩ := ih done
    exact ⟨_,.jump site later⟩
  | op site ran _ ih =>
    obtain ⟨_,later⟩ := ih done
    exact ⟨_,.op site ran later⟩
  | denied site pre _ ih =>
    obtain ⟨_,later⟩ := ih done
    exact ⟨_,.denied site pre later⟩
  | call site pre hit local_ _ _ child more =>
    obtain ⟨_,first⟩ := child rfl
    obtain ⟨_,later⟩ := more done
    exact ⟨_,.call site pre hit local_ first later⟩
  | native site pre hit leaf reply _ ih =>
    obtain ⟨_,later⟩ := ih done
    exact ⟨_,.native site pre hit leaf reply later⟩

theorem recorded (seen : History g policy oracle q pc s m h trace ok out n k) : ∃ tree, Details seen tree := returned seen rfl

def Detailed (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (q : CheckedProc) (pc : Nat) (s : Slots)
    (m : Memory) (h : σ) (ok : Bool) (out : Slots) (n : Memory) (k : σ) (tree : Tree σ) :=
  ∃ calls, ∃ seen : History g policy oracle q pc s m h calls ok out n k, Details seen tree

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
