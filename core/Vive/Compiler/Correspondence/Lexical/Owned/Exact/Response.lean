-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Backward

/-!
# Reconstructing a provider reply

A retained lexical helper supplies its checked execution and public
tree. An opaque provider supplies an actual local invocation or a
native response. Resumption uses that reply and its intermediate
memory and host state.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

variable {g : Checked} {ctx : Session g σ} {prog : Program}

def RealizedTree (prog : Program) (name : String) (ctx : Session g σ) (q : CheckedProc) (pc : Nat) (s : Slots)
    (m : Memory) (h : σ) (ok : Bool) (out : Slots) (n : Memory) (k : σ) (tree : Tree σ) :=
  ∃ raw body, Detailed g ctx.policy ctx.oracle q pc s m h ok raw n k body ∧
    prog.publicSlots name raw = out ∧ prog.visibleTree body = tree

inductive Response (ctx : Session g σ) (name : String) (args : Slots) (m : Memory) (h : σ) :
    Bool → Slots → Memory → σ → Tree σ → Prop where
  | worker (found : Machine.findProc g name = .ok target) (local_ : target.decl.nativeLeaf.isSome = false)
      (run : Detailed g ctx.policy ctx.oracle target 0 (entrySlots target args) m h ok out n k tree) :
      Response ctx name args m h ok out n k tree
  | native (found : Machine.findProc g name = .ok target) (leaf : target.decl.nativeLeaf = some f)
      (reply : ctx.oracle f args m h response state) : Response ctx name args m h response.ok response.slots response.mem state .external

theorem Response.resumed (r : Response ctx name actual m h bit raw n k tree)
    (past : Running ctx q args pc s m h prior) (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (prep : prepareCall s xs ws = .ok (some (actual,parents))) :
    Running ctx q args (if bit then y else z) (restoreArgs (moveArgs s xs) xs (restoreParents parents raw)) n k
      (prior ++ [answer name actual bit raw]) := by
  cases r with
  | worker found local_ child => exact past.call fetch prep found local_ child.history
  | native found leaf replied => exact past.native fetch prep found leaf replied

theorem Response.follow {pc : Nat} {q : CheckedProc} (r : Response ctx name actual m h bit raw n k tree)
    (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (prep : prepareCall s xs ws = .ok (some (actual,parents)))
    (later : Detailed g ctx.policy ctx.oracle q (if bit then y else z) (restoreArgs (moveArgs s xs) xs (restoreParents parents raw))
      n k ok out a b tail) :
    Detailed g ctx.policy ctx.oracle q pc s m h ok out a b (.response (answer name actual bit raw) tree n k tail) := by
  cases r with
  | worker found local_ child => exact Detailed.invoke fetch prep found local_ child later
  | native found leaf replied => exact Detailed.native fetch prep found leaf replied later

theorem Records.outside (source : prog.definition name = none) {run : Runs prog supplied name args prior m h ok out n k}
    (info : Records run tree) : supplied name args m h ok out n k ∧ tree = .external := by
  cases info with
  | external _ h => exact ⟨h,rfl⟩
  | done signal | call signal _ _ | release signal _ | text signal _ _ | item signal _ _ =>
    simp [Program.Next,Program.plan,Program.scripts,source] at signal

theorem Family.suppliesTree (family : Family prog g) (found : Machine.findProc g name = .ok q)
    {run : Evaluation prog ctx name args [] m h ok out n k} (info : Records run tree)
    (child : Member prog g name q → RealizedTree prog name ctx q 0 (entrySlots q args) m h ok out n k tree) :
    ∃ raw body, Response ctx name args m h ok raw n k body ∧ prog.publicSlots name raw = out ∧ prog.nested name body = tree := by
  cases self : prog.definition name with
  | none =>
    obtain ⟨⟨raw,step,eq⟩,rfl⟩ := info.outside self
    cases step with
    | native hit leaf reply => exact ⟨_,_,.native hit leaf reply,eq,by simp⟩
    | worker hit local_ run =>
      obtain ⟨_,seen⟩ := History.ofExecution run
      obtain ⟨body,details⟩ := recorded seen
      exact ⟨_,body,.worker hit local_ ⟨_,_,details⟩,eq,by simp [Program.nested,self]⟩
  | some decl =>
    obtain ⟨member⟩ := family.local_ found (by simp [self])
    obtain ⟨_,_,seen,eq,nested⟩ := child member
    exact ⟨_,_,.worker found member.internal seen,eq,by simpa [Program.nested,self] using nested⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
