-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.History
import Vive.Core.Reference.Provider.Prefix

/-! Place a worker history inside the actual caller stack. Its final
prefix stops at the return instruction before popping the frame. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned
open Core Reference Reference.Machine Provider

private theorem reaching (run : Marked.Observes p policy oracle q pc s m h calls point n k)
    (reached : Prefix p policy oracle root args mem state ⟨q,pc,s⟩ stack m h)
    (complete : point = .returned ok slots) :
    ∃ j, q.code[j]? = some (.ret ok) ∧ Prefix p policy oracle root args mem state ⟨q,j,slots⟩ stack n k := by
  induction run generalizing stack ok slots with
  | request | release | text | item => contradiction
  | ret fetch => cases complete; exact ⟨_,fetch,reached⟩
  | jump fetch _ ih =>
    exact ih (reached.next (.ordinary (by simp [advance,fetch,pure,Except.pure]))) complete
  | op fetch ran _ ih =>
    exact ih (reached.next (.ordinary (Marked.stepOp fetch ran))) complete
  | denied fetch denied _ ih =>
    exact ih (reached.next (.ordinary (by simp [advance,fetch,denied,bind,Except.bind,pure,Except.pure]))) complete
  | native fetch pre target leaf reply _ ih =>
    exact ih (reached.next (.foreign (.dispatch fetch pre target leaf reply))) complete
  | call fetch pre target local_ _ _ child tail =>
    have arrived := reached.next (.ordinary (Marked.stepCall fetch pre target local_))
    obtain ⟨_,ret,last⟩ := child arrived rfl
    exact tail (last.next (.ordinary (by simp [advance,ret,Marked.History.resumeFrame,pure,Except.pure]))) complete

theorem resumed (body : Marked.History p policy oracle q pc s m h calls ok out n k)
    (reached : Prefix p policy oracle root args mem state ⟨q,pc,s⟩ (c :: stack) m h) :
    Prefix p policy oracle root args mem state (Marked.History.resumeFrame c ok out) stack n k := by
  obtain ⟨_,ret,last⟩ := reaching body reached rfl
  exact last.next (.ordinary (by simp [advance,ret,Marked.History.resumeFrame,pure,Except.pure]))

end Vive.Compiler.Correspondence.Lexical.Owned

