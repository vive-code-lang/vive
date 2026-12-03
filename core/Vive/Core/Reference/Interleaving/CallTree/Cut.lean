-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Exact
import Vive.Core.Reference.Interleaving.CallTree.Selection
import Vive.Core.Reference.Library.Execution

/-! Replay a serial caller up to its selected call boundaries.
    An opaque boundary denotes the actual invocation tree and
    chronological state changes of the selected callee. -/
namespace Vive.Core.Reference.Interleaving.CallTree

open Machine (Frame Continuation)
open ParallelReturn (resumeCaller)
open Scheduler (Activation Task World)
open Vive.Memory (Interleave)
variable {d : Hosted.Driver σ} {o : Observe α}

open Provider (Oracle Execution Invocation)
variable {load : σ → τ} {oracle : Oracle τ}

def serial : Op → Bool
  | .alloc .. | .fromWords .. | .reserve .. | .joinStart | .choice | .bank .. | .protocol .. => false
  | _ => true

theorem Change.serial (act : Change policy decl s m op out) (data : serial op) :
    runOp policy s m op = .ok out := by
  cases act with
  | value raw => exact raw
  | denied bad => cases op <;> contradiction
  | scheduled bad _ => cases bad <;> contradiction

def ResultOf (d : Hosted.Driver σ) (load : σ → τ) (p : Checked) (policy : RunPolicy) (q : CheckedProc)
    (args : Slots) (m : Memory) (h : τ) (out : Effect) (k : τ) :=
  if q.decl.nativeLeaf.isSome then Answered d load q.decl args m h out k else Returned d load p policy q args m h out k

/-- An ordinary call can follow its selected instruction graph or
    use a boundary carrying its invocation and the real world
    transitions from that invocation. -/
def Redirect (d : Hosted.Driver σ) (load : σ → τ) (p : Checked) (policy : RunPolicy) (names : List String)
    (target : Checked) (oracle : Oracle τ) :=
  ∀ {name q}, name ∈ names → Machine.findProc p name = .ok q →
    (Machine.findProc target name = .ok q ∧ q.decl.nativeLeaf = none ∧ body names q serial) ∨
    ∃ callee leaf, Machine.findProc target name = .ok callee ∧ callee.decl.nativeLeaf = some leaf ∧
      ∀ args m h out k, ResultOf d load p policy q args m h out k → oracle leaf args m h out k

theorem Eval.redirect (jump_ : Redirect d load p policy names target oracle) (inside : Position names f serial)
    (tree : Eval all d p policy f xs tag slots) (serial_ : Chain d load policy m h xs n k) :
    Execution target policy oracle f [] m h (.returned tag slots) n k := by
  induction tree generalizing m n h k with
  | ret site =>
    cases serial_
    exact .stop (.ordinary (by simp [Machine.advance,site,pure,Except.pure]))
  | jump site _ ih =>
    exact .next (.ordinary (by simp [Machine.advance,site,pure,Except.pure]))
      (ih ⟨inside.1,of_decide_eq_true (inside.valid site)⟩ serial_)
  | op loc act _ ih =>
    cases serial_ with | operation _ flow =>
    have site := inside.found loc
    obtain ⟨accept,next⟩ := inside.edge site
    exact .next (.ordinary (Library.advance_step site (act.serial (act.accepted accept)))) (ih (next _ _) flow)
  | refused site test _ ih =>
    exact .next (.ordinary (by simp [Machine.advance,site,test,bind,Except.bind,pure,Except.pure]))
      (ih ((inside.edge site).2 false _) serial_)
  | call site prepared found plain ran tail child rest =>
    rename_i name ts args ws y no actual parents callee log tag res more ok slots f
    obtain ⟨accept,next_⟩ := inside.edge site
    obtain ⟨mem,before,one,two⟩ := serial_.split
    have after := rest (next_ _ _) two
    rcases jump_ (List.contains_iff_mem.mp accept) found with ⟨target_,ordinary,check⟩ | ⟨callee_,leaf,target_,native,cut⟩
    · refine (Execution.invoked site prepared target_).mpr ⟨.returned tag res,mem,before,?_,after⟩
      rw [Invocation,ordinary]
      exact child ⟨check,of_decide_eq_true (Bool.and_eq_true_iff.mp check).1⟩ one
    · refine (Execution.invoked site prepared target_).mpr ⟨.returned tag res,mem,before,?_,after⟩
      rw [Invocation,native]
      refine ⟨⟨tag,res,mem⟩,cut _ _ _ _ _ ?_,rfl,rfl⟩
      simp only [ResultOf,Option.isNone_iff_eq_none.mp plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      exact ⟨log,ran,one⟩
  | foreign site prep found raw call_ tail ih =>
    cases serial_ with | answer sent flow =>
    obtain ⟨accept,next⟩ := inside.edge site
    rcases jump_ (List.contains_iff_mem.mp accept) found with ⟨_,bad,_⟩|⟨q,leaf,target_,native,cut⟩
    · cases bad.symm.trans raw
    · have use_ := cut _ _ _ _ _ (by simpa [ResultOf,raw] using sent)
      exact .next (.foreign (.dispatch site prep target_ native use_)) (ih (next _ _) flow)
  | fork site _ _ _ _ _ _ _ _ _ =>
    obtain ⟨_,_,here⟩ := fork_at site
    cases (inside.edge here).1

end Vive.Core.Reference.Interleaving.CallTree
