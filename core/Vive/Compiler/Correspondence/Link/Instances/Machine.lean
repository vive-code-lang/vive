-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link.Instances.Graph

/-! The serial machine ignores type arguments at a resolved call.
Matching its actual callees, entry cells, windows and continuation
targets permits the two runs to advance in lockstep. -/
namespace Vive.Compiler.Correspondence.Link.Instances
open Core Reference Reference.Machine

inductive Active (keys : List Pair) : Frame → Frame → Prop where
  | here (h : Related keys a b) : Active keys ⟨a,pc,s⟩ ⟨b,pc,s⟩

inductive Stack (keys : List Pair) : List Continuation → List Continuation → Prop where
  | nil : Stack keys [] []
  | cons (head : Active keys a b) (tail : Stack keys xs ys) :
    Stack keys (⟨a,args,vs,yes,no⟩::xs) (⟨b,args,vs,yes,no⟩::ys)

inductive Effect (p : Checked) (keys : List Pair) : Result Next → Result Next → Prop where
  | error (eq : Fixed p keys → msg = other) : Effect p keys (.error msg) (.error other)
  | done : Effect p keys (.ok (.stop out m)) (.ok (.stop out m))
  | next (head : Active keys a b) (tail : Stack keys xs ys) : Effect p keys (.ok (.next a xs m)) (.ok (.next b ys m))

private theorem Stack.release (h : Stack keys ks ls) (m : Memory) : Machine.unwindStack ks m = Machine.unwindStack ls m := by
  induction h generalizing m with
  | nil => rfl
  | cons cur _ ih =>
    cases cur with
    | here same =>
      simp only [Machine.unwindStack,List.foldl_cons,Continuation.unwinding,Machine.Frame.unwinding]
      rw [CheckedProc.samePriority same.body.2.2.2.2.2]
      exact ih _

theorem Active.enter (h : Related keys a b) (args : Slots) : Active keys (frame a args) (frame b args) := by
  simp only [frame,h.body.entries]
  exact .here h

private theorem plain (h : Related keys a b) (stk : Stack keys ks ls)
    (first : a.code[pc]? = some (.step op yes no)) (second : b.code[pc]? = some (.step op yes no))
    (local_ : Link.target (.step op yes no) = none) :
    Effect p keys (advance p policy ⟨a,pc,s⟩ ks m) (advance q policy ⟨b,pc,s⟩ ls m) := by
  have same : Effect p keys
      (do let e ← runOp policy s m op; return .next ⟨a,if e.ok then yes else no,e.slots⟩ ks e.mem)
      (do let e ← runOp policy s m op; return .next ⟨b,if e.ok then yes else no,e.slots⟩ ls e.mem) := by
    cases runOp policy s m op
    · exact .error (fun _ => rfl)
    · exact .next (.here h) stk
  cases op <;> first | contradiction | simpa only [advance,first,second] using same

theorem Valid.advance (v : Valid p q keys) (cur : Active keys x y) (stk : Stack keys ks ls) :
    Effect p keys (Machine.advance p policy x ks mem) (Machine.advance q policy y ls mem) := by
  cases cur with
  | @here a b pc slots h =>
    cases h.body.point pc with
    | same eq noncall location =>
      cases first : a.code[pc]? with
      | none => simp only [Machine.advance,←eq,first]; exact .error (fun _ => rfl)
      | some i =>
        have second := eq.symm.trans first
        cases i with
        | ret yes =>
          simp only [Machine.advance,first,second]
          cases stk with
          | nil => exact .done
          | cons active rest => cases active with | here head => exact .next (.here head) rest
        | jump dst =>
          simp only [Machine.advance,first,second]
          exact .next (.here h) stk
        | fault =>
          simp only [Machine.advance,first,second]
          change Effect p keys (.ok (.stop (.fault (diagnostic a pc)) (Machine.unwindStack ks _)))
            (.ok (.stop (.fault (diagnostic b pc)) (Machine.unwindStack ls _)))
          rw [stk.release,location first]
          simp only [Machine.Frame.unwinding,CheckedProc.samePriority h.body.2.2.2.2.2]
          exact .done
        | step op y z => exact plain h stk first second (by rw [first] at noncall; exact noncall)
    | @invoke left ts args windows yes no right ts' first second called =>
      obtain ⟨c,d,source,target,child⟩ := v _ (h.callees _ called)
      change p.findProc? left = some c at source
      change q.findProc? right = some d at target
      have ca : findProc p left = .ok c := by simp only [findProc,source]
      have cb : findProc q right = .ok d := by simp only [findProc,target]
      have leaf := child.body.1
      simp only [Machine.advance,first,second,ca,cb]
      cases prepareCall slots args windows with
      | error => exact .error (fun _ => rfl)
      | ok prepared =>
        cases prepared with
        | none => exact .next (.here h) stk
        | some pair =>
          obtain ⟨actual,parents⟩ := pair
          simp only [bind,Except.bind,←leaf]
          by_cases external : c.decl.nativeLeaf.isSome
          · simp only [external,↓reduceIte]
            apply Effect.error
            intro fixed
            have same : left = right := fixed (left,right) (h.callees _ called) (by simpa only [source,Option.any_some])
            rw [same]
          · simp only [external,Bool.false_eq_true,↓reduceIte]
            exact .next (.enter child _) (.cons (.here h) stk)

def Same (p : Checked) (keys : List Pair) (x y : Result (Stop × Memory)) :=
  x.toOption = y.toOption ∧ (Fixed p keys → x = y)

theorem Valid.exec (v : Valid p q keys) (cur : Active keys x y) (stk : Stack keys ks ls) (n : Nat) :
    Same p keys (Machine.exec p policy n x ks m) (Machine.exec q policy n y ls m) := by
  induction n generalizing x y ks ls m with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    have same := v.advance (mem := m) (policy := policy) cur stk
    rw [Machine.exec,Machine.exec]
    generalize Machine.advance p policy x ks m = a, Machine.advance q policy y ls m = b at *
    cases same with
    | error eq => exact ⟨rfl,fun fixed => congrArg Except.error (eq fixed)⟩
    | done => exact ⟨rfl,fun _ => rfl⟩
    | next h tail => exact ih h tail

theorem Certificate.run (cert : Certificate p q key) (a_ : p.findProc? key.1 = some a)
    (b_ : q.findProc? key.2 = some b) :
    Same p cert.keys (Machine.exec p policy n (frame a args) [] m) (Machine.exec q policy n (frame b args) [] m) :=
  cert.valid.exec (.enter (cert.bodies a_ b_) _) .nil _

end Vive.Compiler.Correspondence.Link.Instances
