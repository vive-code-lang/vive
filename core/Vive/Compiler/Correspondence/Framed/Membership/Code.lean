-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Membership.Compute

/-! A finite decision tree with two-way unsigned comparisons. A
    checked embedding of the tree identifies its entry in the typed
    source actions and both targets of each test. -/
namespace Vive.Compiler.Correspondence.Framed.Collection
open Core Reference
open Frame.Order (Program Reached Performs SourceTick Actual Continuation Crosses)
open IR (Cmp)

inductive Code where
  | done (target : Nat)
  | jump (rest : Code)
  | put (slot : Nat) (f : Compute) (rest : Code)
  | test (op : Cmp) (left right : Arg) (yes no : Code)

namespace Code

def run (input : Inputs) : Code → Result Nat
  | .done target => .ok target
  | .jump t => t.run input
  | .put dst f rest => do rest.run (input.store dst (← f.run input))
  | .test cmp x y yes no => do
    let a ← input x
    let b ← input y
    if cmp.eval a b then yes.run input else no.run input

abbrev eval (s : Slots) (c : Code) := c.run (readArg s)

theorem test_run {read_ : Inputs} (left : read_ x = .ok a) (right : read_ y = .ok b) :
    (Code.test cmp x y yes no).run read_ = if cmp.eval a b then yes.run read_ else no.run read_ := by
  simp only [run,left,right]
  rfl

def Fits (p : Frame.Order.Program) (q : CheckedProc) (i : Nat) : Code → Prop
  | .done target => i = target
  | .jump t => match p.read i with
    | some (.jump d) => t.Fits p q d
    | _ => False
  | .put dst f rest => match p.read i with
    | some (.step op j _) =>
      op = f.operation dst ∧ dst < q.decl.slotCount ∧ f.Protected p q ∧ rest.Fits p q j
    | _ => False
  | .test cmp x y yes no => match p.read i with
    | some (.step op a b) => op = .cmp cmp x y ∧ Stable p q x ∧ Stable p q y ∧ yes.Fits p q a ∧ no.Fits p q b
    | _ => False

instance decideFits (p : Frame.Order.Program) (q : CheckedProc) [DecidablePred (Stable p q)] : (c : Code) → DecidablePred (c.Fits p q)
  | .done _ => fun _ => by unfold Fits; infer_instance
  | .jump t | .put _ _ t => fun i => by
    letI := decideFits p q t
    simp only [Fits]; split <;> infer_instance
  | .test _ _ _ a b => fun i => by
    letI := decideFits p q a
    letI := decideFits p q b
    simp only [Fits]; split <;> infer_instance

private theorem equivalent {code : Code} (fits_ : code.Fits p q pc) (eq : Inputs.Same p q a b) :
    code.run a = code.run b := by
  induction code generalizing pc a b with
  | done => rfl
  | jump _ ih =>
    simp only [Fits] at fits_
    split at fits_
    · exact ih fits_ eq
    · contradiction
  | test c x y yes no left right =>
    simp only [Fits] at fits_
    split at fits_
    · obtain ⟨_,hx,hy,pass,fail⟩ := fits_
      simp only [run,eq _ hx,eq _ hy,left pass eq,right fail eq]
    · contradiction
  | put dst f next ih =>
    simp only [Fits] at fits_
    split at fits_
    · obtain ⟨_,_,stable,rest⟩ := fits_
      simp only [run,Compute.equivalent stable eq]
      cases f.run b with
      | error _ => rfl
      | ok v => exact ih rest eq.store
    · contradiction

def Pending (p : Frame.Order.Program) (q : CheckedProc) (target i : Nat) (s : Slots) :=
  ∃ c : Code, c.Fits p q i ∧ c.eval s = .ok target

theorem Pending.step (rule : Pending p q dest i s) (unseen : i ≠ dest) (width : s.size = q.decl.slots.length)
    (move : SourceTick p q policy i s log j t events) :
    Pending p q dest j t := by
  obtain ⟨c,fit,eq⟩ := rule
  cases move with
  | stay => exact ⟨c,fit,eq⟩
  | localTransfer allow ran => exact ⟨c,fit,(equivalent fit (fun _ key => key.extra allow ran)).trans eq⟩
  | jump at_ =>
    cases c with
    | done => cases eq; exact (unseen fit).elim
    | jump next => exact ⟨next,by simpa [Fits,at_] using fit,eq⟩
    | test | put => simp [Fits,at_] at fit
  | act at_ effect =>
    cases c with
    | done => cases eq; exact (unseen fit).elim
    | jump => simp [Fits,at_] at fit
    | put dst f rest =>
      simp only [Fits,at_,← Proc.slots_length] at fit
      obtain ⟨rfl,inside,_,ready⟩ := fit
      obtain ⟨x,computed,rfl,store⟩ := Compute.step (width ▸ inside) effect
      unfold eval at eq
      simp only [run,computed] at eq
      change rest.run (Inputs.store (readArg s) dst x) = _ at eq
      rw [←store] at eq
      exact ⟨rest,ready,eq⟩
    | test op u v yes no =>
      simp only [Fits,at_] at fit
      obtain ⟨rfl,_,_,pass,fail⟩ := fit
      obtain ⟨x,y,left,right,rfl,rfl⟩ := effect.compare
      simp only [eval,run,left,right] at eq
      change (if op.eval x y then yes.eval s else no.eval s) = .ok _ at eq
      split at eq
      · rename_i truth
        exact ⟨yes,by simpa [truth] using pass,eq⟩
      · rename_i truth
        exact ⟨no,by simpa [truth] using fail,eq⟩

private theorem pending_ret (candidate : Pending p q dst i s) (ret : p.read i = some (.ret ok)) : i = dst := by
  obtain ⟨code,fit,eval_⟩ := candidate
  cases code <;> simp [Fits,ret,eval,run] at *; subst_vars; rfl

theorem reaches {code : Code} (valid : code.Fits p q i) (eval_ : code.eval s = .ok dst)
    (align : Frame.Order.Valid p q) (width : start.size = q.decl.slots.length)
    (at_ : Reached p q i pc) (seen : Actual p.graph q policy start pc s log)
    (path : Continuation p.graph q policy pc s log end_ out events) (ret : q.code[end_]? = some (.ret ok)) :
    Crosses p q policy dst (Pending p q dst dst) pc s log end_ out events := by
  have safe : Frame.Order.Preserves p q policy dst (Pending p q dst) := fun h width st move => st.step h width move
  rcases align.crosses width seen at_ ⟨code,valid,eval_⟩ safe path with ⟨_,pos,st,not_⟩ | done
  · obtain ⟨_,rel,_⟩ := align _ _ pos
    cases rel with
    | halt site _ => exact (not_ (pending_ret st site)).elim
    | action _ hit _ _ | fault _ hit | jump _ hit | insertedJump hit | rearrange hit _ => simp [ret] at hit
  · exact done

end Code
end Vive.Compiler.Correspondence.Framed.Collection
