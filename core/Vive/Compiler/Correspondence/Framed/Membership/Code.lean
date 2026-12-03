-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Placements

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
  | test (op : Cmp) (left right : Arg) (yes no : Code)

namespace Code

def eval (s : Slots) : Code → Result Nat
  | .done target => .ok target
  | .jump t => t.eval s
  | .test cmp x y yes no => do
    let a ← readArg s x
    let b ← readArg s y
    if cmp.eval a b then yes.eval s else no.eval s

def Stable (p : Frame.Order.Program) (q : CheckedProc) : Arg → Prop
  | .lit _ => True
  | .reg n => ∀ ins ∈ q.code.toList, Frame.Order.Keeps p (.current n) ins

instance : Decidable (Stable p q a) := by cases a <;> unfold Stable <;> infer_instance

theorem Stable.extra (st : Stable p q a) (allow : Frame.Order.emitted p q i op = true)
    (ran : Performs p.graph d policy s op event ok t) : readArg t a = readArg s a := by
  cases a with
  | lit _ => rfl
  | reg n =>
    obtain ⟨pass,_,_,hit⟩ := Frame.Order.emitted_iff.mp allow
    have same := Frame.Lifetime.unchanged (key := .reg n) ran (st _ hit (Bool.and_eq_true_iff.mp pass).1)
    change liveAt t n = liveAt s n at same
    simp only [readArg,same]

def fits (p : Frame.Order.Program) (q : CheckedProc) (i : Nat) : Code → Bool
  | .done target => i == target
  | .jump t => match p.read i with
    | some (.jump d) => t.fits p q d
    | _ => false
  | .test cmp x y yes no => match p.read i with
    | some (.step op a b) => op == .cmp cmp x y && decide (Stable p q x ∧ Stable p q y) && yes.fits p q a && no.fits p q b
    | _ => false

private theorem extra {code : Code} (fits_ : code.fits p q pc = true) (allow : Frame.Order.emitted p q i op = true)
    (ran : Performs p.graph q.decl policy s op event ok t) : code.eval t = code.eval s := by
  induction code generalizing pc with
  | done => rfl
  | jump _ ih =>
    simp only [fits] at fits_
    split at fits_
    · exact ih fits_
    · contradiction
  | test c x y yes no left right =>
    simp only [fits] at fits_
    split at fits_
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at fits_
      obtain ⟨⟨⟨_,hx,hy⟩,pass⟩,fail⟩ := fits_
      simp only [eval,hx.extra allow ran,hy.extra allow ran,left pass,right fail]
    · contradiction

def Pending (p : Frame.Order.Program) (q : CheckedProc) (target i : Nat) (s : Slots) :=
  ∃ c : Code, c.fits p q i = true ∧ c.eval s = .ok target

theorem Pending.step (rule : Pending p q dest i s) (unseen : i ≠ dest) (move : SourceTick p q policy i s log j t events) :
    Pending p q dest j t := by
  obtain ⟨c,fit,eq⟩ := rule
  cases move with
  | stay => exact ⟨c,fit,eq⟩
  | localTransfer allow ran => exact ⟨c,fit,(extra fit allow ran).trans eq⟩
  | jump at_ =>
    cases c with
    | done => cases eq; exact (unseen (by simpa [fits] using fit)).elim
    | jump next => exact ⟨next,by simpa [fits,at_] using fit,eq⟩
    | test => simp [fits,at_] at fit
  | act at_ effect =>
    cases c with
    | done => cases eq; exact (unseen (by simpa [fits] using fit)).elim
    | jump => simp [fits,at_] at fit
    | test op u v yes no =>
      simp only [fits,at_,Bool.and_eq_true,beq_iff_eq] at fit
      obtain ⟨⟨⟨rfl,_⟩,pass⟩,fail⟩ := fit
      obtain ⟨x,y,left,right,rfl,rfl⟩ := effect.compare
      simp only [eval,left,right] at eq
      change (if op.eval x y then yes.eval s else no.eval s) = .ok _ at eq
      split at eq
      · rename_i truth
        exact ⟨yes,by simpa [truth] using pass,eq⟩
      · rename_i truth
        exact ⟨no,by simpa [truth] using fail,eq⟩

private theorem pending_ret (run : Pending p q dst i s) (ret : p.read i = some (.ret ok)) : i = dst := by
  obtain ⟨code,fit,eval_⟩ := run
  cases code <;> simp [fits,ret,eval] at *; subst_vars; rfl

theorem reaches {code : Code} (valid : code.fits p q i = true) (eval_ : code.eval s = .ok dst)
    (align : Frame.Order.Valid p q) (width : start.size = q.decl.slots.length)
    (at_ : Reached p q i pc) (seen : Actual p.graph q policy start pc s log)
    (path : Continuation p.graph q policy pc s log end_ out events) (ret : q.code[end_]? = some (.ret ok)) :
    Crosses p q policy dst (Pending p q dst dst) pc s log end_ out events := by
  have safe : Frame.Order.Preserves p q policy dst (Pending p q dst) := fun h _ st move => st.step h move
  rcases align.crosses width seen at_ ⟨code,valid,eval_⟩ safe path with ⟨_,pos,st,not_⟩ | done
  · obtain ⟨_,rel,_⟩ := align _ _ pos
    cases rel with
    | halt site _ => exact (not_ (pending_ret st site)).elim
    | action _ hit _ _ | fault _ hit | jump _ hit | insertedJump hit | rearrange hit _ => simp [ret] at hit
  · exact done

end Code
end Vive.Compiler.Correspondence.Framed.Collection
