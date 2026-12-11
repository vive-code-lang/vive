-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Equality
import ViveProofs.Libraries.Resident.Swap
import ViveProofs.Libraries.IndexedSort.Model.Rank

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

def orderTag (r : UInt64) : Value := .record [.word r]
def tag (o : Option UInt64) := o.map orderTag
def comparison (x y : Value) (r : Option UInt64) : Slots := #[ref x,ref y,tag r]
def callback (policy x y : Value) (r : Option UInt64) : Slots := #[ref policy,ref x,ref y,tag r]

def Response (w : Window) (x y : Value) : Option UInt64 → Prop
  | none => w.mayRefuse
  | some r => Three w.order x y r

/-- A terminating read-only comparator. It preserves its operands,
    policy and memory and returns an order code or a permitted refusal. -/
def Policy (p : Checked) (q : CheckedProc) (w : Window) :=
  ∀ pol m x y, w.allowed x → w.allowed y → ∃ fuel r,
    Returns p pol fuel (Machine.frame q (callback w.policy x y none)) m r.isSome (callback w.policy x y r) m ∧
      Response w x y r

/-- A call whose success and refusal edges coincide requires a
    comparator that always returns a code. -/
def Window.atCall (w : Window) (fallible : Bool) : Window :=
  { w with mayRefuse := if fallible then w.mayRefuse else False }

abbrev Callable (p : Checked) (q : CheckedProc) (w : Window) (fallible : Bool) :=
  Policy p q (w.atCall fallible)

theorem allowedReply (h : Response (Window.atCall w fallible) x y r) :
    Response w x y r ∧ (r = none → fallible = true) := by
  cases r with
  | some _ => exact ⟨h,by simp⟩
  | none =>
    cases fallible with
    | false => exact False.elim h
    | true => exact ⟨h,fun _ => rfl⟩

def hasRefusal (q : CheckedProc) (pc : Nat) :=
  match q.code[pc]? with
  | some (.step _ yes no) => yes != no
  | _ => false

namespace Natural

abbrev defaultPolicy := Value.record []

theorem dropPolicy (site : q.code[pc]? = some (.step (.drop i) y z))
    (read : liveAt (packed n s) i = .ok defaultPolicy)
    (next : At p pol q n y m (Bank.set s i none) P) : At p pol q n pc m s P := by
  refine At.clear site i ?_ next
  simp [runOp,read,release,bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]

def decodeCode : List Instr :=
  [.step (.unpack 0 [1]) 1 1,
   .ret true]

theorem decode (body : Body q decodeCode 0) (r : UInt64) :
    Returns p pol 2 (Machine.frame q #[some (orderTag r),none]) m true #[none,word r] m := by
  have op : runOp pol #[some (orderTag r),none] m (.unpack 0 [1]) = .ok ⟨true,#[none,word r],m⟩ := rfl
  simp only [Machine.frame,entry_vacant_locals body.vacant]
  exact ⟨_,(step (body.site 0) op).trans (ret (body.site 1)),rfl⟩

end Natural

end ViveProofs.Libraries.Resident
