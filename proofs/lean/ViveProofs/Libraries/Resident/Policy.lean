-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Equality
import ViveProofs.Libraries.Resident.Swap
import ViveProofs.Libraries.StructuralKeys.Reader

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
  simp [runOp,read,release,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

def window (plan : StructuralKeys.Plan) (xs : Storage) (cap : Nat) (first count : UInt64)
    (inside : first.toNat + count.toNat ≤ xs.size) (addressable : first.toNat + count.toNat ≤ UInt64.size) : Window :=
  ⟨xs,cap,first,count,defaultPolicy,inside,addressable,plan.Ready,plan.order,False⟩

def keysCode (key : String) : List Instr :=
  [.step (.set 3 (.lit 1)) 1 1,
   .step (.call key [] [0, 1, 3] []) 2 2,
   .step (.pack 2 [3]) 3 3,
   .ret true]
def orderCode (keys : String) : List Instr :=
  [.step (.call keys [] [1, 2, 3] []) 1 1,
   .ret true]
def decodeCode : List Instr :=
  [.step (.unpack 0 [1]) 1 1,
   .ret true]

theorem decode (body : Body q decodeCode 0) (r : UInt64) :
    Returns p pol 2 (Machine.frame q #[some (orderTag r),none]) m true #[none,word r] m := by
  have op : runOp pol #[some (orderTag r),none] m (.unpack 0 [1]) = .ok ⟨true,#[none,word r],m⟩ := rfl
  simp only [Machine.frame,entry_vacant_locals body.vacant]
  exact ⟨_,(step (body.site 0) op).trans (ret (body.site 1)),rfl⟩

theorem keys (t : Target p) (body : Body q (keysCode t.name) 1)
    (ran : Returns p pol fuel (Machine.frame t.proc (pair x y 1)) m true (pair x y r) m) :
    ∃ n, Returns p pol n (Machine.frame q (comparison x y none)) m true (comparison x y (some r)) m := by
  let s := (Bank.empty.set 0 (ref x)).set 1 (ref y)
  apply StructuralKeys.Owned.returns
  refine Produces.start body (n := 4) (s := s) ?_ rfl
  refine At.write (body.site 0) 3 1 rfl ?_
  refine At.call t (body.site 1) (·.put 3 r) ran rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
  refine At.advance (body.site 2) (t := s.set 2 (some (orderTag r))) (ok := true) (after := m) rfl ?_
  exact At.finish (body.site 3) (comparison x y (some r)) rfl ⟨rfl,rfl,rfl⟩

private theorem forward (t : Target p) (body : Body q (orderCode t.name) 0) (policy : Value)
    (ran : Returns p pol fuel (Machine.frame t.proc (comparison x y none)) m true (comparison x y (some r)) m) :
    ∃ n, Returns p pol n (Machine.frame q (callback policy x y none)) m true (callback policy x y (some r)) m := by
  let s := ((Bank.empty.set 0 (ref policy)).set 1 (ref x)).set 2 (ref y)
  apply StructuralKeys.Owned.returns
  refine Produces.start body (n := 4) (s := s) ?_ rfl
  refine At.call t (body.site 0) (·.set 3 (some (orderTag r))) ran rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
  exact At.finish (body.site 1) (callback policy x y (some r)) rfl ⟨rfl,rfl,rfl⟩

structure CheckedOrder (p : Checked) (q : CheckedProc) (plan : StructuralKeys.Plan) where
  key : Target p
  refs : Target p
  relation : StructuralKeys.Related .order p key.proc plan
  order_ : Body refs.proc (keysCode key.name) 1
  callback_ : Body q (orderCode refs.name) 0

theorem CheckedOrder.exact (a : CheckedOrder p q plan) (x_ : plan.Ready x) (y_ : plan.Ready y) :
    ∃ n r, Returns p pol n (Machine.frame q (callback policy x y none)) m true
      (callback policy x y (some r)) m ∧ Rank plan.order x y r := by
  obtain ⟨_,r,ran,answer⟩ := a.relation pol m x y x_ y_
  obtain ⟨_,pack⟩ := keys a.key a.order_ ran
  obtain ⟨n,done⟩ := forward a.refs a.callback_ policy pack
  exact ⟨n,r,done,answer⟩

theorem CheckedOrder.policy (a : CheckedOrder p q plan) (allowed : w.allowed = plan.Ready) (ordered : w.order = plan.order) :
    Policy p q w := by
  intro pol m x y hx hy
  rw [allowed] at hx hy
  obtain ⟨n,r,done,answer⟩ := a.exact (policy := w.policy) (pol := pol) (m := m) hx hy
  exact ⟨n,some r,done,by unfold Response; rw [ordered]; exact answer.three⟩

def inspect [DecidableEq Instr] (p : Checked) (q : CheckedProc) (plan : StructuralKeys.Plan) :
    Option (CheckedOrder p q plan) := do
  let refs ← target p q 0
  let key ← target p refs.proc 1
  let relation ← StructuralKeys.relate p key.proc .order plan
  let wrap ← body? refs.proc (keysCode key.name) 1
  let forward ← body? q (orderCode refs.name) 0
  return ⟨key,refs,relation.down,wrap.down,forward.down⟩

end Natural

end ViveProofs.Libraries.Resident
