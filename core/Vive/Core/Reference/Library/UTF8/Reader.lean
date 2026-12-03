-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Raw.Reader

/-! Certify both public validation operations, including ordinary
    source wrappers and the checked three-valued continuation
    index or zero identifying truncation. -/
namespace Vive.Core.Reference.Library.UTF8

open Adapter
namespace Public
inductive Mark where | used | step
  deriving DecidableEq
abbrev Frame := Template Mark Unit
def lit (n : UInt64) : Symbol Mark Unit := .word (.lit n)
def source : Symbol Mark Unit := .object ()
def used : Symbol Mark Unit := .word (.ref .used)
def step : Symbol Mark Unit := .word (.ref .step)
def classify (r : Request) := validated r.answer
abbrev Input := Sample classify
def values (x : Request) : Env Mark Unit where
  scalar
    | .used => x.answer.used.toUInt64
    | .step => (x.answer.error.getD 0).toUInt64
  object _ := .byteView x.view
  policy := x.policy
  memory _ := x.mem
  units := x.len
def env (x : Input b) := values x.val

def pattern (q : Operation) (b : Bool) : Pattern Mark Unit := match q with
  | .validate => ⟨#[source,.vacant,.vacant,.vacant],true,#[source,lit (if b then 0 else 1),used,if b then lit 0 else step],0⟩
  | .valid => ⟨#[source,.vacant],true,#[source,lit (if b then 1 else 0)],0⟩

private theorem meaning (q : Operation) (b) (x : Input b) : (pattern q b).eval (env x) = q.spec x.val := by
  obtain ⟨r,rfl⟩ := x
  change (pattern q (classify r)).eval (values r) = q.spec r
  cases q
  · have last : (values r).value (if classify r then lit 0 else step) = word (r.answer.error.getD 0).toUInt64 := by
      split
      · rename_i t
        have e : r.answer.error = none := Option.isNone_iff_eq_none.mp t
        rw [e]; rfl
      · rfl
    simp only [pattern,Pattern.eval,Env.slots,List.map_toArray,List.map_cons,List.map_nil,last]; rfl
  · rfl

private def checkIn : Frame := #[source,.vacant,.vacant]
private def checkOut (b : Bool) : Frame := #[source,used,if b then .vacant else step]
private theorem render (x : Input b) : form x.val x.val.answer = (env x).slots (checkOut b) := by
  obtain ⟨r,rfl⟩ := x
  change form r r.answer = (values r).slots (checkOut (classify r))
  simp only [form,err,checkOut,classify,validated,Env.slots,List.map_toArray,List.map_cons,List.map_nil,Env.value,step,Env.number,values]
  cases r.answer.error <;> rfl

private def call (c : Raw.Worker p q) (b) : Summary (env (b:=b)) p (entry env q checkIn) 0 :=
  ⟨b,checkOut b,0,c.cost,false,fun x => by
    have h : Returns p x.val.policy (c.cost.bound x.val.len) (Machine.frame q (args x.val)) x.val.mem
      (classify x.val) (form x.val x.val.answer) x.val.mem := c.executes x.val
    rw [render,x.property] at h; exact h,by intro n; contradiction⟩

private theorem width (r : Request) : (r.answer.error.getD 0).toUInt64 ≤ 3 := by
  cases h : r.answer.error
  · decide
  · rename_i k
    have h := (cause r.exact h).2.2
    change k.toUInt64 ≤ 3
    rw [UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' (show k<2^64 by omega)]; exact h

def paths (p : Checked) (q : Operation) : Cases q.spec Bool Mark Unit p where
  all := [true,false]
  covers := by decide
  classify := classify
  world _ := env
  pattern := pattern q
  meaning := meaning q
  reader b := {
    worker := fun proc f m => do
      if h : f=checkIn ∧ m=0 then
        let c ← Raw.raw? p proc
        return h.1 ▸ h.2 ▸ call c b
      none
    compare op a c := match op,a,c with
      | .le,.ref .step,.lit v => if h : v=3 then some ⟨true,fun x => by subst v; exact decide_eq_true (width x.val)⟩ else none
      | _,_,_ => none }
end Public

structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  shape : q.shape proc
  worker : Implementation q.spec p proc
def certify? (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  if h : q.shape proc then ((Public.paths p q).certify? proc).map (Certificate.mk h) else none

end Vive.Core.Reference.Library.UTF8
