-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Raw.Reader
import Vive.Core.Reference.Library.Adapter.Structure

/-! Certify both public validation operations, including ordinary
    source wrappers and the checked three-valued continuation
    index or zero identifying truncation. -/
namespace Vive.Core.Reference.Library.UTF8

open Adapter
namespace Public
inductive Mark where | used | step
  deriving DecidableEq
abbrev Part := Payload Mark Unit
abbrev Frame := Structured Mark Unit
def lit (n : UInt64) : Symbol Mark Part := .word (.lit n)
def source : Symbol Mark Part := .object (.atom ())
def used : Symbol Mark Part := .word (.ref .used)
def step : Symbol Mark Part := .word (.ref .step)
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
def env (x : Input b) := (values x.val).structured

private def check (b : Bool) : Pattern Mark Part :=
  ⟨#[source,.vacant,.vacant],b,#[source,used,if b then .vacant else step],0⟩

private theorem checks (x : Input b) : (check b).eval (env x) = spec x.val := by
  obtain ⟨r,rfl⟩ := x
  change (check (classify r)).eval (values r).structured = spec r
  simp only [check,classify,validated,spec,form,err,Pattern.eval,Env.slots,List.map_toArray,List.map_cons,
    List.map_nil,Env.value,step,Env.number,Env.structured,values]
  cases r.answer.error <;> rfl

def pattern (q : Operation) (b : Bool) : Pattern Mark Part := match q with
  | .validate => ⟨#[source,.vacant,.vacant,.vacant],true,#[source,lit (if b then 0 else 1),used,if b then lit 0 else step],0⟩
  | .valid => ⟨#[source,.vacant],true,#[source,lit (if b then 1 else 0)],0⟩
  | .scan => check b
  | .tagged =>
    let fields := if b then [Payload.word (.lit 0),.word (.ref .used)]
      else [.word (.lit 1),.word (.ref .used),.word (.ref .step)]
    ⟨#[source,.vacant],true,#[source,.object (.tuple fields)],0⟩

private theorem meaning (q : Operation) (b) (x : Input b) : (pattern q b).eval (env x) = q.spec x.val := by
  obtain ⟨r,rfl⟩ := x
  change (pattern q (classify r)).eval (values r).structured = q.spec r
  cases q
  · have last : (values r).structured.value (if classify r then lit 0 else step) = word (r.answer.error.getD 0).toUInt64 := by
      split
      · rename_i t
        have e : r.answer.error = none := Option.isNone_iff_eq_none.mp t
        rw [e]; rfl
      · rfl
    simp only [pattern,Pattern.eval,Env.slots,List.map_toArray,List.map_cons,List.map_nil,last]; rfl
  · rfl
  · simp only [pattern,Operation.spec,Operation.output,classify]
    split <;> rfl
  · exact checks ⟨r,rfl⟩

private theorem width (r : Request) : (r.answer.error.getD 0).toUInt64 ≤ 3 := by
  cases h : r.answer.error
  · decide
  · rename_i k
    have h := (cause r.exact h).2.2
    change k.toUInt64 ≤ 3
    rw [UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' (show k<2^64 by omega)]; exact h

def paths (p : Checked) (q : Operation) : Cases q.spec Bool Mark Part p where
  all := [true,false]
  covers := by decide
  classify := classify
  world _ := env
  pattern := pattern q
  meaning := meaning q
  reader b := {
    worker := (check b).worker Subtype.val checks (Raw.raw? p)
    primitive := structured? (fun x : Input b => values x.val)
    compare op a c := match op,a,c with
      | .le,.ref .step,.lit 3 => some ⟨true,fun x => decide_eq_true (width x.val)⟩
      | _,_,_ => none }
end Public

structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  shape : q.shape proc
  worker : Implementation q.spec p proc
def certify? (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  if h : q.shape proc then
    let scan : Option (Implementation q.spec p proc) :=
      match q with | .scan => Raw.raw? p proc | _ => none
    (scan <|> (Public.paths p q).certify? proc).map (Certificate.mk h)
  else none

end Vive.Core.Reference.Library.UTF8
