-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Model
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply
import Vive.Core.Reference.Library.Collection.Construction
import Vive.Core.Reference.Library.Collection.Reader

/-! Construct the public owner result from one allocation decision. A
    zero-capacity request succeeds without an allocation attempt. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Capacity
open Adapter

namespace Init
open Collection.Dense.Edit

structure Request where
  cap : UInt64
  policy : RunPolicy
  mem : Memory

def Request.acquired (r : Request) := Reference.request r.policy r.mem r.cap.toNat
def Request.ok (r : Request) := r.acquired.1
def Request.fresh (r : Request) := Buffer.empty r.cap.toNat
def Request.spec (format : Format) (r : Request) : Call :=
  let args := #[word r.cap]
  ⟨replyArgs format args none,r.mem,r.policy,0,true,
    reply format args r.ok r.fresh.owner,r.acquired.2⟩

theorem Request.valid (r : Request) : r.fresh.Valid := Buffer.Valid.empty r.cap.toNat_lt
theorem Request.zero (r : Request) (z : r.cap = 0) : r.acquired = (true,r.mem) := by
  rw [acquired,z]; rfl

def signature (proc : CheckedProc) :=
  match proc.decl.args.map (fun s => (s.ty,s.live)) with
  | [(.word,true),(.named _ _,false)] => true
  | _ => false

structure Certificate (p : Checked) (proc : CheckedProc) where
  format : Format
  shape : signature proc
  worker : Implementation (Request.spec format) p proc

open Collection.Construction in
def plan (capacityFirst : Bool) : Collection.Contract :=
  if capacityFirst then Collection.Bundle.contract input.reverse
    (output (mark .buffer width)).reverse [⟨.buffer,width⟩]
  else vector false

def Request.input (r : Request) : Collection.Input :=
  { scalar := fun _ => r.cap, policy := r.policy, mem := r.mem }

theorem Request.matches (r : Request) (f : Format) :
    f.returned ((plan true).spec r.input) = Request.spec f r := by
  have grant : Collection.Question.test r.input (.admit [] (.fresh .buffer Collection.Construction.width)) = r.acquired.1 := rfl
  simp only [plan,↓reduceIte,Collection.Bundle.contract,Collection.Bundle.open_,Collection.Bundle.stages,
    Collection.Bundle.Want.demand,Collection.Contract.spec,Collection.Contract.answer,Diagram.eval,grant]
  cases h : r.acquired.1 <;> cases f <;> simp only [Request.spec,Request.ok,h,Bool.false_eq_true,↓reduceIte] <;> rfl

def certify? (p : Checked) (proc : CheckedProc) : Option (Certificate p proc) :=
  if h : signature proc then
    Format.sums.findSome? fun f => do
      let impl ← f.read? ((plan true).paths p) (fun _ _ => ⟨_,rfl⟩) proc
      return ⟨f,h,impl.cost,fun r => by simpa only [Function.comp_apply,r.matches] using impl.executes r.input⟩
  else none

end Init
end Capacity
end Vive.Core.Reference.Library.WordVector
