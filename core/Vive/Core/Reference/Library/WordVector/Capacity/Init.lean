-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Model
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply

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

private abbrev Input := Sample Request.ok
private abbrev Frame := Structured Unit Unit

private def values (x : Input s) : Env Unit Unit where
  scalar _ := x.val.cap
  object _ := x.val.fresh.owner
  policy := x.val.policy
  memory i := if i = 0 then x.val.mem else x.val.acquired.2
private abbrev env (x : Input s) := (values x).structured

private theorem allocate (x : Input s) (f : Frame) (h : f.number? cap = some (.ref ())) :
    runOp x.val.policy ((env x).slots f) x.val.mem (.init dst cap) =
      .ok ⟨s,(env x).slots (if s then f.set! dst (.object (.atom ())) else f),x.val.acquired.2⟩ := by
  have a : readArg ((env x).slots f) cap = .ok x.val.cap := (env x).arg h
  have b : x.val.acquired.1 = s := x.property
  unfold Request.acquired at b
  simp only [runOp,a,bind,Except.bind,pure,Except.pure,b]
  cases s <;> simp only [Bool.false_eq_true,↓reduceIte,Env.put] <;> rfl

private def reader (p : Checked) (s : Bool) : Reader (env (s := s)) p where
  primitive op f m := match op,m with
    | .init dst cap,0 =>
      if h : f.number? cap = some (.ref ()) then
        some ⟨s,if s then f.set! dst (.object (.atom ())) else f,1,fun x => allocate x f h⟩ else none
    | raw,m => structured? values raw f m

def cases_ (format : Format) (p : Checked) : Cases (Request.spec format) Bool Unit (Payload Unit Unit) p where
  all := [false,true]
  covers := by intro s; cases s <;> decide
  classify := Request.ok
  world _ := env
  pattern s :=
    let args : Frame := #[.word (.ref ())]
    ⟨replyArgs format args .vacant,true,response format args s (.atom ()),1⟩
  meaning s x := by
    simp only [Pattern.eval,env,argsEval,replyEval,Request.spec,x.property]
    rfl
  reader := reader p

def certify? (p : Checked) (proc : CheckedProc) : Option (Certificate p proc) :=
  if h : signature proc then
    Format.sums.findSome? fun format =>
      ((cases_ format p).certify? proc).map (Certificate.mk format h)
  else none
end Init

end Capacity

end Vive.Core.Reference.Library.WordVector
