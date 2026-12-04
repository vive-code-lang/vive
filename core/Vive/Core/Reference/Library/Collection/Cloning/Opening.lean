-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Builder
import Vive.Core.Reference.Library.Collection.Capacity.Laws
import Vive.Core.Reference.Library.Body
import Vive.Core.Reference.Library.Call

/-! Clone construction reserves enough space for the entire
    source before lending its first item. Extending a vector
    preserves its initialized prefix and uses geometric growth. -/
namespace Vive.Core.Reference.Library.Collection

namespace Cloning

namespace Opening
abbrev method := Capacity.Mode.reserve false
abbrev reserve := Capacity.spec .vector method
def check? := Delegate.lift reserve Capacity.Request.input (Capacity.exact .vector method (by decide))
structure Start where
  src : Slice
  old : Capacity.State := ⟨0,#[]⟩
  valid : old.valid .vector
namespace Start
variable (s : Start)
abbrev items := s.old.items
abbrev count := s.src.data.size
abbrev mem := s.src.mem
abbrev policy := s.src.policy
def vector := Value.buffer s.old.cap s.items
def source := Store.slice s.src.data
def capacity : Capacity.Request .vector := ⟨s.old,s.valid,s.count.toUInt64,s.policy,s.mem⟩
def initial (extend : Bool) := if extend then s.items else #[]
def grant (extend : Bool) : Capacity.Result_ :=
  if extend then Capacity.result s.capacity method else
    let req := Reference.request s.policy s.mem s.count
    ⟨req.1,s.count,req.2⟩
def started (extend : Bool) : Builder :=
  ⟨{s.src with mem:=(s.grant extend).mem},(s.grant extend).cap,s.initial extend,0,s.count.toUInt64,.word 0⟩
def args (extend : Bool) : Slots := if extend then #[some s.source,some s.vector,none] else #[some s.source,none]
def out (extend : Bool) : Slots :=
  if (s.grant extend).ok then
    let t := (s.started extend).token
    if extend then #[some s.source,none,some t] else #[some s.source,some t]
  else s.args extend
def spec (extend : Bool) : Adapter.Call :=
  ⟨s.args extend,s.mem,s.policy,0,(s.grant extend).ok,s.out extend,(s.grant extend).mem⟩
theorem room (e) (ok : (s.grant e).ok) : (s.initial e).size+s.count≤(s.grant e).cap := by
  cases e
  · simp [grant,initial]
  · change (Capacity.result s.capacity method).ok at ok
    have h := Capacity.enough s.capacity false
    rw [←(Capacity.granted s.capacity ok).1] at h
    change s.items.size+s.count.toUInt64.toNat≤(s.grant true).cap at h
    rw [UInt64.toNat_ofNat_of_lt' s.src.fits] at h
    exact h
end Start

def dst (extend : Bool) := if extend then 1 else 2
def token (extend : Bool) := if extend then 2 else 1
def alloc (extend : Bool) (name : String) : Op := if extend then .call name [] [1,3] [] else .init 2 (.reg 3)
def code (extend : Bool) (name : String) : List Instr := [
  .step (.len 3 0) 1 1,.step (alloc extend name) 2 5,
  .step (.set 4 (.lit 0)) 3 3,.step (.pack (token extend) [dst extend,4,3]) 4 4,
  .ret true,.ret false]
abbrev shape (q : CheckedProc) (e : Bool) (name : String := "") := Body q (code e name) (if e then 2 else 3)
def spec (e : Bool) (s : Start) := s.spec e
variable {s : Start} {e : Bool} {q : CheckedProc} {p : Checked}
def slots (s : Start) (e : Bool) (buf len pos : Option Value) : Slots :=
  if e then #[some s.source,buf,none,len,pos] else #[some s.source,none,buf,len,pos]
def old (s : Start) (e : Bool) := if e then some s.vector else none
def size (s : Start) := word s.count.toUInt64
def start (s : Start) (e : Bool) := slots s e (old s e) none none
def measured (s : Start) (e : Bool) := slots s e (old s e) (size s) none
def buffer (s : Start) (e : Bool) := some (s.started e).vector
def got (s : Start) (e : Bool) (ok : Bool) := slots s e (if ok then buffer s e else old s e) (size s) none
def zero (s : Start) (e : Bool) := slots s e (buffer s e) (size s) (word 0)
def done (s : Start) (e : Bool) : Slots :=
  let t := some (s.started e).token
  if e then #[some s.source,none,t,none,none] else #[some s.source,t,none,none,none]
private theorem frame_ (b : shape q e name) : Machine.frame q (s.args e)=⟨q,0,start s e⟩ := by
  rw [Machine.frame,entry_vacant_locals b.vacant]; cases e <;> rfl
private theorem len : runOp s.policy (start s e) s.mem (.len 3 0)=.ok ⟨true,measured s e,s.mem⟩ := by
  cases e <;> rfl
local notation "result" => (s.grant e)
private theorem init : runOp s.policy (got s e true) (result).mem (.set 4 (.lit 0))=.ok ⟨true,zero s e,(result).mem⟩ := by cases e <;> rfl
private theorem pack_ : runOp s.policy (zero s e) (result).mem (.pack (token e) [dst e,4,3])=.ok ⟨true,done s e,(result).mem⟩ := by cases e <;> rfl
private theorem settled (b : shape q e name) :
    Returns p s.policy 3 ⟨q,if (result).ok then 2 else 5,got s e (result).ok⟩ (result).mem (result).ok (s.out e) (result).mem := by
  cases ok : (result).ok
  · have stop : Returns p s.policy 1 ⟨q,5,got s e false⟩ (result).mem false (s.out e) (result).mem := by
      refine ⟨_,ret (b.site 5),?_⟩
      simp only [Start.out,ok,Bool.false_eq_true,↓reduceIte]; cases e <;> rfl
    exact stop.extend (by decide)
  · have stop : Returns p s.policy 1 ⟨q,4,done s e⟩ (result).mem true (s.out e) (result).mem := by
      refine ⟨_,ret (b.site 4),?_⟩
      simp only [Start.out,ok,↓reduceIte]; cases e <;> rfl
    exact stop.before ((step (b.site 2) init).trans (step (b.site 3) pack_))
private theorem allocated :
    runOp s.policy (measured s false) s.mem (.init 2 (.reg 3))=
      .ok ⟨(s.grant false).ok,got s false (s.grant false).ok,(s.grant false).mem⟩ := by
  have val : readArg (measured s false) (.reg 3)=.ok s.count.toUInt64 := rfl
  have n : s.count.toUInt64.toNat=s.count := UInt64.toNat_ofNat_of_lt' s.src.fits
  have req : Reference.request s.policy s.mem s.count=((s.grant false).ok,(s.grant false).mem) := rfl
  simp only [runOp,val,n,req,bind,Except.bind,pure,Except.pure]
  cases (s.grant false).ok <;> rfl
def make (b : shape q false) : Adapter.Implementation (spec false) p q where
  cost := ⟨5,0⟩
  executes s := by
    change Returns p s.policy 5 (Machine.frame q (s.args false)) _ _ _ _
    rw [frame_ b]
    exact (settled (s:=s) b).before ((step (b.site 0) len).trans (step (b.site 1) allocated))
abbrev Worker (p : Checked) := Library.Worker p (Adapter.Implementation reserve p)
private theorem restore : restoreArgs (moveArgs (measured s true) [1,3]) [1,3] (reserve s.capacity).out=got s true (s.grant true).ok := by
  have val : (reserve s.capacity).out=#[buffer s true,size s] := rfl
  rw [val]
  cases ok : (s.grant true).ok
  · have eq := (Capacity.denied (m:=method) s.capacity ok).1
    have res : buffer s true=some s.vector := by
      change some (Value.buffer (Capacity.result s.capacity method).cap s.items)=_
      rw [eq]; rfl
    rw [res]; rfl
  · rfl
def extend (w : Worker p) (b : shape q true w.name) : Adapter.Implementation (spec true) p q where
  cost := ⟨w.cert.cost.fixed+5,0⟩
  executes s := by
    have args : ([1,3].map fun i => (measured s true)[i]!).toArray=(reserve s.capacity).args := rfl
    have next := w.call (b.site 1) args (w.cert.executes _) (Nat.le_refl 2) restore (settled (s:=s) b)
    change Returns _ _ (w.cert.cost.fixed+5) (Machine.frame q (s.args true)) _ _ _ _
    rw [frame_ b]
    exact next.before (step (b.site 0) len)
def read? [DecidableEq Instr] (extend_ : Bool) (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (spec extend_) p q) :=
  match extend_ with
  | false => (body? q (code false "") 3).map fun b=>make b.down
  | true => do
    let t ← Library.Worker.find? p q 1 (check? p)
    let b ← body? q (code true t.name) 2
    return extend t b.down
end Opening
end Cloning

end Vive.Core.Reference.Library.Collection
