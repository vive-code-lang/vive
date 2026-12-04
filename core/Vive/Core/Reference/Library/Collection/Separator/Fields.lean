-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Separator.Model
import Vive.Core.Reference.Library.Collection.Separator.Plan

/-! The symbolic fields encode positions, direction and
    budget exactly. The representation checks justify
    converting between natural indexes and word slots. -/
namespace Vive.Core.Reference.Library.Collection

namespace Separator

def env (s : Bounds) (p : Nat) (b h : Bool) (v : UInt64 := 0) : Input where
  store k := s.source.store k.kind
  mem := s.source.mem
  policy := s.source.policy
  scalar
    | "lo" => s.low.toUInt64 | "hi" => s.high.toUInt64 | "left" => s.left.toUInt64
    | "rev" => (flag s.reverse).toUInt64 | "cap" => (flag s.cap).toUInt64
    | "pos" => p.toUInt64 | "back" => (flag b).toUInt64 | "matched" => (flag h).toUInt64
    | _ => v
def Scan.env (s : Scan) := Separator.env s.bounds s.pos s.back s.hit
def Reply.env (r : Reply) := Separator.env r.probe.bounds r.probe.index r.probe.back false r.answer
namespace Fields
variable {s : Bounds} {p : Nat} {b h : Bool} {v : UInt64}
local notation "r" => env s p b h v
private theorem flag_ (x : Bool) : (flag x).toUInt64.toNat=flag x := by cases x <;> rfl
@[simp] theorem left : index r Plan.left=s.left := UInt64.toNat_ofNat_of_lt' s.room
@[simp] theorem lo : index r Plan.lo=s.low := UInt64.toNat_ofNat_of_lt' s.fits.1
@[simp] theorem hi : index r Plan.hi=s.high := UInt64.toNat_ofNat_of_lt' s.fits.2
@[simp] theorem back : index r Plan.back=flag b := flag_ b
@[simp] theorem cap : index r Plan.cap=flag s.cap := flag_ s.cap
@[simp] theorem hit : index r Plan.hit=flag h := flag_ h
@[simp] theorem answer : index r Plan.answer=v.toNat := rfl
theorem pos (valid : p≤s.high) : index r Plan.pos=p := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt valid s.fits.2)
theorem on : (Plan.on i j a z).eval (Question.test r)=(if index r i=index r j then a else z).eval (Question.test r) := by
  simp only [Plan.on,Adapter.Diagram.eval,Laws.eq,decide_eq_true_eq]; split <;> rfl
theorem last (yes no : Tree Outcome) :
    (Plan.last yes no).eval (Question.test r)=(if s.last then yes else no).eval (Question.test r) := by
  unfold Plan.last
  rw [on,left,Laws.atOne]
  by_cases ok : s.left=1
  · have e (v : Bool) : flag v=1 ↔ v=true := by cases v <;> decide
    rw [if_pos ok,on,cap,Laws.atOne];simp only [e,Bounds.last,ok,true_and]
  · simp [ok,Bounds.last]
theorem dir (f) : (Plan.dir f).eval (Question.test r)=(f b).eval (Question.test r) := by
  unfold Plan.dir; rw [on,back,Laws.atZero];cases b <;> rfl
theorem matched (a z : Tree Outcome) :
    (Plan.on Plan.hit 1 a z).eval (Question.test r)=(if h then a else z).eval (Question.test r) := by
  rw [on,hit,Laws.atOne];cases h <;> rfl
theorem target (d) : index r (Plan.bound d)=s.bound d := by cases d <;> first | exact hi | exact lo
theorem done_ (valid : p≤s.high) (a z : Tree Outcome) :
    (Plan.on Plan.pos (Plan.bound b) a z).eval (Question.test r)=
      (if p=s.bound b then a else z).eval (Question.test r) := by rw [on,pos valid,target]
theorem encoding (d) : evaluate r (Plan.flag d)=(flag (s.back d)).toUInt64 := by
  change IR.Bin.xor.eval (flag s.reverse).toUInt64 (evaluate r (Plan.bit d))=_
  have eq : evaluate r (Plan.bit d)=(flag d).toUInt64 := by cases d <;> rfl
  rw [eq];unfold Bounds.back;cases s.reverse <;> cases d <;> decide
end Fields
def initial (b c : Bool) (x : Start) := env (x.bounds b c) 0 false false
theorem initialized (b c : Bool) (x : Start) : (Plan.start b c).spec (initial b c x)=begin_ b c x := by
  have n : x.limit.toNat.toUInt64=x.limit := by simp
  cases c
  · cases b <;> rfl
  · let v := (x.bounds b true).role
    let call := fun k=>x.src.call [word k,none] (some [word k,some v])
    change _=call x.limit
    rw [←n];cases b <;> rfl
def prior (s : Bounds) := env s 0 false false
theorem begun (s : Bounds) (d : Bool) : (Plan.begin_ d).spec (prior s)=enter d s := by
  let t := prior s
  have left : index t Plan.left=s.left := Fields.left
  have dir : evaluate t (Plan.flag d)=(flag (s.back d)).toUInt64 := Fields.encoding d
  have cmp : index t (Plan.flag d)=flag (s.back d) := by unfold index;rw [dir]; cases s.back d <;> rfl
  let a := if s.back d then Plan.hi else Plan.lo
  have start (v : s.active) : value t (Plan.scan a (Plan.flag d) 0)=(Scan.start s d v).role := by
    have x : evaluate t a=(s.point (s.back d)).toUInt64 := by unfold a Bounds.point;cases s.back d <;> rfl
    simp only [Plan.scan,Iterator.tuple_value,List.map_cons,List.map_nil,Laws.evalBits,dir,x];rfl
  change (Plan.begin_ d).spec t=_
  unfold enter
  by_cases active : s.active
  · have chosen : (Plan.begin_ d).answer t=⟨true,[Plan.source,none,Plan.scan a (Plan.flag d) 0],[]⟩ := by
      simp only [Plan.begin_,Contract.answer,Plan.on,Adapter.Diagram.eval,Laws.eq,Laws.atZero,decide_eq_true_eq,left,cmp]
      rw [if_neg (Nat.ne_of_gt active)]
      unfold a; cases s.back d <;> rfl
    simp only [Contract.spec,chosen,dif_pos active,interpret,List.map_cons,Option.map,start active];rfl
  · have z : s.left=0 := Nat.eq_zero_of_not_pos active
    simp only [Contract.spec,Contract.answer,Plan.begin_,Plan.on,Adapter.Diagram.eval,Laws.eq,Laws.atZero,decide_eq_true_eq,left,z,↓reduceIte,dif_neg active];rfl
def start? (rev c : Bool) := Delegate.lift (begin_ rev c) (initial rev c) (initialized rev c)
def begin? (d : Bool) := Delegate.lift (enter d) prior (fun s=>begun s d)
end Separator

end Vive.Core.Reference.Library.Collection
