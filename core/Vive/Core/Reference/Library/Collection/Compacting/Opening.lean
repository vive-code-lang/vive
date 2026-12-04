-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Compacting.State

/-! Opening a bounded scan keeps the original prefix, selects
    exactly the requested interval and leaves its suffix outside
    the replacement or extraction protocol. -/
namespace Vive.Core.Reference.Library.Collection

namespace Compacting

structure Start where
  data : Array Value
  bound : data.size<2^64
  cap : Nat
  low : UInt64
  high : UInt64
  seed : Value := .word 0
  mem : Memory
  policy : RunPolicy
namespace Start
variable (s : Start) (whole : Bool)
def left := if whole then 0 else s.low.toNat
def right := if whole then s.data.size else s.high.toNat
def width := s.right whole-s.left whole
def valid := s.left whole≤s.right whole ∧ s.right whole≤s.data.size
instance : Decidable (s.valid whole) := inferInstanceAs (Decidable (_ ∧ _))
def buffer := Value.buffer s.cap s.data
def tail := s.data.toList.drop (s.left whole)
def scan : Scan where
  cap := s.cap
  kept := s.data.toList.take (s.left whole)
  holes := 0
  unread := (s.tail whole).take (s.width whole)
  suffix := (s.tail whole).drop (s.width whole)
  policy := s.policy
  mem := s.mem
  small := by simp [tail]; have := s.bound; omega
theorem remainder : (s.scan whole).remaining=s.tail whole := List.take_append_drop ..
theorem taken : (s.scan whole).cursor=Core.Compaction.startAt s.data (s.left whole) := by
  rw [Scan.cursor,remainder]; rfl
theorem count (h : s.valid whole) : (s.scan whole).left=s.width whole := by
  have := h.2; simp [scan,Scan.left,width,tail]; omega
theorem restored : (s.scan whole).vector=s.buffer := by
  rw [Scan.vector,Scan.contents,remainder]; simp [scan,tail,buffer]
def storage : (f : Form) → Store f | .buffer => (s.cap,s.data) | f => Store.blank f
def env : Input where
  store t := s.storage t.kind
  scalar k := if k="first" then s.low else s.high
  object _ := s.seed
  policy := s.policy
  mem := s.mem
def fields (clone : Bool) (v seed out : Option Value) :=
  ([v]++(if whole then [] else [word s.low,word s.high])++(if clone then [seed] else [])++[out]).toArray
def args (clone : Bool) := s.fields whole clone s.buffer s.seed none
def out (clone : Bool) := s.fields whole clone none none ((s.scan whole).tagged clone s.seed)
def spec (clone : Bool) : Adapter.Call :=
  ⟨s.args whole clone,s.mem,s.policy,0,decide (s.valid whole),
    if s.valid whole then s.out whole clone else s.args whole clone,s.mem⟩
private def a := if whole then (0 : Scalar) else Plan.lo
private def b := if whole then Plan.count else Plan.hi
private theorem size : index s.env Plan.count=s.data.size := UInt64.toNat_ofNat_of_lt' s.bound
private theorem lo : index s.env (a whole)=s.left whole := by cases whole <;> rfl
private theorem hi : index s.env (b whole)=s.right whole := by cases whole; rfl; exact size s
private theorem test : Question.test s.env (.edit (Plan.start (a whole)))=decide (s.left whole≤s.data.size) := by
  change (!(index s.env (a whole)>s.data.size))=_
  rw [lo]; by_cases ok : s.left whole≤s.data.size <;> simp [ok,Nat.not_lt.mpr,Nat.lt_of_not_ge]
private theorem result (h : s.valid whole) :
    value s.env (Plan.started (a whole) (b whole))=(s.scan whole).token := by
  have cur : value s.env (Plan.start (a whole)).removed=(s.scan whole).value := by
    rw [Scan.value,taken]
    change Value.compact s.cap (Core.Compaction.startAt s.data (index s.env (a whole)))=_
    rw [lo]; rfl
  have len : index s.env (b whole-a whole)=(s.scan whole).left := by
    rw [Laws.sub _ (by rw [lo,hi]; exact h.1),lo,hi,count _ _ h]; rfl
  unfold Plan.started Plan.role Scan.token
  rw [Iterator.tuple_value]; simp [cur,←len,index]
private theorem selected (yes_ no_ : Tree Outcome) :
    (Plan.setup whole (a whole) (b whole) yes_ no_).eval (Question.test s.env)=
    (if s.valid whole then yes_ else no_).eval (Question.test s.env) := by
  cases whole
  case true =>
    simp [Plan.setup,Adapter.Diagram.eval,Laws.le,lo,hi,test,valid,left,right]
  simp only [Plan.setup, Bool.false_eq_true,↓reduceIte,Adapter.Diagram.eval,Laws.le,lo,hi,size,test,decide_eq_true_eq]
  by_cases h : s.left false≤s.right false
  · by_cases cap : s.right false≤s.data.size
    · simp [valid,h,cap,Nat.le_trans h cap]
    · simp [valid,cap]
  · simp [valid,h]
private theorem params (clone : Bool) : interpret s.env (Plan.begin_ whole clone).input = s.args whole clone := by
  cases whole <;> cases clone <;> rfl
private theorem output (h : s.valid whole) (clone : Bool) :
    interpret s.env (Plan.fields whole clone none none (Plan.tagged clone (Plan.started (a whole) (b whole))))=s.out whole clone := by
  have eq : value s.env (Plan.tagged clone (Plan.started (a whole) (b whole)))=(s.scan whole).tagged clone s.seed := by
    cases clone
    · exact result _ _ h
    · simp [Plan.tagged,Scan.tagged,result s whole h]; rfl
  unfold out
  cases whole <;> cases clone <;> simp [interpret,Plan.fields,fields,fill,eq] <;> first | rfl | exact ⟨rfl,rfl⟩
theorem exact_ (clone : Bool) : (Plan.begin_ whole clone).spec s.env=s.spec whole clone := by
  let args_ := (Plan.begin_ whole clone).input
  let out_ := Plan.fields whole clone none none (Plan.tagged clone (Plan.started (a whole) (b whole)))
  have e : (Plan.begin_ whole clone).answer s.env =
      (if s.valid whole then success out_ else refuse args_).eval (Question.test s.env) := selected ..
  by_cases ok : s.valid whole
  · simp only [Contract.spec,e,spec,ok,↓reduceIte,success,Adapter.Diagram.eval,out_,params,output _ _ ok,decide_true]; rfl
  · simp only [Contract.spec,e,spec,ok,↓reduceIte,refuse,Adapter.Diagram.eval,args_,params,decide_false]; rfl
end Start
end Compacting

end Vive.Core.Reference.Library.Collection
