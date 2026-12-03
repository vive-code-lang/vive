-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.ClearLoop
import Vive.Core.Reference.Library.Collection.Linked.Creation
import Vive.Core.Reference.Library.Collection.Linked.Operations
import Vive.Core.Reference.Library.Collection.Linked.Admission

/-! Interpret a program of endpoint operations, reservations and
    clears on a managed list. Its sequence semantics uses only
    values and the success flag observed for each command. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
inductive Command where
  | push (back : Bool) (value : Value)
  | pop (back : Bool)
  | reserve (n : UInt64)
  | clear

theorem picks (b : Bool) (xs : List α) (f : α → β) : pick b (xs.map f)=(pick b xs).map f := by
  cases b <;> simp [pick,orient,←List.map_reverse]
theorem rests (b : Bool) (xs : List α) (f : α → β) : rest b (xs.map f)=(rest b xs).map f := by
  cases b <;> simp only [rest,orient,Bool.false_eq_true,↓reduceIte,List.map_reverse,List.map_tail]

namespace Command
def perform (x : Owned) : Command → Owned
  | .push b v => x.push b v | .pop b => x.pop b | .reserve n => x.grow n | .clear => Clear.clear x
def allowed (x : Owned) : Command → Bool
  | .push .. => x.available | .pop b => (pick b x.contents).isSome
  | .reserve n => (Reserve.after (x.request n)).ok | .clear => true
def spec (x : Owned) (c : Command) : Adapter.Call :=
  let next := c.perform x
  let p := some x.arena.pack
  let q := some next.arena.pack
  let ok := c.allowed x
  match c with
  | .push _ v => ⟨#[p,some v],x.mem,x.policy,0,ok,#[q,if ok then none else some v],next.mem⟩
  | .pop b => ⟨#[p,none],x.mem,x.policy,0,ok,#[q,pick b x.contents],next.mem⟩
  | .reserve n => ⟨#[p,word n],x.mem,x.policy,0,ok,#[q,word n],next.mem⟩
  | .clear => ⟨#[p],x.mem,x.policy,x.length,ok,#[q],next.mem⟩
theorem add (x : Owned) (b : Bool) (v : Value) : Placement.spec (.push b) (x.add v)=spec x (.push b v) := rfl
theorem take (x : Owned) (b : Bool) : Removal.spec (.pop false b) x.full=spec x (.pop b) := by
  rw [Into.side_eq]
  have status : ((pick b x.items).map Node.item).isSome=(pick b x.items).isSome := by cases pick b x.items <;> rfl
  simp only [spec,allowed,Owned.contents,picks,status]; rfl
theorem space (x : Owned) (n : UInt64) : Reserve.spec (x.request n)=spec x (.reserve n) := rfl
theorem empty (x : Owned) : Clear.spec x.full=spec x .clear := rfl

def update (items : List Value) (result : Command × Bool) :=
  match result with
  | (_,false) => items
  | (.push b v,true) => attachEnd items b v
  | (.pop b,true) => rest b items
  | (.reserve _,true) => items
  | (.clear,true) => []
theorem newState (x : Owned) (c : Command) : (c.perform x).contents=update x.contents (c,c.allowed x) := by
  cases c
  case push b v =>
    cases h : x.available
    · have no : ¬x.available := by simp [h]
      simp only [perform,update,allowed,h,Owned.hold x no]; rfl
    · simp only [perform,update,allowed,h]; exact x.inserted h b v
  case pop b =>
    have eq : (x.pop b).contents=rest b x.contents := by simp [Owned.contents,rests]
    simp only [perform,eq,allowed]
    cases h : pick b x.contents
    · have nil_ : x.contents=[] := by cases b <;> simpa [pick,orient] using h
      rw [nil_]; cases b <;> rfl
    · rfl
  case reserve n => simp only [allowed]; cases (Reserve.after (x.request n)).ok <;> rfl
  case clear => rfl

def run (x : Owned) : List Command → Owned
  | [] => x | c::cs => run (perform x c) cs
def replies (x : Owned) : List Command → List (Command × Bool)
  | [] => [] | c::cs => (c,allowed x c)::replies (perform x c) cs
def sequence (input : List Value) (replies : List (Command × Bool)) := replies.foldl update input
theorem result (x : Owned) (cs : List Command) : (run x cs).contents=sequence x.contents (replies x cs) := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih => rw [run,ih,newState]; rfl
end Command
end Linked

end Vive.Core.Reference.Library.Collection
