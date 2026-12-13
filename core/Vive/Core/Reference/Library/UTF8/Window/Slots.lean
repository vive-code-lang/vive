-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Window.Entry
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! Control points of the inner loop. The first visit initializes a
    packet. Later visits retain exactly the working word, used
    byte count, limit, and arbitrary private scratch slots. -/
namespace Vive.Core.Reference.Library.UTF8.Window

open Adapter
def tree (first : Bool) := if first then intro_ else loop
def pulled (first : Bool) (x : Current) := if first then Current.first x.p x.saved else x
def values (first : Bool) (x : Current) : Env Name Unit where
  scalar := fields (pulled first x)
  object _ := .word 0
  policy := (pulled first x).p.policy
  memory _ := (pulled first x).p.mem
  saved := x.saved

structure Phase where
  first : Bool
  route : (tree first).Leaf
def allFrom (b : Bool) := (tree b).leaves.attach.map (Phase.mk b)
def all := allFrom false ++ allFrom true
theorem covers (k : Phase) : k ∈ all := by
  obtain ⟨b,t⟩ := k
  have h : Phase.mk b t ∈ allFrom b := List.mem_map.mpr ⟨t,List.mem_attach _ _,rfl⟩
  cases b
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

abbrev Input (k : Phase) := Formula.Input (values k.first) (tree k.first) k.route
abbrev world (k : Phase) := Formula.world (values k.first) (tree k.first) k.route
def cur (k : Phase) (x : Input k) := pulled k.first x.val
def node (b : Bool) (x : Current) : Sigma Input := ⟨⟨b,Formula.choose (tree b) (values b) x⟩,x,rfl⟩
theorem routeCorrect (k : Phase) (x : Input k) : assumed k.first (cur k x) k.route.out := by
  have e : k.route.out = read (cur k x) (tree k.first) := Formula.chosen x
  rw [e]
  obtain ⟨b,t⟩ := k
  cases b
  · exact iteration x.val
  · exact start x.val.p x.val.saved

abbrev Frame := Template Term Unit
def key (t : Term) : Symbol Term Unit := .word t.asNumber
def args_ : Frame := #[key input,key room,.vacant,.vacant]
def locals (bits room used error limit work : α) (save : Nat → α) : Array α :=
  ([bits,room,used,error,limit] ++ (List.range' 5 19).map save ++ [work,save 25]).toArray
def mid (u l w : Term) : Flow.Site Frame Nat :=
  ⟨8,locals (key input) (key room) (key u) .vacant (key l) (key w) .saved,0⟩
def fin (u : Term) (e : Option Nat) : Flow.End Frame Nat :=
  let last := match e with | none => Symbol.vacant | some k => Symbol.word (.lit k.toUInt64)
  ⟨e.isNone,#[key input,key room,key u,last],0⟩
def site (k : Phase) : Flow.Site Frame Nat := if k.first then ⟨0,args_.enter 22,0⟩ else mid used stop data
def dst : Transition → Flow.Target Frame Nat
  | .final u e => .done (fin u e)
  | .again u l w => .more (mid u l w)
def outcome (p : Packet) (r : Verdict) : Flow.End Slots Memory := ⟨validated r,output p r,p.mem⟩
def scheme : Flow.Scheme Input Term Unit where
  world := world
  site := site
  target k := dst k.route.out
  result k x := outcome (cur k x).p (cur k x).result
  potential k x := (cur k x).left+(if k.first then 1 else 0)+1

def entered (p : Packet) := node true (Current.first p #[])
def resumed (x : Current) (s : Slots) := node false {x with saved := s}
theorem resumed_policy (x : Current) (s) : scheme.invariant.policy (resumed x s)=x.p.policy := rfl
theorem resumed_out (x : Current) (s) : scheme.invariant.result (resumed x s)=outcome x.p x.result := rfl
theorem resumed_cost (x : Current) (s) : scheme.invariant.potential (resumed x s)=x.left+1 := rfl
theorem num (k : Phase) (x : Input k) (t : Term) : (world k x).number t.asNumber = val (cur k x) t :=
  Formula.asNumber_eq ..

end Vive.Core.Reference.Library.UTF8.Window
