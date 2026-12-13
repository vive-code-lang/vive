-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.ASCII.Steps
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! The loop checkpoints preserve the borrowed input, length,
    high mask and cursor. Other local cells belong to the worker. -/
namespace Vive.Core.Reference.Library.UTF8.ASCII
open Adapter

inductive Source where | data | group
  deriving DecidableEq

def groupView (x : Point h) : ByteView := {x.r.view with start := x.r.view.start+x.i,length := 8*h.words}
def values (h : Stage) (x : Point h) : Env Mark Source where
  scalar := fields x
  object | .data => .byteView x.r.view | .group => .byteView (groupView x)
  policy := x.r.policy
  memory _ := x.r.mem
  saved := x.saved

structure Phase where
  stage : Stage
  route : (tree stage).Leaf
def stages : List Stage := [.enter,.tiny,.probe,.large,.medium,.tail]
def phases := stages.flatMap fun h => (tree h).leaves.attach.map (Phase.mk h)
theorem covers (k : Phase) : k ∈ phases := by
  obtain ⟨h,t⟩ := k
  apply List.mem_flatMap.mpr
  exact ⟨h,by cases h <;> simp [stages],List.mem_map.mpr ⟨t,List.mem_attach _ _,rfl⟩⟩

abbrev Input (k : Phase) := Formula.Input (values k.stage) (tree k.stage) k.route
abbrev env (k : Phase) := Formula.world (values k.stage) (tree k.stage) k.route
def node (x : Point h) : Sigma Input := ⟨⟨h,Formula.choose (tree h) (values h) x⟩,x,rfl⟩
theorem numeric (x : Input k) (t : Term) : (env k x).number t.asNumber = val x.val t := Formula.asNumber_eq ..
theorem test (x : Input k) (h : (t,b) ∈ k.route.val.tests) : truth x.val t=b :=
  Diagram.test (d:=tree k.stage) x.property h

abbrev Frame := Template Term Source
def key (t : Term) : Symbol Term Source := .word t.asNumber
def source : Symbol Term Source := .object .data
def args_ : Frame := #[source,.vacant]
def locals (k : Stage) (view hole size high i : α) (save : Nat → α) :=
  let tail := if k=.tiny then [i,save 6,save 7,save 8] else [save 5,save 6,high,i]
  ([view,hole,size,save 3,save 4] ++ tail ++ (List.range' 9 17).map save).toArray
def mid (k : Stage) (i : Term) : Flow.Site Frame Nat :=
  ⟨k.pc,locals k source .vacant (key len) (key (.lit Bytes.Lanes.high)) (key i) .saved,0⟩
def site (k : Phase) : Flow.Site Frame Nat :=
  if k.stage=.enter then ⟨0,args_.enter 24,0⟩ else mid k.stage pos
def dst : Jump → Flow.Target Frame Nat
  | .done t => .done ⟨true,#[source,key t],0⟩
  | .next k i => .more (mid k i)
def outcome (r : Request) : Flow.End Slots Memory := ⟨true,#[Bytes.view r.view,word (stop r).toUInt64],r.mem⟩
def spec (r : Request) : Call := ⟨#[Bytes.view r.view,none],r.mem,r.policy,r.len,true,(outcome r).out,r.mem⟩
def scheme : Flow.Scheme Input Term Source where
  world := env
  site := site
  target k := dst k.route.out
  result _ x := outcome x.val.r
  potential _ x := x.val.potential

def entered (r : Request) := node (h:=.enter) ⟨r,0,Nat.zero_le _,rfl,#[]⟩
private def state (k : Stage) (r : Request) (i : UInt64) (s : Slots) : Flow.Site Slots Memory :=
  ⟨k.pc,locals k (Bytes.view r.view) none (word r.len.toUInt64) (word Bytes.Lanes.high) (word i) (s[·]!),r.mem⟩
private theorem rendered (x : Input k) (j t s) :
    (mid j t).eval ((env k x).withSaved s) = state j x.val.r (val x.val t) s := by
  rw [←numeric]
  simp only [Flow.Site.eval,mid,state,locals,Env.slots,List.map_toArray,List.map_append,List.map_map]
  split <;> rfl
private theorem resumed (x : Point h) (go : h≠.enter) :
    scheme.invariant.state (node x) = state h x.r x.i.toUInt64 x.saved := by
  let y := node x
  have eq : site y.1 = mid h pos := by unfold site; exact if_neg go
  change (site y.1).eval (env y.1 y.2) = _
  rw [eq]
  exact rendered y.2 h pos x.saved

theorem sound : scheme.soundFor true := by
  intro k x saved
  change scheme.invariant.progress ⟨k,x⟩ 0 ((dst k.route.out).destination true (env k x) saved)
  have chosen : k.route.out = read x.val (tree k.stage) := Formula.chosen x
  have ok : valid x.val k.route.out := chosen.symm ▸ step x.val
  cases target : k.route.out with
  | done t =>
    rw [target] at ok
    have e : (env k x).number t.asNumber = (stop x.val.r).toUInt64 := (numeric x t).trans ok
    refine ⟨?_,?_⟩
    · change outcome x.val.r = (Flow.End.mk true #[source,key t] 0).eval (env k x)
      simp only [Flow.End.eval,Env.slots,List.map_toArray,List.map_cons,List.map_nil,key,Env.value,e]
      rfl
    · have pos : 0<k.stage.cost := by cases k.stage <;> decide
      change 1 ≤ x.val.r.len-x.val.i+k.stage.cost
      omega
  | next j t =>
    rw [target] at ok
    obtain ⟨go,prefix_,fits_,less⟩ := ok
    let y : Point j := ⟨x.val.r,(val x.val t).toNat,prefix_,fits_,saved⟩
    refine ⟨node y,rfl,rfl,?_,?_⟩
    · change scheme.invariant.state (node y) = (mid j t).eval ((env k x).withSaved saved)
      rw [resumed y go,rendered]
      simp [y]
    · change 1+(x.val.r.len-(val x.val t).toNat+j.cost)≤x.val.potential
      omega

end Vive.Core.Reference.Library.UTF8.ASCII
