-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Scan.Steps
import Vive.Core.Reference.Library.Adapter.Flow.Reader
import Vive.Core.Reference.Library.Bytes.Model

/-! Relate the live view, length and cursor slots at each
    loop header to a matching prefix in the original memory. -/
namespace Vive.Core.Reference.Library.Bytes.Scan
open Adapter

variable {s : Mode} {h : Stage s}
inductive Source where | data (right : Bool) | group (right : Bool)
  deriving DecidableEq

def values (h : Stage s) (x : Point h) : Env Mark Source where
  scalar := fields x
  object
    | .data b => .byteView (s.source x.r b)
    | .group b => .byteView (Order.PrefixLength.cut (s.source x.r b) x.i h.size)
  policy := s.policy x.r
  memory _ := s.memory x.r
  saved := x.saved

structure Phase (s : Mode) where
  stage : Stage s
  route : (tree stage).Leaf
def stages : (s : Mode) → List (Stage s)
  | .ascii => [.enter,.tiny,.probe,.large,.medium,.tail]
  | .common => [.enter,.start,.tiny,.large,.medium,.tail]
def phases (s : Mode) := (stages s).flatMap fun h => (tree h).leaves.attach.map (Phase.mk h)
theorem covers (k : Phase s) : k ∈ phases s := by
  obtain ⟨h,t⟩ := k
  apply List.mem_flatMap.mpr
  exact ⟨h,by cases s <;> cases h <;> simp [stages],List.mem_map.mpr ⟨t,List.mem_attach _ _,rfl⟩⟩

variable {k : Phase s}
abbrev Input (k : Phase s) := Formula.Input (values k.stage) (tree k.stage) k.route
abbrev env (k : Phase s) := Formula.world (values k.stage) (tree k.stage) k.route
def node (x : Point h) : Sigma (@Input s) := ⟨⟨h,Formula.choose (tree h) (values h) x⟩,x,rfl⟩
theorem numeric (x : Input k) (t : Term) : (env k x).number t.asNumber = val x.val t := Formula.asNumber_eq ..
theorem test (x : Input k) (h : (t,b) ∈ k.route.val.tests) : truth x.val t=b :=
  Diagram.test (d:=tree k.stage) x.property h

abbrev Frame := Template Term Source
def key (t : Term) : Symbol Term Source := .word t.asNumber
def input (right : Bool) : Symbol Term Source := .object (.data right)
def slots (s : Mode) (src : Bool → α) (out : α) :=
  match s with | .ascii => #[src false,out] | .common => #[src false,src true,out]
def locals (s : Mode) (tiny : Bool) (src : Bool → α) (hole limit high i : α) (save : Nat → α) : Array α :=
  match s with
  | .ascii =>
    let tail := if tiny then [i,save 6,save 7,save 8] else [save 5,save 6,high,i]
    ([src false,hole,limit,save 3,save 4] ++ tail ++ (List.range' 9 17).map save).toArray
  | .common =>
    let tail := if tiny then [save 6,save 7,save 8,i] else [i,save 7,save 8,save 9]
    ([src false,src true,hole,limit,save 4,save 5] ++ tail ++ (List.range' 10 17).map save).toArray
def mid (h : Stage s) (i n : Term) : Flow.Site Frame Nat :=
  ⟨h.pc,locals s (decide (h=.tiny)) input .vacant (key n) (key (.lit Lanes.high)) (key i) .saved,0⟩
def site (k : Phase s) : Flow.Site Frame Nat :=
  if k.stage=.enter then ⟨0,Template.enter (slots s input .vacant) 24,0⟩ else mid k.stage pos len
def dst : Jump s → Flow.Target Frame Nat
  | .done t => .done ⟨true,slots s input (key t),0⟩
  | .next k i n => .more (mid k i n)
def outcome (s : Mode) (r : s.Request) : Flow.End Slots Memory :=
  ⟨true,slots s (view ∘ s.source r) (word (s.stop r).toUInt64),s.memory r⟩
def spec (s : Mode) (r : s.Request) : Call :=
  ⟨slots s (view ∘ s.source r) none,s.memory r,s.policy r,s.length r,true,(outcome s r).out,s.memory r⟩
def scheme (s : Mode) : Flow.Scheme (@Input s) Term Source where
  world := env
  site := site
  target k := dst k.route.out
  result _ x := outcome s x.val.r
  potential _ x := x.val.potential

def entered (s : Mode) (r : s.Request) := node (s:=s) (h:=.enter) ⟨r,0,Nat.zero_le _,rfl,#[]⟩
private def state (h : Stage s) (r : s.Request) (i n : UInt64) (saved : Slots) : Flow.Site Slots Memory :=
  ⟨h.pc,locals s (decide (h=.tiny)) (view ∘ s.source r) none (word n) (word Lanes.high) (word i) (saved[·]!),s.memory r⟩
private theorem rendered (x : Input k) (j : Stage s) (t n saved) :
    (mid j t n).eval ((env k x).withSaved saved) = state j x.val.r (val x.val t) (val x.val n) saved := by
  rw [←numeric x t,←numeric x n]
  cases s <;> simp only [Flow.Site.eval,mid,state,locals,Env.slots,List.map_toArray,List.map_append,List.map_map]
  all_goals split <;> rfl
private theorem resumed (x : Point h) (go : h≠.enter) :
    (scheme s).invariant.state (node x) = state h x.r x.i.toUInt64 (s.length x.r).toUInt64 x.saved := by
  let y := node x
  have eq : site y.1 = mid h pos len := by unfold site; exact if_neg go
  change (site y.1).eval (env y.1 y.2) = _
  rw [eq]; exact rendered y.2 h pos len x.saved

theorem sound (s : Mode) : (scheme s).soundFor true := by
  intro k x saved
  change (scheme s).invariant.progress ⟨k,x⟩ 0 ((dst k.route.out).destination true (env k x) saved)
  have chosen : k.route.out = read x.val (tree k.stage) := Formula.chosen x
  have ok : valid x.val k.route.out := chosen.symm ▸ step x.val
  cases target : k.route.out with
  | done t =>
    rw [target] at ok
    have e := (numeric x t).trans ok
    refine ⟨?_,?_⟩
    · change outcome s x.val.r = (Flow.End.mk true (slots s input (key t)) 0).eval (env k x)
      cases s <;> simp only [slots,Flow.End.eval,Env.slots,List.map_toArray,List.map_cons,List.map_nil,key,Env.value,e] <;> rfl
    · have pos : 0<k.stage.cost := by cases k.stage <;> simp [Stage.cost]
      change 1 ≤ s.length x.val.r-x.val.i+k.stage.cost
      omega
  | next j t n =>
    rw [target] at ok
    obtain ⟨size,go,before,fits_,less⟩ := ok
    let y : Point j := ⟨x.val.r,(val x.val t).toNat,before,fits_,saved⟩
    refine ⟨node y,rfl,rfl,?_,?_⟩
    · change (scheme s).invariant.state (node y) = (mid j t n).eval ((env k x).withSaved saved)
      rw [resumed y go,rendered,size]; simp [y]
    · change 1+(s.length x.val.r-(val x.val t).toNat+j.cost)≤x.val.potential
      omega

end Vive.Core.Reference.Library.Bytes.Scan
