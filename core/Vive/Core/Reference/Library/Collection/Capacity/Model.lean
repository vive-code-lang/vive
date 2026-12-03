-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Capacity.Route
import Vive.Core.Reference.Library.Collection.Laws.Construction.Text
import Vive.Core.Reference.Library.WordVector.Capacity.Growth

/-! The mathematical destination uses unbounded sizes. A plain buffer
    falls back to exact growth when doubling would overflow. Text
    and byte vectors retain separate logical and aligned capacities. -/
namespace Vive.Core.Reference.Library.Collection

namespace Capacity
abbrev top := 2^64-1
abbrev maxBytes := Construction.Text.max
def Style.limit (s : Style) := if s.packed then maxBytes else top
def Style.backing (s : Style) (cap : Nat) := if s.packed then Construction.Text.alignUp cap else cap
structure State where
  cap : Nat
  items : Array Value
def State.len (v : State) := v.items.size
def State.valid (v : State) (s : Style) := v.len ≤ v.cap ∧ v.cap ≤ s.limit
def State.contents (s : Style) (v : State) :=
  s.store Value.record (.buffer (s.backing v.cap) v.items) (.word v.cap.toUInt64)
structure Request (s : Style) where
  source : State
  valid : source.valid s
  n : UInt64
  policy : RunPolicy := {}
  mem : Memory := {}

def Request.input (r : Request s) : Input :=
  ({policy:=r.policy,mem:=r.mem,scalar:=fun k => if k="capacity" then r.source.cap.toUInt64 else r.n} : Input).bind
    cells (s.backing r.source.cap,r.source.items)
def Request.param (r : Request s) (m : Mode) := if m.arg?.isSome then r.n else 0
def Request.slots (r : Request s) (m : Mode) (cap : Nat) (ok : Bool) :=
  (m.frame Value.record (State.contents s {r.source with cap}) (.word (r.param m)) ok).toArray
def Request.call (r : Request s) (m : Mode) (ok : Bool) (cap : Nat) (after : Memory) : Adapter.Call :=
  ⟨r.slots m r.source.cap false,r.mem,r.policy,0,ok,r.slots m cap ok,after⟩

def growth (cap need : Nat) :=
  let doubled := WordVector.Capacity.growth cap
  if doubled≤top then max doubled need else need
def expand (packed exact_ : Bool) (cap need : Nat) :=
  if exact_ then need else if packed then max (max (cap+cap) need) 8 else growth cap need
def wanted (m : Mode) (v : State) (arg : Nat) :=
  if m.grow then v.len+arg else max v.len arg

/-- The ordinary return, settled capacity and post-state before packaging the owner. -/
structure Result_ where
  ok : Bool
  cap : Nat
  mem : Memory
def retained (r : Request s) (ok : Bool) : Result_ := ⟨ok,r.source.cap,r.mem⟩
def charge (r : Request s) (next : Nat) :=
  let old := s.backing r.source.cap
  let dst := s.backing next
  if dst<old then dst else dst-old
def released (r : Request s) (next : Nat) := if s.backing next<s.backing r.source.cap then s.backing r.source.cap else 0
def acquire (r : Request s) (next : Nat) : Result_ :=
  let ask := Reference.request r.policy r.mem (charge r next)
  if ask.1 then ⟨true,next,{ask.2 with held:=ask.2.held-released r next}⟩
  else ⟨false,r.source.cap,ask.2⟩
def next (r : Request s) (m : Mode) :=
  let old := r.source.cap
  let need := wanted m r.source (r.param m).toNat
  match m with
  | .reserve exact_ => if need≤old then old else expand s.packed exact_ old need
  | _ => min old need
def result (r : Request s) (m : Mode) :=
  let cap := next r m
  if cap≤s.limit then acquire r cap else retained r false
def spec (s : Style) (m : Mode) (r : Request s) : Adapter.Call :=
  let v := result r m
  r.call m v.ok v.cap v.mem

theorem acceptable (s : Style) : s.limit ≤ top := by cases s <;> decide
theorem monotone (s : Style) (h : a ≤ b) : s.backing a ≤ s.backing b := by
  unfold Style.backing Construction.Text.alignUp
  split <;> omega
theorem encloses (s : Style) (n : Nat) : n≤s.backing n := by
  unfold Style.backing; split
  · exact (Construction.Text.least _).1
  · exact Nat.le_refl _
@[simp] theorem unchanged (r : Request s) : acquire r r.source.cap=retained r true := by
  simp [acquire,charge,released,Reference.request,retained]
theorem covers (p e : Bool) (n k : Nat) : k ≤ expand p e n k := by
  unfold expand growth; dsimp only
  repeat' split
  all_goals omega
theorem enough (r : Request s) (e : Bool) : r.source.len+r.n.toNat ≤ next r (.reserve e) := by
  have h := covers s.packed e r.source.cap (r.source.len+r.n.toNat)
  unfold next; change _ ≤ if _ then _ else _; simp [wanted,Mode.grow,Request.param,Mode.arg?]; split <;> omega
theorem destination (r : Request s) (m : Mode) : r.source.len ≤ next r m := by
  have h := r.valid.1
  cases m
  · rename_i e; have := enough r e; omega
  · simp [next,wanted,Mode.grow]; omega
  · simp [next,wanted,Mode.grow]; omega
theorem granted (r : Request s) (h : (result r m).ok) :
    (result r m).cap=next r m ∧ next r m≤s.limit := by
  unfold result at h ⊢
  dsimp only at h ⊢
  split <;> rename_i valid
  · refine ⟨?_,valid⟩
    simp only [valid,↓reduceIte] at h
    simp only [acquire] at *
    split <;> simp_all
  · simp [valid,retained] at h
theorem denied (r : Request s) (h : (result r m).ok=false) :
    (result r m).cap=r.source.cap ∧
    (result r m).mem={r.mem with attempts:=r.mem.attempts + (if next r m≤s.limit then 1 else 0)} := by
  unfold result at h ⊢
  dsimp only at h ⊢
  split <;> rename_i valid
  · simp only [valid,↓reduceIte] at h
    simp only [acquire,Reference.request] at *
    split <;> simp_all
    split <;> simp_all
  · simp [retained]
theorem invariant (r : Request s) (m : Mode) : State.valid {r.source with cap:=(result r m).cap} s := by
  cases ok : (result r m).ok
  · rw [(denied r ok).1]; exact r.valid
  · obtain ⟨h,k⟩ := granted r ok; rw [h]; exact ⟨destination r m,k⟩
theorem compact (r : Request s) : next r .box=r.source.len := by
  simp [next,wanted,Request.param,Mode.arg?,Mode.grow,Nat.min_eq_right r.valid.1]
end Capacity

end Vive.Core.Reference.Library.Collection
