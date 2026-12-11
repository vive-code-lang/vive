-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.Decision

/-! A session alternates original midpoint loans with
    caller-supplied replies. On ordered replies it returns
    the last equal resident or the insertion position. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Searching
open Reference (Value)
open Reference.Library.Collection.Decision
variable (lib : Inventory files) (t : Ty)
abbrev Method (n : String) (r : Rule) := Worker lib n [t] r
def name (part : Bool) := if part then "slice_partition_answer" else "slice_search_answer"
structure Family where
  start : Method lib t "slice_binary_search_by" Catalog.Decision.start
  probe : Method lib t "slice_search_probe" Catalog.Decision.probe
  answer : (part : Bool) → Method lib t (name part) (Catalog.Decision.answer part)
  result : Method lib t "slice_search_result" Catalog.Decision.result_
def certify : Result (Family lib t) := do
  let read n r := Worker.read lib n [t] r
  return ⟨←read _ _,←read _ _,← Worker.both fun part=>read (name part) (Catalog.Decision.answer part),←read _ _⟩
variable {lib t}
abbrev Query := Value→UInt64
def codes (part : Bool) (q : Query) := code part ∘ q
def valid (part : Bool) (q : Query) (src : Slice) := ∀ i<src.data.size,codes part q (src.element i)≤2
def next (p : Bool) (q : Query) (s : Scan) (h : s.active) := s.after (codes p q s.query) h
def reply (q : Query) (s : Scan) (h : s.active) := Reply.mk s h (q s.query)
inductive Walk (f : Family lib t) (part : Bool) (q : Query) : Scan→Scan→Prop
  | done (zero : s.len=0) (probe : f.probe.runs s.probe) : Walk f part q s s
  | more (h : s.active) (probe : f.probe.runs s.probe)
      (query : s.src.data[s.mid]?=some s.query)
      (answer : (f.answer part).runs ((reply q s h).spec part))
      (ok : ((reply q s h).spec part).ok)
      (out : (reply q s h).after part=next part q s h)
      (walk : Walk f part q (next part q s h) final) : Walk f part q s final
theorem trace (f : Family lib t) (part : Bool) (q : Query) (s : Scan) (k : valid part q s.src) :
    Walk f part q s (s.final (codes part q)) := by
  rw [Scan.final]
  by_cases h : s.active
  · rw [dif_pos h]
    have good : (reply q s h).order part≤2 := k _ (s.inside h)
    refine .more h (f.probe.executes _) (s.present h) ((f.answer part).executes _) ?_ rfl (trace f part q _ k)
    simp [Reply.spec,if_pos good,Reference.Library.Collection.Boundary.Slice.call]
  · rw [dif_neg h];exact .done (Nat.eq_zero_of_not_pos h) (f.probe.executes _)
termination_by s.len
decreasing_by exact s.smaller (by assumption)
def end_ (src : Slice) (part : Bool) (q : Query) := (Scan.start src).final (codes part q)
def result_ (s : Scan) (ans : Nat×Bool) :=
  s.src.call [s.token,none,none] (some [none,some (val ans.1),some (val (bit ans.2))])
structure Report (f : Family lib t) (sr : Slice) (part : Bool) (q : Query) (ans : Nat×Bool) : Prop where
  start : f.start.runs (Scan.opened sr)
  walk : Walk f part q (.start sr) (end_ sr part q)
  value : (end_ sr part q).answer=ans
  result : f.result.runs (result_ (end_ sr part q) ans)
theorem report (f : Family lib t) (src : Slice) (p : Bool) (q : Query) (v : valid p q src)
    (h : (end_ src p q).answer=a) : Report f src p q a := by
  let s := end_ src p q
  have done : s.len=0 := (Scan.complete ..).1
  have key : s.result=result_ s a := by rw [←h,Scan.result,if_pos done];rfl
  exact ⟨f.start.executes _,trace f _ _ _ v,h,by rw [←key];exact f.result.executes s⟩
def ranks (src : Slice) (q : Query) := key src (codes false q)
theorem Family.search (f : Family lib t) (src : Slice) (q : Query)
    (accepted : valid false q src) (asc : sorted src.data.size (ranks src q)) :
    let key := ranks src q
    let u := split src.data.size key
    let answer := Reference.Library.Collection.Decision.result key u
    Report f src false q answer ∧
      (if answer.2 then answer.1<src.data.size ∧ key answer.1=1 ∧ (∀ j,j<src.data.size → key j=1 → j≤answer.1)
       else answer.1≤src.data.size ∧ ∀ j,j<src.data.size → (j<answer.1 ↔ key j=0) ∧ (answer.1≤j ↔ 1<key j)) := by
  have c := linear asc
  exact ⟨report f src false q accepted (Scan.search src (codes false q) c),c.answers asc⟩
theorem Family.partition (f : Family lib t) (src : Slice) (q : Query) (u : Nat) (inside : u≤src.data.size)
    (before : ∀ i<src.data.size,i<u ↔ (q (src.element i)).toNat≠0) : Report f src true q (u,false) := by
  have v : valid true q src := by
    intro i _;unfold codes Function.comp code; simp;split <;> omega
  exact report f src true q v (Reference.Library.Collection.Decision.partition src q inside before)
end Searching

end ViveProofs.Libraries.Authored
