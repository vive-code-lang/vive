-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.DequeKeys
import ViveProofs.Libraries.Authored.DequeProtocol.Select

/-! Compose the five checked public workers. For a fixed order or
    predicate on residents, the trace records every probe and decision
    up to exhaustion and the exact final position. -/
namespace ViveProofs.Libraries.Authored.DequeProtocol
open Vive.Core
open Reference (Value)
open Reference.Library.Collection.Ring (Request)
open Catalog.DequeSearch

variable (lib : Inventory files) (ty : Ty)
abbrev Method (name : String) (r : Rule) := Worker lib name [ty] r
def answerName (part : Bool) := if part then "deque_partition_answer" else "deque_search_answer"
structure Family where
  start : Method lib ty "deque_binary_search_by" Protocol.start
  probe : Method lib ty "deque_search_probe" Protocol.probe
  answer : (part : Bool) → Method lib ty (answerName part) (Protocol.answer part)
  result : Method lib ty "deque_search_result" Protocol.result
def certify : Result (Family lib ty) := do
  let read n c := Worker.read lib n [ty] c
  return ⟨←read _ _,←read _ _,←Worker.both fun b => read (answerName b) (Protocol.answer b),←read _ _⟩

variable {lib ty}
abbrev Query := Value → UInt64
def ranks (r : Request) (part : Bool) (q : Query) (i : Nat) :=
  Reference.Library.Collection.Decision.code part (q (r.ring.at_ i))
def valid (r : Request) (part : Bool) (q : Query) := ∀ i < r.ring.len, ranks r part q i ≤ 2
def reply (s : Search) (q : Query) (a : s.scan.active) : Reply := ⟨s,a,q (s.ring.at_ s.scan.logical)⟩
inductive Walk (f : Family lib ty) (part : Bool) (q : Query) : Search → Search → Prop
  | done (no : ¬s.scan.active) (probe : f.probe.runs s.probe) : Walk f part q s s
  | more (a : s.scan.active) (probe : f.probe.runs s.probe)
      (resident : s.ring.get s.scan.logical = some (s.ring.at_ s.scan.logical))
      (answer : (f.answer part).runs (Reply.respond part (reply s q a)))
      (ok : (Reply.respond part (reply s q a)).ok)
      (rest : Walk f part q (s.advance a ((reply s q a).order part)) final) : Walk f part q s final

theorem trace (f : Family lib ty) (s : Search) (accepted : valid s.toRequest part q) :
    Walk f part q s (s.final (ranks s.toRequest part q)) := by
  rw [Search.final];split
  · rename_i a
    have lo := (Scan.Valid.probe s.scan s.valid s.sound a).1
    have good : (reply s q a).order part ≤ 2 := accepted _ lo
    refine .more a (f.probe.executes s) (s.valid.live _ lo) ((f.answer part).executes _) ?_ (trace f _ accepted)
    simp [Reply.respond,if_pos good,Reference.Library.Collection.Ring.Request.call]
  · rename_i no; exact .done no (f.probe.executes s)
termination_by s.scan.budget
decreasing_by apply Search.smaller

def last (r : Request) (part : Bool) (q : Query) := (Search.begin_ r).final (ranks r part q)
def returned (s : Search) (a : Nat × Bool) :=
  s.toRequest.call s.args (some [root s.toRequest,none,Value.word a.1.toUInt64,Value.word (flag a.2).toUInt64])
structure Report (f : Family lib ty) (r : Request) (part : Bool) (q : Query) (a : Nat × Bool) : Prop where
  start : f.start.runs (initial r)
  walk : Walk f part q (Search.begin_ r) (last r part q)
  source : (last r part q).toRequest = r
  value : (last r part q).answer = a
  result : f.result.runs (returned (last r part q) a)

private theorem report (f : Family lib ty) (r : Request) (v : valid r part q) (eq : (last r part q).answer = a) :
    Report f r part q a := by
  obtain ⟨done,same⟩ := Search.complete (Search.begin_ r) (ranks r part q)
  have out : (last r part q).result = returned (last r part q) a := by
    rw [←eq,Search.result,if_neg (show ¬(last r part q).scan.active from done)]; rfl
  exact ⟨f.start.executes r,trace f _ v,same,eq,by rw [←out]; exact f.result.executes _⟩

open Reference.Library.Collection.Decision (sorted split)
theorem Family.search (f : Family lib ty) (r : Request) (q : Query)
    (accepted : valid r false q) (ordered : sorted r.ring.len (ranks r false q)) :
    let key := ranks r false q
    let a := expected r key (split r.ring.len key)
    Report f r false q a ∧
      (let (pos,yes) := a
       if yes then pos < r.ring.len ∧ key pos=1 ∧
         (¬pivot r key → ∀ i < r.ring.len, key i=1 → i≤pos)
       else pos ≤ r.ring.len ∧ ∀ i < r.ring.len, (i<pos ↔ key i=0) ∧ (pos≤i ↔ 1<key i)) := by
  have cut := Reference.Library.Collection.Decision.linear ordered
  refine ⟨report f r accepted (Search.selected r cut),?_⟩
  by_cases found : pivot r (ranks r false q)
  · simp only [expected,if_pos found,↓reduceIte]
    have wrap := found.1
    unfold Reference.Library.Collection.Ring.Data.second at wrap
    exact ⟨by omega,found.2,fun no => (no found).elim⟩
  · simpa [expected,found] using cut.answers ordered

theorem Family.partition (f : Family lib ty) (r : Request) (q : Query) (u : Nat)
    (limit : u ≤ r.ring.len) (before : ∀ i < r.ring.len, i<u ↔ (q (r.ring.at_ i)).toNat ≠ 0) :
    Report f r true q (u,false) := by
  have codes (i) (low : i < r.ring.len) : ranks r true q i = if i < u then 0 else 2 := by
    simp only [ranks,Reference.Library.Collection.Decision.code,↓reduceIte,before i low]; split <;> simp_all
  have good : valid r true q := by intro i low;rw [codes i low]; split <;> omega
  exact report f r good (Search.partition r limit codes)

end ViveProofs.Libraries.Authored.DequeProtocol
