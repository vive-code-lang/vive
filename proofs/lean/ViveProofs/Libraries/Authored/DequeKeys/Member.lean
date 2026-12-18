-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeKeys.Scan

/-! A successful scan of either run witnesses a match at a logical
    index, even when the second run begins in physical bucket zero. -/
namespace ViveProofs.Libraries.Authored.DequeKeys.Member
open Vive.Core Reference Library IndexedSort

def code (split scan : String) : List Instr :=
  [.step (.call split [] [0,3,4] []) 1 1,
   .step (.borrow 5 0 ⟨true,[0]⟩) 2 2,
   .step (.unpack 3 [6,7]) 3 3,
   .step (.unpack 4 [8,9]) 4 4,
   .step (.call scan [] [5,1,6,7,10] []) 5 12,
   .step (.scalar 11 (.wordOfBool 10)) 6 6,
   .step (.cmp .lt (.lit 0) (.reg 11)) 13 9,
   .step (.scalar 2 (.boolSet true)) 8 8,.ret true,
   .step (.call scan [] [5,1,8,9,2] []) 14 15,.ret true,.ret false,
   .step (.endLoans [5]) 11 11,.step (.endLoans [5]) 7 7,
   .step (.endLoans [5]) 10 10,.step (.endLoans [5]) 11 11]

structure Worker (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) where
  split : Target p
  scan : Target p
  body : Body q (code split.name scan.name) 9
  pieces : Adapter.Implementation Collection.Ring.Request.shared p split.proc
  search : Scan.Worker rs p scan.proc ty

def inspect (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Option (Worker rs p q ty) := do
  let split ← target p q 0
  let scan ← target p q 4
  let body ← body? q (code split.name scan.name) 9
  return ⟨split,scan,body.down,←Collection.Ring.shared? p split.proc,←Scan.inspect rs p scan.proc ty⟩

def found (r : Query k) := ∃ i, i < r.ring.len ∧ r.match_ i

theorem either (r : Query k) : found r ↔ Scan.found r r.front ∨ Scan.found r r.back := by
  constructor
  · rintro ⟨i,low,yes⟩
    by_cases h : i < r.ring.first
    · exact .inl ⟨i,h,by change r.match_ (0+i); simpa using yes⟩
    · right
      refine ⟨i-r.ring.first,?_,?_⟩
      · change i-r.ring.first < r.ring.len-r.ring.first; omega
      · change r.match_ (r.ring.first+(i-r.ring.first)); rwa [Nat.add_sub_of_le (by omega)]
  · have lift (w : Run r.ring) : Scan.found r w → found r := by
      rintro ⟨i,low,yes⟩
      exact ⟨_,by have := w.logical; omega,yes⟩
    exact fun h => h.elim (lift r.front) (lift r.back)

variable (g : Worker rs p q ty) (r : Query g.search.key)
private def start := (Bank.empty.set 0 (ref r.ring.value)).set 1 (ref r.needle)
private def reading :=
  (((((start g r).set 5 (ref r.ring.storage)).set 6 (reg r.ring.head)).set 7 (reg r.ring.first)).set 8 (reg 0)).set 9 (reg r.ring.second)

private theorem check : At p r.policy q 12 4 r.mem (reading g r) (Slices.decision r.args r.mem (found r)) := by
  let b := g.body
  obtain ⟨_,hit,ran,seen⟩ := Scan.run g.search r r.front
  refine At.call g.scan (b.site 4) (·.put 10 (StructuralKeys.bit hit)) ran rfl (restore_set rfl) ?_
  refine At.write (b.site 5) 11 (StructuralKeys.bit hit) rfl ?_
  let tested := ((reading g r).put 10 (StructuralKeys.bit hit)).put 11 (StructuralKeys.bit hit)
  refine At.advance (b.site 6) (ok:=hit) (t:=tested) (after:=r.mem) (by cases hit <;> rfl) ?_
  cases hit with
  | true =>
    have present : found r := (either r).mpr (.inl (seen.mp rfl))
    refine At.clear (b.site 13) 5 rfl ?_
    refine At.write (b.site 7) 2 1 rfl ?_
    exact At.finish (b.site 8) (r.args (word 1)) rfl ⟨true,rfl,rfl,rfl,by simp [present]⟩
  | false =>
    have absent : ¬Scan.found r r.front := by simpa using seen.symm
    obtain ⟨_,found_,ran,yes⟩ := Scan.run g.search r r.back
    refine At.call g.scan (b.site 9) (·.put 2 (StructuralKeys.bit found_)) ran rfl (restore_set rfl) ?_
    refine At.clear (b.site 14) 5 rfl ?_
    exact At.finish (b.site 10) (r.args (word (StructuralKeys.bit found_))) rfl
      ⟨found_,rfl,rfl,rfl,by simpa [either,absent] using yes⟩

theorem run : Produces p r.policy (Machine.frame q (r.args none)) r.mem (Slices.decision r.args r.mem (found r)) := by
  let b := g.body
  let front := some (Collection.Ring.Request.piece r.ring.head r.ring.first)
  let back := some (Collection.Ring.Request.piece 0 r.ring.second)
  let t := (((start g r).set 4 back).set 5 (ref r.ring.storage)).set 6 (reg r.ring.head)
  refine Produces.start b (s := start g r) (n := 12) ?_ rfl
  refine At.call g.split (b.site 0) (fun s => (s.set 3 front).set 4 back)
    (g.pieces.executes r.toRequest) rfl (restore_pair rfl) ?_
  refine At.borrow (b.site 1) r.ring.storage rfl ?_
  refine At.advance (b.site 2) (ok:=true) (after:=r.mem) (t:=t.set 7 (reg r.ring.first)) rfl ?_
  exact At.advance (b.site 3) (ok:=true) rfl (check g r)

end ViveProofs.Libraries.Authored.DequeKeys.Member
