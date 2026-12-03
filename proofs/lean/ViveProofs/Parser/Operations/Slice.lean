-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operations.Module
import ViveProofs.Parser.Declarations.Sentinel

/-! The retained slice ends after its balanced closing brace and
optional semicolon, strictly before the file's unique end marker. -/
namespace ViveProofs.Parser
open Vive.Surface (Token)

private theorem segment (limit : i+n ≤ ts.size) : Segment ts i ((ts.toList.drop i).take n) (i+n) := by
  induction n generalizing i with
  | zero => simpa using (Segment.nil (ts := ts) (i := i))
  | succ n ih =>
    have pos : i < ts.size := by omega
    have tail := ih (i := i+1) (by omega)
    rw [List.drop_eq_getElem_cons (show i < ts.toList.length by simpa)]
    simpa [pos,Nat.add_right_comm,Nat.add_assoc] using tail.next

theorem Segment.extract (order : i ≤ j) (limit : j ≤ ts.size) :
    Segment ts i (ts.extract i j).toList j := by
  have eq : i+(j-i) = j := by omega
  simpa [eq,Array.toList_extract,List.extract] using (segment (ts := ts) (i := i) (n := j-i) (by omega))

namespace Declarations

theorem Terminated.clean (marked : Terminated ts) (limit : j < ts.size) :
    ∀ tok ∈ (ts.extract i j).toList, tok.text ≠ "<eof>" := by
  intro tok member end_
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp member
  rw [Array.getElem?_toList] at at_
  rw [Array.getElem?_extract] at at_
  split at at_
  · have := (marked.index at_).mp end_
    omega
  · cases at_

private theorem Group.closed (h : Group "{" "}" s t) (marked : Terminated t.tokens) : t.pos < t.tokens.size := by
  obtain ⟨_,n,extent,rfl⟩ := h
  change Terminated s.tokens at marked
  change n < s.tokens.size
  have bound := extent.bounds
  have close := extent.closing
  by_cases pos : n < s.tokens.size
  · exact pos
  have eq : n = s.tokens.size := by omega
  rw [eq,←Array.back?_eq_getElem?,marked.back] at close
  simp at close

private theorem Branches.closed (h : Branches s t) (marked : Terminated t.tokens) : t.pos < t.tokens.size := by
  cases h with
  | failure _ b | success b | both _ _ b => exact b.closed marked

private theorem Retained.closed (h : Retained n s f t) (marked : Terminated t.tokens) : t.pos < t.tokens.size := by
  obtain ⟨⟨u,b,rfl⟩,_⟩ := h
  have prior : Terminated u.tokens := (finishAt_span (s := u)).tokens ▸ marked
  have pos := b.closed prior
  unfold finishAt
  split
  · rename_i semi
    have word := beq_iff_eq.mp semi
    change u.pos+1 < u.tokens.size
    by_cases step : u.pos+1 < u.tokens.size
    · exact step
    have eof := (prior.index (Array.getElem?_eq_getElem pos)).mpr (by omega)
    simp [token,pos,eof] at word
  · exact pos

private theorem Retained.extract (h : Retained n s f t) (op : f.body = .operation raw) (marked : Terminated t.tokens) :
    raw = t.tokens.extract n t.pos ∧ t.pos < t.tokens.size := by
  exact ⟨by simpa [h.2] using op.symm,h.closed marked⟩

theorem Call.extract (c : Call forms pub n role s f t) (op : f.body = .operation raw) (marked : Terminated t.tokens) :
    raw = t.tokens.extract n t.pos ∧ t.pos < t.tokens.size := by
  cases c with
  | value p => simpa [Ordinary,op] using p.ordinaryBody
  | lexical _ _ _ tail =>
    obtain ⟨_,_,_,_,b⟩ := tail
    exact b.extract op marked
  | redirect _ r =>
    cases r with
    | forwarding => cases op
    | operation _ _ _ _ b => exact b.extract op marked

theorem Item.extract (item : Item parserBodies path role s d t) (op : Operations.Retains d raw)
    (marked : Terminated s.tokens) : raw = s.tokens.extract s.pos t.pos ∧ t.pos < s.tokens.size := by
  obtain ⟨f,eq,body⟩ := op
  have valid : Unframed d.value := by simp [eq,Unframed,body]
  have same := (item.span valid).tokens
  rw [←same] at marked ⊢
  obtain ⟨_,form⟩ := item
  cases form with
  | frame _ read => exact (frame_special read valid).elim
  | projection _ p => cases p; cases eq
  | nominal _ _ p =>
    cases p with
    | domain r | record r | sum r | resource r => cases r; cases eq
  | implementation _ p => cases p; cases eq
  | callable _ _ c =>
    cases eq
    exact c.extract body marked

theorem Item.checkedOperation (item : Item parserBodies path role s d t) (op : Operations.Retains d raw)
    (member : d ∈ m.declarations)
    (checked : Operations.Validated path m)
    (shapes : Grammar.Supplies g Operations.operationShapes) (safe : excludesSentinel g) (marked : Terminated s.tokens) :
    Syntax g (.ref "declaration") s t := by
  obtain ⟨_,parsed,valid⟩ := checked d member raw op
  obtain ⟨rfl,limit⟩ := item.extract op marked
  obtain ⟨fn,eq,body⟩ := op
  have span := item.span (by simp [eq,Unframed,body])
  exact ⟨span.tokens,_,Segment.extract span.forward (Nat.le_of_lt limit),
    parsed.derives valid shapes safe (marked.clean limit)⟩

end Declarations
end ViveProofs.Parser
