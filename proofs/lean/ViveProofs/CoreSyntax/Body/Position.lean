-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Scan

/-! C-LEX-001. A source label addresses the first instruction after
    lowering the preceding physical lines. This counts every instruction
    inserted by an earlier expansion, including result writebacks. -/
namespace ViveProofs.CoreSyntax.Body
open Vive.Core
open Vive.Frontend.Body
open Vive.Frontend.Header (Resolve)

def Position (resolve : Resolve) (records : List Record) (fields : List ByteFields)
    (r : Reader) (lines : List Line) (name : String) (pc : Nat) : Prop :=
  ∃ before line after mid, lines = before ++ line :: after ∧ writtenLabel line = some name ∧
    scan resolve records fields r before = .ok mid ∧ mid.proc.body.size = pc

private theorem cons_iff (advance : step resolve records fields r ln = .ok mid) :
    Position resolve records fields r (ln :: rest) name pc ↔
      (writtenLabel ln = some name ∧ r.proc.body.size = pc) ∨ Position resolve records fields mid rest name pc := by
  constructor
  · rintro ⟨_ | ⟨head,t⟩,line,tail,s,eq,mark,read,at_⟩
    · cases eq
      cases read
      exact .inl ⟨mark,at_⟩
    · obtain ⟨rfl,rest⟩ := List.cons.inj eq
      refine .inr ⟨t,line,tail,s,rest,mark,?_,at_⟩
      simpa [scan,advance,bind,Except.bind] using read
  · rintro (⟨mark,at_⟩ | ⟨before,line,after,s,eq,mark,read,at_⟩)
    · exact ⟨[],ln,rest,r,rfl,mark,rfl,at_⟩
    · exact ⟨ln :: before,line,after,s,by simp [eq],mark,by simpa [scan,advance,bind,Except.bind] using read,at_⟩

theorem scan_positions (read : scan resolve records fields r lines = .ok out) :
    (name,pc) ∈ visible out.proc.labels ↔
      (name,pc) ∈ visible r.proc.labels ∨ Position resolve records fields r lines name pc := by
  induction lines generalizing r with
  | nil => cases read; simp [Position]
  | cons ln rest ih =>
    unfold scan at read
    rw [List.foldlM_cons] at read
    obtain ⟨mid,s,t⟩ := Result.bind_ok read
    rw [ih t,(step_progress s).labels,List.mem_append,cons_iff s]
    cases writtenLabel ln <;> simp [eq_comm,or_left_comm,or_assoc]

theorem finish_iff : finish loc p = .ok q ↔ p.body ≠ #[] ∧ (∀ addr ∈ p.labels, addr.2 < p.body.size) ∧
    q = {p with labels := p.labels.reverse} := by
  unfold finish
  cases empty : p.body.isEmpty
  · have body := Array.isEmpty_eq_false_iff.mp empty
    have bound : (p.labels.any fun a => a.2 ≥ p.body.size) = false ↔ ∀ addr ∈ p.labels, addr.2 < p.body.size := by
      simp only [List.any_eq_false,decide_eq_true_eq,Nat.not_le]
    rw [← bound]
    cases p.labels.any fun a => a.2 ≥ p.body.size <;> simp [body,pure,Except.pure,throw,bind,Except.bind,eq_comm]
  · have body : p.body = #[] := by simpa using empty
    simp [body,throw,bind,Except.bind]

theorem read_parts : read resolve records fields loc p body = .ok q ↔
    ∃ out, scan resolve records fields (start p) body.toList = .ok out ∧
      (out.priorities.isEmpty ∧ out.proc.body ≠ #[]) ∧
      (∀ addr ∈ out.proc.labels, addr.2 < out.proc.body.size) ∧ q = {out.proc with labels := out.proc.labels.reverse} := by
  unfold Vive.Frontend.Body.read scan
  rw [Header.bind_iff,← Array.foldlM_toList]
  apply exists_congr
  intro r
  cases e : r.priorities.isEmpty <;> simp [pure,Except.pure,e,finish_iff,throw,bind,Except.bind]

structure Finished (p : Proc) (body : Array Line) (q : Proc) : Prop where
  header : Body.header q = Body.header p
  code : p.body.toList <+: q.body.toList
  nonempty : q.body ≠ #[]
  bounds : ∀ addr ∈ q.labels, addr.2 < q.body.size
  order : (visible q.labels).map Prod.fst = (visible p.labels.reverse).map Prod.fst ++ names body.toList
  unique : (names body.toList).Nodup

theorem finished (h : read resolve records fields loc p body = .ok q) : Finished p body q := by
  obtain ⟨r,scan_,⟨_,code⟩,bounds,rfl⟩ := read_parts.mp h
  have s := scanned scan_
  refine ⟨s.header,s.code,code,?_,?_,s.unique⟩
  · simpa using bounds
  · simp [List.map_reverse,s.order,start]

theorem read_positions (empty : p.labels = []) (h : read resolve records fields loc p body = .ok q) :
    (name,pc) ∈ visible q.labels ↔ Position resolve records fields (start p) body.toList name pc := by
  obtain ⟨r,s,_,_,rfl⟩ := read_parts.mp h
  change (name,pc) ∈ visible r.proc.labels.reverse ↔ _
  rw [visible_reverse,List.mem_reverse,scan_positions s]
  simp [start,empty,visible]

theorem read_at (empty : p.labels = []) (h : read resolve records fields loc p body = .ok q)
    (split : body.toList = before ++ line :: rest) (label : writtenLabel line = some name) :
    ∃ r, scan resolve records fields (start p) before = .ok r ∧ Header.Name name ∧
      (name,r.proc.body.size) ∈ q.labels ∧ r.proc.body.size < q.body.size := by
  obtain ⟨_,s,_⟩ := read_parts.mp h
  rw [split,scan,List.foldlM_append] at s
  obtain ⟨r,read,_⟩ := Result.bind_ok s
  have hit := (read_positions empty h).mpr ⟨before,line,rest,r,split,label,read,rfl⟩
  obtain ⟨addr,valid⟩ := visible_iff.mp hit
  exact ⟨r,read,valid,addr,(finished h).bounds _ addr⟩

end ViveProofs.CoreSyntax.Body
