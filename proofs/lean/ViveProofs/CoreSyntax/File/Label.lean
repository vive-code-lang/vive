-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Inputs
import ViveProofs.CoreSyntax.File.Position
import ViveProofs.CoreSyntax.Body.Position

/-! Map a label on an authored file row to the next instruction
    position in the body reader, accounting for all expansions
    of statements on previous physical rows. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Core (ByteFields Record Proc Line)
open Vive.Frontend (locatedLine)
open Vive.Frontend.Header (Resolve)
open Vive.Source.Rows (Row)

def bodyLine (path : String) (file : Option String) (r : Row) := locatedLine path (lineAt file r)

def bodyLines (path : String) (file : Option String) (rs : List Row) :=
  (retained file rs).map (locatedLine path)

private theorem line_cons (r : Row) : bodyLines path file (r::rs) =
    if written r = [] then bodyLines path file rs else bodyLine path file r :: bodyLines path file rs := by
  by_cases h : written r = [] <;> simp [bodyLines,retained,h,bodyLine]

private theorem lines_append (a b : List Row) :
    bodyLines path file (a ++ b) = bodyLines path file a ++ bodyLines path file b := by
  simp [bodyLines,retained]

private theorem line_split (h : bodyLines path file rs = before ++ line :: after) :
    ∃ pre r post, rs = pre ++ r :: post ∧ written r ≠ [] ∧ bodyLines path file pre = before ∧ bodyLine path file r = line := by
  induction rs generalizing before with
  | nil => simp [bodyLines,retained] at h
  | cons x xs ih =>
    rw [line_cons] at h
    by_cases blank : written x = []
    · rw [if_pos blank] at h
      obtain ⟨pre,r,post,rfl,full,t,eq⟩ := ih h
      exact ⟨x::pre,r,post,rfl,full,by rw [line_cons,if_pos blank,t],eq⟩
    rw [if_neg blank] at h
    cases before with
    | nil => exact ⟨[],x,xs,rfl,blank,rfl,(List.cons.inj h).1⟩
    | cons l ls =>
      obtain ⟨rfl,rest⟩ := List.cons.inj h
      obtain ⟨pre,r,post,rfl,full,t,eq⟩ := ih rest
      exact ⟨x::pre,r,post,rfl,full,by rw [line_cons,if_neg blank,t],eq⟩

theorem Interval.body (i : Interval file head rows d) (path : String) :
    (d.body.map (locatedLine path)).toList = bodyLines path file rows := by
  simp [bodyLines,←i.instructions]

def Label (resolve : Resolve) (records : List Record) (fields : List ByteFields) (p : Proc)
    (path : String) (file : Option String) (body : List Row) (name : String) (pc : Nat) :=
  ∃ before at_ after state, body = before ++ at_ :: after ∧ written at_ ≠ [] ∧
    Body.writtenLabel (bodyLine path file at_) = some name ∧
    Body.scan resolve records fields (Vive.Frontend.Body.start p) (bodyLines path file before) = .ok state ∧
    state.proc.body.size = pc

theorem Interval.labels_iff (i : Interval file head rows d) (empty : p.labels = [])
    (read : Vive.Frontend.Body.read resolve records fields loc p (d.body.map (locatedLine path)) = .ok q) :
    (name,pc) ∈ Body.visible q.labels ↔ Label resolve records fields p path file rows name pc := by
  rw [Body.read_positions empty read,i.body]
  constructor
  · rintro ⟨before,line,after,state,h,marker,scan,size⟩
    obtain ⟨pre,r,post,eq,full,t,mark⟩ := line_split h
    exact ⟨pre,r,post,state,eq,full,mark ▸ marker,t ▸ scan,size⟩
  · rintro ⟨pre,r,post,state,rfl,full,marker,scan,size⟩
    rw [lines_append,line_cons,if_neg full]
    exact ⟨_,_,_,state,rfl,marker,scan,size⟩

end ViveProofs.CoreSyntax.File
