-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Frames.Entries
import ViveProofs.Parser.Headers.Signature
import Vive.Surface.Frame.Module

/-! One source declaration contributes a nonempty batch of Core
    declarations, optionally paired with retained procedure bodies. -/
namespace ViveProofs.Parser.Frames.Entries
open Vive.Surface
open Vive.Surface.Frame (Pending Entry)
open Declarations (Terminated)

def marked (op vis : String) (mobile : Bool) : List String :=
  (if (vis = "private" ∨ vis = "policy") ∧ op ≠ "resource" then [vis] else []) ++
    if mobile then ["mobile"] else []

theorem modifiers_eq : Frame.modifiers op vis b = marked op vis b := by simp [Frame.modifiers,marked]

def physical (file : Option String) (modifier : List String) (s : Cursor) (entry : Entry) (t : Cursor) :=
  ∃ d, Procedure file s d t ∧ Frame.physicalEntry modifier d = entry

def nominal (file : Option String) (modifier : List String) (s : Cursor) (entry : Entry) (t : Cursor) :=
  ∃ d, Nominals.Decl file modifier s d t ∧ {declaration := d} = entry

def Selected (file : Option String) (vis : String) (mobile : Bool) (s : Cursor) (entry : Entry) (t : Cursor) :=
  let op := (token s).text
  let marks := marked op vis mobile
  if op = "fn" then Logical file marks s entry t
  else if op = "extern" then Logical file (if vis == "pub" then ["pub"] else []) s entry t
  else if op = "proc" then physical file marks s entry t
  else if op ∈ ["struct","packed","type","record","variant","resource","host"] ∧ (token s 1).text ≠ "(" then nominal file marks s entry t
  else Directive file (if op ∈ ["import","bind"] then [] else marks) s entry t

theorem selected_iff (h : Terminated s.tokens) :
    Reads (Frame.readEntry file vis mobile) s x t ↔ Selected file vis mobile s x t := by
  unfold Selected
  simp only [Frame.readEntry,reads_bind,reads_peek,and_assoc,exists_and_left,exists_eq_left',modifiers_eq]
  by_cases fn : (token s).text = "fn"
  · simp [fn,logical_iff]
  by_cases ext : (token s).text = "extern"
  · simp [ext,logical_iff]
  by_cases proc : (token s).text = "proc"
  · have live := h.at (by simp [proc])
    simp [proc,physical,procedure_iff live,and_assoc,exists_and_left]
  by_cases group : (token s).text ∈ ["struct","packed","type","record","variant","resource","host"] <;>
    by_cases args : (token s 1).text = "(" <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at group <;>
    simp [fn,ext,proc,group,args,reads_ite,nominal,Nominals.decl_iff,directive_iff,and_assoc,exists_and_left]

theorem Selected.span (h : Selected file vis b s x t) : Span s t := by
  unfold Selected at h
  dsimp only at h
  split at h
  · exact h.span
  split at h
  · exact h.span
  split at h
  · obtain ⟨_,d,_⟩ := h; exact d.span
  split at h
  · obtain ⟨_,d,_⟩ := h; exact d.span
  · exact h.span

def isInterface (s : Cursor) := (token s).text ∈ ["interface","impl","dynamic"]

inductive Group (file : Option String) (vis : String) (mobile : Bool) (s : Cursor) : List Entry → Cursor → Prop
  | interface_ (kw : isInterface s) (read : Interfaces.Form s.frameHeaders file (vis == "private") s ds t) :
      Group file vis mobile s (ds.toList.map fun d => {declaration := d}) t
  | single (other : ¬isInterface s) (read : Selected file vis mobile s x t) :
      Group file vis mobile s [x] t

theorem group_iff (ok : Terminated s.tokens) :
    Reads (Frame.declarations file vis mobile) s xs t ↔ Group file vis mobile s xs t := by
  have kw : Frame.Interface.keywords.contains (token s).text ↔ isInterface s := by simp [isInterface,Frame.Interface.keywords]
  simp [Frame.declarations,reads_ite,Interfaces.parse_iff,selected_iff ok,and_assoc,exists_and_left,kw]
  constructor
  · rintro (⟨yes,_,read,rfl⟩ | ⟨no,_,read,rfl⟩)
    · exact .interface_ yes read
    · exact .single no read
  · intro h
    cases h with
    | interface_ yes read => exact .inl ⟨yes,_,read,rfl⟩
    | single no read => exact .inr ⟨no,_,read,rfl⟩

theorem Group.span (h : Group file vis b s xs t) : Span s t := by
  cases h with
  | interface_ _ ds => exact ds.span
  | single _ d => exact d.span

theorem Group.nonempty (h : Group file vis b s xs t) : xs ≠ [] := by
  cases h with
  | interface_ _ ds => simpa using ds.nonempty
  | single => simp

def Visibility (ordinary : Bool) (s : Cursor) (vis : String) (t : Cursor) :=
  if (token s).text ∈ ["pub","private","policy"] then (token s).text = vis ∧ advance s = t
  else (if ordinary then "private" else "") = vis ∧ s = t

theorem visibility_iff : Reads (Frame.visibility ordinary) s vis t ↔ Visibility ordinary s vis t := by
  simp [Frame.visibility,accept_bind,Visibility]
  by_cases pub : (token s).text = "pub"
  · simp [pub,and_comm]
  by_cases private_ : (token s).text = "private"
  · simp [private_,and_comm]
  by_cases policy : (token s).text = "policy" <;> simp [pub,private_,policy,and_comm]

theorem Visibility.span (h : Visibility ordinary s vis t) : Span s t := by
  unfold Visibility at h
  split at h <;> rw [←h.2]
  · exact .advance
  · exact .refl

def Mobile (s : Cursor) (b : Bool) (t : Cursor) :=
  if b then (token s).text = "mobile" ∧ advance s = t else (token s).text ≠ "mobile" ∧ s = t

private theorem mobile_iff : Reads (accept "mobile") s b t ↔ Mobile s b t := by cases b <;> simp [Mobile]

theorem Mobile.span (h : Mobile s b t) : Span s t := by
  unfold Mobile at h
  split at h <;> rw [←h.2]
  · exact .advance
  · exact .refl

def DeclarationsBatch (file : Option String) (ordinary : Bool) (s : Cursor) (xs : List Entry) (t : Cursor) :=
  if Frame.Logical.implicitHeader s.tokens s.pos then ∃ x, Logical file [] s x t ∧ [x] = xs
  else ∃ vis u, Visibility ordinary s vis u ∧ ∃ b v, Mobile u b v ∧ Group file vis b v xs t

theorem batch_iff (ok : Terminated s.tokens) : Reads (Frame.readBatch file ordinary) s xs t ↔ DeclarationsBatch file ordinary s xs t := by
  by_cases short : Frame.Logical.implicitHeader s.tokens s.pos
  · simp [Frame.readBatch,DeclarationsBatch,short,logical_iff,and_assoc,exists_and_left]
  simp only [Frame.readBatch,DeclarationsBatch,reads_bind,reads_get,short,Bool.false_eq_true,↓reduceIte,
    pure_bind,visibility_iff,mobile_iff,and_assoc,exists_and_left,exists_eq_left']
  refine exists_congr fun vis => exists_congr fun u => and_congr_right fun vh =>
    exists_congr fun b => exists_congr fun v => and_congr_right fun mh => ?_
  exact group_iff ((vh.span.trans mh.span).tokens.symm ▸ ok)

theorem DeclarationsBatch.span (h : DeclarationsBatch file ordinary s xs t) : Span s t := by
  unfold DeclarationsBatch at h
  split at h
  · obtain ⟨_,g,_⟩ := h; exact g.span
  obtain ⟨_,_,v,_,_,b,d⟩ := h
  exact (v.span.trans b.span).trans d.span

theorem DeclarationsBatch.nonempty (h : DeclarationsBatch file ordinary s xs t) : xs ≠ [] := by
  unfold DeclarationsBatch at h
  split at h
  · obtain ⟨_,_,rfl⟩ := h; simp
  obtain ⟨_,_,_,_,_,_,g⟩ := h
  exact g.nonempty

def Batch (file : Option String) (ordinary : Bool) (s : Cursor) (xs : List Entry) (t : Cursor) :=
  if (token s).text = "signature" then
    ∃ src : Array Token, ∃ u headers, TokenPrefix inHeader s src.toList u ∧
      Headers.ScopeUpdate s.frameHeaders s.path (src.push ((token u).toSite.token "<eof>")) headers ∧
      (token u).text = ";" ∧ xs = [] ∧ advance {u with frameHeaders := headers} = t
  else DeclarationsBatch file ordinary s xs t

private theorem written (f : Cursor → Cursor) (v : Unit) : Reads (modify f) s v t ↔ f s = t := by
  cases v
  exact reads_modify _

theorem entries_iff (ok : Terminated s.tokens) : Reads (Frame.readEntries file ordinary) s xs t ↔ Batch file ordinary s xs t := by
  by_cases sig : (token s).text = "signature"
  · simp [Frame.readEntries,Batch,sig,takePrefix_iff,lift_iff,Headers.scope_iff,written,inHeader,and_assoc,exists_and_left]
    unfold inHeader
    simp [token,and_comm,and_left_comm,and_assoc]
  · simp [Frame.readEntries,Batch,sig,batch_iff ok,and_assoc,exists_and_left]

theorem Batch.span (h : Batch file ordinary s xs t) : Span s t := by
  unfold Batch at h
  split at h
  · obtain ⟨_,u,scope,raw,_,_,_,rfl⟩ := h
    exact raw.span.trans ⟨rfl,Nat.le_succ u.pos⟩
  · exact h.span

theorem Batch.nonempty (h : Batch file ordinary s xs t) : xs ≠ [] ↔ (token s).text ≠ "signature" := by
  unfold Batch at h
  split at h
  · obtain ⟨_,_,_,_,_,_,rfl,_⟩ := h
    simp_all
  · exact ⟨fun _ => by assumption, fun _ => h.nonempty⟩

end ViveProofs.Parser.Frames.Entries
