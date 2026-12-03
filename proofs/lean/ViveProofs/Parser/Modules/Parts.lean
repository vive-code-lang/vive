-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Modules.Publication

/-! The paired reader starts with an ordinary module preamble. Both
    projections retain source order, and the value result records the
    statement heads and calls of the final cursor. -/
namespace ViveProofs.Parser.Modules
open Vive.Surface (Token Cursor Parse Decl ImportDecl ModuleRole ModuleParts)
open Vive.Surface.Parser (readParts parseParts readImports readItems)
open Declarations (start assembled except_bind_ok)

def record (mixed : Bool) (role : ModuleRole) (imports : Array ImportDecl) (s : Cursor) :=
  if mixed || !imports.isEmpty || role == .implementation then {s with collectedCalls := some []} else s

theorem record_span : Span s (record mixed role imports s) := by
  unfold record
  split
  · exact ⟨rfl,by simp⟩
  · exact .refl

inductive Header (s : Cursor) : Token → Cursor → Prop
  | named (kw : (token s).text = "module") (name : Path (advance s) n u) (semi : (token u).text = ";") :
      Header s n (advance u)

theorem Header.span (h : Header s n t) : Span s t := by
  cases h with | named _ name => exact (Span.advance.trans name.span.1).trans .advance

inductive Form (mixed : Bool) (path : String) (role : ModuleRole) (file : Option String) (s : Cursor) :
    ModuleParts → Cursor → Prop
  | source (header : Header s n u) (deps : Imported mixed file u imps p v)
      (decls : Defined file path role mixed p (record mixed role imps v) ds q t) :
      Form mixed path role file s ⟨assembled n imps ds t,q⟩ t

private theorem calls_iff (p : Parse α) : Reads (if mixed || !imports.isEmpty || role == .implementation then
    modify (fun s : Cursor => {s with collectedCalls := some []}) >>= (fun _ => p) else p) s a t ↔
    Reads p (record mixed role imports s) a t := by
  unfold record
  split <;> rfl

private theorem itemReady (ok : Context s) (h : Header s n u) (imports : Imported mixed file u imps p v) :
    Ready file p (record mixed role imps v) := by
  have ready := imports.ready (ok.next h.span)
  exact ⟨ready.1,ready.2.next record_span⟩

theorem form_iff (ok : Context s) : Reads (readParts path role file mixed) s m t ↔ Form mixed path role file s m t := by
  simp only [readParts,reads_bind,reads_expect,reference_iff,reads_pure,Prod.exists,reads_get,pure_bind,calls_iff,
    and_assoc,exists_and_left,exists_eq_left']
  simp
  constructor
  · rintro ⟨kw,n,u,name,semi,imps,p,v,deps,ds,q,entries,rfl⟩
    have head := Header.named kw name semi
    have imports := (imported_iff (ok.next head.span)).mp deps
    exact .source head imports ((defined_iff (itemReady ok head imports)).mp entries)
  · rintro ⟨head,deps,defs⟩
    have imports := (imported_iff (ok.next head.span)).mpr deps
    have decls := (defined_iff (itemReady ok head deps)).mpr defs
    cases head with | named kw name semi => exact ⟨kw,_,_,name,semi,_,_,_,imports,_,_,decls,rfl⟩

theorem Form.span (h : Form mixed path role file s m t) (ok : Context s) : Span s t := by
  cases h with
  | source head imports defs =>
    have valid := (itemReady (role := role) ok head imports).2
    exact ((head.span.trans imports.span).trans record_span).trans (defs.span valid)

theorem Form.eof (h : Form mixed path role file s m t) : (token t).text = "<eof>" := by
  obtain ⟨_,_,_,rows,_⟩ := h
  simpa using rows.end_

theorem Form.distinct (h : Form mixed path role file s m t) : Declarations.Distinct m.values.declarations.toList := by
  cases h with | source _ _ defs => exact defs.distinct

theorem Form.member (h : Form mixed path role file s m t) (ok : Context s) (mem : d ∈ m.values.declarations) :
    ∃ u v, Span s u ∧ Declarations.Item Declarations.completeBodies path role u d v ∧ Span v t := by
  cases h with
  | source head imports defs =>
    have valid := (itemReady (role := role) ok head imports).2
    obtain ⟨_,_,before,decl,after⟩ := defs.member valid mem
    exact ⟨_,_,((head.span.trans imports.span).trans record_span).trans before,decl,after⟩

theorem Form.header (h : Form mixed path role file s m t) : ∃ u, Header s m.values.name u := by
  cases h with | source head => exact ⟨_,head⟩

theorem parts_iff (ok : Context (start path ts)) : parseParts path ts role file mixed = .ok m ↔
    ∃ t, Form mixed path role file (start path ts) m t := by
  simp only [parseParts,except_bind_ok,Prod.exists,finish_iff,pure,Except.pure,Except.ok.injEq]
  change (∃ a t, Reads (readParts path role file mixed) (start path ts) a t ∧ a = m) ↔ _
  simp only [form_iff ok,exists_and_right,exists_eq_right]

end ViveProofs.Parser.Modules
