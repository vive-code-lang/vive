-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Ordinary.Admissible
import ViveProofs.CoreSyntax.Protocol.Clauses

/-! The physical source interval excludes generated private
    names from result tokens. Successful linking supplies the
    actual procedure name and the three ordinary clause derivations. -/
namespace ViveProofs.CoreSyntax.Ebnf.Ordinary
open Vive.Source (Declaration Procedure sourceHeader)
open Linked (AuthoredWorker)
open Grammar (Rules)
open Grammar.Rule (ref)

private theorem outputs (out : Header.ExitClause words_ edge) : edge.fields ⊆ words_ := by
  rcases out with ⟨_,rfl⟩ | ⟨_,_,⟨_,empty⟩ | ⟨_,_,eq⟩⟩
  · exact fun _ m => List.mem_cons_of_mem _ m
  · rw [empty]; simp
  · rw [eq]; exact fun _ m => m

private theorem tail_kept (ws : List String) : ws.tail ⊆ sourceHeader ws := by
  unfold sourceHeader
  split
  · exact fun _ hit => hit
  have sub : ws.tail ⊆ ws := by cases ws <;> simp
  split
  · exact fun _ hit => List.mem_cons_of_mem _ (sub hit)
  · exact sub

private theorem tokens (parsed : Header.Declared ws p) :
    p.frame.ok.fields ++ p.frame.err.fields ⊆ sourceHeader ws := by
  obtain ⟨pre,c,rfl,_,_,_,yes,no,_,y,n,shape⟩ := Protocol.source_clauses parsed
  rw [shape]
  intro w mem
  apply tail_kept
  rcases List.mem_append.mp mem with a | b
  · have hit := outputs y a
    cases pre <;> cases grouped : c.grouped <;> simp [Segments.words, Segments.inputs,grouped,hit]
  · have hit : w ∈ c.no := by
      rw [←Header.suffix c.no]
      exact List.mem_append_left _ (outputs n b)
    cases pre <;> cases grouped : c.grouped <;> simp [Segments.words, Segments.inputs,grouped,hit]

def Literal (d : Declaration) (p : Procedure) :=
  Header.Declared d.header.words p ∧ ∃ chars, Unicode.Sentence chars (sourceHeader d.header.words)

theorem Literal.spellable (lit : Literal d p) : Spellable p.frame := by
  obtain ⟨src,_,words_⟩ := lit
  exact fun _ mem => Schemas.Groups.lexical_key words_ (tokens src mem)

theorem literal (site : File.Site file rows d) (hit : d.procedure = some p) : Literal d p := by
  obtain ⟨_,head,_,_,_,_,i,_⟩ := site
  obtain ⟨_,sig,parsed⟩ := i.declared
  cases Option.some.inj (sig.symm.trans hit)
  unfold Literal
  rw [i.opening]
  refine ⟨parsed,head.slice.toString.toList,?_⟩
  change Unicode.Sentence _ (sourceHeader (Vive.Source.visibleHeader (File.written head)))
  rw [parsed.spelled]
  exact (Unicode.tokens_iff _).mp rfl

def Prefix (d : Declaration) := ProcedureLine.Prefix "proc" d.header.words

theorem Prefix.physical (h : Prefix d) : Linked.Physical d.header.words := by
  obtain ⟨flag,tail,src⟩ := h
  rw [src]
  cases flag
  · exact .exported
  · exact .local_

structure HeaderProof (g : Rules) (ws : List String) (proc : Procedure) where
  shape : ProcedureLine
  original : shape.words "proc" = ws
  delimiters : shape.args.canonical
  fields : shape.frame proc
  storage : Grouped g (ref "storage-header") ([shape.name] :: MethodRules.before shape)
  inputs : Written g entryClause shape.args.inputs
  success : Written g (ref "exit-list") shape.args.yes
  failure : Written g (ref "exit-list") (Header.refusal shape.args.no)
  checked : Admissible proc.frame

theorem Syntax.checked (r : Syntax g) (methods : MethodRules g) (w : AuthoredWorker ms v m d p)
    (pre : Prefix d) (lit : Literal d w.original) : Nonempty (HeaderProof g d.header.words w.original) := by
  let bare : Declaration := {header := d.header}
  have parse := (Header.declared_iff (d := bare) rfl).mpr lit.1
  obtain ⟨x,src,canon,frame⟩ := (ProcedureLine.line_iff bare (.inl rfl)).mp ⟨pre,parse⟩
  have decl : Generic x.name := by
    obtain ⟨_,has,_,ok⟩ := w.toWorker.identity
    cases Option.some.inj (has.symm.trans w.opening)
    rw [frame.1]
    exact .inr ⟨_,ok⟩
  have stored := (methods.header_form x).mpr ⟨decl,_,frame.2.2⟩
  have valid := admissible w lit.spellable (canon.2.2 _ frame.2.2)
  obtain ⟨items,yes,no,a,b,c,eq⟩ := frame.2.2
  have ok := valid
  rw [eq] at ok
  exact ⟨⟨x,src,canon,frame,stored,r.entry a ok.1,r.outputs b ok.2.1,r.outputs c ok.2.2,valid⟩⟩

theorem HeaderProof.derives (h : HeaderProof g ws proc) (r : Syntax g) (name_ : Header.Name proc.name)
    (body : ∀ row ∈ rows, BodyRow g row) : Written g (ref "procedure") (sourceHeader ws ++ FrameRules.block rows) := by
  rw [←h.original]
  exact r.derives _ (h.fields.1 ▸ name_) h.fields.2.2 h.checked body

end ViveProofs.CoreSyntax.Ebnf.Ordinary
