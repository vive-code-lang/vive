-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Names
import ViveProofs.Effects.Publication
import ViveProofs.Parser.Declarations.Document

namespace ViveProofs.Effects.Link
open Vive.Surface
open ViveProofs.Parser
open ViveProofs.Parser.Declarations
open Symbols (Simple)

private abbrev Clean := Inference.Persistence.Plain

private theorem joined (x : Clean s) (y : Clean t) : Clean (s ++ "." ++ t) := by
  simp [Clean,Inference.Persistence.Plain]
  exact ⟨x,y⟩

private theorem fields_clean (read : Fields s xs t) (names : PlainNames s) (head : Clean name) :
    Clean (spelling name xs) := by
  induction read generalizing name with
  | stop _ => exact head
  | cons _ valid _ ih =>
    have next := names.span .advance
    exact ih (next.span .advance) (joined head (Symbols.simple (next _ valid)).1)

theorem path_clean (path : ViveProofs.Parser.Path s n t) (names : PlainNames s) : Inference.Persistence.Plain n.text := by
  obtain ⟨name,xs,fields,rfl⟩ := path
  exact fields_clean fields (names.span .advance) (Symbols.simple (names _ name)).1

private theorem retained (r : Retained pos s f t) : Mask (mask f.effects) := by rw [r.2]; exact .inl rfl

private theorem callable (h : Call forms pub pos role s f t) : Mask (mask f.effects) := by
  cases h with
  | redirect _ route =>
    cases route with
    | operation _ _ _ _ tail => exact retained tail
    | forwarding => exact .inl rfl
  | lexical _ _ _ route =>
    cases route with | body _ _ _ _ tail => exact retained tail
  | value proc =>
    obtain ⟨_,_,_,⟨_,_,_,effects,_,_⟩,tail⟩ := proc
    cases tail <;> exact parsed_mask effects

def Heading (token : Token) (val : DeclValue) :=
  ∀ fn, val = .function fn → Simple token.text ∧ Mask (mask fn.effects)

private theorem nominal (h : Nominal k s (.function f) t) : False := by
  cases h <;> rename_i h <;> cases h

theorem item_heading (read : Item completeBodies path role s d t) (names : PlainNames s) :
    Heading d.name d.value := by
  obtain ⟨vis,body⟩ := read
  have plain := names.span vis.span
  intro fn val
  cases body with
  | nominal _ _ got =>
    simp only [Vive.Surface.Parser.located] at val
    rw [val] at got
    exact (nominal got).elim
  | projection _ read => cases read; cases val
  | callable _ key tail =>
    cases DeclValue.function.inj val
    exact ⟨Symbols.simple (plain _ key),callable tail⟩
  | implementation _ read => cases read; cases val
  | frame _ read =>
    cases read with
    | parsed _ _ name _ =>
      cases DeclValue.function.inj val
      exact ⟨Symbols.lexical name,.inl rfl⟩

private theorem checked_items (read : Items completeBodies path role s ds t) (ctx : Parser.Ordinary s)
    (last : Terminated s.tokens) (names : PlainNames s) : ∀ d ∈ ds, Heading d.name d.value := by
  induction read with
  | stop _ => simp
  | next _ first _ ih =>
    have span := first.completeSpan ctx last
    rw [List.forall_mem_cons]
    exact ⟨item_heading first names,ih (ctx.next span) (by rwa [span.tokens]) (names.span span)⟩

/-- The parsed name claims are distinct. Each callable has a
    lexical identifier and an optional empty or singleton grant. -/
structure ModuleNames (m : ParsedModule) : Prop where
  path : Inference.Persistence.Plain m.name.text
  distinct : Distinct m.declarations.toList
  heading : ∀ d ∈ m.declarations, Heading d.name d.value

theorem document_names (doc : Document path text role m) : ModuleNames m := by
  obtain ⟨tokens,t,input,form⟩ := doc
  obtain ⟨_,name,_,deps,items,unique⟩ := form
  have begin : PlainNames (start path tokens) := start_plain
  have first : Span (start path tokens) _ := .advance
  have prefix_ := ((first.trans name.span.1).trans .advance).trans deps.span
  have ctx := source_ordinary input
  refine ⟨path_clean name (begin.span first),unique,?_⟩
  intro d mem
  apply checked_items items (ctx.next (prefix_.trans recordCalls_span)) ?_
    (begin.span (prefix_.trans recordCalls_span)) d (Array.mem_toList.mpr mem)
  rw [(prefix_.trans recordCalls_span).tokens]
  exact terminated input

end ViveProofs.Effects.Link
