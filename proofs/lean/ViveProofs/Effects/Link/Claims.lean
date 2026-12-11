-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Graph

/-! Projection expansion emits the same ordered names that the
    declaration reader claimed, including every grouped member. -/
namespace ViveProofs.Effects.Link
open Vive.Surface
open ViveProofs.Parser
open ViveProofs.Parser.Declarations
open Symbols (Simple)
open Vive.Core.Result (bind_ok)

private theorem name_simple (h : LocatedName s t u) (plain : PlainNames s) : Simple t.text := by
  cases h with | token ok => exact Symbols.simple (plain _ ok)

private theorem comma_names (read : Commas LocatedName s xs t) (plain : PlainNames s) : ∀ n ∈ xs, Simple n.text := by
  induction read with
  | stop => simp
  | more _ take _ ih =>
    have next := plain.span .advance
    exact List.forall_mem_cons.mpr ⟨name_simple take next,ih (next.span take.span)⟩

private theorem listed (read : Separated LocatedName s xs t) (plain : PlainNames s) : ∀ n ∈ xs, Simple n.text := by
  cases read with
  | first take rest => exact List.forall_mem_cons.mpr ⟨name_simple take plain,comma_names rest (plain.span take.span)⟩

private theorem nominal_nonprojection (h : Nominal k s v t) : ∀ ns ty, v ≠ .projection ns ty := by
  cases h <;> rename_i h <;> cases h <;> simp

private theorem scalar_name (h : ∀ ns ty, v ≠ .projection ns ty) : Vive.Surface.Parser.entries n v = #[n] := by
  cases v <;> first | rfl | exact (h _ _ rfl).elim

theorem item_names (read : Item completeBodies path role s d t) (plain : PlainNames s) : ∀ n ∈ namesOf d, Simple n := by
  obtain ⟨vis,body⟩ := read
  have next := plain.span vis.span
  cases body with
  | nominal _ name h =>
    simp [namesOf,Vive.Surface.Parser.located,scalar_name (nominal_nonprojection h)]
    exact Symbols.simple (next.span .advance _ name)
  | projection _ part =>
    cases part with
    | group _ _ take _ _ _ _ =>
      simp only [namesOf,Vive.Surface.Parser.located,Vive.Surface.Parser.entries,List.forall_mem_map]
      exact listed take ((next.span .advance).span .advance)
  | implementation _ part =>
    cases part with
    | defined _ take _ _ =>
      simp [namesOf,Vive.Surface.Parser.located,Vive.Surface.Parser.entries]
      exact name_simple take (next.span .advance)
  | callable _ name _ =>
    simp [namesOf,Vive.Surface.Parser.located,Vive.Surface.Parser.entries]
    exact Symbols.simple (next _ name)
  | frame _ part =>
    cases part with
    | parsed _ _ name _ =>
      simp [namesOf,Vive.Surface.Parser.located,Vive.Surface.Parser.entries]
      exact Symbols.lexical name

theorem document_labels (doc : Modules.Document label text file m p) : ∀ n ∈ declaredNames m.declarations.toList, Simple n := by
  intro n mem
  obtain ⟨d,hit,here⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,_,_,span,take⟩ := doc.member (Array.mem_toList.mp hit)
  exact item_names take (start_plain.span span) _ here

private theorem appends {α β γ : Type} {act : α → β → Except String (ForInStep β)} {xs : Array α} {init out : β}
    (proj : β → List γ) (adds : α → List γ) (run : forIn xs init act = .ok out)
    (one : ∀ x a b, act x a = .ok b → ∃ z, b = .yield z ∧ proj z = proj a ++ adds x) :
    proj out = proj init ++ xs.toList.flatMap adds := by
  rw [←Array.forIn_toList] at run
  generalize xs.toList = inputs at *
  induction inputs generalizing init with
  | nil => cases run; simp
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,step,rest⟩ := bind_ok run
    obtain ⟨_,rfl,add⟩ := one _ _ _ step
    rw [ih rest,add,List.append_assoc,List.flatMap_cons]

def labels (xs : Array Decl) := xs.toList.map (·.name.text)

theorem projection_labels (ok : Operations.expandProjections path m provider opts = .ok out) :
    labels out.declarations = declaredNames m.declarations.toList := by
  unfold Operations.expandProjections at ok
  dsimp only at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨_,build,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    refine appends labels namesOf build ?_
    intro x before result ok
    split at ok
    · rename_i ns ty h
      obtain ⟨next,each,ok⟩ := bind_ok ok
      cases Except.ok.inj ok
      refine ⟨_,rfl,?_⟩
      rw [namesOf,h,Vive.Surface.Parser.entries,List.map_eq_flatMap]
      refine appends labels (fun t : Token => [t.text]) each ?_
      intro n xs out ok
      split at ok
      · obtain ⟨_,_,ok⟩ := bind_ok ok
        split at ok
        · split at ok
          · cases Except.ok.inj ok
            exact ⟨_,rfl,by simp [labels]⟩
          · cases ok
        · cases ok
      · cases ok
    · rename_i no
      cases Except.ok.inj ok
      exact ⟨_,rfl,by simp [labels,namesOf,scalar_name no]⟩
  · rename_i none_
    cases Except.ok.inj ok
    unfold labels declaredNames
    rw [List.map_eq_flatMap]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro d hit
    have no : ∀ ns ty, d.value ≠ .projection ns ty := by
      intro ns ty pos
      apply none_
      exact Array.any_eq_true'.mpr ⟨d,Array.mem_toList.mp hit,by simp [pos]⟩
    simp [namesOf,scalar_name no]

structure Identifiers (g : ModuleGraph) : Prop where
  modules : (Capture.names g.modules).Nodup
  plain : ∀ u ∈ g.modules, Inference.Persistence.Plain u.parsed.name.text
  distinct : ∀ u ∈ g.modules, (labels u.parsed.declarations).Nodup
  simple : ∀ u ∈ g.modules, ∀ d ∈ u.parsed.declarations, Simple d.name.text

private theorem unit_claims (ok : Visibility.expand provider opts u = .ok v) :
    v.parsed.name = u.parsed.name ∧ labels v.parsed.declarations = declaredNames u.parsed.declarations.toList := by
  obtain ⟨m,done_,eq⟩ := bind_ok ok
  cases Except.ok.inj eq
  exact ⟨(Effects.Visibility.expands_unit ok).name,projection_labels done_⟩

/-- Every module has its own parse witness and the graph assigns distinct module names. -/
structure Documents (g : ModuleGraph) : Prop where
  names : (Capture.names g.modules).Nodup
  syntax_ : ∀ u ∈ g.modules, ∃ frame, Modules.Document u.label u.source u.path u.parsed frame

theorem restored_documents (restore_ : ModuleGraph.restore c docs = .ok g) : Documents g :=
  ⟨(Capture.restore_provenance restore_).namesUnique, fun _ mem => ⟨_,(Capture.restore_document restore_ mem).2⟩⟩

theorem Documents.expanded (docs : Documents g) (read : Visibility.Expansion g xs provider options) :
    Identifiers {g with modules := xs} := by
  have pair := (ViveProofs.Surface.Rewrite.mapM_ok ..).mp read
  have names : Capture.names xs = Capture.names g.modules := by
    unfold Capture.names
    rw [←Array.toList_map,←Array.toList_map]
    congr 1
    apply Array.ext (by simpa using pair.1.symm)
    intro i a b
    simp only [Array.getElem_map]
    rw [(unit_claims (pair.2 i _ _)).1]
  have claims : ∀ v ∈ xs, (labels v.parsed.declarations).Nodup ∧ ∀ name ∈ labels v.parsed.declarations, Simple name := by
    intro v hit
    obtain ⟨u,member,ok⟩ := pair.mem_right hit
    rw [(unit_claims ok).2]
    obtain ⟨_,doc⟩ := docs.syntax_ u member
    exact ⟨(List.nodup_cons.mp doc.distinct).2,document_labels doc⟩
  have plain (v) (hit : v ∈ xs) : Inference.Persistence.Plain v.parsed.name.text := by
    obtain ⟨u,member,ok⟩ := pair.mem_right hit
    rw [(unit_claims ok).1]
    obtain ⟨_,doc⟩ := docs.syntax_ u member
    exact (mixed_names doc).path
  refine ⟨names.symm ▸ docs.names,plain,fun v h => (claims v h).1,?_⟩
  intro v h d hit
  exact (claims v h).2 _ (List.mem_map.mpr ⟨d,Array.mem_toList.mpr hit,rfl⟩)

theorem expanded_identifiers (restore_ : ModuleGraph.restore c docs = .ok g) (read : Visibility.Expansion g xs provider options) :
    Identifiers {g with modules := xs} := (restored_documents restore_).expanded read

private theorem item_labels (seq : Items completeBodies path role s ds t) (ctx : Parser.Ordinary s)
    (plain : PlainNames s) (mark : Terminated s.tokens) (mem : d ∈ ds) : ∀ n ∈ namesOf d, Simple n := by
  induction seq with
  | stop _ => cases mem
  | next _ x _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Effects.Link.item_names x plain
    have span := x.completeSpan ctx mark
    exact ih (ctx.next span) (plain.span span) (span.tokens.symm ▸ mark) tail

theorem value_labels (h : Document path text role m) (seen : d ∈ m.declarations) : ∀ n ∈ namesOf d, Simple n := by
  obtain ⟨ts,t,input,kw,name,semi,imports,decls,unique⟩ := h
  rename_i n u v imps ds
  have span : Span (start path ts) (recordCalls role imps v) :=
    (((Span.advance.trans name.span.1).trans .advance).trans imports.span).trans recordCalls_span
  have mark := terminated input
  exact item_labels decls ((source_ordinary input).next span) (start_plain.span span) (span.tokens.symm ▸ mark) (Array.mem_toList.mpr seen)

end ViveProofs.Effects.Link
