-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Files
import Vive.Compiler.Correspondence.Whole
import ViveProofs.Surface.RootSelection

/-! The captured-file path used by the standalone coverage query. The signature
    of a translation fixes the original files, host configuration and root.
    Its worker table relates the retained syntax, the selected declaration
    and the actual instructions consumed by Reference. -/
namespace ViveProofs.Surface

open Vive.Core Vive.Compiler.Correspondence

/-- One concrete graph and its source interpretation. The names come
    from the compiler's root selection. The input declarations and retained
    sources are supplied by the file loader or the package linker. -/
structure Selected (input : Checked) (src : Selection.Inputs) (catalog : Catalog) (root : String) where
  graph : Checked
  named : Selection.Names
  prepared : input.prepareRoots root = .ok (graph, named)
  selection : Selection.Validation src input graph named root
  validated : Selection.validate src input graph named root = .ok selection
  whole : Whole.Certificate catalog selection
  expanded : Whole.certify catalog selection = .ok whole

private def witness (step : Result α) : Result {v : α // step = .ok v} :=
  match step with
  | .error reason => .error reason
  | .ok v => .ok ⟨v, rfl⟩

/-- Select and validate the graph used by a concrete coverage query. -/
def select (input : Checked) (src : Selection.Inputs) (catalog : Catalog) (root : String) :
    Result (Selected input src catalog root) := do
  let ⟨(graph, named), prepared⟩ ← witness (input.prepareRoots root)
  let ⟨selection, validated⟩ ← witness (Selection.validate src input graph named root)
  let ⟨whole, expanded⟩ ← witness (Whole.certify catalog selection)
  return ⟨graph, named, prepared, selection, validated, whole, expanded⟩

private theorem witness_ok {step : Result α} (h : step = .ok v) :
    witness step = .ok ⟨v,h⟩ := by
  cases h
  rfl

/-- The stored three checks reconstruct the complete result of the reader. -/
theorem Selected.replay (s : Selected input src catalog root) :
    select input src catalog root = .ok s := by
  cases s with
  | mk g ns prep v valid c expanded =>
    unfold select
    simp only [witness_ok prep,witness_ok valid,witness_ok expanded,bind,Except.bind,pure]
    rfl


/-- A file query builds the declarations and source catalog from one snapshot. -/
structure Translation (files : Vive.Source.Files) (root : String)
    (configure : Program → Result Program := pure) where
  input : Checked
  loaded : Vive.Compiler.fromFiles files configure = .ok input
  selected : Selected input (Selection.standalone input) (fileCatalog files input) root

/-- Compile a captured closure, then certify its entry. A compilation error
    or unsupported validation returns the original diagnostic. -/
def certify (files : Vive.Source.Files) (root : String)
    (configure : Program → Result Program := pure) : Result (Translation files root configure) := do
  let ⟨input, loaded⟩ ← witness (Vive.Compiler.fromFiles files configure)
  return ⟨input, loaded, ← select input (Selection.standalone input) (fileCatalog files input) root⟩

theorem Translation.replay (t : Translation files root configure) : certify files root configure = .ok t := by
  cases t with
  | mk p loaded s =>
    unfold certify
    simp only [witness_ok loaded,bind,Except.bind,pure,s.replay]
    rfl

private theorem alignment_names (h : Alignment.certify left right root = .ok cert) :
    cert.names = left.procs.map (·.decl.name) := by
  unfold Alignment.certify at h
  dsimp only at h
  split at h
  · obtain ⟨lookup, _, proof⟩ := Result.bind_ok h
    cases proof
    rfl
  · contradiction

private theorem selection_names {s : Selection.Validation src linked graph named root}
    (done : Selection.validate src linked graph named root = .ok s) :
    s.forward.names = s.meaning.procs.map (·.decl.name) ∧ s.backward.names = graph.procs.map (·.decl.name) := by
  unfold Selection.validate at done
  split at done <;> try contradiction
  split at done <;> try contradiction
  obtain ⟨_,_,done⟩ := Result.bind_ok done
  split at done <;> try contradiction
  obtain ⟨_,_,done⟩ := Result.bind_ok done
  obtain ⟨_,_,done⟩ := Result.bind_ok done
  obtain ⟨_,left,done⟩ := Result.bind_ok done
  obtain ⟨_,right,done⟩ := Result.bind_ok done
  cases done
  exact ⟨alignment_names left,alignment_names right⟩

private theorem whole_names {selection : Selection.Validation src input graph named root}
    {whole : Whole.Certificate catalog selection} (h : Whole.certify catalog selection = .ok whole) :
    whole.forward.names = whole.meaning.procs.map (·.decl.name) ∧
    whole.backward.names = graph.procs.map (·.decl.name) := by
  unfold Whole.certify at h
  obtain ⟨members, _, rest⟩ := Result.bind_ok h
  obtain ⟨forward, left, rest⟩ := Result.bind_ok rest
  obtain ⟨backward, right, made⟩ := Result.bind_ok rest
  cases made
  exact ⟨alignment_names left, alignment_names right⟩

private theorem in_table {graph : Checked} (found : graph.findProc? name = some q) :
    name ∈ graph.procs.map (·.decl.name) := by
  rw [Checked.findProc?_eq] at found
  exact List.mem_map.mpr ⟨q, List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

private theorem membership (fwd : Alignment.Certificate p g root) (rev : Alignment.Certificate g p root)
    (both : fwd.names = p.procs.map (·.decl.name) ∧ rev.names = g.procs.map (·.decl.name))
    (found : g.findProc? name = some q) : name ∈ fwd.names ∧ name ∈ rev.names := by
  have present : name ∈ rev.names := by rw [both.2]; exact in_table found
  obtain ⟨_,_,_,source,_⟩ := rev.lookup name present
  exact ⟨by rw [both.1]; exact in_table source,present⟩

namespace Selected
variable (t : Selected input src catalog root)

/-- This certificate identifies the full ordinary compiler selection. -/
theorem reachableNamed : input.reachableNamed root = .ok (t.graph, t.named) := by
  rw [← RootSelection.cached_eq]
  exact t.prepared

theorem reachable : input.reachable root = .ok t.graph := by
  rw [Checked.reachable, t.reachableNamed]
  rfl

theorem specializeRoots : input.specializeRoots [root] = .ok (t.graph, t.named) :=
  (RootSelection.singleton_iff input root).mpr t.reachableNamed

/-- Membership in both alignments of the reconstructed Core specialization. -/
theorem selection_covered (found : t.graph.findProc? name = some q) :
    name ∈ t.selection.forward.names ∧ name ∈ t.selection.backward.names :=
  membership _ _ (selection_names t.validated) found

theorem reconstructed_covered (found : t.selection.meaning.findProc? name = some q) :
    name ∈ t.selection.forward.names := by
  rw [(selection_names t.validated).1]
  exact in_table found

/-- Both alignments cover every named procedure selected by the compiler. -/
theorem covered (found : t.graph.findProc? name = some q) :
    name ∈ t.whole.forward.names ∧ name ∈ t.whole.backward.names :=
  membership _ _ (whole_names t.expanded) found

/-- Each name in the selected graph has a source interpretation and an
    original specialized declaration or a generated key worker. The
    instruction alignment holds in both directions at that same name. -/
theorem worker (found : t.graph.findProc? name = some q) :
    ∃ m ∈ t.whole.members, m.proc.decl.name = name ∧ m.actual = q ∧
      t.whole.meaning.findProc? name = some m.proc ∧ Selection.Origin t.selection.context m.chosen ∧
      Alignment.Body t.whole.meaning t.graph t.whole.forward.names m.proc q ∧
      Alignment.Body t.graph t.whole.meaning t.whole.backward.names q m.proc := by
  obtain ⟨f, b⟩ := t.covered found
  obtain ⟨m, inside, key, got, origin, left⟩ := t.whole.member f
  have actual := m.checked
  rw [key, found] at actual
  cases Option.some.inj actual
  obtain ⟨_, _, target, input, right⟩ := t.whole.backward.lookup name b
  cases Option.some.inj (target.symm.trans found)
  cases Option.some.inj (input.symm.trans got)
  exact ⟨m, inside, key, rfl, got, origin, left, right⟩

/-- The source of a named instance is determined by the input declarations.
    Catalog lookup for its authored name succeeded, even when that lookup
    reported a Core or provider body with no retained Surface syntax. -/
theorem definition (found : t.graph.findProc? name = some q)
    (selected : Selection.instanceOf t.named name = some i) :
    ∃ raw m authored, m ∈ t.whole.members ∧ t.whole.meaning.findProc? name = some m.proc ∧
      m.actual = q ∧ Selection.Original t.selection.context i raw m.chosen ∧ catalog i.name = .ok authored := by
  obtain ⟨m, inside, key, target, got, origin, _⟩ := t.worker found
  have chosen : m.chosen.decl.name = name := (t.selection.origin m.original).1.trans key
  rcases origin with ⟨j, raw, checked⟩ | ⟨missing, _⟩
  · have same : Selection.instanceOf t.named name = some j := chosen ▸ checked.selected
    cases Option.some.inj (same.symm.trans selected)
    have read := m.source
    rw [key] at read
    cases h : catalog i.name with
    | error e => simp [Whole.read, selected, h, bind, Except.bind] at read
    | ok authored => exact ⟨raw, m, authored, inside, got, target, checked, rfl⟩
  · have absent : Selection.instanceOf t.named name = none := chosen ▸ missing
    rw [selected] at absent
    cases absent

/-- The requested root is a concrete local entry in both execution graphs. -/
theorem entry : ∃ a b, t.whole.meaning.findProc? root = some a ∧ t.graph.findProc? root = some b ∧
    a.decl.nativeLeaf = none ∧ b.decl.nativeLeaf = none := by
  obtain ⟨a, b, source, target, body⟩ := t.whole.forward.lookup _ t.whole.forward.rootMem
  have local_ := t.selection.local_
  simp only [target, Option.any_some, Option.isNone_iff_eq_none] at local_
  exact ⟨a, b, source, target, body.header.2.1.trans local_, local_⟩

/-- A retained brace body has a derivation for its resolved header and all
    statement branches. Its lexical expansion is the procedure in the source
    graph at the corresponding instance, with verified operand and action order. -/
theorem value (found : t.graph.findProc? name = some q)
    (selected : Selection.instanceOf t.named name = some i)
    (source : catalog i.name = .ok (some (.value s))) :
    Vive.Surface.Annotation.WellTyped s.types s.templates s.fn ∧
      ∃ v : Values.Translation (s.concrete t.named) t.selection.context t.graph q,
        t.whole.meaning.findProc? name = some v.checked.proc := by
  obtain ⟨_, same, v, read⟩ := t.whole.value (t.covered found).1 selected source
  cases Option.some.inj (same.symm.trans found)
  refine ⟨?_, v, read⟩
  have typed := v.typed.body
  unfold Expression.Source.concrete at typed
  split at typed <;> exact typed

/-- Framed syntax retains its authored contract after substituting the
    instance types. The interpretation and selected worker share the
    command expansion and are bound to the same physical name. -/
theorem framed (found : t.graph.findProc? name = some q)
    (selected : Selection.instanceOf t.named name = some i)
    (source : catalog i.name = .ok (some (.framed s))) :
    ∃ f : Frame.Translation {s with inst := i.types} t.selection.context t.graph q,
      t.whole.meaning.findProc? name = some f.proc := by
  obtain ⟨_, same, f, read⟩ := t.whole.framed (t.covered found).1 selected source
  cases Option.some.inj (same.symm.trans found)
  exact ⟨f, read⟩

end Selected

/-- For a file query each named instance has an actual defining procedure
    in the result of loading the snapshot. -/
theorem Translation.definition (t : Translation files root configure)
    (found : t.selected.graph.findProc? name = some q)
    (selected : Selection.instanceOf t.selected.named name = some i) :
    ∃ original m, t.input.findProc? i.name = some original ∧ m ∈ t.selected.whole.members ∧
      t.selected.whole.meaning.findProc? name = some m.proc ∧ m.actual = q ∧
      Selection.Original t.selected.selection.context i (Vive.Compiler.Package.Body.pack original) m.chosen := by
  obtain ⟨raw, m, _, member, definition, target, origin, _⟩ := t.selected.definition found selected
  have hit := origin.read
  simp [Selection.Validation.context, Selection.Inputs.read, Selection.standalone] at hit
  obtain ⟨original, h, rfl⟩ := hit
  exact ⟨original, m, by simpa using h, member, definition, target, origin⟩

/-- A standalone brace query connects the admitted lexical frontend and
    the checked program to the same text. Its source catalog retains the
    bodies and annotations used in this invocation. -/
structure BraceTranslation (text root : String) where
  front : Vive.Surface.Frontend
  input : Checked
  admitted : ∃ parsed linked, Vive.Surface.parseModule "<source>" text = .ok parsed ∧
    Vive.Surface.Frontend.admit (Vive.Surface.ModuleGraph.single "<source>" text parsed) = .ok front ∧
    front.lowerLinked = .ok linked ∧ Vive.Compiler.check [linked.unit] = .ok input
  loaded : Vive.Compiler.fromSource text = .ok input
  catalog : Catalog
  retained : clientCatalog {} front input = .ok catalog
  body : Expression.Source
  source : catalog root = .ok (some (.value body))
  selected : Selected input (Selection.standalone input) catalog root

/-- Run the standalone text reader's brace path and certify the selected
    graph with the frontend retained from that same elaboration. -/
def certifyBrace (text root : String) : Result (BraceTranslation text root) := do
  if h : Vive.Surface.Frame.isModule text = false ∧ Vive.Source.isSurface text = true then
    let ⟨parsed, hp⟩ ← witness (Vive.Surface.parseModule "<source>" text)
    let ⟨front, hf⟩ ← witness (Vive.Surface.Frontend.admit (Vive.Surface.ModuleGraph.single "<source>" text parsed))
    let ⟨linked, hl⟩ ← witness front.lowerLinked
    let ⟨input, checked⟩ ← witness (Vive.Compiler.check [linked.unit])
    have loaded : Vive.Compiler.fromSource text = .ok input := by
      obtain ⟨decls, hd, hc⟩ := Result.bind_ok checked
      exact (admitBrace_iff text input h.2 h.1).mpr ⟨parsed, front, linked, decls, hp, hf, hl, hd, hc⟩
    let ⟨catalog, retained⟩ ← witness (clientCatalog {} front input)
    match source : catalog root with
    | .ok (some (.value body)) =>
      let selected ← select input (Selection.standalone input) catalog root
      return ⟨front, input, ⟨parsed, linked, hp, hf, hl, checked⟩, loaded, catalog, retained, body, source, selected⟩
    | .error reason => throw reason
    | _ => throw s!"expected a retained brace body for '{root}'"
  throw "expected a standalone brace module"

/-- The entry in the actual compiled graph implements the typed body
    retained when the standalone text was elaborated. -/
theorem BraceTranslation.entry (t : BraceTranslation text root) :
    Vive.Surface.Annotation.WellTyped t.body.types t.body.templates t.body.fn ∧
    ∃ q, t.selected.graph.findProc? root = some q ∧
      ∃ v : Values.Translation (t.body.concrete t.selected.named) t.selected.selection.context t.selected.graph q,
        t.selected.whole.meaning.findProc? root = some v.checked.proc := by
  obtain ⟨_, q, _, target, _⟩ := t.selected.entry
  obtain ⟨typed, translation⟩ := t.selected.value target t.selected.selection.instance_ t.source
  exact ⟨typed, q, target, translation⟩

end ViveProofs.Surface
