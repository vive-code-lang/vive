-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Request
import ViveProofs.Diagnostics.Editor.Lexical.Loaded
import ViveProofs.Effects.Api.Edits.Outline.Cut
import ViveProofs.Effects.Api.Edits.Outline.Listed
import ViveProofs.Parser.Modules.Graph

/-! The native authoring requests return the precise interval in the
    text supplied for their entry. Graph requests may read imports
    through the filesystem or through the client's overlays. -/
namespace ViveProofs.Effects.Api.Edits.Outline
open Vive.Surface Authoring
open ViveProofs.Parser.Declarations (Statements parseModule_document_iff parseModule_distinct terminated)
open ViveProofs.Parser.Modules (readGraphUnit_iff)
open Diagnostics.Editor (Returned)
open Diagnostics.Editor.Returned (given before then_)

def Spans (json : Lean.Json) (text : String) (m : ParsedModule) :=
  ∀ d ∈ m.declarations, ∀ f, d.value = .function f → Statements f →
    ∃ a b pre gap post, Listed json d.name.text a b ∧ Cut text f a b pre gap post

theorem single (h : parseModule path text .source = .ok m) : Spans (outline m) text m := by
  intro d mem f eq stmt
  obtain ⟨a,b,body⟩ := (parseModule_document_iff.mp h).editable mem eq stmt
  obtain ⟨pre,gap,post,ok⟩ := cut body
  exact ⟨a,b,pre,gap,post,listed (parseModule_distinct h) mem eq body.saved,ok⟩

theorem mixed (h : readGraphUnit label text path = .ok (m,frame)) : Spans (outline m) text m := by
  intro d mem f eq stmt
  have doc := readGraphUnit_iff.mp h
  obtain ⟨ts,u,v,input,span,item⟩ := doc.member mem
  obtain ⟨a,b,r⟩ := item.bodyRange (span.tokens.symm ▸ terminated input) eq stmt
  rw [span.tokens] at r
  obtain ⟨pre,gap,post,ok⟩ := cut (r.editable input)
  exact ⟨a,b,pre,gap,post,listed doc.distinct mem eq r.saved,ok⟩

theorem parse_request (run : Returned (parseRequest "authoring-parse" obj) start result stop) :
    ∃ path text m, obj.getObjValAs? String "path" = .ok path ∧ obj.getObjValAs? String "source" = .ok text ∧
      parseModule path text .source = .ok m ∧ Spans result text m := by
  obtain ⟨path,p,run⟩ := before.mp run
  obtain ⟨src,s,run⟩ := before.mp run
  obtain ⟨m,parse,run⟩ := before.mp run
  cases (given.mp run).1
  exact ⟨path,src,m,p,s,parse,single parse⟩

theorem graph_root {g : ModuleGraph} (loc : g.modules[0]? = some unit) :
    Json.field? (graphJson g lib) "root" = some (outline unit.parsed) := by
  obtain ⟨b,e⟩ := Array.getElem?_eq_some_iff.mp loc
  unfold graphJson
  rw [Json.get,getElem!_pos g.modules 0 b,e]
  rfl

/-- A parsed root reports editable body spans in the exact supplied text. -/
def Lexical (result : Lean.Json) (text : String) :=
  ∃ label file m frame root, readGraphUnit label text file = .ok (m,frame) ∧
    Json.field? result "root" = some root ∧ Spans root text m

theorem graph_spans (read_ : Returned (Driver.FileInput.read path opts (some text)) start (.modules g) stop) :
    Lexical (graphJson g lib) text := by
  unfold Driver.FileInput.read at read_
  simp only [Diagnostics.Editor.Returned.proceed] at read_
  split at read_
  · cases (given.mp read_).1
  obtain ⟨graph,_,loaded,done⟩ := then_.mp read_
  cases (given.mp done).1
  obtain ⟨input⟩ := Diagnostics.Editor.Lexical.loaded loaded
  obtain ⟨unit,loc,_,written,_⟩ := input.first
  obtain ⟨event⟩ := input.closure.sources _ (Array.mem_of_getElem? loc)
  have parse := event.parsed
  rw [written] at parse
  exact ⟨unit.label,unit.path,unit.parsed,_,outline unit.parsed,parse,graph_root loc,mixed parse⟩

/-- A physical outline does not offer any editable function body. -/
def Physical (result : Lean.Json) :=
  ∃ root rows, Json.field? result "root" = some root ∧ Json.field? root "functions" = some (.arr rows) ∧
    ∀ row ∈ rows, Json.field? row "body" = some .null

private theorem physical (reply : Returned (Driver.FrameRequest.handle path src "authoring-graph" obj mapped) start result stop) :
    Physical result := by
  obtain ⟨input,_,_,reply⟩ := then_.mp reply
  obtain ⟨libraries,_,_,reply⟩ := then_.mp reply
  cases (given.mp reply).1
  unfold Physical
  simp only [Driver.json,Json.get]
  refine ⟨_,_,rfl,by rw [Json.get]; rfl,?_⟩
  intro row mem
  obtain ⟨d,_,eq⟩ := Array.mem_filterMap.mp mem
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some.mp eq
  rw [Json.get]; rfl

private theorem options (loaded : Returned (Driver.loadOptions obj) start opts stop) :
    opts.source = Driver.string? obj "source" := by
  unfold Driver.loadOptions at loaded
  have ok : Driver.moduleOptions obj = .ok opts := by
    split at loaded
    · split at loaded
      · exact (Diagnostics.Editor.Returned.lifted.mp loaded).1
      · exact (Diagnostics.Editor.Returned.impossible loaded).elim
    · exact (Diagnostics.Editor.Returned.lifted.mp loaded).1
  unfold Driver.moduleOptions at ok
  split at ok <;> obtain ⟨_,_,ok⟩ := Vive.Core.Result.bind_ok ok <;>
    obtain ⟨_,_,ok⟩ := Vive.Core.Result.bind_ok ok <;> cases ok <;> rfl

/-- Every successful outline for supplied text either reports only uneditable
    physical rows or preserves the lexical body spans in that text. -/
theorem graph_request (reply : Returned (Driver.handle obj author session) start result stop)
    (operation : obj.getObjValAs? String "operation" = .ok "authoring-graph")
    (source : Driver.string? obj "source" = some text) :
    Physical result ∨ Lexical result text := by
  obtain ⟨op,got,reply⟩ := before.mp reply
  cases Except.ok.inj (got.symm.trans operation)
  simp at reply
  obtain ⟨path,_,reply⟩ := before.mp reply
  obtain ⟨opts,_,loaded,reply⟩ := then_.mp reply
  have supplied := (options loaded).trans source
  simp [supplied] at reply
  obtain ⟨unit,_,read_,reply⟩ := then_.mp reply
  cases unit with
  | raw => exact .inl (physical reply)
  | modules g =>
    by_cases has : g.frames.contains g.root
    · have full : ¬g.frames.isEmpty := fun empty => by
        rw [Std.HashMap.contains_of_isEmpty empty] at has
        cases has
      simp [has,full] at reply
      exact .inl (physical reply)
    · simp only [has] at reply
      obtain ⟨lib,_,_,reply⟩ := then_.mp reply
      cases (given.mp reply).1
      exact .inr (graph_spans read_)

end ViveProofs.Effects.Api.Edits.Outline
