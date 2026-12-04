-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Groups.Table
import ViveProofs.Inference.Bodies.Replacements.Family

/-! The syntax of the group identifies each shared
    procedure or domain by name. Discovery and body
    checking use that same selection at every call. -/
namespace ViveProofs.Inference.Bodies.Conversions.DiscoveryRules
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema specification preparedLanguage)
open Setup (Declared OrdinaryAnswers)

def accepts (s : Schema) (n : Token) := Discovery.Unambiguous s.language n ∧ Groups.allowedBy s (Declared s) n

def resolver (s : Schema) : Heads := ⟨accepts s,Groups.destinations s⟩

structure Grammar (s : Schema) (ws : Array Work) : Prop where
  written : OrdinaryAnswers s.env (Declared s)
  bodies : ∀ w ∈ ws, ∃ xs, w.function.body = .statements xs ∧ Blocks.Forms (accepts s) s.env xs

structure Profile (s : Schema) (ws : Array Work) : Prop extends Grammar s ws where
  distinct : Setup.Distinct ws

def Plain (s : Schema) (ws : Array Work) := Profile s ws ∧ Persistence.Shapes ws.toList

theorem Profile.from_units (h : Profile s (workList units)) : Plain s (workList units) :=
  ⟨h,fun w mem => ((Effects.Generation.work_iff units w).mp (Array.mem_toList.mp mem)).function⟩

theorem reindex (inc : Output.Includes s ans) (h : accepts s n) : Groups.allowedBy s ans n := by
  obtain ⟨unambiguous,rule⟩ := h
  unfold Groups.allowedBy at rule ⊢
  cases hit : Groups.destinations s n <;> rw [hit] at rule
  · exact Checking.Allowed.available ⟨unambiguous,rule⟩ inc
  · exact rule

theorem Profile.source (h : Profile s ws) (inc : Output.Includes s ans) (ord : OrdinaryAnswers s.env ans) : Groups.Source s ws ans := by
  refine ⟨h.distinct,ord,?_⟩
  intro w mem
  obtain ⟨xs,body,shape⟩ := h.bodies w mem
  exact ⟨xs,body,fun st k => Checking.reindex_step (fun _ => reindex inc) (shape st k)⟩

variable {ws : Array Work} {ts : Headers.Templates} {env : TypeEnv}
variable (prep : prepare ws env ext ts = .ok checker)
include prep

theorem chosen (src : accepts (specification ws env ts) n) :
    Replacements.Selected (preparedLanguage checker.problem) (resolver (specification ws env ts)) n ∧
      Checking.SupportedHead (Ordinary env) (preparedLanguage checker.problem) n := by
  let s := specification ws env ts
  have u : Discovery.Unambiguous (preparedLanguage checker.problem) n := by
    rw [←Headers.unambiguous_eq (Headers.prepared_tags prep),Headers.prepared_schema prep]
    exact src.1
  have use : Groups.allowedBy s (Declared s) n := src.2
  have eq : (resolver (specification ws env ts)).target n = Groups.destinations s n := rfl
  unfold Groups.allowedBy at use
  simp only [Replacements.Selected,eq]
  cases hit : Groups.destinations s n <;> rw [hit] at use
  · have k := Checking.selected prep (show Checking.Allowed s n from ⟨src.1,use⟩)
    exact ⟨k,.inl k⟩
  · rename_i t
    have found : Calls.Named (preparedLanguage checker.problem).calls n (.conversion t) := by
      have e : (preparedLanguage checker.problem).calls.env = s.env := (Headers.prepared prep).env
      simp only [Calls.Named,Calls.Scope.numeric,e]
      exact use.1
    exact ⟨⟨u,found⟩,.inr ⟨t,u,found,use.2⟩⟩

variable (src : Plain (specification ws env ts) ws)
include src

theorem covers : Replacements.Covers (resolver (specification ws env ts)) ws checker.problem :=
  ⟨Replacements.input_from prep (fun _ h => (chosen prep h).1),Replacements.catalog_from prep src.1.distinct src.2 src.1.bodies⟩

theorem test_ : Checking.ReadsForms (preparedLanguage checker.problem) (Headers.declarations ws) :=
  Checking.scanned_with prep src.2 src.1.bodies (fun _ h => (chosen prep h).2) src.1.written.1

theorem installed (read_ : privateInputs (Headers.declarations ws) checker.problem = .ok () z) :
    Groups.Source (specification ws env ts) ws (Setup.Known z) := by
  have ins := Setup.installation (Headers.prepared prep).catalog read_
  exact src.1.source (fun _ _ d => Setup.annotated prep ins d)
    (Checking.ordinary_with prep src.1.distinct src.1.written (test_ prep src) read_)

end ViveProofs.Inference.Bodies.Conversions.DiscoveryRules
