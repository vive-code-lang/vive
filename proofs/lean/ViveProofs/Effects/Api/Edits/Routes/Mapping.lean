-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Routes.Walk

/-! The linker resolves an alias target in its source
    namespace. Its binding names still denote the labels
    written in the alias after qualification. -/
namespace ViveProofs.Effects.Api.Edits.Routes
open Vive.Surface
open Vive.Surface.Resolve

open Vive.Core.Result (bind_ok)

def resolved (f : FunctionDecl) :=
  match f.body with
  | .forwarding t bs => Action.alias t.text (labels bs)
  | _ => .direct (form f)

theorem declared (term : Forward.Terminal f) : action g u f = .direct (Link.Directory.expected g u f) := by
  unfold action
  split
  · exact (term _ _ (by assumption)).elim
  rfl

theorem final_ (term : Forward.Terminal f) : resolved f = .direct (form f) := by
  unfold resolved
  split
  · exact (term _ _ (by assumption)).elim
  rfl

theorem target (names : Link.Directory.Distinct g) (unit : u ∈ g.modules) (q : (Names.collect g).qualifiedTypes)
    (original : d.value = .function f) (body : f.body = .forwarding t bs) (run : Symbols.rename g u d = .ok out)
    (val : out.value = .function fn) :
    ∃ t', fn.body = .forwarding t' bs ∧ t'.text = Link.Directory.address g u false t.text := by
  unfold Symbols.rename at run
  simp only [q,if_pos] at run
  unfold declaration at run
  dsimp only at run
  rw [original] at run
  dsimp only at run
  rw [body] at run
  repeat' first
    | simp only [pure_bind] at run
    | obtain ⟨_,step,run⟩ := bind_ok run
    | split at run
    | contradiction
  cases Except.ok.inj run
  cases DeclValue.function.inj val
  exact ⟨_,rfl,Link.Directory.callable (Link.Directory.selected_unit names unit) (by assumption)⟩

theorem mapped (names : Link.Directory.Distinct g) (unit : u ∈ g.modules) (q : (Names.collect g).qualifiedTypes)
    (original : d.value = .function f) (run : Symbols.rename g u d = .ok out) (val : out.value = .function fn) :
    action g u f = resolved fn := by
  by_cases h : Symbols.forwarding f
  · obtain ⟨t,bs,edge⟩ := (Symbols.route f).mp h
    obtain ⟨_,body,ref⟩ := target names unit q original edge run val
    simp [action,resolved,edge,body,ref]
  have term := (Symbols.terminal f).mpr h
  obtain ⟨_,_,_,_,same,_,_,kind,_⟩ := Symbols.header unit original run
  cases DeclValue.function.inj (val.symm.trans same)
  have last : Forward.Terminal fn := (Symbols.terminal fn).mpr (kind ▸ h)
  rw [declared term,final_ last]
  obtain ⟨_,found,form_,_⟩ := Link.Directory.renamed names unit original run
  cases DeclValue.function.inj (val.symm.trans found)
  rw [form_]

end ViveProofs.Effects.Api.Edits.Routes
