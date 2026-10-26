import Vive.Std.Primitives

/-! Every source program elaborates against the same linked rules. Imports
resolve library names; procedure signatures describe the capabilities held. -/
namespace Vive.StandardFrontend

open Vive.Language
open Vive.Frontend
open Vive.Standard (Ctx Op Cut Local Event)

abbrev Checked := Compiled Standard.rules

def compileDocument (doc : Frontend.Document) : Frontend.Result Checked :=
  elaborate Standard.rules Std.Primitives.resolver doc

def compile (source : String) : Frontend.Result Checked := do
  compileDocument (← Frontend.parse source)

private def entryCtx (n : Nat) : Ctx :=
  ((List.replicate n .vacant, .both), some .root, some (.live .fresh))

def Closed (t : Ctx) : Prop := System.Kind.owner ∉ t.1.1 ∧ t.1.2 = {} ∧
  t.2.1 = some .observed ∧ t.2.2 = some .settled

structure Executable (p : Checked) where
  mainId : Nat
  decl : Proc Ctx Op Cut
  lookup : p.core[mainId]? = some decl
  fresh : decl.entry = entryCtx decl.entry.1.1.length
  terminal : ∀ b, Closed (pick decl.exits b)

private theorem initialized (n id : Nat) : (Standard.model 1 Standard.ticket id).rep
    (Standard.territory n) (entryCtx n) (Standard.initial n id) Standard.shared := by
  exact ⟨⟨System.initial_rep n, ⟨rfl,fun _ h => h,fun _ _ => rfl,by simp [Standard.initial]⟩⟩,
    Frame.Rep.held True.intro, Frame.Rep.held ⟨rfl,rfl,rfl,rfl⟩⟩

/-- The image returned by parsing a Standard executable runs without faults on
    every finite schedule. Either declared exit represents a closed service. -/
theorem executable_safe {p : Checked} (e : Executable p) (id : Nat) (turns : List (Turn Event)) :
    let n := e.decl.entry.1.1.length
    let m := Standard.model 1 Standard.ticket id
    ∃ s g, run (Standard.runtime 1 Standard.ticket) p.image
        (.active e.mainId 0 (Standard.initial n id)) Standard.shared turns = some (s,g) ∧
      m.world g ∧ ∀ b x, s.result? = some (b,x) →
        m.rep (Standard.territory n) (pick e.decl.exits b) x g ∧ Standard.Closed Standard.ticket id x g := by
  have world : (Standard.model 1 Standard.ticket id).world Standard.shared :=
    ⟨⟨True.intro,Channel.initial_valid _ _⟩,Publish.empty_valid _,⟨by decide,Or.inl rfl⟩⟩
  obtain ⟨s,g,ran,_,ok,returns⟩ := Language.checked_run (Standard.laws 1 Standard.ticket id)
    p.admitted e.lookup (e.fresh ▸ initialized _ id) world turns
  refine ⟨s,g,p.sameInstructions ▸ ran,ok,?_⟩
  intro b x out
  obtain ⟨released,closed,observed,settled⟩ := e.terminal b
  exact ⟨returns b x out,Standard.closed_return (returns b x out) ok released closed observed settled⟩

end Vive.StandardFrontend
