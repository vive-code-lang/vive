-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Emission.Groups
import ViveProofs.Surface.Emission.Layout
import Vive.Core.Result

/-! Every successfully lowered statement body emits its physical
    procedure before any generated helpers. Its name, frame,
    source location, slots and instruction body come from the
    selected layout and compiled source body. -/

namespace ViveProofs.Surface.Emission

open Vive.Surface

open Vive.Source (Declaration)
open Vive.Core.Result (bind_ok)

def StatementBody (f : CheckedFunction) :=
  ∃ fn stmts, f.decl.value = .function fn ∧ fn.body = .statements stmts

def compile (p : Pipeline) (links : Layouts) (f : CheckedFunction) (l : ProcedureLayout) :=
  compileBody f.path p.checked.types f l links p.providers none (p.operandTemps f.decl.name.text)

def declaration (f : CheckedFunction) (l : ProcedureLayout) (b : CompiledBody) :=
  {l.declaration f.path f.decl.name.toSite b.lines with sourceSlots := l.sourceSlots f}

structure Primary (p : Pipeline) (ls : Layouts) (f : CheckedFunction) (l : ProcedureLayout) (d : Declaration) : Prop where
  selected : ls[f.decl.name.text]? = some l
  issued : ∃ body, compile p ls f l = .ok body ∧ d = declaration f l body

theorem Primary.procedure (h : Primary p ls f l d) : d.procedure = some ⟨l.name,l.frame,false⟩ := by
  obtain ⟨_,_,rfl⟩ := h.issued
  rfl

theorem Primary.source (h : Primary p ls f l d) :
    d.header.file = some f.path ∧ d.header.number = f.decl.name.line ∧ d.header.column = f.decl.name.column ∧
      d.sourceSlots = l.sourceSlots f := by
  obtain ⟨_,_,rfl⟩ := h.issued
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem generated (p : Pipeline) (ls : Layouts) (l : ProcedureLayout) (h : StatementBody f)
    (ok : lowerProcedureGroup f.path p.checked.types f l ls p.providers (p.operandTemps f.decl.name.text) = .ok ds) :
    ∃ body, compile p ls f l = .ok body ∧ ds = #[declaration f l body] ++ body.helpers := by
  obtain ⟨fn,stmts,value,body⟩ := h
  unfold lowerProcedureGroup at ok
  obtain ⟨group,build,done_⟩ := bind_ok ok
  unfold compileProcedure at build
  cases fn
  dsimp only at body
  simp only [value,body,pure_bind] at build
  obtain ⟨b,read,created⟩ := bind_ok build
  have eq := Except.ok.inj created
  have finished := Except.ok.inj done_
  exact ⟨b,read,finished.symm.trans (congrArg ProcedureGroup.declarations eq.symm)⟩

abbrev Store := Pipeline.Declarations
abbrev Building := GeneratedHelpers × Store

def Stored (m : Store) (path : String) (d : Declaration) := d ∈ m.getD path #[]
def Keeps (m n : Store) := ∀ path d, Stored m path d → Stored n path d

theorem Keeps.refl (m : Store) : Keeps m m := fun _ _ h => h
theorem Keeps.then (a : Keeps m n) (b : Keeps n o) : Keeps m o := fun p d h => b p d (a p d h)

def extend (store : Store) (path : String) (group : Array Declaration) :=
  store.alter path fun old => some (old.getD #[] ++ group)

private theorem stored_iff (m : Store) (path key : String) (group : Array Declaration) (d : Declaration) :
    Stored (extend m path group) key d ↔ Stored m key d ∨ (path = key ∧ d ∈ group) := by
  by_cases same : path = key <;>
    simp [Stored,extend,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_alter,same]

private theorem extending (m : Store) (path : String) (group : Array Declaration) : Keeps m (extend m path group) :=
  fun k d h => (stored_iff m path k group d).mpr (.inl h)

theorem collect_keeps (ok : Pipeline.collectBody p links s f = .ok z) : Keeps s.2 z.2 := by
  obtain ⟨known_,store⟩ := s
  unfold Pipeline.collectBody at ok
  dsimp only at ok
  repeat' first
    | split at ok
    | contradiction
    | (cases ok; exact .refl _)
    | (obtain ⟨group,_,made⟩ := bind_ok ok; cases made; exact extending store f.path (known_.collect group f.path).2)
    | simp only [pure_bind] at ok

theorem collect_primary (ok : Pipeline.collectBody p ls s f = .ok z) (body : StatementBody f) :
    ∃ l d, Primary p ls f l d ∧ Stored z.2 f.path d := by
  obtain ⟨known_,store⟩ := s
  obtain ⟨fn,stmts,v,b⟩ := body
  unfold Pipeline.collectBody at ok
  simp only [v,b,↓reduceIte,pure_bind] at ok
  split at ok <;> try contradiction
  rename_i l layout
  obtain ⟨ds,compiled,inserted⟩ := bind_ok ok
  obtain ⟨code,build,rfl⟩ := generated p ls l ⟨fn,stmts,v,b⟩ compiled
  cases inserted
  let d := declaration f l code
  let group := #[d] ++ code.helpers
  let kept := (known_.collect group f.path).2
  refine ⟨l,d,⟨layout,code,build,rfl⟩,(stored_iff store f.path f.path kept d).mpr (.inr ⟨rfl,?_⟩)⟩
  exact Array.mem_of_getElem? (primary_position (i := 0) known_ f.path group 1 (by decide) (by simp [group,Array.getElem?_append]))

end ViveProofs.Surface.Emission
