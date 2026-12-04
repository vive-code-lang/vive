-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Declarations.Inference

/-! A syntactic profile for ordinary procedures uses distinct
    labels, ordinary written annotations, and unambiguous
    calls whose input slots are copyable at entry. -/
namespace ViveProofs.Inference.Bodies.Checking
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema specification)
open Setup (Declared)

def Allowed (s : Schema) (n : Token) :=
  Discovery.Unambiguous s.language n ∧ Setup.Available s (Declared s) n

theorem Allowed.source (h : Allowed s n) : Declarations.Head s n := by
  obtain ⟨single,head,p,found,_⟩ := h
  exact ⟨single,head,p,found⟩

theorem Allowed.available (h : Allowed s n) (inc : Output.Includes s answer) : Setup.Available s answer n := by
  obtain ⟨_,head,plan,found,args⟩ := h
  refine ⟨head,plan,found,?_⟩
  intro i hi
  rcases args i hi with all|⟨ty,hit,no⟩
  · exact .inl all
  · exact .inr ⟨ty,inc _ _ hit,no⟩

theorem reindex {old new_ : Token → Prop} (each : ∀ n, old n → new_ n) (h : Term old e) : Term new_ e := by
  induction h with
  | literal => exact .literal
  | boolean => exact .boolean
  | name => exact .name
  | unary op _ ih => exact .unary op ih
  | binary op _ _ x y => exact .binary op x y
  | predicate op _ _ x y => exact .predicate op x y
  | call head _ ih => exact .call (each _ head) ih

theorem shape_map {old new_ : Token → Prop} {prop result : Option Token → Prop} {a b : Prop}
    (each : ∀ n, old n → new_ n) (notes : ∀ n, prop n → result n) (permitted : a → b)
    (h : Blocks.Shape old prop a st) : Blocks.Shape new_ result b st := by
  induction h with
  | ret value => exact .ret (reindex each value)
  | binding value note => exact .binding (reindex each value) (notes _ note)
  | assignment h x => exact .assignment (permitted h) (reindex each x)
  | loop term _ go => exact .loop (reindex each term) go
  | branch term _ _ y n => exact .branch (reindex each term) y n
  | count term _ go => exact .count (reindex each term) go
  | transfer => exact .transfer

theorem reindex_step {old new_ : Token → Prop} (each : ∀ n, old n → new_ n)
    (h : Blocks.Form old env st) : Blocks.Form new_ env st := shape_map each (fun _ a => a) id h

def Form (s : Schema) (replacements : Bool) :=
  Blocks.Shape (Allowed s) (Blocks.OrdinaryNote s.env) (replacements = true ∧ Blocks.NoRecords s.env)

theorem shared (form : Form s false st) : Declarations.Shared (Declarations.Head s) st :=
  shape_map (fun _ head => head.source) (fun _ _ => True.intro) (fun h => Bool.noConfusion h.1) form

def Syntax (s : Schema) (work : Array Work) (replacements := false) :=
  ∀ w ∈ work, ∃ xs, w.function.body = .statements xs ∧ ∀ a ∈ xs, Form s replacements a

structure Profile (s : Schema) (work : Array Work) (replacements : Bool := false) : Prop where
  distinct : Setup.Distinct work
  written : Setup.OrdinaryAnswers s.env (Declared s)
  body : Syntax s work replacements

theorem Profile.grammar (h : Profile s work r) (mem : w ∈ work) :
    ∃ xs, w.function.body = .statements xs ∧ Blocks.Forms (Allowed s) s.env xs := by
  obtain ⟨xs,form,syntax_⟩ := h.body w mem
  exact ⟨xs,form,fun a hit => shape_map (fun _ x => x) (fun _ x => x) And.right (syntax_ a hit)⟩

def Plain (s : Schema) (work : Array Work) (replacements := false) := Profile s work replacements ∧ Persistence.Shapes work.toList

theorem Profile.plain (h : Profile s (workList units) r) : Plain s (workList units) r :=
  ⟨h,fun w mem => ((Effects.Generation.work_iff units w).mp (Array.mem_toList.mp mem)).function⟩

theorem Plain.program (h : Plain (specification work env ts) work) :
    Declarations.Program (specification work env ts) work := by
  apply Declarations.placed h.1.distinct.unique h.2
  intro w mem xs body
  obtain ⟨_,shape,script⟩ := h.1.body w mem
  cases FunctionBody.statements.inj (shape.symm.trans body)
  exact fun a hit => shared (script a (Array.mem_toList.mp hit))

theorem Profile.bodies (h : Profile s work r) (includes_ : Output.Includes s ans) :
    ∀ w ∈ work, ∃ xs, w.function.body = .statements xs ∧ Blocks.Forms (Setup.Available s ans) s.env xs := by
  intro w mem
  obtain ⟨xs,source,shape⟩ := h.grammar mem
  exact ⟨xs,source,fun t present => reindex_step (fun n h => Allowed.available h includes_) (shape t present)⟩

end ViveProofs.Inference.Bodies.Checking
