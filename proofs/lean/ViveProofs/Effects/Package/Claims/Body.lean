-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Claims.Retention

/-! The two source spellings of a separate value implementation
    reach the same grant check through the real package pipeline. -/
namespace ViveProofs.Effects.Package.Claims
open Vive.Surface Vive.Surface.Package
open Implementation (Honors)
open Physical (Target)
open Generation (LocalScope InBlock)

inductive Spelling (d : Decl) : Option (Array Token) → Array Stmt → Prop
  | ordinary (val : d.value = .function fn) (private_ : d.isPublic = false) (ground : fn.typeParameters = #[])
      (body : fn.body = .statements stmts) : Spelling d fn.effects stmts
  | implements (val : d.value = .implements names_ stmts) : Spelling d none stmts

theorem Spelling.terminal (s : Spelling d ann xs) : Terminal d := by
  cases s with
  | ordinary val _ _ body => simp [Terminal,Target,val,body]
  | implements val => simp [Terminal,Target,val]

theorem Spelling.defined (s : Spelling d ann xs) : LocalUnits.defines d := by
  cases s with
  | @ordinary fn _ val _ _ body => cases fn; cases body; simp [LocalUnits.defines,val]
  | implements val => simp [LocalUnits.defines,val]

theorem Spelling.body (s : Spelling d ann xs) : Implementation.original? d = some (.statements xs) := by
  cases s with
  | ordinary val _ _ body => simp [Implementation.original?,val,body]
  | implements val => simp [Implementation.original?,val]

theorem Spelling.link (s : Spelling d ann xs) (code : linkDeclaration view d = .ok out)
    (has : view.owner.members[d.name.text]? = some hdr) (clear : d.name.text ∉ view.owner.privateFinalizers) :
    Implementation.Link view d hdr ann #[] out := by
  cases s with
  | ordinary val private_ ground _ =>
    have pair := (Implementation.separate ⟨val,private_,clear,has⟩ code).2
    rwa [ground] at pair
  | implements val =>
    obtain ⟨_,lookup,linked_⟩ := Implementation.implements val code
    cases Option.some.inj (lookup.symm.trans has)
    exact linked_

structure Body (i : Inputs) (c : Claim) (header : Member) (limit : Option (Array Token)) (xs : Array Stmt) : Prop where
  file : c.file ∈ i.units
  owner : i.scope.module? c.file.module = .ok c.owner
  source : ∃ u, c.file.parsed = some u ∧ c.decl ∈ u.declarations
  public : header.public
  shared : c.owner.members[c.decl.name.text]? = some header
  spelling : Spelling c.decl limit xs

theorem Body.claimed (b : Body i c hdr lim xs) : Implements i c := by
  obtain ⟨u,read,mem⟩ := b.source
  exact ⟨b.file,b.owner,u,read,mem,
    by simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,b.shared],b.spelling.defined⟩

structure Realized (m : CheckedModule) (c : Claim) (hdr : Member) (lim : Option (Array Token))
    (xs : Array Stmt) (row : CheckedFunction) : Prop where
  member : row ∈ m.functions
  path : row.path = c.file.disk
  linked : ∃ v : Context, v.owner = c.owner ∧ v.file = c.file.disk ∧ linkDeclaration v c.decl = .ok row.decl
  lexical : LocalScope row ↔ InBlock xs
  grants : row.effects = Effects.grants (some hdr.effects)
  honors : Honors m row hdr lim

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem realized (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (pass : Preparation.Run i provider keep deps t out) (src : Body i c hdr lim xs) :
    ∃ p row, t.checked.pipeline = some p ∧ Realized p.checked c hdr lim xs row := by
  obtain ⟨units,p,d,run,pipe,original_,u,unit,here⟩ := retained cap pass src.claimed src.spelling.terminal
  obtain ⟨v,owner,disk,step⟩ := original_.link
  have visible := (cap.lexical.owners _ src.file _ src.owner).1
  have link := src.spelling.link step (owner.symm ▸ src.shared) (owner.symm ▸ (cap.valid_names visible).visible src.shared src.public)
  obtain ⟨fn,body,eq,paired,vars,val,rewrite_⟩ := link.entry
  have raw := src.spelling.body
  rw [val] at raw
  cases Option.some.inj raw
  obtain ⟨row,mem,path,decl,honors⟩ := link.honored run.admits.source unit here
  have scope := (Physical.rewritten rewrite_).2
  have grant : Vive.Surface.Effects.annotation row = some hdr.effects := by
    simp only [Vive.Surface.Effects.annotation,decl,eq,paired.1]
  have bounded : Bounded t.required.names row := .inr (.inr (by simp [grant]))
  refine ⟨p,row,pipe,mem,path,⟨v,owner,disk,by rw [decl]; exact step⟩,?_,?_,honors⟩
  · simpa [LocalScope,Generation.InBody,decl,eq] using scope.symm
  · rw [run.admits.grants mem bounded,grant]

end ViveProofs.Effects.Package.Claims
