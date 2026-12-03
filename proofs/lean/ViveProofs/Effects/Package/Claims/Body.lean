-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Claims.Rendering

/-! A separate value implementation reaches the real grant checker
    through lexical rewriting and physical forwarding. -/
namespace ViveProofs.Effects.Package.Claims
open Vive.Surface Vive.Surface.Package
open Implementation (Honors)
open Generation (LocalScope InBody)

inductive Spelling (d : Decl) : Option (Array Token) → FunctionBody → Prop
  | ordinary (val : d.value = .function fn) (private_ : d.isPublic = false) (ground : fn.typeParameters = #[])
      (defines : LocalUnits.defines d) : Spelling d fn.effects fn.body
  | implements (val : d.value = .implements names_ stmts) : Spelling d none (.statements stmts)

theorem Spelling.defined (s : Spelling d ann b) : LocalUnits.defines d := by
  cases s with
  | ordinary _ _ _ defines => exact defines
  | implements val => simp [LocalUnits.defines,val]

theorem Spelling.body (s : Spelling d ann b) : Implementation.original? d = some b := by
  cases s with
  | ordinary val _ _ _ | implements val => simp [Implementation.original?,val]

theorem Spelling.link (s : Spelling d ann raw) (code : linkDeclaration view d = .ok out)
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

structure Body (i : Inputs) (c : Claim) (header : Member) (limit : Option (Array Token)) (raw : FunctionBody) : Prop where
  file : c.file ∈ i.units
  owner : i.scope.module? c.file.module = .ok c.owner
  source : ∃ u, c.file.parsed = some u ∧ c.decl ∈ u.declarations
  public : header.public
  shared : c.owner.members[c.decl.name.text]? = some header
  spelling : Spelling c.decl limit raw

theorem Body.claimed (b : Body i c hdr lim raw) : Implements i c := by
  obtain ⟨u,read,mem⟩ := b.source
  exact ⟨b.file,b.owner,u,read,mem,
    by simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,b.shared],b.spelling.defined⟩

structure Realized (m : CheckedModule) (c : Claim) (hdr : Member) (lim : Option (Array Token))
    (raw : FunctionBody) (row : CheckedFunction) : Prop where
  member : row ∈ m.functions
  path : row.path = c.file.disk
  linked : ∃ v : Context, ∃ r fn units, v.owner = c.owner ∧ v.file = c.file.disk ∧ linkDeclaration v c.decl = .ok r ∧
    r.value = .function fn ∧ resolvedBody v #[] raw = .ok fn.body ∧ Rendered v.scope units r row.decl
  lexical : LocalScope row ↔ InBody raw
  grants : row.effects = Effects.grants (some hdr.effects)
  honors : Honors m row hdr lim

theorem Realized.direct (result : Realized m c hdr lim raw row) (plain : Physical.Plain raw) :
    ∃ v : Context, v.owner = c.owner ∧ v.file = c.file.disk ∧ linkDeclaration v c.decl = .ok row.decl := by
  obtain ⟨v,_,_,_,owner,file,step,fn,linked_,made⟩ := result.linked
  rw [made.same_of_plain fn ((Physical.rewritten linked_).1 plain)] at step
  exact ⟨v,owner,file,step⟩

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem realized (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (pass : Preparation.Run i provider keep deps t out) (src : Body i c hdr lim raw) :
    ∃ p row, t.checked.pipeline = some p ∧ Realized p.checked c hdr lim raw row := by
  obtain ⟨_,p,d,g,run,pipe,original_,expansion,at_⟩ := rendered cap pass src.claimed
  obtain ⟨_,_,u,fs,_,_,_,step⟩ := original_
  let v := ctx i t.imported.env deps c u fs
  have visible := (cap.lexical.owners _ src.file _ src.owner).1
  have link := src.spelling.link step src.shared ((cap.valid_names visible).visible src.shared src.public)
  obtain ⟨fn,body,eq,paired,vars,val,rewrite_⟩ := link.entry
  have same := Option.some.inj (val.symm.trans src.spelling.body)
  subst body
  obtain ⟨final_,value,ty,limit,declared_,lexical⟩ := expansion.bounds eq
  obtain ⟨row,mem,path,decl⟩ := at_.checked value (ty.trans vars) run.admits.source
  have preserved : Implementation.Paired hdr lim final_ :=
    ⟨(declared_ (by simp [paired.1])).trans paired.1,limit.trans paired.2⟩
  have row_ : row.decl.value = .function final_ := by rw [decl,value]
  have grant : Vive.Surface.Effects.annotation row = some hdr.effects := by
    simp only [Vive.Surface.Effects.annotation,row_,preserved.1]
  have bounded : Bounded t.required.names row := .inr (.inr (by simp [grant]))
  refine ⟨p,row,pipe,mem,path,⟨v,d,fn,t.inputs,rfl,rfl,step,eq,rewrite_,?_⟩,?_,?_,
    Implementation.honors run.admits.source mem row_ preserved⟩
  · rw [decl]; exact expansion
  · simpa [LocalScope,row_] using lexical.trans (Physical.rewritten rewrite_).2.symm
  · rw [run.admits.grants mem bounded,grant]

end ViveProofs.Effects.Package.Claims
