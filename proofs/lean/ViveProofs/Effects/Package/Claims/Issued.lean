-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Claims.Collection
import ViveProofs.Effects.Package.Claims.Forms
import ViveProofs.Effects.Package.Preparation.Files

/-! Compare the private or shared key of a linked declaration to the
    identity used by the package's duplicate-implementation check. -/
namespace ViveProofs.Effects.Package.Claims
open Vive.Surface Vive.Surface.Package
open LocalUnits (defines fileScope FileScope bundle)
open Preparation (calls)
open Physical (Present)
open Std (HashMap)

def ctx (i : Inputs) (env : TypeEnv) (deps : Frame.Callables) (c : Claim) (u : ParsedModule) (fs : FileScope) :=
  let extra := fs.imports u env deps
  linkContext i.scope c.owner c.file.disk (bundle (Prototypes.bodies c.owner u) extra) (calls c.owner c.file.disk extra)

def Issued (i : Inputs) (env : TypeEnv) (deps : Frame.Callables) (c : Claim) (r : Decl) :=
  c.file ∈ i.units ∧ i.scope.module? c.file.module = .ok c.owner ∧ ∃ u fs, c.file.parsed = some u ∧
    c.decl ∈ u.declarations ∧ fileScope i c.owner c.file u = .ok fs ∧ linkDeclaration (ctx i env deps c u fs) c.decl = .ok r

theorem Issued.claim (src : Issued i env deps c r) (found : c.decl.name.text ∈ c.owner.members) (def_ : defines c.decl) :
    Implements i c := by
  obtain ⟨file,lookup,u,_,parsed,decl,_⟩ := src
  exact ⟨file,lookup,u,parsed,decl,found,def_⟩

theorem Issued.link (src : Issued i env deps c r) :
    ∃ view : Context, view.owner = c.owner ∧ view.file = c.file.disk ∧ linkDeclaration view c.decl = .ok r := by
  obtain ⟨_,_,u,fs,_,_,_,pass⟩ := src
  exact ⟨ctx i env deps c u fs,rfl,rfl,pass⟩

theorem Issued.determines (a : Issued i env deps c x) (b : Issued i env deps c y) : x = y := by
  obtain ⟨_,_,u,fs,file,_,names,read⟩ := a
  obtain ⟨_,_,v,gs,other,_,ctx_,write⟩ := b
  cases Option.some.inj (file.symm.trans other)
  cases Except.ok.inj (names.symm.trans ctx_)
  exact Except.ok.inj (read.symm.trans write)

private theorem resolved (def_ : defines d) (pass : linkDeclaration view d = .ok r) :
    (Procedure d ∨ d.name.text ∈ view.owner.members) ∧ view.resolve d.name = .ok r.name := by
  cases v : d.value
  case function f => exact ⟨.inl ⟨f,v⟩,(callable pass v).1⟩
  case implements ps xs =>
    obtain ⟨_,hit,route⟩ := Implementation.implements v pass
    exact ⟨.inr (by simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,hit]),route.name⟩
  all_goals simp [defines,v] at def_

theorem Issued.symbol (src : Issued i env deps c r) (lex : Lexical pkg i) (def_ : defines c.decl) :
    Symbol c.owner c.file.disk c.decl.name.text r.name.text := by
  obtain ⟨mem,owner,u,fs,input,decl,_,pass⟩ := src
  obtain ⟨eligible,name⟩ := resolved def_ pass
  have canon := (lex.owners _ mem _ owner).2.2.2
  have simple := (lex.labels _ mem u input).defined decl def_
  exact Claims.symbol (call_names _ _ _ _) canon simple (Array.mem_append.mpr (.inl (Prototypes.filtered decl def_))) eligible name

theorem Issued.address (x : Issued i env deps a r) (y : Issued i env deps b s)
    (lex : Lexical pkg i) (left : defines a.decl) (right : defines b.decl) (eq : r.name.text = s.name.text) :
    a.owner = b.owner ∧ a.decl.name.text = b.decl.name.text := by
  obtain ⟨_,pa,ma,_⟩ := lex.owners _ x.1 _ x.2.1
  obtain ⟨_,pb,mb,_⟩ := lex.owners _ y.1 _ y.2.1
  have one := x.symbol lex left
  rw [eq] at one
  obtain ⟨same,name⟩ := one.same (y.symbol lex right) (pa.trans pb.symm)
  have found := x.2.1
  rw [←ma,same,mb] at found
  exact ⟨Except.ok.inj (found.symm.trans y.2.1),name⟩

theorem Issued.unique (lex : Lexical pkg i) (run : LocalUnits.load i env deps required = .ok out)
    (impl : Implements i a) (x : Issued i env deps a r) (y : Issued i env deps b s)
    (right : defines b.decl) (eq : r.name.text = s.name.text) : a = b ∧ r = s := by
  obtain ⟨_,_,_,_,_,present,left⟩ := impl
  obtain ⟨owner,name⟩ := x.address y lex left right eq
  have member : b.decl.name.text ∈ b.owner.members := by rw [←owner,←name]; exact present
  have id_ := Claims.unique run (x.claim present left) (y.claim member right) (by simp [Claim.key,owner,name])
  cases id_
  exact ⟨rfl,x.determines y⟩

theorem issued (ok : LocalUnits.load i env deps required = .ok out) (decl : Implements i c) :
    ∃ r, Present out.sources c.file.disk r ∧ Issued i env deps c r := by
  obtain ⟨file,mod,u,parsed,item,_,def_⟩ := decl
  obtain ⟨⟨p,m⟩,hit,disk,_,_,fs,in_,owner,scope_,pass⟩ := Preparation.selected ok file (by simp [parsed])
  cases Option.some.inj (parsed.symm.trans in_)
  cases Except.ok.inj (mod.symm.trans owner)
  obtain ⟨r,mem,read⟩ := (Implementation.declarations pass).mem_left (Array.mem_append.mpr (.inl (Prototypes.filtered item def_)))
  exact ⟨r,⟨m,(show p = c.file.disk from disk) ▸ hit,mem⟩,file,mod,u,fs,parsed,item,scope_,read⟩

end ViveProofs.Effects.Package.Claims
