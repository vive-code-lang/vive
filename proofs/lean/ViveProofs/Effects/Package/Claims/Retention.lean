-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Claims.Issued
import ViveProofs.Effects.Package.Claims.Frames
import ViveProofs.Effects.Package.Claims.External

/-! A physical alias competing at a shared implementation's key
    must come from the same source declaration. The real claims
    table supplies uniqueness, including in mixed files. -/
namespace ViveProofs.Effects.Package.Claims
open Vive.Surface Vive.Surface.Package
open Physical (Target Present)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem local_alias (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (run : Preparation.Run i provider retain deps t result)
    (mem : Present t.sources.sources p d) (target : Target d n) :
    ∃ c, Issued i t.imported.env deps c d ∧ ∃ k, Target c.decl k := by
  obtain ⟨u,unit,hit⟩ := mem
  rcases Preparation.provenance run.localUnits unit with required | ⟨file,local_,read⟩
  · exact ((required_unit cap run.required required).plain hit target).elim
  obtain ⟨_,src,m,fs,parsed,owner,scope_,linked_⟩ := read
  obtain ⟨raw,seen,step⟩ := (Implementation.declarations linked_).mem_right hit
  obtain ⟨_,k,request⟩ := forwarding step target
  exact ⟨⟨m,file,raw⟩,⟨local_,owner,src,fs,parsed,authored_alias seen request,scope_,step⟩,k,request⟩

theorem same_alias (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (run : Preparation.Run i provider retain deps t result) (impl : Implements i c) (src : Issued i t.imported.env deps c r)
    (loc : Present t.sources.sources c.file.disk r) (other : Present t.inputs p d) (req : Target d n)
    (eq : d.name.text = r.name.text) : d = r ∧ ∃ k, Target c.decl k := by
  obtain ⟨a,raw,k,alias_⟩ := local_alias cap run (original loc other eq) req
  obtain ⟨rfl,same⟩ := src.unique cap.lexical run.localUnits impl raw (target_defined alias_) eq.symm
  exact ⟨same.symm,k,alias_⟩

theorem requested (ask : n ∈ Physical.names units) : ∃ p d k, Present units p d ∧ d.name.text = n ∧ Target d k := by
  obtain ⟨⟨label,key⟩,hit,eq⟩ := Array.mem_map.mp ask
  obtain ⟨a,src,name,tar⟩ := Physical.requests_iff.mp hit
  obtain ⟨p,u,loc,d,mem,rfl⟩ := Physical.entries_iff.mp src
  exact ⟨p,d,key,⟨u,loc,mem⟩,name.trans eq,tar⟩

def Terminal (d : Decl) := ∀ n, ¬Target d n

theorem isolated (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (run : Preparation.Run i provider retain deps t result) (impl : Implements i c) (src : Issued i t.imported.env deps c r)
    (loc : Present t.sources.sources c.file.disk r) (terminal : Terminal c.decl) : r.name.text ∉ Physical.names t.inputs := by
  intro ask
  obtain ⟨_,_,_,other,eq,req⟩ := requested ask
  obtain ⟨_,name,bad⟩ := same_alias cap run impl src loc other req eq
  exact terminal name bad

theorem retained (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (run : Preparation.Run i provider retain deps t result) (impl : Implements i c) (terminal : Terminal c.decl) :
    ∃ units p d, Preparation.Active i.scope t.sources.sources t.imported provider t.required.names units p ∧
      t.checked.pipeline = some p ∧ Issued i t.imported.env deps c d ∧ Present units c.file.disk d := by
  obtain ⟨r,loc,src⟩ := issued run.localUnits impl
  have off := isolated cap run impl src loc terminal
  have some_ : t.sources.sources ≠ #[] := by rintro empty; simp [Present,empty] at loc
  obtain ⟨units,p,active,check,_⟩ := run.active some_
  exact ⟨units,p,r,active,check,src,Physical.retained active.forwards (Preparation.entering loc) off⟩

end ViveProofs.Effects.Package.Claims
