-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Qualifiers.Link
import ViveProofs.Inference.Package.Workers.Placement

/-! Every acquired public package alias selects the same immediate
    procedure in its logical header and checked forwarding body. -/
namespace ViveProofs.Effects.Package.Qualifiers
open Vive.Surface Vive.Surface.Package
open Manifest (Captured)
open Claims (Claim Context Issued Rendered)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

structure Connected (m : CheckedModule) (c : Claim) (r : ForwardTarget) (row : CheckedFunction) : Prop where
  member : row ∈ m.functions
  path : row.path = c.file.disk
  public : row.decl.isPublic
  linked : ∃ v : Context, ∃ d units, v.owner = c.owner ∧ v.file = c.file.disk ∧ linkDeclaration v c.decl = .ok d ∧
    Physical.Target d (destination r) ∧ Rendered v.scope units d row.decl
  call : Invokes (destination r) row.decl

theorem checked (cap : Captured o pkg ordinary specs docs trace i) (pass : Preparation.Run i provider keep deps t out)
    (src : Source b c.file c.decl) (req : Request trace.scope i b c r base public_) :
    ∃ p row, t.checked.pipeline = some p ∧ Connected p.checked c r row := by
  obtain ⟨_,p,d,raw,run,pipe,issued_,expansion,loc⟩ := Claims.rendered cap pass req.claim
  have edge := selected cap pass.imported req issued_
  obtain ⟨pub,f,val,params⟩ := src.public
  obtain ⟨fn,decl,exposed,ps,_⟩ := visible issued_ pub req.member req.projection.public val
  obtain ⟨out,form,arg,_⟩ := expansion.bounds decl
  obtain ⟨row,mem,path,info⟩ := loc.checked form (arg.trans (ps.trans params)) run.admits.source
  obtain ⟨_,_,u,fs,_,_,_,step⟩ := issued_
  have after_ : Rendered i.scope t.inputs d row.decl := by rw [info]; exact expansion
  exact ⟨p,row,pipe,mem,path,(public_transfer after_).trans exposed,
    ⟨Claims.ctx i t.imported.env deps c u fs,d,t.inputs,rfl,rfl,step,edge,after_⟩,calls after_ edge⟩

def Linked (s : Scope) (i : Inputs) (out : Prepared) (b : Manifest.Bundle) (file : InputFile) (d : Decl) :=
  ∃ owner dst base pub idx m row, Request s i b ⟨owner,file,d⟩ dst base pub ∧ out.index? = some idx ∧
    idx.functions = m.functions ∧ idx.types = m.types ∧ Connected m ⟨owner,file,d⟩ dst row

theorem retained (cap : Captured o pkg ordinary specs docs trace i) (run : prepare i provider true deps = .ok out)
    (mem : b ∈ trace.bundles) (src : Source b file d) : Linked trace.scope i out b file d := by
  obtain ⟨t,pass⟩ := Preparation.stages run
  obtain ⟨owner,dst,base,pub,route⟩ := request cap mem src
  obtain ⟨p,row,pipe,call⟩ := checked cap pass src route
  obtain ⟨_,_,env⟩ := pass.pipeline pipe
  have made := pass.materialize
  rw [pipe] at made
  obtain ⟨idx,keep,_,types,rows⟩ := Inference.Package.Workers.retained made
  exact ⟨owner,dst,base,pub,idx,p.checked,row,route,pass.index.trans keep,rows,types.trans env,call⟩

theorem input_targets (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay templates) inputs)
    (run : prepare inputs provider true deps = .ok out) :
    ∃ trace, Manifest.Opened Manifest.runtime dir pkg specs choices overlay trace.access templates trace.deps ∧
      Captured Manifest.runtime pkg ordinary specs docs trace inputs ∧
      ∀ b ∈ trace.bundles, ∀ file d, Source b file d → Linked trace.scope inputs out b file d := by
  obtain ⟨trace,begin_,cap⟩ := Manifest.input_files read
  exact ⟨trace,begin_,cap,fun _ mem _ _ src => retained cap run mem src⟩

end ViveProofs.Effects.Package.Qualifiers
