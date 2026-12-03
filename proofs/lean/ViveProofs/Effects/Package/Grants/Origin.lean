-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Grants.Raw

/-! At a public shared symbol the physical forwarding table chooses
    a linked declaration from an acquired file belonging to that
    module, or the exact bodyless stub of its registered header. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
open Manifest (Bundle Event Captured)
open Claims (Claim Issued)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M} {n : String}

structure Origin (s : Scope) (b : Bundle) (e : Event) (u : ParsedModule) (c : Claim) : Prop where
  registered : Closed s b.catalog c.owner
  file : e ∈ b.events
  event : e.file = c.file
  unit : e.file.parsed = some u
  declaration : c.decl ∈ u.declarations

theorem origin_of (cap : Captured o pkg ordinary specs docs trace i) (src : Issued i env deps c d) :
    ∃ b ∈ trace.bundles, ∃ e u, Origin trace.scope b e u c := by
  obtain ⟨file,owner,u,_,read,decl,_⟩ := src
  obtain ⟨b,mem,e,event,eq,_,m,_,_,found,closed⟩ := cap.file_owner file
  rw [Except.ok.inj (found.symm.trans owner)] at closed
  exact ⟨b,mem,e,u,closed,event,eq,by rwa [eq],decl⟩

def Located (trace : Manifest.Trace M) (i : Inputs) (env : TypeEnv) (deps : Frame.Callables) (owner : Interface)
    (n : String) (p : String) (d : Decl) :=
  ∃ file src, file.disk = p ∧ src.name.text = n ∧ Prototypes.keep owner src ∧
    Issued i env deps ⟨owner,file,src⟩ d ∧ ∃ b ∈ trace.bundles, ∃ e u, Origin trace.scope b e u ⟨owner,file,src⟩

theorem located (cap : Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (known : Known i.scope m) (slot : m.members[n]? = some hdr) (pub : hdr.public) (at_ : Physical.Present t.inputs p d)
    (proc : Claims.Procedure d) (phys : d.name.text = key m n) : Located trace i t.imported.env deps m n p d := by
  obtain ⟨file,src,path,issued_,label,kept⟩ := raw cap run known slot pub at_ proc phys
  exact ⟨file,src,path,label,kept,issued_,origin_of cap issued_⟩

def Original (trace : Manifest.Trace M) (i : Inputs) (t : Preparation.Stages) (deps : Frame.Callables) (owner : Interface)
    (n : String) (f : FunctionDecl) (hdr : Member) :=
  (∃ p d, Located trace i t.imported.env deps owner n p d ∧ d.value = .function f) ∨
    (Physical.local? t.inputs (key owner n) = none ∧ f.body = .signature ∧
     f.effects = some hdr.effects ∧ f.implementationEffects = none)

theorem selected (cap : Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (known : Known i.scope m) (slot : m.members[n]? = some hdr) (pub : hdr.public)
    (load : Forwarding.declarations t.inputs i.scope = .ok ds) (read : (ds.get! (key m n)).decl.value = .function f) :
    Original trace i t deps m n f hdr := by
  rcases Physical.original load read with ⟨a,hit,raw⟩ | ⟨⟨v,k⟩,inc,absent,eq,sig,eff,impl⟩
  · obtain ⟨seen,name⟩ := Physical.local_source hit
    obtain ⟨p,u,mem,d,at_,rfl⟩ := Physical.entries_iff.mp seen
    exact .inl ⟨p,d,located cap run known slot pub ⟨u,mem,at_⟩ ⟨f,raw⟩ name,raw⟩
  obtain ⟨⟨label,found⟩,_⟩ := Physical.imported_iff.mp inc
  rw [cap.exported.1.origin label v found] at found
  obtain ⟨rfl,rfl⟩ := same found known eq
  simp [Std.HashMap.getElem!_eq_getD_default,Std.HashMap.getD_eq_getD_getElem?,slot] at eff
  exact .inr ⟨absent,sig,eff,impl⟩

theorem input_origins (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (ok : prepare i provider retain deps = .ok out) :
    ∃ trace t, Captured Manifest.runtime pkg ordinary specs docs trace i ∧ Preparation.Run i provider retain deps t out ∧
      ∀ m, Known i.scope m → ∀ (n : String) hdr, m.members[n]? = some hdr → hdr.public →
        ∀ ds, Forwarding.declarations t.inputs i.scope = .ok ds → ∀ f, (ds.get! (key m n)).decl.value = .function f →
          Original trace i t deps m n f hdr := by
  obtain ⟨trace,_,cap⟩ := Manifest.input_files read
  obtain ⟨t,run⟩ := Preparation.stages ok
  exact ⟨trace,t,cap,run,fun _ known _ _ slot pub _ load _ hit => selected cap run known slot pub load hit⟩

end ViveProofs.Effects.Package.Grants
