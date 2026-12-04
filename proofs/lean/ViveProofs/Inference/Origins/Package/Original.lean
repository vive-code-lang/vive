-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Package.Frames
import ViveProofs.Inference.Origins.Package.Forwarding
import ViveProofs.Inference.Package.Workers.Inputs
import ViveProofs.Inference.Headers.Unique

/-! A checked local site belongs to its exact parsed manifest unit through type supplementation, forwarding, template instantiation and signature pairing. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

namespace Package
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)
open ViveProofs.Surface

open Effects.Package.Manifest (Captured)
open Effects.Package.Preparation (Run Active)
open Effects.Package.Physical (Present)
open ViveProofs.Effects.Package
open ViveProofs.Inference.Package.Workers (disjoint)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

def InUnit (src : ParsedModule) (decl : Site) (k : Key) (t : Token) :=
  ∃ d ∈ src.declarations, d.name.toSite = decl ∧ Binds d k t

/-- Recover the lexical declaration in the selected manifest input.
    Reserved filenames exclude imported schemes, and physical
    signature projections are excluded by their synthetic sites. -/
theorem local_file (cap : Captured o pkg phys_ specs docs source_ i) (run : Run i provider retain deps st result)
    (file_ : file ∈ i.units) (some_ : file.parsed = some src) (hit : Present st.sources.sources file.disk d)
    (e : Edge d k t) : InUnit src d.name.toSite k t := by
  obtain ⟨u,mem,seen⟩ := hit
  rcases Preparation.provenance run.localUnits mem with foreign | ⟨f,other,eq,parsed,_,ctx,read,_,_,got⟩
  · exact (disjoint run.required file_ foreign rfl).elim
  have same := Effects.Link.unique_key InputFile.disk _ cap.distinct_files (Array.mem_toList.mpr file_) (Array.mem_toList.mpr other) eq
  cases same
  cases Option.some.inj (some_.symm.trans read)
  obtain ⟨raw,old,step⟩ := (Implementation.declarations got).mem_right seen
  obtain ⟨site,edge⟩ := Package.original step e
  exact ⟨raw,retained old edge,site,edge⟩

theorem from_unit (cap : Captured o pkg phys_ specs docs source_ i) (run : Run i provider retain deps st result)
    (active : Active i.scope st.sources.sources st.imported provider st.required.names us pipeline)
    (file_ : file ∈ i.units) (some_ : file.parsed = some src) (hit : Present us file.disk d)
    (e : Edge d k t) : InUnit src d.name.toSite k t := by
  have old := before_forwards (aliases cap run) active.forwards hit e
  obtain ⟨_,fn,_⟩ := e.2.2
  exact local_file cap run file_ some_ (Grants.authored (Grants.data cap) cap.exported.1 run.imported old fn) e

theorem binding (cap : Captured o pkg phys_ specs docs source_ i) (run : Run i provider retain deps st result)
    (active : Active i.scope st.sources.sources st.imported provider st.required.names us pipeline)
    (file_ : file ∈ i.units) (some_ : file.parsed = some src) (fn_ : Worker us f) (path_ : f.path = file.disk)
    (read : Local f k t) : InUnit src f.decl.name.toSite k t := by
  have names_ := Inference.Headers.admitted_unique active.admits
  obtain ⟨⟨p,m⟩,mem,d,orig,eq,site,e⟩ := (fn_.authored names_).edge read.1 read.2.1 read.2.2
  rw [←site]
  have present : Present us file.disk d := ⟨m,(show p = file.disk from eq.trans path_) ▸ mem,orig⟩
  exact from_unit cap run active file_ some_ present e

theorem InUnit.exact_ (hit : InUnit src d k t) (read : Manifest.Read true file physical_ text src) : Tokens.Exact text k t := by
  obtain ⟨_,mem,_,edge⟩ := hit
  exact (element read mem).endpoints edge

end Package

end ViveProofs.Inference.Origins
