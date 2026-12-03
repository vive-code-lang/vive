-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Finish
import ViveProofs.Effects.Package.Manifest.Files

/-! A module receipt relates the specified shared header and ordered
    source files to the completed catalog before export closure. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface
open Vive.Surface.Package
open Vive.Surface.Package.Manifest (Access Draft Files loadModule complete finalizerNames)
open ViveProofs.Surface.Rewrite (Ordered)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Observation M}

structure Bundle where
  spec : ModuleSpec
  header? : Option Header
  events : List Event
  catalog : Interface

def Bundle.paths (b : Bundle) (root : System.FilePath) := headerPaths root b.header? ++ Manifest.paths root b.events

def Bundle.procedures (b : Bundle) := contributions false (b.header?.map Header.parsed) ++ cells b.events

def Admitted (o : Observation M) (r : Access M) (b : Bundle) :=
  ∃ files a z, Start o r b.spec b.header? files a ∧ Steps o r a (requests b.spec) b.events z ∧
    complete z.catalog z.files.units = .ok b.catalog

theorem admitted (load : o.Returns (loadModule r spec files) out) :
    ∃ b, Admitted o r b ∧ b.spec = spec ∧ b.catalog = out.catalog ∧
      out.files.units.toList = files.units.toList ++ records b.events ∧
      out.files.paths.toList = files.paths.toList ++ b.paths r.root ∧
      (∀ xs, Unique xs files → Unique xs out.files) := by
  unfold loadModule at load
  obtain ⟨draft,init,load⟩ := o.then_ load
  obtain ⟨mid,one,load⟩ := o.then_ load
  obtain ⟨last,two,load⟩ := o.then_ load
  obtain ⟨result,finished,load⟩ := o.then_ load
  obtain ⟨head,src⟩ := start init
  obtain ⟨xs,p⟩ := receive one
  obtain ⟨ys,q⟩ := receive two
  have both := p.append q
  cases o.returned load
  refine ⟨⟨spec,head,xs++ys,result⟩,⟨files,draft,last,src,both,o.check finished⟩,rfl,rfl,?_,?_,?_⟩
  · rw [both.units,src.units]
  · simp only [Bundle.paths,both.locations,src.locations,List.append_assoc]
  · exact fun _ valid => both.unique (src.unique valid)

theorem Admitted.header (h : Admitted o r b) :
    b.spec.interface = b.header?.map Header.disk ∧ ∀ x, b.header? = some x → x.read o r := by
  obtain ⟨_,_,_,init,_,_⟩ := h
  exact ⟨init.selects,init.read⟩

theorem Admitted.events (h : Admitted o r b) : Ordered (Requested o r) (requests b.spec) b.events := by
  obtain ⟨_,_,_,_,ev,_⟩ := h; exact ev.ordered

theorem Admitted.directory (h : Admitted o r b) : ∃ m, Catalog.Extends (base r.identity b.spec.name) b.procedures m ∧
    Hidden (finalizerNames m) m b.catalog := by
  obtain ⟨_,_,z,init,ev,end_⟩ := h
  exact ⟨z.catalog,init.incorporates.catalog.append ev.catalog,completed end_⟩

theorem Admitted.address (h : Admitted o r b) : b.catalog.package = r.identity ∧ b.catalog.name = b.spec.name := by
  obtain ⟨_,p,_,q,_⟩ := h.directory
  exact Prod.mk.inj (q.address.trans p.address)

theorem Admitted.owner (h : Admitted o r b) (src : e ∈ b.events) : e.file.module = b.spec.name := by
  obtain ⟨_,_,_,begin_,rest,_⟩ := h
  exact (rest.owner src).trans (congrArg Prod.snd begin_.incorporates.catalog.address)

inductive From (b : Bundle) : Bool → ParsedModule → Prop
  | contract (has : b.header? = some h) : From b false h.parsed
  | source (event : e ∈ b.events) (read : e.file.parsed = some u) : From b true u

theorem Admitted.includes (h : Admitted o r b) (src : From b body u) : Collection.Includes body u b.catalog := by
  obtain ⟨_,_,z,init,ev,end_⟩ := h
  obtain ⟨_,extra,_⟩ := completed end_
  cases src with
  | contract has => exact ((init.incorporates.includes (by rw [has]; rfl)).later ev.catalog).later extra
  | source member val => exact (ev.includes member val).later extra

theorem members : x ∈ b.procedures ↔ ∃ body u, From b body u ∧ x ∈ Collection.entries body u := by
  simp only [Bundle.procedures,cells,contributions,List.mem_append,List.mem_flatMap,Option.mem_toList,Option.mem_def,Option.map_eq_some']
  constructor
  · rintro (⟨_,⟨_,has,rfl⟩,yes⟩|⟨e,member,u,found,item⟩)
    · exact ⟨false,_,.contract has,yes⟩
    · exact ⟨true,u,.source member found,item⟩
  · rintro ⟨_,_,h,mem⟩
    cases h with
    | contract has => exact .inl ⟨_,⟨_,has,rfl⟩,mem⟩
    | source ev val => exact .inr ⟨_,ev,_,val,mem⟩

theorem Admitted.public (h : Admitted o r b) {f : Member} (pub : f.public) :
    b.catalog.members[k]? = some f ↔ f.name.text = k ∧ ∃ body u, From b body u ∧ Collection.SourceMember body u f := by
  obtain ⟨mid,items,extra⟩ := h.directory
  rw [extra.public pub,items.member]
  simp [base,members,Collection.source_member,and_comm]

end ViveProofs.Effects.Package.Manifest
