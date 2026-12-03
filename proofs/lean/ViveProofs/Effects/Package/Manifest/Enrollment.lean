-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Bundle
import ViveProofs.Effects.Package.Locals

/-! Source names are registered only after the full module succeeds.
    Ordered descriptors relate the accumulated catalog, file units
    and dependency paths to each manifest entry. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface.Package
open Vive.Surface.Package.Manifest (Access Registry)
open Std (HashSet)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Observation M}

def initial (ordinary : List String) : Registry := {files := {disks := HashSet.ofList ordinary}}

structure Registered (identity : String) (ordinary : List String) (r : Registry) : Prop where
  addresses : Addresses identity r.modules.toList
  names : ∀ m ∈ r.modules, m.name ∈ r.names
  unique : Unique ordinary r.files

theorem Registered.begin_ : Registered pkg ordinary (initial ordinary) :=
  ⟨by simp [Addresses,initial],by simp [initial],Unique.start ordinary⟩

theorem Registered.push (h : Registered pkg ordinary st) (fresh : ¬st.names.contains name)
    (identity : m.package = pkg) (label : m.name = name) (files : Unique ordinary next) :
    Registered pkg ordinary ⟨st.names.insert name,st.modules.push m,next⟩ := by
  have no (u : Interface) (mem : u ∈ st.modules) : u.name ≠ m.name := by
    intro eq; rw [←label,←eq] at fresh
    exact fresh (HashSet.mem_iff_contains.mp (h.names u mem))
  refine ⟨⟨?_,?_⟩,?_,files⟩
  · change (((st.modules.push m).toList).map Interface.name).Nodup
    have names_ : (st.modules.push m).toList = st.modules.toList ++ [m] := by simp
    rw [names_,List.map_append,List.Nodup,List.pairwise_append]
    refine ⟨h.addresses.1,by simp,?_⟩
    intro x mem y at_
    obtain ⟨u,hit,rfl⟩ := List.mem_map.mp mem
    have : y = m.name := by simpa using at_
    rw [this]; exact no u (Array.mem_toList.mp hit)
  · intro u mem
    rcases Array.mem_push.mp (Array.mem_toList.mp mem) with old | rfl
    · exact h.addresses.2 _ (Array.mem_toList.mpr old)
    · exact identity
  · intro u mem
    rcases Array.mem_push.mp mem with old | rfl
    · simp [h.names u old]
    · simp [label]

structure Enrolled (o : Observation M) (r : Access M) (spec : ModuleSpec) (st out : Registry) (b : Bundle) : Prop where
  spec : b.spec = spec
  admitted : Admitted o r b
  module_ : out.modules = st.modules.push b.catalog
  units : out.files.units.toList = st.files.units.toList ++ records b.events
  paths : out.files.paths.toList = st.files.paths.toList ++ b.paths r.root
  valid : ∀ ordinary, Registered r.identity ordinary st → Registered r.identity ordinary out

theorem enrolled (pass : o.Returns (Vive.Surface.Package.Manifest.enroll r st spec) out) :
    ∃ b, Enrolled o r spec st out b := by
  unfold Vive.Surface.Package.Manifest.enroll at pass
  split at pass
  · obtain ⟨_,fail,_⟩ := o.then_ pass
    exact (o.failed fail).elim
  rename_i fresh
  obtain ⟨_,_,pass⟩ := o.then_ pass
  obtain ⟨_,read,pass⟩ := o.then_ pass
  cases o.returned pass
  obtain ⟨b,h,rfl,eq,units,paths,unique⟩ := admitted read
  obtain ⟨pkg,name⟩ := h.address
  refine ⟨b,rfl,h,by simp [eq],units,paths,?_⟩
  rw [eq] at pkg name
  exact fun ordinary valid => valid.push fresh pkg name (unique ordinary valid.unique)

def files (bs : List Bundle) := bs.flatMap fun b => records b.events

def pathsOf (root : System.FilePath) (bs : List Bundle) := bs.flatMap fun b => b.paths root

structure Enrollment (o : Observation M) (r : Access M) (specs : List ModuleSpec) (first last : Registry)
    (bs : List Bundle) : Prop where
  order : bs.map Bundle.spec = specs
  admitted : ∀ b ∈ bs, Admitted o r b
  modules : last.modules.toList = first.modules.toList ++ bs.map Bundle.catalog
  units : last.files.units.toList = first.files.units.toList ++ files bs
  paths : last.files.paths.toList = first.files.paths.toList ++ pathsOf r.root bs
  valid : ∀ ordinary, Registered r.identity ordinary first → Registered r.identity ordinary last

theorem enrollment {specs : List ModuleSpec}
    (pass : o.Returns (specs.foldlM (Vive.Surface.Package.Manifest.enroll r) first) last) :
    ∃ bs, Enrollment o r specs first last bs := by
  induction specs generalizing first with
  | nil =>
    cases o.returned pass
    exact ⟨[],rfl,by simp,by simp,by simp [files],by simp [pathsOf],fun _ => id⟩
  | cons spec specs ih =>
    obtain ⟨_,read,pass⟩ := o.then_ pass
    obtain ⟨b,head⟩ := enrolled read
    obtain ⟨bs,rest⟩ := ih pass
    exact ⟨b::bs,by simp [head.spec,rest.order],List.forall_mem_cons.mpr ⟨head.admitted,rest.admitted⟩,
      by simp [rest.modules,head.module_],by simp [rest.units,head.units,files],by simp [rest.paths,head.paths,pathsOf],
      fun x ok => rest.valid x (head.valid x ok)⟩

end ViveProofs.Effects.Package.Manifest
