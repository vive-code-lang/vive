-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Inventory
import ViveProofs.Effects.Package.Consumer.Transfer

/-! The original package publishes a header for each local module.
    An external supplier comes from a dependency document supplied
    to the original package. Both can enter a consumer by origin. -/
namespace ViveProofs.Effects.Package.Consumer
open Vive.Surface Vive.Surface.Package
open Manifest (Inventory Captured Observation Trace latest?)
open ViveProofs.Json (field?)
open Lean (Json)

def Deliver (src dst : Inventory) (out : Json) (id : String) :=
  id ∉ dst.owned ∧ latest? dst.docs id = src.document? out id

structure Reads (src dst : Inventory) (out : Json) (id : String) : Prop where
  module_ : Deliver src dst out id
  bindings : ∀ j recv, field? out id = some j → Interface.fromApi j = .ok recv →
    ∀ (q origin : String), recv.typeBindings[q]? = some origin → ('/' ∉ q.toList ∨ q = origin) ∧ Deliver src dst out origin

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Observation M} {trace trace' : Trace M}

theorem emitted (cap : Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (mem : m ∈ i.modules) :
    field? out.logical m.origin = some (Emission.view i.scope t.checked.env m).api := by
  rw [run.logical]
  exact Emission.sent mem (Emission.owned cap.exported.2.1.loaded mem)

theorem document (cap : Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (known : Known i.scope m) :
    ∃ doc, (Inventory.mk pkg specs docs).document? out.logical m.origin = some doc ∧
      (∀ recv, Interface.fromApi doc = .ok recv → Supplier i.scope m recv) := by
  unfold Inventory.document?
  by_cases own : m.origin ∈ (Inventory.mk pkg specs docs).owned
  · rw [if_pos own]
    exact ⟨_,emitted cap run (cap.local_ known own),fun _ load => .archive (Inference.Package.Nominal.snapshot load)⟩
  rw [if_neg own]
  obtain ⟨j,last,deps⟩ := (cap.external_iff own).mp known
  refine ⟨j,last,?_⟩
  intro recv read
  cases Except.ok.inj (deps.symm.trans read)
  exact .same

theorem supplied (cap : Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (other : Captured o pkg' ordinary' specs' docs' trace' j)
    (known : Known i.scope m) (sep : Deliver ⟨pkg,specs,docs⟩ ⟨pkg',specs',docs'⟩ out.logical m.origin) :
    ∃ u, j.scope.modules[m.origin]? = some u ∧ Supplier i.scope m u := by
  obtain ⟨doc,here,to_⟩ := document cap run known
  obtain ⟨u,load,reg⟩ := other.available sep.1 (sep.2.trans here)
  exact ⟨u,reg,to_ u load⟩

structure Delivery (dst : Inputs) (out : Json) (m recv : Interface) (doc : Json) : Prop where
  emitted : field? out m.origin = some doc
  read : Interface.fromApi doc = .ok recv
  selected : dst.scope.modules[m.origin]? = some recv
  registered : Known dst.scope recv

theorem delivery (cap : Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (other : Captured o pkg' ordinary' specs' docs' trace' j) (mem : m ∈ i.modules)
    (load : Deliver ⟨pkg,specs,docs⟩ ⟨pkg',specs',docs'⟩ out.logical m.origin) :
    ∃ recv doc, Delivery j out.logical m recv doc := by
  have src := emitted cap run mem
  have found := load.2
  rw [Inventory.document?,if_pos (cap.own mem),src] at found
  obtain ⟨owner,read,reg⟩ := other.available load.1 found
  have copy := Inference.Package.Nominal.snapshot read
  exact ⟨owner,_,src,read,reg,by rw [Known,copy.origin,reg]⟩

structure Connected (src dst : Inputs) (out : Json) (m recv : Interface) (doc : Json) : Prop extends Delivery dst out m recv doc where
  providers : Supplies src.scope dst.scope m

theorem connection (cap : Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (other : Captured o pkg' ordinary' specs' docs' trace' j) (mem : m ∈ i.modules)
    (load : Reads ⟨pkg,specs,docs⟩ ⟨pkg',specs',docs'⟩ out.logical m.origin) :
    ∃ recv doc, Connected i j out.logical m recv doc := by
  obtain ⟨recv,doc,delivered⟩ := delivery cap run other mem load.module_
  have copy := Inference.Package.Nominal.received cap run mem delivered.emitted delivered.read
  refine ⟨recv,doc,delivered,?_⟩
  intro q m' used_ slot
  have key_ := (copy.owners q m'.origin).mpr ⟨used_,by rw [slot]; rfl⟩
  obtain ⟨spell,select_⟩ := load.bindings _ _ delivered.emitted delivered.read q _ key_
  have valid := cap.exported.1
  exact ⟨spell,supplied cap run other (((binding_iff valid).mp slot).known valid) select_⟩

theorem package_transfer (source : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (produce : prepare i provider retain deps = .ok out)
    (target : Manifest.runtime.Returns (inputFiles dir' pkg' ordinary' specs' docs' choices' overlay') j)
    (consume : prepare j provider' retain' deps' = .ok out') :
    ∃ t u, Preparation.Run i provider retain deps t out ∧ Preparation.Run j provider' retain' deps' u out' ∧
      ∀ m ∈ i.modules, Reads ⟨pkg,specs,docs⟩ ⟨pkg',specs',docs'⟩ out.logical m.origin →
        ∃ recv doc, Connected i j out.logical m recv doc ∧ ∀ (n : String) f, m.members[n]? = some f → f.public →
          Transferred i t out.logical j u m n f recv := by
  obtain ⟨_,_,cap⟩ := Manifest.input_files source
  obtain ⟨_,_,dst⟩ := Manifest.input_files target
  obtain ⟨t,run⟩ := Preparation.stages produce
  obtain ⟨u,run'⟩ := Preparation.stages consume
  refine ⟨t,u,run,run',?_⟩
  intro m mem read
  obtain ⟨recv,doc,conn⟩ := connection cap run dst mem read
  exact ⟨recv,doc,conn,fun _ _ slot pub => transfer cap run dst run' mem slot pub conn.emitted conn.read conn.registered conn.providers⟩

end ViveProofs.Effects.Package.Consumer
