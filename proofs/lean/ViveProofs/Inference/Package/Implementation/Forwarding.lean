-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Implementation.Arguments
import ViveProofs.Effects.Package.Preparation

/-! The physical call of a package alias uses the labels
    of the imported signature in order. Fixing a label inserts
    the authored argument at that position, irrespective of
    the implementation's local parameter spelling. -/

namespace ViveProofs.Inference.Package.Implementation

open Vive.Surface

open Resolve
open ViveProofs.Effects.Package

theorem forwarded_labels (expand : Physical.Expansion scope headers units d t ds name base output)
    (decl : d.value = .function fn) (route : fn.body = .forwarding t bs) (known_ : headers[t.text]? = some sig) :
    Forwards d.name t bs (sig.params.map Prod.fst) output := by
  have src : (ds.get! d.name.text).decl.value = .function fn := by rw [expand.selected,decl]
  obtain ⟨_,_,emit⟩ := expand.resolves.action src route
  obtain ⟨ps,pick_,claim⟩ := applied emit
  rwa [expand.selected,(shared_labels known_ pick_).1] at claim

theorem Forwards.position {i : Nat} (h : Forwards name t bs ns fn) (label : ns[i]? = some n) :
    ∃ args, fn.body = .statements #[.ret name.toSite (some (.call t args))] ∧
      args[i]? = some (actual name (supplied bs) n i) := by
  obtain ⟨b,rfl⟩ := Array.getElem?_eq_some_iff.mp label
  exact ⟨_,h.call,by simp [arguments,b]⟩

theorem Forwards.bound {i : Nat} (h : Forwards name t bs ns fn) (label : ns[i]? = some n) (selected : supplied bs n = some e) :
    ∃ args, fn.body = .statements #[.ret name.toSite (some (.call t args))] ∧ args[i]? = some e := by
  simpa [actual,selected] using h.position label

theorem prepared_alias (run : Preparation.Run input provider retain deps stages result)
    (local_ : Physical.Present stages.sources.sources path d) (one : Physical.Unshadowed stages.inputs d)
    (decl : d.value = .function fn) (alias_ : fn.body = .forwarding t bs) (ground : fn.typeParameters = #[])
    (pub : d.isPublic) (sig_ : stages.imported.env.signatures[t.text]? = some sig) :
    ∃ p, stages.checked.pipeline = some p ∧ ∃ row ∈ p.checked.functions, ∃ next, row.path = path ∧
      row.decl = {d with value := .function next} ∧ Forwards d.name t bs (sig.params.map Prod.fst) next := by
  obtain ⟨p,pipe,_,_,_,next,expansion,row,mem,site,same,_⟩ := run.alias local_ one decl alias_ ground pub
  exact ⟨p,pipe,row,mem,next,site,same,forwarded_labels expansion decl alias_ sig_⟩

end ViveProofs.Inference.Package.Implementation
