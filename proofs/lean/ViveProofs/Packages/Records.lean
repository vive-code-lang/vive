-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Plans
import Vive.Core.CLayout.Requirements
import Vive.HostView.Inventory

/-! VC-017. Each emitted recipe contains exactly the source records
    used by the layouts of its retained declarations and host views,
    in declaration order. Type arguments are instantiated at each
    field. A recursive view can bring in additional nested views. -/
namespace ViveProofs.Packages.Records
open Vive.Core Vive.Compiler.Package
open Vive.HostView (schema)
open Vive.HostView.Schema (Uses select mem_select)
open Native.Layout (Required Resolved)

def Used (rs : List Record) (roots : List Ty) (n : String) :=
  (∃ args, Required rs roots (.named n args)) ∨ Uses rs (Required rs roots) n

noncomputable def required (rs : List Record) (roots : List Ty) : List Record := select rs (Used rs roots)

private def nominal : Ty → Option String
  | .named n _ => some n
  | _ => none

private theorem name_iff : nominal t = some n ↔ ∃ args, t = .named n args := by
  cases t <;> simp [nominal]

private theorem view_iff (v : Native.Layout.Inventory p roots ts) (mem : r ∈ p.records) :
    r.name ∈ (schema p.records ts).map Record.name ↔ Uses p.records (Required p.records roots) r.name := by
  constructor
  · intro h
    obtain ⟨s,h,same⟩ := List.mem_map.mp h
    rw [←same]
    exact ((Vive.HostView.Schema.emitted_iff (fun _ => v.required)).mp h).2
  · intro h
    exact List.mem_map.mpr ⟨r,(Vive.HostView.Schema.emitted_iff (fun _ => v.required)).mpr ⟨mem,h⟩,rfl⟩

private theorem name_used (v : Native.Layout.Inventory p roots ts) :
    n ∈ ts.filterMap nominal ↔ ∃ args, Required p.records roots (.named n args) := by
  constructor
  · intro h
    obtain ⟨t,used,name⟩ := List.mem_filterMap.mp h
    obtain ⟨args,rfl⟩ := name_iff.mp name
    exact ⟨args,v.required.mp used⟩
  · rintro ⟨args,h⟩
    exact List.mem_filterMap.mpr ⟨_,v.required.mpr h,rfl⟩

private theorem emit (ok : Native.reachableTypes p roots = .ok ts) :
    recordsFor p roots = .ok (required p.records roots) := by
  classical
  have v := Native.Layout.reachableTypes_exact ok
  unfold recordsFor
  rw [ok]
  change Except.ok (p.records.filter fun r =>
    (Std.HashSet.ofList ((ts.filterMap nominal) ++ (schema p.records ts).map Record.name)).contains r.name) = _
  unfold required select
  apply congrArg Except.ok
  apply List.filter_congr
  intro r h
  apply Bool.eq_iff_iff.mpr
  rw [Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_append,view_iff v h,name_used v,decide_eq_true_eq]
  rfl

theorem computed : recordsFor p roots = .ok rs ↔ Resolved p roots ∧ rs = required p.records roots := by
  constructor
  · intro h
    obtain ⟨ts,ok,_⟩ := Result.bind_ok h
    exact ⟨Native.Layout.reachableTypes_iff.mp ⟨ts,ok⟩,Except.ok.inj (h.symm.trans (emit ok))⟩
  · rintro ⟨safe,rfl⟩
    obtain ⟨_,ok⟩ := Native.Layout.reachableTypes_iff.mpr safe
    exact emit ok

theorem included (ran : recordsFor p roots = .ok rs) : r ∈ rs ↔ r ∈ p.records ∧ Used p.records roots r.name := by
  rw [(computed.mp ran).2,required,mem_select]

def roots (r : Recipe) := WorkerRecipe.types (r.bodies ++ r.inlineBodies)

theorem inputs (h : Plans.Certificate p es trusted o obj pub mode sel out l ws hs) (mem : r ∈ out.units) :
    recordsFor l.workers.graph (roots r) = .ok r.records := by
  cases host : r.host
  · obtain ⟨_,_,_,_,worker⟩ := h.units.internal mem host
    simpa [roots,worker.header] using worker.records
  · obtain ⟨_,_,_,_,wrapper⟩ := h.units.publicEntry mem host
    exact wrapper.records

def Includes (l : Placement) (out : LinkPlan) := ∀ r ∈ out.units,
  Resolved l.workers.graph (roots r) ∧ r.records = required l.workers.graph.records (roots r)

theorem compiled {req : LinkRequest} (ok : req.compile units = .ok out) :
    ∃ p l ws hs, link units = .ok p ∧
      Plans.Certificate p req.exports req.trusted (req.options units) (.ofList req.objectCalls) (.ofList req.archiveWorkers)
        req.closed req.selection out l ws hs ∧ Includes l out := by
  obtain ⟨p,l,ws,hs,base,h⟩ := Plans.compiled ok
  exact ⟨p,l,ws,hs,base,h,fun _ m => computed.mp (inputs h m)⟩

end ViveProofs.Packages.Records
