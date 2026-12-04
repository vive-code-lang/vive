-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Assembly.Header

/-! The preservation solver tracks sparse tables and compact cursors. No requested formal in the compiler’s forwarding graph can belong to a non-owning assembly signature. -/
namespace ViveProofs.Execution.Assembly
open Vive.Core Vive.Core.Typing
open ViveProofs.Typing.Producer

open CallFrame (Requested)
open ViveProofs.Typing.Producer.Tables (carrier)

private theorem lift (h : Selection p g) (req : Requested g k) : Requested p k := by
  induction req with
  | root hit =>
    obtain ⟨q,mem,found⟩ := List.mem_flatMap.mp hit
    obtain ⟨a,read,e⟩ := h.worker q mem
    have code := congrArg CheckedProc.code e
    change a.code = q.code at code
    exact .root (List.mem_flatMap.mpr ⟨a,(findDecl?_member read).1,by rwa [code]⟩)
  | @step parent _ _ prev run next ih =>
    cases run
    have changed : CallFrame.children (CallFrame.bodies p) parent = CallFrame.children (CallFrame.bodies g) parent := by
      cases hit : g.findProc? parent.1
      · simp only [CallFrame.children,CallFrame.bodies_eq,hit,Option.bind,Option.elim_none] at next
        contradiction
      simp only [CallFrame.children,h.body_eq hit]
    exact ih.step rfl (changed.symm ▸ next)

private theorem allocated (h : carrier t) : t.owns := by
  unfold carrier at h
  split at h <;> first | rfl | contradiction

private theorem Header.plain (data : Header d) (p : Checked) (i : Nat) : ¬carrier ((env p d {}).ty i) := by
  simp only [Env.ty,Env.slot,env,Proc.slots,data.locals,List.append_nil,List.getElem?_toArray]
  cases hit : d.args[i]?
  · intro impossible; contradiction
  exact fun bad => data.free _ (List.mem_of_getElem? hit) (allocated bad)

theorem unrequested (lower : lowerKeys input root = .ok g) (need : Requested g k) (found : g.findProc? k.1 = some q) :
    ¬q.decl.isAssembly := by
  intro asm
  obtain ⟨_,_,img,_,_,again,cut⟩ := KeyLower.lowerKeys_build lower
  have pick := selection_pruned (img.recheck_unique again) cut
  obtain ⟨_,run⟩ := img.recheck_bodies again
  obtain ⟨mem,name⟩ := findDecl?_member found
  obtain ⟨a,source,eq⟩ := pick.worker _ mem
  rw [name] at source
  have carrier_ := Tables.requested_type (plan:={}) run (lift pick need) source
  have original := congrArg (fun b : CheckedProc => b.decl.isAssembly) eq
  change a.decl.isAssembly = q.decl.isAssembly at original
  exact (produced run (findDecl?_member source).1 (original.symm ▸ asm)).plain _ _ carrier_

theorem requested_body (lower : lowerKeys input root = .ok g) (need : Requested g k) :
    CallFrame.bodies g k.1 = CallFrame.bodies g.declineAssembly k.1 := by
  simp only [CallFrame.bodies_eq,Checked.declined_find]
  cases found : g.findProc? k.1
  · rfl
  rename_i q
  simp only [Option.map,q.assembly_kept (unrequested lower need found)]
  rfl

theorem children (p : Checked) (k : CallFrame.Formal) :
    CallFrame.children (CallFrame.bodies p) k = CallFrame.children (CallFrame.bodies p.declineAssembly) k := by
  simp only [CallFrame.children,CallFrame.bodies_eq,Checked.declined_find]
  cases p.findProc? k.1
  · rfl
  rename_i q
  simp only [Option.map,Option.bind]
  by_cases asm : q.decl.isAssembly
  · obtain ⟨_,leaf⟩ := native asm
    obtain ⟨decl,code⟩ := q.assembly_declined asm
    simp only [CallFrame.body?,leaf,decl,code,Option.isSome_some,Bool.true_or,↓reduceIte]
    split <;> rfl
  rw [q.assembly_kept asm]
  rfl

theorem demands (h : Opaque p) :
    (p.declineAssembly.procs.flatMap fun q => CallFrame.demands q.code) =
    (p.procs.flatMap fun q => CallFrame.demands q.code) := by
  simp only [Checked.declineAssembly,List.flatMap_map]
  unfold List.flatMap
  apply congrArg List.flatten
  apply List.map_congr_left
  intro q mem
  by_cases asm : q.decl.isAssembly
  · have empty : q.code = #[] := by simpa using h _ mem asm
    rw [empty,(q.assembly_declined asm).2]
    rfl
  rw [q.assembly_kept asm]

end ViveProofs.Execution.Assembly
