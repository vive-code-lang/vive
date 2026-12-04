-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Requirements
import ViveProofs.CoreSyntax.Policy.Sites

/-! The safety graph retains the original limited call at its
    PC. Selection can retarget it to a concrete implementation.
    The permit-bearing declaration and source row are intact. -/
namespace ViveProofs.CoreSyntax.Policy
open Vive.Core (Checked CheckedProc Instr)
open Vive.Core.AdmissionInstances (Dispatch calls bindCalls nameInstances dispatchFor prepare)
open Vive.Core.Requirements (Application)
open Inventory (Limited)

def Picks (q : CheckedProc) (pc : Nat) (d : Dispatch) (app : Application) :=
  ∃ ins args windows y n, q.code[pc]? = some ins ∧
    calls d.methods d.names [] ins (!q.decl.params.isEmpty) = .step (.call app.name app.types args windows) y n

def Selection (p : Checked) (q : CheckedProc) (pc : Nat) (initial : Application) (target : CheckedProc) (next : Application) :=
  (target = q ∧ next = initial) ∨ ∃ insts, p.methodInstances p.needsLogicalInstances = .ok insts ∧
    let d := dispatchFor p (nameInstances p insts)
    target = bindCalls d [] q ∧ Picks q pc d next

theorem Selection.decl (picked : Selection p q pc a t b) : t.decl = q.decl := by
  rcases picked with ⟨rfl,_⟩ | ⟨_,_,rfl,_⟩ <;> rfl

private theorem intended : ∃ (a : Application),
    calls methods names [] (.step (.call n ts args windows) y z) symbolic =
      .step (.call a.name a.types args windows) y z := by
  unfold calls
  dsimp only
  split
  · exact ⟨⟨_,_⟩,rfl⟩
  · split <;> exact ⟨⟨_,_⟩,rfl⟩

theorem rebound (d : Dispatch) (site : Limited q pc ln app ps) :
    ∃ a, Picks q pc d a ∧ Limited (bindCalls d [] q) pc ln a ps := by
  obtain ⟨hit,perms,args,ws,y,z,loc⟩ := site
  let lift := fun i => calls d.methods d.names [] i (!q.decl.params.isEmpty)
  obtain ⟨a,chosen⟩ := intended (methods := d.methods) (names := d.names) (symbolic := !q.decl.params.isEmpty)
    (n := app.name) (ts := app.types) (args := args) (windows := ws) (y := y) (z := z)
  obtain ⟨r,index⟩ := Vive.Core.SSA.build_reads q.decl (q.code.map lift) d.signatures (fun _ => []) pc
  change (bindCalls d [] q).code[pc]? = _ at index
  simp only [Array.getElem?_map,loc,lift,Option.map_some,chosen] at index
  change (bindCalls d [] q).code[pc]? = some (r.instruction (calls d.methods d.names []
    (.step (.call app.name app.types args ws) y z) (!q.decl.params.isEmpty))) at index
  rw [chosen,Vive.Core.ReadMap.instruction,r.call] at index
  exact ⟨a,⟨_,_,_,_,_,loc,chosen⟩,hit,perms,_,_,_,_,index⟩

/-- Each caller in the original graph is still present at its own
    name, with any method calls rebound to the safety graph. -/
def Rebound (p : Checked) (q target : CheckedProc) :=
  target = q ∨ ∃ insts, p.methodInstances p.needsLogicalInstances = .ok insts ∧
    target = bindCalls (dispatchFor p (nameInstances p insts)) [] q

theorem Rebound.decl (h : Rebound p q t) : t.decl = q.decl := by
  rcases h with rfl | ⟨_,_,rfl⟩ <;> rfl

theorem worker_image (scope : Vive.Core.Admission.Safety unit safety visits) (original : unit.checked.findProc? q.decl.name = some q) :
    ∃ t, safety.findProc? t.decl.name = some t ∧ Rebound unit.checked q t := by
  obtain ⟨instances,named,h⟩ := scope
  split at h
  · obtain ⟨_,source⟩ := h
    unfold prepare at source
    dsimp only at source
    split at source
    · cases source
      exact ⟨q,original,.inl rfl⟩
    simp only [pure_bind] at source
    obtain ⟨more,_,done⟩ := Vive.Core.Result.bind_ok source
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Except.ok.inj done)
    let d := dispatchFor unit.checked (nameInstances unit.checked instances)
    refine ⟨_,?_,.inr ⟨instances,named,rfl⟩⟩
    rw [Checked.findProc?_eq] at original ⊢
    simp only [List.find?_append,List.find?_map]
    change ((unit.checked.procs.find? (fun x => x.decl.name == q.decl.name)).map (bindCalls d [])).or _ = _
    rw [original]
    rfl
  · rw [h.1]
    exact ⟨q,original,.inl rfl⟩

theorem image (scope : Vive.Core.Admission.Safety unit safety visits) (original : unit.checked.findProc? q.decl.name = some q)
    (site : Limited q pc ln app ps) :
    ∃ t, safety.findProc? t.decl.name = some t ∧ ∃ selected, Selection unit.checked q pc app t selected ∧ Limited t pc ln selected ps := by
  obtain ⟨t,found,match_⟩ := worker_image scope original
  refine ⟨t,found,?_⟩
  rcases match_ with rfl | ⟨insts,named,rfl⟩
  · exact ⟨app,.inl ⟨rfl,rfl⟩,site⟩
  · obtain ⟨a,chosen,call⟩ := rebound (dispatchFor unit.checked (nameInstances unit.checked insts)) site
    exact ⟨a,.inr ⟨insts,named,rfl,chosen⟩,call⟩

end ViveProofs.CoreSyntax.Policy
