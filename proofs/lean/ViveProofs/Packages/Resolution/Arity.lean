-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Winner
import ViveProofs.Packages.Resolution.Headers
import ViveProofs.Packages.Reselection
import ViveProofs.Typing.Producer.Headers
import ViveProofs.Typing.Producer.CallArity

/-! Every requested and selected instance in a source-built deployment
    has exactly its declared number of type arguments. The receiver
    consumes one argument, and family selection extracts its nominal
    arguments in place of the requested tuple. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core Instances
open ViveProofs.Typing.Producer

def Arity (p : Checked) (i : ProcInstance) := ∃ q, p.findProc? i.name = some q ∧ i.types.length = q.decl.params.length

theorem Arity.agree (left : Arity p i) (right : Arity p j) (name : i.name = j.name) : i.types.length = j.types.length := by
  obtain ⟨_,get,a⟩ := left
  obtain ⟨_,look,b⟩ := right
  rw [name,look] at get
  cases get
  exact a.trans b.symm

theorem requested_arity {o : Admission.Origin} (ok : o.Produces raw mode p)
    (use_ : Requested p src i) : Arity p i := by
  obtain ⟨q,read,n,ts,site,rfl⟩ := use_
  have member := (findDecl?_member read).1
  rcases site with ⟨_,_,_,_,_,_,_,body⟩ | ⟨_,cb⟩
  · obtain ⟨t,hit,len,_⟩ := produced_arity ok member body
    exact ⟨t,hit,by simpa [ProcInstance.ofCall] using len⟩
  obtain ⟨_,hit,len⟩ := produced_callback (plan := {}) (cb := (n,ts)) ok member (by simp [cb])
  obtain ⟨t,found,rfl⟩ := Option.map_eq_some'.mp hit
  exact ⟨t,found,by simpa [ProcInstance.ofCall] using len⟩

private theorem supplied_arity {ren : String → String} (offer : Supplies b dest entry)
    (target : dest.params.length = b.openArity + b.params.length)
    (request : ts.length = b.types.length + b.openArity)
    (pick : Selects (entry.rename ren) ts i) :
    i.name = ren dest.name ∧ i.types.length = dest.params.length := by
  cases offer with
  | tuple fixed simple =>
    cases pick
    simp [fixed,simple] at target
    exact ⟨rfl,by simp [target]⟩
  | receiver _ simple nominal =>
    cases pick
    simp [simple] at target
    simp [nominal] at request
    refine ⟨rfl,?_⟩
    dsimp only
    omega
  | family _ fixed _ =>
    cases pick
    rename_i arity
    simp [fixed] at target
    exact ⟨rfl,arity.trans target.symm⟩

private theorem offer_arity {o : Admission.Origin} (ok : o.Produces raw mode p)
    (stored : Stored (get p.methods req.name) offer) (pick : Selects offer req.types i)
    (known : Arity p req ∨ ∃ name, offer = .tuple req.types name)
    (hit : p.findProc? i.name = some worker) : Arity p i := by
  obtain ⟨b,run,source,_,table,_⟩ := ok.bound
  rw [ok.image,Methods.inherit_methods,ByteLiterals.intern_methods,←table] at stored
  have published : Published b.methods req.name offer := by
    apply stored_in
    cases offer <;> exact lookup_mem stored
  obtain ⟨key,item,local_ | imp,method,binding⟩ := ((bound run).choices .nil).mp published
  · obtain ⟨spec,_,m,d,evidence⟩ := local_
    obtain ⟨trace⟩ := Admission.scope_trace run
    have ar : req.types.length = spec.types.length + spec.openArity := by
      rcases known with ⟨caller,found,len⟩ | ⟨name,tuple⟩
      · have params := retained_parameters ok trace source evidence.method
          (show p.findProc? (relocate b m.name) = some caller by rw [evidence.name,method]; exact found)
        rw [params] at len
        exact len.trans evidence.arguments.choose_spec.1.symm
      rw [tuple] at binding
      cases evidence.entry <;> simp [Binding.rename] at binding
      rename_i fixed simple
      simp [fixed,binding.1]
    obtain ⟨name,size⟩ := supplied_arity evidence.entry evidence.frame.arity ar (binding.symm ▸ pick)
    have dest := retained_parameters ok trace source evidence.target (name ▸ hit)
    exact ⟨worker,hit,by rw [dest]; exact size⟩
  · simp [Published] at imp

theorem selected_arity {o : Admission.Origin} (ok : o.Produces raw mode p)
    (known : Arity p req) (sel : p.selectMethod req = .ok i) (hit : p.findProc? i.name = some worker) : Arity p i := by
  rcases chosen (requested sel) with rfl | route
  · exact known
  cases route with
  | direct first pick => exact offer_arity ok first pick (.inl known) hit
  | through _ _ second => exact offer_arity ok second .tuple (.inr ⟨_,rfl⟩) hit

theorem reached_arity {o : Admission.Origin} (ok : o.Produces raw mode p)
    (run : p.specializeRoots roots = .ok (g,named)) (visit : Needed p (roots.map Instances.concrete) i) : Arity p i := by
  obtain ⟨q,found,_⟩ := ((native run).resolved.resolved _ (((native run).needed i).mpr visit)).1
  cases visit with
  | root m =>
    obtain ⟨n,hit,rfl⟩ := List.mem_map.mp m
    obtain ⟨d,read,params⟩ := Reselection.root_parameters run hit
    exact ⟨d,procedure_iff.mp read,by rw [params]; rfl⟩
  | call _ step =>
    obtain ⟨req,site,sel⟩ := step
    exact selected_arity ok (requested_arity ok site) sel found

theorem source_arity (ok : check raw = .ok p) (run : p.specializeRoots roots = .ok (g,named))
    (visit : Needed p (roots.map Instances.concrete) i) : Arity p i := by
  obtain ⟨_,made⟩ := check_bodies ok
  exact reached_arity made run visit

end ViveProofs.Packages.Resolution
