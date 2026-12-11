-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Closure
import Vive.Core.Requirements.Captures
import Vive.Core.Result.Lists

/-! Structural permissions for the declarations and feasible instructions
    of the graph that passed the compiler's requirement checker. -/
namespace Vive.Core.Requirements
open Typing (Duty Permit)

private def local_ (g : Typing.Env) (q : CheckedProc) (pc : Nat) : Instr → List Permit
  | .step .joinStart .. => Typing.captures g q pc
  | .step op .. => Typing.usedBy g op
  | _ => []

theorem Inference.needs (r : Inference p instances seeds table) (proc : q ∈ p.procs) (seen : q.LocalBody)
    (live : ProcFlow.Visited q.code pc) (read_ : q.code[pc]? = some ins)
    (ok : Covers r.ctx q.decl.name (fun n _ => notes.faulty.contains n) ins)
    (used : d ∈ Typing.needs (Typing.env p q.decl plan) notes q pc ins) : Valid p.records d.1 d.2 := by
  have direct (here : d ∈ local_ (Typing.env p q.decl plan) q pc ins) : Valid p.records d.1 d.2 := by
    unfold local_ at here
    split at here
    · exact r.captures proc read_ here
    · exact r.operation proc seen live read_ here
    · contradiction
  unfold Typing.needs at used
  cases e : ins.faultArgsWith (fun n _ => notes.faulty.contains n) <;> simp only [e] at used
  · exact direct used
  rcases List.mem_append.mp used with here | has
  · exact direct here
  obtain ⟨i,owns,permit⟩ := List.mem_filterMap.mp has
  split at permit <;> try contradiction
  rename_i absent
  cases Option.some.inj permit
  exact r.release proc seen live read_ ok e owns (by simpa using absent)

theorem Inference.view (r : Inference p instances seeds table) (proc : q ∈ p.procs)
    (local_ : s ∈ q.decl.slots) (typed : s.ty = .view w elem) : Valid p.records .object elem := by
  obtain ⟨_,_,b⟩ := Result.mapM_keeps r.prepared proc
  obtain ⟨sites,_,b⟩ := Result.bind_ok b
  obtain ⟨_,_,b⟩ := Result.bind_ok b
  obtain ⟨needs,types,b⟩ := Result.bind_ok b
  obtain ⟨_,rows,_⟩ := Result.bind_ok b
  let u : Use := ⟨.property .cObject elem,s.location.getD q.decl.location,.direct "typed view",none⟩
  have mem : u ∈ needs := by
    unfold objectUses at types
    obtain ⟨_,_,types⟩ := Result.bind_ok types
    split at types
    · obtain ⟨_,_,e⟩ := Result.bind_ok types
      cases Except.ok.inj e
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_filterMap.mpr ⟨s,local_,by rw [typed]⟩
    cases Except.ok.inj types
    apply List.mem_append_left
    exact List.mem_filterMap.mpr ⟨s,local_,by rw [typed]⟩
  obtain ⟨_,_,ok⟩ := Result.mapM_keeps rows (List.mem_append_right _ mem)
  exact checked_duty (a := (.object,elem)) ok rfl

structure Header (rs : List Record) (q : CheckedProc) : Prop where
  forget : ∀ s ∈ q.decl.slots, s.derivedForget.isSome → Valid rs .forget s.ty
  transport : (q.decl.foreignMode == .transport) → q.decl.locals = []

theorem Inference.declarations (r : Inference p instances seeds table) (proc : q ∈ p.procs)
    (h : Header p.records q) (used : d ∈ Typing.declaredUses (Typing.env p q.decl plan)) :
    Valid p.records d.1 d.2 := by
  simp only [Typing.declaredUses,Typing.env,List.toList_toArray] at used
  obtain ⟨s,slot,needs⟩ := List.mem_flatMap.mp used
  rcases List.mem_append.mp needs with discarded | t
  · split at discarded <;> try contradiction
    cases List.mem_singleton.mp discarded
    exact h.forget s slot (by assumption)
  split at t <;> try contradiction
  · cases List.mem_singleton.mp t
    exact r.view proc slot (by assumption)
  split at t <;> try contradiction
  rename_i travel
  cases List.mem_singleton.mp t
  simp only [Proc.slots,h.transport travel,List.append_nil] at slot
  exact r.transport proc travel slot (by assumption)

def Visits (p : Checked) (n : Typing.Notes) :=
  ∀ q ∈ p.procs, ∀ pc, q.LocalBody → n.active q.decl.name pc → pc < q.code.size → ProcFlow.Visited q.code pc

def Settled (ctx : Context) (notes : Typing.Notes) :=
  ∀ q ∈ ctx.program.procs, ∀ pc ins, q.LocalBody → notes.active q.decl.name pc → q.code[pc]? = some ins →
    Covers ctx q.decl.name (fun n _ => notes.faulty.contains n) ins

theorem Inference.authorizes_needs (r : Inference p instances seeds table) (nominals : Typing.Nominals.Admitted p.records)
    (hdr : ∀ q ∈ p.procs, Header p.records q) (live : Visits p n) (known : Settled r.ctx n) :
    Typing.Contracts.Authorizes p.records (Typing.Contracts.roots p n Typing.declaredUses Typing.needs) := by
  apply authorizes nominals
  rw [Typing.Contracts.all_roots]
  intro q proc
  refine ⟨fun _ h => r.declarations proc (hdr q proc) h,?_⟩
  intro pc ins body active read_ d here
  have seen : q.LocalBody := by simpa [Typing.body,CheckedProc.LocalBody] using body
  exact r.needs proc seen (live q proc pc seen active (Array.getElem?_eq_some_iff.mp read_).choose)
    read_ (known q proc pc ins seen active read_) here

theorem plain_effect {p : Checked} (plain : p.methods = []) (read_ : p.callRestrictions [] policy = .ok r) (name : String) (ts : List Ty) :
    r.callEffect name ts = if r.blocked.contains name then .excluded else .safe := by
  obtain ⟨_,_,_,_,_,_,table,index,profile⟩ := Checked.restrictions_graph read_
  have empty : r.instances = [] := (Except.ok.inj table).symm
  have none_ : r.openEffects = none := by simpa [CallPolicy.openEffects,plain,pure,Except.pure] using profile.symm
  simp [CallRestrictions.callEffect,CallRestrictions.contains,Id.run,index,empty,none_]

theorem Inference.settled (r : Inference p [] seeds table) (plain : p.methods = [])
    (subset : ∀ name ∈ n.faulty, name ∈ r.faults.blocked) : Settled r.ctx n := by
  intro q _ pc ins _ _ _ name ts _ _ _ _ _ member
  unfold settles
  have yes := Std.HashSet.mem_iff_contains.mp (subset name (Std.HashSet.mem_iff_contains.mpr member))
  simp only [ctx,Context.ofProgram,plain_effect plain r.effects,yes,if_true]

end Vive.Core.Requirements
