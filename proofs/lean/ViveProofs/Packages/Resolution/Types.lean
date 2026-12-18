-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Arity
import ViveProofs.Typing.Producer.Protocol.Callback.Admission

/-! Calls and callbacks propagate fully formed type tuples. Selecting
    an exact implementation, forwarding a receiver's trailing arguments
    or extracting a family's nominal arguments preserves formation. -/
namespace ViveProofs.Packages.Resolution

open Vive.Core Instances ViveProofs.Typing.Producer
open Vive.Core.Typing (Formed BindsTypes)
open Protocol.Callback (Claim)
variable {o : Admission.Origin}

def Types (rs : List Record) (ps : List String) (ts : List Ty) :=
  ∀ t ∈ ts, Formed (findDecl? rs Record.name) ps false t

def CallbackTypes (p : Checked) :=
  ∀ q ∈ p.procs, ∀ cb ∈ q.decl.callback.toList, Types p.records q.decl.params cb.2

theorem callback_types (ok : o.Produces input mode p) (raw : Claim.foreign.Inputs input.procs) :
    CallbackTypes p := by
  obtain ⟨_,bound,same,_⟩ := ok.bound
  have known := Claim.declarations bound raw
  rw [same] at known
  intro q mem cb lookup
  obtain ⟨d,inside,b,resolve,frame⟩ := ok.frame mem
  have init := congrArg Proc.callback frame.decl
  change q.decl.callback = (o.candidate b).decl.callback at init
  obtain ⟨n,ts⟩ := cb
  have got : b.decl.callback = some (n,ts) := by simpa [init.trans (Admission.callback_eq b.elaborate_frame)] using lookup
  rcases Admission.resolveBody_callback resolve with src|⟨_,_,_,_,_,empty⟩
  · have sym : (d.foreignSymbol.isSome || d.isRegion) = true := by
      cases h : d.foreignSymbol
      · cases reg : d.isRegion
        · have no := known d inside ⟨h,reg⟩
          rw [src,no] at got
          cases got
        rfl
      rfl
    have checked := Check.declaration_callback_types ok.declarations inside (src.symm.trans got) sym
    have before := congrArg Proc.params (Admission.resolveBody_contract resolve)
    simp only [Admission.declaredContract] at before
    have orig : b.decl.params = d.params := by split at before <;> exact before
    have prior := congrArg Proc.params (b.elaborate_frame (callees:=o.batch.callees) (quiet:=o.batch.withoutErr))
    change (o.candidate b).decl.params = b.decl.params at prior
    have new_ := congrArg Proc.params frame.decl
    change q.decl.params = (o.candidate b).decl.params at new_
    rw [Types,new_,prior,orig]
    rw [ok.records,ok.lookup] at checked
    exact checked
  have := congrArg Prod.snd (Option.some.inj (got.symm.trans empty))
  change ts = [] at this
  simp [this,Types]

theorem lexical_callbacks (read : Vive.Compiler.fromFiles files = .ok p) : CallbackTypes p := by
  obtain ⟨_,_,read⟩ := Result.bind_ok read
  obtain ⟨_,parse,read⟩ := Result.bind_ok read
  obtain ⟨_,ok⟩ := check_bodies read
  exact callback_types ok (Claim.modules parse)

theorem invoked_types (ok : o.Produces raw mode p) (callbacks : CallbackTypes p)
    (member : q ∈ p.procs) (call : q.Invokes n ts) : Types p.records q.decl.params ts := by
  rcases call with ⟨_,_,_,_,_,_,_,hit⟩ | ⟨_,cb⟩
  · rcases (produced_operator (plan:={}) ok member hit).resolved with h | bad <;> try contradiction
    obtain ⟨_,_,app⟩ := h.1
    exact app.2.2.1
  exact callbacks _ member (n,ts) (by simp [cb])

def Applied (p : Checked) (i : ProcInstance) := Arity p i ∧ Types p.records [] i.types

theorem Applied.binds (sel : Applied p i) (hit : p.findProc? i.name = some q) :
    BindsTypes (findDecl? p.records Record.name) q.decl.params [] (q.decl.params.zip i.types) := by
  obtain ⟨⟨_,slot,size⟩,args⟩ := sel
  cases Option.some.inj (slot.symm.trans hit)
  exact .zip size args

theorem requested_types (ok : o.Produces raw mode p) (callbacks : CallbackTypes p)
    (parent : Applied p i) (site : Requested p i req) : Applied p req := by
  refine ⟨requested_arity ok site,?_⟩
  obtain ⟨q,found,n,ts,call,rfl⟩ := site
  have at_ := invoked_types ok callbacks (findDecl?_member found).1 call
  intro _ h
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp h
  exact ((at_ _ m).substitute (parent.binds found)).elim id id

theorem Selects.types (s : Selects entry ts i) (t : Types rs ps ts) : Types rs ps i.types := by
  cases s
  · simp [Types]
  · exact fun _ m=>t _ (List.mem_cons_of_mem _ m)
  have nominal := t _ List.mem_cons_self
  cases nominal
  assumption

theorem selected_types (ok : o.Produces raw mode p) (known : Applied p req)
    (sel : p.selectMethod req = .ok i) (worker : p.findProc? i.name = some q) : Applied p i := by
  refine ⟨selected_arity ok known.1 sel worker,?_⟩
  rcases chosen (requested sel) with rfl | route
  · exact known.2
  cases route with
  | direct _ pick => exact pick.types known.2
  | through => simp [Types]

theorem reached_types (ok : o.Produces raw mode p) (callbacks : CallbackTypes p)
    (run : p.instancesFrom roots = .ok all) (inputs : ∀ i ∈ roots, Applied p i) (visit : Needed p roots i) :
    Applied p i := by
  induction visit with
  | root m => exact inputs _ m
  | call parent edge ih =>
    obtain ⟨q,found,_⟩ := ((covers run).resolved _ ((covers run).needed (.call parent edge))).1
    obtain ⟨req,site,sel⟩ := edge
    exact selected_types ok (requested_types ok callbacks ih site) sel found

def ClosedInput (p : Checked) (i : ProcInstance) := i.types = [] ∧ Arity p i

theorem ClosedInput.applied (h : ClosedInput p i) : Applied p i := ⟨h.2,by simp [Types,h.1]⟩

theorem lexical_types (src : Vive.Compiler.fromFiles fs = .ok p) (run : p.instancesFrom roots = .ok all)
    (inputs : ∀ i ∈ roots, Applied p i) (member : i ∈ all) : Applied p i := by
  have cb := lexical_callbacks src
  obtain ⟨_,_,src⟩ := Result.bind_ok src
  obtain ⟨_,_,src⟩ := Result.bind_ok src
  obtain ⟨_,ok⟩ := check_bodies src
  exact reached_types ok cb run inputs (((instances_exact run).2 i).mp member)

theorem specialized_types (src : Vive.Compiler.fromFiles fs = .ok p)
    (run : p.specializeRoots roots = .ok (g,named)) (visit : Needed p (roots.map Instances.concrete) i) :
    Applied p i := by
  have choose := native run
  apply lexical_types src (Instances.specialized run) ?_ ((choose.needed i).mpr visit)
  intro j m
  obtain ⟨n,hit,rfl⟩ := List.mem_map.mp m
  obtain ⟨d,read,params⟩ := Reselection.root_parameters run hit
  exact ClosedInput.applied ⟨rfl,d,procedure_iff.mp read,by rw [params]; rfl⟩

end ViveProofs.Packages.Resolution
