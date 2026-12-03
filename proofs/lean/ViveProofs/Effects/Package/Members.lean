-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Completeness

/-! Closing one interface publishes exactly the derivable members in
    its callable table. Existing declarations take precedence. -/
namespace ViveProofs.Effects.Package
open Vive.Surface (Decl)
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)
open Std (HashMap)

def Forwardable (s : Scope) (m : Interface) := ∀ n ∈ m.forwards, ∃ f, Resolves s m n f

structure Closed (s : Scope) (m out : Interface) : Prop where
  header : out = {m with members := out.members}
  ready : Forwardable s m
  member : ∀ (n : String) (f : Member), out.members[n]? = some f ↔ Resolves s m n f

theorem Closed.origin (h : Closed s m out) : out.origin = m.origin := by
  have same := congrArg Interface.origin h.header
  exact same

/-- Retrieve a published alias along with its exact inherited token
    array, physical origin and finite path from the alias. -/
theorem Closed.forwarded (h : Closed s m out) (entry : n ∈ m.forwards) (alias : m.members[n]? = none) :
    ∃ fn owner name target, out.members[n]? = some fn ∧ Below s (owner,name) (m,n) ∧ Known s owner ∧
      owner.members[name]? = some target ∧ target.public ∧ fn.effects = target.effects := by
  obtain ⟨fn,plan⟩ := h.ready n entry
  obtain ⟨u,k,t,path⟩ := plan.terminal alias
  exact ⟨fn,u,k,t,(h.member n fn).mpr plan,path⟩

private abbrev Methods := HashMap String Member
private abbrev Group := Methods × ExportState
private abbrev Request := String × Decl

private def step (s : Scope) (m : Interface) (x : Group) (req : Request) : Result Group := do
  let (f,next) ← forwarded s m req.1 x.2
  return (x.1.insert req.1 f,next)

private theorem stages (s m st) : closeMembers s m st = (do
    let (table,next) ← m.forwards.toList.foldlM (step s m) (m.members,st)
    return ({m with members := table},next)) := by
  rw [closeMembers,HashMap.foldM_eq_foldlM_toList]
  rfl

private def Sound (s : Scope) (m : Interface) (ms : Methods) :=
  ∀ (key : String) (f : Member), ms[key]? = some f → Resolves s m key f

private theorem Sound.add (prev : Sound s m ms) (add_ : Resolves s m n f) : Sound s m (ms.insert n f) := by
  intro key v hit
  rw [HashMap.getElem?_insert] at hit
  split at hit
  · rename_i eq
    cases eq_of_beq eq; cases Option.some.inj hit; exact add_
  · exact prev _ _ hit

private structure Done (s : Scope) (m : Interface) (req : List Request) (base : Methods) (out : Group) : Prop where
  memo : Memo s out.2
  idle : Idle out.2
  sound : Sound s m out.1
  kept : ∀ n ∈ base, n ∈ out.1
  called : ∀ r ∈ req, r.1 ∈ out.1

private theorem done_ {x : Group} {req : List Request} (coh : Coherent s) (known : Known s m) (memo : Memo s x.2) (idle : Idle x.2)
    (valid : Sound s m x.1) (ran : req.foldlM (step s m) x = .ok out) : Done s m req x.1 out := by
  induction req generalizing x with
  | nil => cases ran; exact ⟨memo,idle,valid,fun _ => id,by simp⟩
  | cons p ps ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨_,act,ran⟩ := bind_ok ran
    obtain ⟨⟨f,t⟩,call,act⟩ := bind_ok act
    cases act
    have item := checked coh known memo call
    have after := ih item.memo (item.idle idle) (valid.add item.resolved) ran
    refine ⟨after.memo,after.idle,after.sound,fun k hit => after.kept k (by simp [hit]),?_⟩
    exact List.forall_mem_cons.mpr ⟨after.kept _ (by simp),after.called⟩

private theorem requests (ok : Done s m m.forwards.toList m.members out) (hit : n ∈ m.forwards) : n ∈ out.1 := by
  have k : (n,m.forwards[n]) ∈ m.forwards.toList :=
    HashMap.mem_toList_iff_getElem?_eq_some.mpr (HashMap.getElem?_eq_some_getElem (h' := hit))
  exact ok.called _ k

theorem published (coh : Coherent s) (known : Known s m) (memo : Memo s st) (idle : Idle st)
    (run : closeMembers s m st = .ok (r,out)) : Closed s m r ∧ Memo s out ∧ Idle out := by
  rw [stages] at run
  obtain ⟨⟨table,t⟩,ran,run⟩ := bind_ok run
  cases run
  have h := done_ (x := (m.members,st)) coh known memo idle (fun _ _ => Resolves.member) ran
  refine ⟨⟨rfl,?_,?_⟩,h.memo,h.idle⟩
  · intro n mem
    have hit := requests h mem
    exact ⟨_,h.sound n _ (HashMap.getElem?_eq_some_getElem (h' := hit))⟩
  intro n f
  refine ⟨h.sound n f,fun path => ?_⟩
  have hit : n ∈ table := path.declared.elim (h.kept n) (requests h)
  have eq := HashMap.getElem?_eq_some_getElem (h' := hit)
  exact eq.trans (congrArg some ((h.sound _ _ eq).unique coh path))

private theorem finish {x : Group} (coh : Coherent s) (known : Known s m) (memo : Memo s x.2) (idle : Idle x.2)
    (req : List Request) (all : ∀ pair ∈ req, ∃ f, Resolves s m pair.1 f) :
    ∃ out, req.foldlM (step s m) x = .ok out := by
  induction req generalizing x with
  | nil => exact ⟨x,rfl⟩
  | cons item req ih =>
    obtain ⟨f,plan⟩ := all item (.head _)
    obtain ⟨out,run⟩ := idle.resolve memo coh known plan
    have ok := checked coh known memo run
    obtain ⟨last,done_⟩ := ih (x := (x.1.insert item.1 f,out)) ok.memo (ok.idle idle) (fun _ h => all _ (.tail _ h))
    exact ⟨last,by simpa [List.foldlM_cons,step,run,bind,Except.bind,pure,Except.pure] using done_⟩

theorem Forwardable.publish (all : Forwardable s m) (coh : Coherent s) (know : Known s m) (memo : Memo s st) (idle : Idle st) :
    ∃ r t, closeMembers s m st = .ok (r,t) := by
  obtain ⟨⟨methods,t⟩,ok⟩ := finish (x := (m.members,st)) coh know memo idle m.forwards.toList (by
    rintro ⟨n,d⟩ hit
    have yes := HashMap.mem_toList_iff_getElem?_eq_some.mp hit
    exact all n (by simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,yes]))
  refine ⟨{m with members := methods},t,?_⟩
  rw [stages,ok]; rfl

theorem members_iff (coh : Coherent s) (know : Known s m) (memo : Memo s st) (idle : Idle st) :
    (closeMembers s m st).isOk ↔ Forwardable s m := by
  constructor
  · intro yes
    cases run : closeMembers s m st with
    | error e => rw [run] at yes; cases yes
    | ok pair =>
      obtain ⟨r,t⟩ := pair
      exact (published coh know memo idle run).1.ready
  · intro all
    obtain ⟨_,_,run⟩ := all.publish coh know memo idle
    rw [run]; rfl

end ViveProofs.Effects.Package
