-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.DirectPolicy
import ViveProofs.Typing.Producer.Selection
import ViveProofs.Typing.Producer.Protocol.Visits

/-! Transfer read-only input certificates to a selected worker inventory.
    Keep only names that survived selection. Every forwarded key used at
    an active site names a direct, reachable callee, so it survives too. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Reference.Typed (Monomorphic)
open KeyLower (unhide)
open ScalarInputs

namespace SharedProjection

noncomputable def live (p : Checked) (name : String) (pc : Nat) : Bool := by
  classical
  exact decide (∃ q, p.findProc? name = some q ∧ q.LocalBody ∧ ProcFlow.Visited q.code pc)

private theorem reached (known : Packages.WorkerLookup.Exact p) : BankEffects.Reached p (live p) := by
  classical
  rintro q mem sites run ⟨ins,pc⟩ loc active
  obtain ⟨r,hit,impl,visit⟩ := of_decide_eq_true active
  rw [known q mem] at hit
  cases Option.some.inj hit
  exact (CheckedProc.reachable_iff run).mpr ⟨impl,visit,by simpa using List.mem_zipIdx_iff_getElem?.mp loc⟩

def Available (p : Checked) := ∀ plan, Contracts.Shares p (live p) (sharedInputs p plan)

theorem available {o : Admission.Origin} (made : o.Produces input mode excluded p) (mono : Monomorphic p)
    (methods : p.methods = []) (scanned : Scanned p) (distinct : (p.procs.map (·.decl.name)).Nodup)
    (links : ∀ q ∈ p.procs, ∀ w, q.decl.nativeLeaf ≠ some (.linked w)) : Available p := by
  intro plan
  have known : Packages.WorkerLookup.Exact p := fun _ m => findDecl?_named distinct m
  exact produced_shares made (produced_scalar_scope made mono links)
    (produced_banks made mono methods (reached known) scanned) scanned distinct

private def retain (p : Checked) (inputs : Shared) : Shared :=
  Std.HashSet.ofList (inputs.toList.filter fun k => (p.findProc? k.1).isSome)

private theorem kept : i ∈ retain p s ↔ i ∈ s ∧ (p.findProc? i.1).isSome := by
  simp [retain,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,Std.HashSet.mem_toList]

private theorem source_ (at_ : i ∈ repeated ins ∨ ∃ j, i ∈ forwards j ins) :
    ∃ ts args ws y no, ins = .step (.call i.1 ts args ws) y no := by
  rcases at_ with rep | ⟨j,ref⟩
  · unfold repeated at rep
    split at rep <;> try contradiction
    split at rep <;> try contradiction
    obtain ⟨⟨_,_⟩,_,same⟩ := List.mem_filterMap.mp rep
    dsimp at same
    split at same <;> try contradiction
    cases Option.some.inj same
    exact ⟨_,_,_,_,_,rfl⟩
  unfold forwards at ref
  split at ref <;> try contradiction
  obtain ⟨⟨_,_⟩,_,same⟩ := List.mem_filterMap.mp ref
  dsimp at same
  split at same <;> try contradiction
  cases Option.some.inj same
  exact ⟨_,_,_,_,_,rfl⟩

private theorem target {pc : Nat} (calls : Packages.Preparation.Targets g) (mem : b ∈ g.procs)
    (impl : b.LocalBody) (visit : ProcFlow.Visited b.code pc) (hit : b.code[pc]? = some ins)
    (key : i ∈ repeated ins ∨ ∃ j, i ∈ forwards j ins) : (g.findProc? i.1).isSome := by
  obtain ⟨ts,_,_,_,_,rfl⟩ := source_ key
  exact (calls _ mem impl _ _ ⟨pc,_,_,_,_,visit,hit⟩).2

private theorem local_ (shape : CodeShape q) {pc : Nat} (hit : q.code[pc]? = some ins) : q.LocalBody := by
  unfold CodeShape at shape
  split at shape
  · rename_i yes
    simpa [CheckedProc.LocalBody,body] using yes
  simp [Array.isEmpty_iff.mp shape] at hit

private theorem retained {n : Notes} (map_ : Selection p g) (targets : Packages.Preparation.Targets g)
    (shapes : ∀ b ∈ g.procs, CodeShape b) (seen : Requirements.Visits g n) (old : Retains p (live p) inputs) :
    Retains g n.active (retain g inputs) := by
  classical
  intro key h
  obtain ⟨prior,found⟩ := kept.mp (Std.HashSet.mem_toList.mp h)
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨member,name⟩ := findDecl?_member hit
  obtain ⟨a,read_,same⟩ := map_.worker b member
  rw [name] at read_
  obtain ⟨q,hq,slot,hs,ok,sites⟩ := old key (Std.HashSet.mem_toList.mpr prior)
  cases Option.some.inj (read_.symm.trans hq)
  have args := congrArg (fun x : CheckedProc => x.decl.args) same
  change a.decl.args = b.decl.args at args
  have code := congrArg CheckedProc.code same
  change a.code = b.code at code
  refine ⟨b,hit,slot,by rwa [args] at hs,?_,?_⟩
  · exact (congrArg (fun x : CheckedProc => ProviderKeeps x.decl key.2 slot) same).mp ok
  rintro ⟨ins,pc⟩ loc active
  have fetch : b.code[pc]? = some ins := by simpa using List.mem_zipIdx_iff_getElem?.mp loc
  have impl := local_ (shapes b member) fetch
  have visit := seen b member pc impl (name.symm ▸ active) (Array.getElem?_eq_some_iff.mp fetch).1
  have older : live p key.1 pc := by
    apply decide_eq_true
    exact ⟨a,read_,(congrArg CheckedProc.LocalBody same).mpr impl,code.symm ▸ visit⟩
  obtain ⟨keeps,next_⟩ := sites (ins,pc) (code.symm ▸ loc) older
  refine ⟨(congrArg (fun x : CheckedProc => Vive.Core.Typing.Keeps x.decl key.2 slot.ty ins) same).mp keeps,?_⟩
  exact fun child forwarded => kept.mpr ⟨next_ child forwarded,target targets member impl visit fetch (.inr ⟨_,forwarded⟩)⟩

private theorem head_ {g : Env} (m : i ∈ Contracts.guarded g) : i.1 = g.caller.name := by
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp m
  split at hit <;> try contradiction
  cases List.mem_singleton.mp hit
  rfl

theorem Available.selected {n : Notes} (available : Available p) (map_ : Selection p g)
    (targets : Packages.Preparation.Targets g) (lookup : Packages.WorkerLookup.Exact g)
    (shapes : ∀ b ∈ g.procs, CodeShape b) (seen : Requirements.Visits g n) :
    Contracts.Shares g n.active (activeInputs g n) := by
  obtain ⟨xs,ok,inputs⟩ := available n.plan
  refine ⟨_,retained map_ targets shapes seen ok,?_⟩
  apply (Contracts.all_roots (· ∈ retain g xs)).mpr
  intro b mem
  obtain ⟨a,read_,same⟩ := map_.worker b mem
  have source := (findDecl?_member read_).1
  have all (i : Input) (h : i ∈ Contracts.guarded (env p a.decl n.plan) ++ a.code.toList.flatMap repeated) :
      i ∈ xs := inputs _ (List.mem_flatMap.mpr ⟨_,source,h⟩)
  have code := congrArg CheckedProc.code same
  change a.code = b.code at code
  constructor
  · intro i h
    have guard_ := congrArg (fun x : CheckedProc => Contracts.guarded (env p x.decl n.plan)) same
    have origin : i ∈ Contracts.guarded (env p a.decl n.plan) := by
      change Contracts.guarded (env p a.decl n.plan) = Contracts.guarded (env g b.decl n.plan) at guard_
      rwa [guard_]
    have name : i.1 = b.decl.name := head_ h
    exact kept.mpr ⟨all i (List.mem_append_left _ origin),by rw [name,lookup _ mem]; rfl⟩
  intro pc ins impl active hit i h
  have local_ : b.LocalBody := by simpa [CheckedProc.LocalBody,body] using impl
  have visit := seen b mem pc local_ active (Array.getElem?_eq_some_iff.mp hit).1
  refine kept.mpr ⟨all _ (List.mem_append_right _ ?_),target targets mem local_ visit hit (.inl h)⟩
  rw [code]
  exact List.mem_flatMap.mpr ⟨ins,Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit),h⟩

theorem checked (accepted : Vive.Core.check raw = .ok p) (mono : Monomorphic p) (plain : p.methods = []) :
    Available p := by
  have logic := Signature.logical (fun q mem => check_signatures accepted q mem (CallFrame.infer p)) mono
  obtain ⟨_,ok⟩ := check_bodies accepted
  apply available ok mono plain _ (check_unique accepted) (fun _ mem _ => ok.unlinked mem)
  exact check_scanned accepted (by simp [ScalarInputs.Direct,plain,logic,MethodTable.preparesInstances])

theorem rechecked {image : KeyLower.ConcreteImage} (accepted : image.recheck = .ok p)
    (mono : Monomorphic p) (plain : Admission.Ordinary p)
    (links : ∀ q ∈ p.procs, ∀ w, q.decl.nativeLeaf ≠ some (.linked w)) : Available p := by
  obtain ⟨_,ok⟩ := image.recheck_bodies accepted
  apply available ok mono plain.1 _ (image.recheck_unique accepted) links
  exact image.recheck_scanned accepted (by simp [ScalarInputs.Direct,plain.1,plain.2,MethodTable.preparesInstances])

end SharedProjection

end ViveProofs.Typing.Producer
