-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.SafetyAgreement
import ViveProofs.Typing.Producer.PermissionProjection

/-! Reconcile direct and group permission requests in a reused
    worker with the corresponding checked operations in safety. -/
namespace ViveProofs.Typing.Producer.SafetyAgreement
open Vive.Core Vive.Core.Typing
open ProcFlow (Visited)
open KeyLower

theorem no_keys (keep : sourceGraph? p all = .ok (some g)) (mem : q ∈ g.procs)
    (hit : q.code[(pc : Nat)]? = some ins) : (keyOperand? ins) = none := by
  have good := ((sourceGraph_workers keep).2.2 q mem).2
  simp only [reusableBody,Bool.and_eq_true,Bool.not_eq_true',Array.any_eq_false] at good
  obtain ⟨hi,eq⟩ := Array.getElem?_eq_some_iff.mp hit
  have no := good.2 pc hi
  rw [eq] at no
  cases h : keyOperand? ins <;> simp_all

theorem mapped_fault (m : ReadMap) (ins : Instr) (no : keyOperand? ins = none) (blocked) :
    (m.instruction ins).faultArgsWith blocked = ins.faultArgsWith blocked := by
  cases ins <;> try rfl
  rename_i op y z
  cases op <;> first | contradiction | rfl | skip
  case call => simp [ReadMap.instruction,Allocation.map_call,Instr.faultArgsWith]
  all_goals rename_i x; cases x <;> rfl

private theorem read_type {g : Env} (m : ReadMap) (typed : m.Typed g.slots) (i) : g.ty (m.slot i) = g.ty i := by
  have ok := typed.places i
  unfold ReadMap.typeAt at ok
  unfold Env.ty Env.slot
  cases a : g.slots[m.slot i]? <;> cases b : g.slots[i]? <;> simp_all

theorem remapped (m : ReadMap) (typed : m.Typed g.slots) (plain : keyOperand? (.step op y no) = none) :
    usedBy g (m.operation op) = usedBy g op := by
  cases op <;> first | contradiction | rfl | skip
  case equalViews dst a b =>
    change usedBy g (.equalViews dst (m.slot a) (m.slot b)) = _
    simp only [usedBy,read_type m typed]
  all_goals rename_i inner; cases inner <;> try rfl
  rename_i dst elem count
  change [(Duty.copy,g.ty (m.slot elem))] = [(.copy,g.ty elem)]
  rw [read_type m typed]

private theorem callee (src : Matches g s) (used : (g.findProc? name).isSome) :
    (s.findProc? name).map CheckedProc.decl = (g.findProc? name).map CheckedProc.decl := by
  obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp used
  obtain ⟨mem,n⟩ := findDecl?_member hit
  obtain ⟨r,found,same⟩ := src q mem
  rw [n] at found
  rw [found,hit]
  exact congrArg some same.decl.symm

theorem used (src : Matches g s) (targets : Packages.Preparation.Targets g)
    (frame : Frame q r) (mem : q ∈ g.procs) (impl : q.LocalBody)
    (active : Visited q.code pc) (hit : q.code[pc]? = some (.step op y no)) :
    usedBy (env s r.decl plan) op = usedBy (env g q.decl plan) op := by
  rw [←frame.decl]
  unfold usedBy
  split <;> try rfl
  rename_i name ts args ws
  have hit := (targets _ mem impl name ts ⟨pc,_,_,_,_,active,hit⟩).2
  have eq : (env s q.decl plan).callee name = (env g q.decl plan).callee name := callee src hit
  rw [eq]

theorem Frame.gate (frame : Frame q r) (visit : Visited q.code pc) (hit : q.code[pc]? = some (.step .joinStart y no)) :
    r.code[pc]? = some (.step .joinStart y no) := by
  obtain ⟨_,_,called⟩ := frame.scan _ _ visit hit
  exact called

theorem Frame.worker (frame : Frame q r) (visit : Visited q.code pc) (hit : q.code[pc]? = some (.step (.call name ts args []) y no)) :
    r.code[pc]? = some (.step (.call name ts args []) y no) := by
  obtain ⟨m,_,called⟩ := frame.scan _ _ visit hit
  simpa [ReadMap.instruction,Allocation.map_call] using called

private theorem arms (frame : Frame q r) (active : Visited q.code pc) (source : Parallel.site q pc = .ok a)
    (safety : Parallel.site r pc = .ok b) :
    a.left.name = b.left.name ∧ a.left.slots = b.left.slots ∧ a.right.name = b.right.name ∧ a.right.slots = b.right.slots := by
  obtain ⟨_,gate,⟨_,l⟩,⟨_,r,_⟩⟩ := Reference.ParallelReturn.site_calls _ _ _ source
  obtain ⟨_,gate',⟨_,l'⟩,⟨_,r',_⟩⟩ := Reference.ParallelReturn.site_calls _ _ _ safety
  obtain ⟨lv,rv,_⟩ := Protocol.arms active source
  have x := frame.gate active gate
  have pc_ : a.leftPC = b.leftPC := (IR.Instruction.step.inj (Option.some.inj (x.symm.trans gate'))).2.1
  have y := frame.worker lv l
  rw [pc_] at y
  obtain ⟨left,next,_⟩ := IR.Instruction.step.inj (Option.some.inj (y.symm.trans l'))
  have z := frame.worker rv r
  rw [next] at z
  have right := (IR.Instruction.step.inj (Option.some.inj (z.symm.trans r'))).1
  obtain ⟨nl,_,sl,_⟩ := Operation.call.inj left
  obtain ⟨nr,_,sr,_⟩ := Operation.call.inj right
  exact ⟨nl,sl,nr,sr⟩

private theorem capture_shape (frame : Frame q r) :
    captureDuty (env g q.decl plan) = captureDuty (env s r.decl plan) := by
  rw [frame.decl]
  rfl

private theorem captures_subset (src : Matches g s) (targets : Packages.Preparation.Targets g)
    (frame : Frame q r) (member : q ∈ g.procs) (impl : q.LocalBody) (active : Visited q.code pc)
    (site : Parallel.site r pc = .ok b) :
    captures (env g q.decl plan) q pc ⊆ captures (env s r.decl plan) r pc := by
  cases got : Parallel.site q pc with
  | error _ => simp [captures,got,Id.run]
  | ok a =>
    obtain ⟨lv,rv,_⟩ := Protocol.arms active got
    obtain ⟨_,_,⟨_,l⟩,⟨_,right,_⟩⟩ := Reference.ParallelReturn.site_calls q pc a got
    have eq (name) (used : (g.findProc? name).isSome) :
        (env s r.decl plan).callee name = (env g q.decl plan).callee name := callee src used
    have one := eq _ (targets _ member impl _ _ ⟨_,_,_,_,_,lv,l⟩).2
    have two := eq _ (targets _ member impl _ _ ⟨_,_,_,_,_,rv,right⟩).2
    obtain ⟨lName,lSlots,rName,rSlots⟩ := arms frame active got site
    have same := capture_shape (g:=g) (s:=s) (plan:=plan) frame
    simp only [captures,got,site,List.flatMap_cons,List.flatMap_nil,←lName,←lSlots,←rName,←rSlots,one,two,←same]
    exact fun _ h => h

private def immediate (e : Env) (q : CheckedProc) (pc : Nat) : Instr → List Permit
  | .step .joinStart .. => captures e q pc
  | .step act .. => usedBy e act
  | _ => []

private theorem regular (h : op ≠ .joinStart) : immediate g q pc (.step op y z) = usedBy g op := by
  cases op <;> first | rfl | contradiction

private theorem nongate (m : ReadMap) (op : Op) (h : op ≠ .joinStart) : m.operation op ≠ .joinStart := by
  intro same
  cases op <;> try contradiction
  all_goals rename_i inner; cases inner <;> contradiction

private theorem contains (src : Matches g s) (targets : Packages.Preparation.Targets g)
    (frame : Frame q r) (member : q ∈ g.procs) (impl : q.LocalBody) (visit : Visited q.code pc)
    (group : ∀ y z, q.code[pc]? = some (.step .joinStart y z) → ∃ b, Parallel.site r pc = .ok b)
    {m : ReadMap} (typed : m.Typed q.decl.slots.toArray) (hit : q.code[pc]? = some ins) (no : keyOperand? ins = none) :
    immediate (env g q.decl plan) q pc ins ⊆ immediate (env s r.decl plan) r pc (m.instruction ins) := by
  cases ins <;> try exact fun _ h => h
  rename_i op y z
  by_cases start : op = .joinStart
  · subst op
    obtain ⟨_,here⟩ := group _ _ hit
    exact captures_subset src targets frame member impl visit here
  have h := used (plan:=plan) src targets frame member impl visit hit
  have valid : m.Typed (env s r.decl plan).slots := by rw [←frame.decl]; exact typed
  change immediate _ _ _ (.step op y z) ⊆ immediate _ _ _ (.step (m.operation op) y z)
  rw [regular start,regular (nongate m _ start),remapped m valid no,h]
  exact fun _ h => h

theorem needs_subset (src : Matches g s) (targets : Packages.Preparation.Targets g)
    (frame : Frame q r) (member : q ∈ g.procs) (impl : q.LocalBody) (visit : Visited q.code pc)
    (group : ∀ y z, q.code[pc]? = some (.step .joinStart y z) → ∃ b, Parallel.site r pc = .ok b)
    {m : ReadMap} (typed : m.Typed q.decl.slots.toArray) (hit : q.code[pc]? = some ins) (no : keyOperand? ins = none) :
    needs (env g q.decl plan) n q pc ins ⊆ needs (env s r.decl plan) n r pc (m.instruction ins) := by
  have core := contains (plan:=plan) src targets frame member impl visit group typed hit no
  unfold needs
  rw [mapped_fault m ins no]
  cases x : ins.faultArgsWith (fun name _ => n.faulty.contains name)
  · exact core
  intro v h
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (core h)
  apply List.mem_append_right
  rwa [frame.unwind,frame.decl] at h

private def application : Instr → Option (String × List Ty)
  | .step (.call name ts ..) .. => some (name,ts)
  | _ => none

private theorem same_application (m : ReadMap) (ins : Instr) : application (m.instruction ins) = application ins := by
  cases ins <;> try rfl
  rename_i op _ _
  cases op <;> try rfl
  all_goals rename_i inner; cases inner <;> rfl

theorem covered (m : ReadMap) (ok : Requirements.Covers ctx caller blocked ins) :
    Requirements.Covers ctx caller blocked (m.instruction ins) := by
  intro name ts args ws y z eq may
  have raw : application ins = some (name,ts) := by rw [←same_application m ins,eq]; rfl
  unfold application at raw
  split at raw <;> try contradiction
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj raw)
  exact ok _ _ _ _ _ _ rfl may

end ViveProofs.Typing.Producer.SafetyAgreement
