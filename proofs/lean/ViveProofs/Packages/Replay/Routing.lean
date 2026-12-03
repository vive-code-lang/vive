-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Replay.Revision

/-! Reuse decisions, derived-key requests and cloning in a revision
    with the same inputs on the selected instance graph. -/
namespace ViveProofs.Packages.Replay.Revision
open Vive.Core KeyLower

variable (h : Revision p q reads)
include h

theorem reuse : reusableBody p = reusableBody q := by
  funext d
  unfold reusableBody
  rw [h.methods]

theorem source (within : Within all reads) : sourceGraph? p all = sourceGraph? q all := by
  unfold sourceGraph? sourceGraphWith
  simp only [h.reuse,h.reset]
  congr 1
  apply forIn_same
  intro i m
  simp only [h.find (within i m)]

theorem requests (within : Within all reads) : KeyLower.requests p all = KeyLower.requests q all := by
  unfold KeyLower.requests
  simp only [h.records]
  congr 1
  apply forIn_same
  intro i m
  simp only [h.find (within i m)]

omit h in
private theorem reify {p q : Checked} {ins : Instr}
    (same : ∀ n ts args windows yes no, ins = .step (.call n ts args windows) yes no →
      p.selectMethod (ProcInstance.ofCall n ts binds) = q.selectMethod (ProcInstance.ofCall n ts binds)) :
    reifyInstruction p named key decl binds locals line ins following =
      reifyInstruction q named key decl binds locals line ins following := by
  cases ins <;> try rfl
  rename_i op y n
  cases op <;> try rfl
  case call name ts args ws =>
    simp only [reifyInstruction,same name ts args ws y n rfl]

private abbrev Emit := List Slot → Line → Instr → List (Instr × Nat) →
  Result (List Vive.Source.Instruction × Option (Slot × String))

omit h in
private theorem visit {f g : Emit}
    (same : ∀ ins pc, (ins,pc) ∈ rows → ∀ locals line rest, f locals line ins rest = g locals line ins rest) :
    clone.visit d f rows = clone.visit d g rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨ins,pc⟩ := row
    have head := same ins pc List.mem_cons_self
    have tail := ih (fun i loc hit => same i loc (List.mem_cons_of_mem _ hit))
    funext locals labels body
    rw [clone.visit,clone.visit]
    simp only [head,tail]

omit h in
private theorem scope (d : Proc) :
    (ValueInputs.bodyScope d).params = d.params ∧ (ValueInputs.bodyScope d).nativeLeaf = d.nativeLeaf ∧
      (ValueInputs.bodyScope d).callback = d.callback := by
  unfold ValueInputs.bodyScope
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem clone (cover : Instances.Covers p roots all) (within : Within all reads) (m : i ∈ all) :
    KeyLower.clone p named names i symbol key = KeyLower.clone q named names i symbol key := by
  obtain ⟨body,find,_⟩ := (cover.resolved i m).1
  have source : p.procedure i.name = .ok body := by rw [Checked.procedure,find]; rfl
  let bindings := (ValueInputs.bodyScope body.decl).params.zip i.types
  have choose (n ts) (call : body.Invokes n ts) :
      p.selectMethod (ProcInstance.ofCall n ts bindings) = q.selectMethod (ProcInstance.ofCall n ts bindings) := by
    apply h.called cover within m
    exact ⟨body,find,n,ts,call,by rw [show bindings = body.decl.params.zip i.types by simp only [bindings,(scope _).1]]⟩
  let d := ValueInputs.bodyScope body.decl
  have emitted (rows : List (Instr × Nat)) (ok : body.reachable = .ok rows) :
      KeyLower.clone.visit d (reifyInstruction p named key d bindings) rows =
        KeyLower.clone.visit d (reifyInstruction q named key d bindings) rows := by
    apply visit
    intro ins pc hit locals line rest
    obtain ⟨local_,reached,read⟩ := (CheckedProc.reachable_iff ok).mp hit
    apply reify
    rintro name ts args ws y n rfl
    exact choose name ts (.inl ⟨local_,pc,args,ws,y,n,reached,read⟩)
  unfold KeyLower.clone
  rw [←h.find (within i m),source]
  simp only [bind,Except.bind]
  by_cases foreign : (ValueInputs.bodyScope body.decl).nativeLeaf.isSome
  · simp only [foreign,↓reduceIte]
    cases cb : (ValueInputs.bodyScope body.decl).callback with
    | none => rfl
    | some pair =>
      obtain ⟨n,ts⟩ := pair
      have native : ¬body.LocalBody := fun plain => by rw [(scope _).2.1,plain.1] at foreign; cases foreign
      have call : body.Invokes n ts := .inr ⟨native,(scope _).2.2.symm.trans cb⟩
      have eq := choose n ts call
      dsimp only [bindings] at eq
      simp only [Option.mapM,eq]
  · simp only [foreign,Bool.false_eq_true,↓reduceIte]
    cases (ValueInputs.bodyScope body.decl).byteMap with
    | some _ => rfl
    | none =>
      cases ok : body.reachable with
      | error e => rfl
      | ok rows =>
        have eq := emitted rows ok
        dsimp only [d,bindings] at eq
        simp only [eq]

end ViveProofs.Packages.Replay.Revision
