-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Reuse
import ViveProofs.Packages.Replay.Revision
import ViveProofs.Packages.Enumeration
import ViveProofs.Cost.KeyRequests.Sources

/-! Reuse decisions, derived-key requests and cloning in a revision
    with the same inputs on the selected instance graph. -/
namespace ViveProofs.Packages.Replay.Revision
open Vive.Core KeyLower

variable (h : Revision p q reads)
include h

theorem reuse : reusableBody p = reusableBody q := by
  funext d
  unfold reusableBody ordinaryCode
  rw [h.methods]

theorem source (within : Within all reads) : sourceGraph? p all = sourceGraph? q all := by
  unfold sourceGraph? sourceGraphWith
  simp only [h.reuse,h.reset]
  rw [sourceBodies_congr [] (fun i m => h.find (within i m)) (fun _ _ _ _ => rfl)]

theorem requests (within : Within all reads) : KeyLower.requests p all = KeyLower.requests q all := by
  apply Cost.KeyRequests.requests_congr h.records
  intro i m
  unfold Cost.KeyRequests.events
  rw [h.find (within i m)]

omit h in
private theorem reify {p q : Checked} {ins : Instr}
    (same : ∀ n ts args windows yes no, ins = .step (.call n ts args windows) yes no →
      p.selectMethod (ProcInstance.ofCall n ts binds) = q.selectMethod (ProcInstance.ofCall n ts binds)) :
    reifyInstruction (.build p named key) decl binds locals line ins following =
      reifyInstruction (.build q named key) decl binds locals line ins following := by
  cases ins <;> try rfl
  rename_i op y n
  cases op <;> try rfl
  case openScalar =>
    simp only [reifyInstruction]
    split <;> first | rfl | contradiction
  case call name ts args ws =>
    simp only [reifyInstruction,same name ts args ws y n rfl]

private abbrev Emit := List Slot → Line → Instr → List (Instr × Nat) →
  Result (List Vive.Source.Instruction × Option (Slot × String))

omit h in
private theorem visit {f g : Emit}
    (same : ∀ ins pc, (ins,pc) ∈ rows → ∀ locals line rest, f locals line ins rest = g locals line ins rest) :
    clone.visit d bindings f leaves rows = clone.visit d bindings g leaves rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨ins,pc⟩ := row
    have head := same ins pc List.mem_cons_self
    have tail := ih (fun i loc hit => same i loc (List.mem_cons_of_mem _ hit))
    funext locals labels body
    rw [clone.visit,clone.visit]
    simp only [head,tail]

theorem clone (cover : Instances.Covers p roots (named.map Prod.fst))
    (within : Within (named.map Prod.fst) reads) (m : i ∈ named.map Prod.fst) :
    KeyLower.clone (.build p named key) names i symbol = KeyLower.clone (.build q named key) names i symbol := by
  obtain ⟨body,find,_⟩ := (cover.resolved i m).1
  have source : p.procedure i.name = .ok body := by rw [Checked.procedure,find]; rfl
  let bindings := body.decl.params.zip i.types
  have choose (n ts) (call : body.Invokes n ts) :
      p.selectMethod (ProcInstance.ofCall n ts bindings) = q.selectMethod (ProcInstance.ofCall n ts bindings) := by
    apply h.called cover within m
    exact ⟨body,find,n,ts,call,rfl⟩
  have same : privateLeafNames p.procedure named = privateLeafNames q.procedure named := by
    apply filterMap_agree
    rintro ⟨j,n⟩ mem
    dsimp only
    rw [h.find (within _ (List.mem_map.mpr ⟨(j,n),mem,rfl⟩))]
  have issuers : privateLeaves p.procedure named = privateLeaves q.procedure named := by
    unfold privateLeaves
    rw [same]
  let d := ValueInputs.bodyScope body.decl
  have emitted (rows : List (Instr × Nat)) (ok : body.reachable = .ok rows) :
      KeyLower.clone.visit body.decl bindings (reifyInstruction (.build p named key) d bindings) (privateLeaves p.procedure named) rows =
        KeyLower.clone.visit body.decl bindings (reifyInstruction (.build q named key) d bindings) (privateLeaves q.procedure named) rows := by
    rw [issuers]
    apply visit
    intro ins pc hit locals line rest
    obtain ⟨local_,reached,read⟩ := (CheckedProc.reachable_iff ok).mp hit
    apply reify
    rintro name ts args ws y n rfl
    exact choose name ts (.inl ⟨local_,pc,args,ws,y,n,reached,read⟩)
  unfold KeyLower.clone
  dsimp only
  rw [←h.find (within i m),source]
  simp only [bind,Except.bind]
  by_cases foreign : body.decl.nativeLeaf.isSome
  · simp only [foreign,↓reduceIte]
    cases cb : body.decl.callback with
    | none => rfl
    | some pair =>
      obtain ⟨n,ts⟩ := pair
      have native : ¬body.LocalBody := fun plain => by rw [plain.1] at foreign; cases foreign
      have call : body.Invokes n ts := .inr ⟨native,cb⟩
      have eq := choose n ts call
      dsimp only [bindings] at eq
      simp only [Option.mapM,eq,issuers]
  · simp only [foreign,Bool.false_eq_true,↓reduceIte]
    cases body.decl.byteMap with
    | some _ => simp only [issuers]
    | none =>
      cases ok : body.reachable with
      | error e => rfl
      | ok rows =>
        have eq := emitted rows ok
        dsimp only [d,bindings] at eq
        simp only [eq]

end ViveProofs.Packages.Replay.Revision
