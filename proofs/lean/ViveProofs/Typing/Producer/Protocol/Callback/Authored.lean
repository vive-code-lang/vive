-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Program
import Vive.Core.Result.Lists

/-! Authored native targets are external symbols, indirect methods, regions, assembly or ambient leaves. External frames enter admission with fresh permission metadata. -/
namespace ViveProofs.Typing.Producer.Protocol.Callback

open Vive.Core Result

def Unlinked (target : Option NativeLeaf) := ∀ w, target ≠ some (.linked w)

def Clear (xs : List Slot) := ∀ s ∈ xs, s.derivedForget = none

def Authored (d : Proc) :=
  Unlinked d.nativeLeaf ∧
  ((d.nativeLeaf.isSome || d.isMethod) → Clear d.args ∧ Clear d.locals) ∧
  ((d.foreignMode == .transport) → d.nativeLeaf.isSome ∧ d.locals = [])

theorem Authored.local_ (leaf : d.nativeLeaf = none) (method : d.isMethod = false)
    (mode : (d.foreignMode == .transport) = false) : Authored d := by
  simp [Authored,leaf,method,mode,Unlinked]

theorem Authored.not_transport (ok : Authored d) (leaf : d.nativeLeaf = none) :
    (d.foreignMode == .transport) = false := by
  cases mode : d.foreignMode == .transport
  · rfl
  have := (ok.2.2 mode).1
  rw [leaf] at this
  contradiction

theorem Clear.drop (clear : Clear xs) (n : Nat) : Clear (xs.drop n) := fun s h=>clear s (List.mem_of_mem_drop h)

theorem Authored.map (ok : Authored d) (args locals : Slot → Slot)
    (a : ∀ s, (args s).derivedForget = s.derivedForget) (l : ∀ s, (locals s).derivedForget = s.derivedForget) :
    Authored { d with args := d.args.map args,locals := d.locals.map locals } := by
  refine ⟨ok.1,fun ext=>?_,fun mode=>?_⟩
  · simpa only [Clear,List.forall_mem_map,a,l] using ok.2.1 ext
  obtain ⟨native,none_⟩ := ok.2.2 mode
  exact ⟨native,by simp [none_]⟩

open Vive.Frontend Syntax

def ProviderTarget (leaf : Option NativeLeaf) :=
  (∃ n, leaf = some (.external n) ∨ leaf = some (.indirect n)) ∨ ∃ a b, leaf = some (.region a b)

def RawHeader (raw : RawProc) := Unlinked raw.nativeLeaf ∧ (raw.callback ≠ none → ProviderTarget raw.nativeLeaf)

private theorem foreign (read : Vive.Source.Declaration.foreignBinding d = .ok out) :
    Unlinked (some out.target) ∧ (out.callback ≠ none → ProviderTarget (some out.target)) := by
  obtain ⟨⟨_,_⟩,_,read⟩ := bind_ok read
  dsimp only at read
  split at read <;> try cases read
  split at read
  · repeat' first | split at read | contradiction | obtain ⟨_,_,read⟩ := bind_ok read
    all_goals cases read; simp [Unlinked,ProviderTarget]
  simp only [pure_bind] at read
  obtain ⟨target,decode,read⟩ := bind_ok read
  have allowed : Unlinked (some target) ∧ ProviderTarget (some target) := by
    unfold Vive.Source.ForeignBinding.readTarget at decode
    split at decode <;> cases decode <;> simp [Unlinked,ProviderTarget]
  repeat' first | split at read | obtain ⟨_,_,read⟩ := bind_ok read
  all_goals cases read; exact ⟨allowed.1,fun _ => allowed.2⟩

private theorem table (read : RawProc.table h v ws = .ok out) : RawHeader out := by
  unfold RawProc.table at read
  split at read <;> try contradiction
  repeat' obtain ⟨_,_,read⟩ := bind_ok read
  cases read
  simp [RawHeader,Unlinked]

private theorem assembly (read : RawProc.assembly h ws body = .ok out) : RawHeader out := by
  unfold RawProc.assembly at read
  repeat' first | split at read | contradiction | obtain ⟨_,_,read⟩ := bind_ok read
  cases read
  simp [RawHeader,Unlinked]

private theorem ambient (read : RawProc.ambient h name ty ee = .ok out) : RawHeader out := by
  unfold RawProc.ambient at read
  repeat' obtain ⟨_,_,read⟩ := bind_ok read
  cases read
  simp [RawHeader,Unlinked]

private theorem worker (read : Inputs.worker path d = .ok out) : RawHeader out := by
  simp only [Inputs.worker,pure_bind] at read
  split at read <;> try contradiction
  all_goals try {cases read; simp [RawHeader,Unlinked,RawProc.pendingMap]}
  all_goals try exact ambient (of_mapError read)
  all_goals obtain ⟨_,made,read⟩ := bind_ok read; cases read
  all_goals first | exact foreign made | (have h := table (of_mapError made); exact h) | (have h := assembly (of_mapError made); exact h)

private theorem classify (read : Inputs.classify path d = .ok (.proc raw)) : RawHeader raw := by
  simp only [Inputs.classify,pure_bind] at read
  split at read
  · split at read <;> try contradiction
    split at read <;> cases read
    simp [RawHeader,Unlinked,Inputs.ordinary]
  split at read <;> try cases read
  split at read <;> try cases read
  · unfold Inputs.importItem at read
    repeat' first | split at read | cases read
  obtain ⟨_,made,read⟩ := bind_ok read
  cases read
  exact worker made

theorem raw_header (read : Inputs.classify path d = .ok (.proc root)) (origin : CoreSyntax.Linked.Expands v root raw) :
    RawHeader raw := by
  obtain ⟨_,made,mem⟩ := origin
  unfold Vocabulary.expand at made
  split at made
  · obtain ⟨_,_,made⟩ := bind_ok (of_mapError made)
    obtain ⟨_,_,made⟩ := bind_ok made
    cases made
    obtain ⟨⟨_,_,_⟩,_,rfl⟩ := List.mem_map.mp mem
    simp [MapHeader.worker,RawHeader,Unlinked]
  cases made
  rw [List.mem_singleton.mp mem]
  exact classify read

theorem unlinked (read : Inputs.classify path d = .ok (.proc root)) (origin : CoreSyntax.Linked.Expands v root raw) :
    Unlinked raw.nativeLeaf := (raw_header read origin).1

private theorem argument (read : Header.argument resolve params loc sig formal = .ok arg) : arg.derivedForget = none := by
  obtain ⟨_,_,read⟩ := bind_ok read
  obtain ⟨_,base,read⟩ := bind_ok read
  obtain ⟨⟨_,_⟩,_,base⟩ := bind_ok base
  obtain ⟨_,_,base⟩ := bind_ok base
  cases base
  cases read
  rfl

theorem header (read : Header.read resolve imports loc file name visible signature = .ok d) :
    d.nativeLeaf = none ∧ d.isMethod = false ∧ (d.foreignMode == .transport) = false ∧
    d.callback = none ∧ Clear d.args ∧ d.locals = [] := by
  obtain ⟨_,_,read⟩ := bind_ok read
  obtain ⟨_,args,read⟩ := bind_ok read
  repeat' obtain ⟨_,_,read⟩ := bind_ok read
  cases read
  refine ⟨rfl,rfl,rfl,rfl,fun s h=>?_,rfl⟩
  obtain ⟨_,_,built⟩ := mapM_produced args h
  exact argument built

end ViveProofs.Typing.Producer.Protocol.Callback
