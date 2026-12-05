-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Assembly.Context
import ViveProofs.CoreSyntax.Physical.Assembly.Checked

/-! The native assembly declaration has a fresh, non-owning frame. Its refusal mask is the entry mask. -/
namespace ViveProofs.Execution.Assembly
open Vive.Core Vive.Core.Typing
open ViveProofs.Typing.Producer

open Result Admission
open CoreSyntax.Physical.Assembly (Admitted)

structure Header (d : Proc) : Prop where
  locals : d.locals = []
  incoming : ∀ s ∈ d.args, d.liveOnExit false s = s.live
  free : ∀ s ∈ d.args, ¬s.ty.owns

private theorem parameter (mode : d.foreignMode = .noescape) (asm : d.nativeLeaf = some (.assembly vs))
    (run : Foreign.checkedParam d s rs = .ok out) : ¬s.ty.owns := by
  intro owns
  have bad : ¬s.ty.isByteView ∧ s.ty ≠ .word ∧ ¬Foreign.assemblyView s.ty := by
    cases ty : s.ty <;> simp [ty,Ty.owns] at owns
    all_goals simp [Ty.isByteView,Foreign.assemblyView]
  simp [Foreign.checkedParam,mode,asm,ForeignMode.borrowsBytes,bad.1,bad.2.1,bad.2.2] at run
  contradiction

private theorem shaped (ok : Admitted d rs vs) (asm : d.nativeLeaf = some (.assembly vs)) :
    Header d := by
  have run := ok.2.2.1
  simp only [Foreign.checkShape,ok.2.1,asm,
    show (ForeignMode.noescape == .transport) = false from rfl, show ForeignMode.noescape.borrowsBytes = true from rfl,
    Bool.not_true,Bool.and_false,Bool.false_or,Bool.false_and,Bool.false_eq_true,↓reduceIte,pure_bind] at run
  split at run <;> try contradiction
  rename_i valid
  simp only [Bool.and_eq_true] at valid
  have empty : d.locals = [] := List.isEmpty_iff.mp valid.1.1.1.1.1.2
  refine ⟨empty,fun s hit => (ok.2.2.2.2.1 s hit).1,?_⟩
  obtain ⟨_,loop,_⟩ := bind_ok run
  intro s hit
  have done := Check.forM_ok loop hit
  simp only [Foreign.checkScopedParam,asm,Bool.false_and,Bool.false_eq_true,↓reduceIte] at done
  split at done <;> try contradiction
  obtain ⟨_,_,good⟩ := bind_ok done
  obtain ⟨_,param,_⟩ := bind_ok good
  exact parameter ok.2.1 asm param

private theorem raw_leaf (run : resolveBody p scope methods d = .ok b) : b.decl.nativeLeaf = d.nativeLeaf := by
  have eq := congrArg Proc.nativeLeaf (resolveBody_contract run)
  unfold declaredContract at eq
  split at eq <;> exact eq

theorem produced {o : Origin} (ok : o.Produces src mode omit_ p) (mem : q ∈ p.procs)
    (asm : q.decl.isAssembly) : Header q.decl := by
  obtain ⟨vs,selected⟩ := native asm
  obtain ⟨d,hit,b,read,frame⟩ := ok.frame mem
  have source : d.nativeLeaf = some (.assembly vs) := by
    have left := congrArg Proc.nativeLeaf frame.decl
    have right := congrArg Proc.nativeLeaf (b.elaborate_frame (callees:=o.batch.callees) (quiet:=o.batch.withoutErr))
    exact ((left.trans right).trans (raw_leaf read)).symm.trans selected
  have data := shaped (CoreSyntax.Physical.Assembly.admitted (Check.local_decl (Check.declaration_local ok.declarations hit)).1 source) source
  have raw : b.decl = {d with callback := b.decl.callback} := by
    simp only [resolveBody,source,Option.isSome_some,Bool.true_or,↓reduceIte] at read
    repeat' split at read
    all_goals rw [←Except.ok.inj read] <;> simp only [source]
  have leaf := (raw_leaf read).trans source
  have eq := frame.decl
  simp only [Origin.candidate,Body.elaborate,leaf,Option.isSome_some,Bool.true_or,↓reduceIte] at eq
  rw [raw] at eq
  have width := congrArg (fun d : Proc => d.locals.length) eq
  simp [beforePromising,data.locals] at width
  have args := congrArg Proc.args eq
  change q.decl.args = d.args at args
  have incoming := congrArg (fun d : Proc => d.liveOnExit false) eq
  change q.decl.liveOnExit false = d.liveOnExit false at incoming
  refine ⟨width,?_,?_⟩
  · rw [args,incoming]
    exact data.incoming
  rw [args]
  exact data.free

theorem lowered_header (run : lowerKeys p name = .ok graph) (mem : q ∈ graph.procs) (asm : q.decl.isAssembly) :
    Header q.decl := by
  obtain ⟨_,_,img,_,_,done,keep⟩ := KeyLower.lowerKeys_build run
  obtain ⟨_,raw⟩ := img.recheck_bodies done
  obtain ⟨a,hit,span⟩ := keep.worker mem
  have leaf := congrArg (fun q : CheckedProc => q.decl.isAssembly) span.unhide
  change q.decl.isAssembly = a.decl.isAssembly at leaf
  have header_ := produced raw hit (leaf ▸ asm)
  have eq := congrArg (fun q : CheckedProc => Header q.decl) span.unhide
  have head : Header (KeyLower.unhide a).decl := ⟨header_.locals,header_.incoming,header_.free⟩
  change Header (KeyLower.unhide q).decl = Header (KeyLower.unhide a).decl at eq
  rw [←eq] at head
  exact ⟨head.locals,head.incoming,head.free⟩

end ViveProofs.Execution.Assembly
