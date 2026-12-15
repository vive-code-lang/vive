-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Exchange.Shape
import Vive.Compiler.Rendered.Survey
import Vive.C.Filling

namespace Vive.Compiler.Optimization.Filling
open Core Native
open C.Filling (Block)
open C.Service (Profile)
open Optimizer.Workers (Frame)

structure Site where
  dst : Nat
  first : Option Arg
  stop : Arg
  seed : Nat
  yes : Nat
  no : Nat
  deriving Repr, DecidableEq

def Site.op (s : Site) : Op := .fillRange s.dst s.first s.stop s.seed
def Site.instruction (s : Site) : Instr := .step s.op s.yes s.no
def Site.read : Instr → Option Site
  | .step (.fillRange b lo hi src) yes no => some ⟨b,lo,hi,src,yes,no⟩
  | _ => none

def sites (p : CheckedProc) := Analysis.Indexed.entries p.code Site.read

private theorem Site.read_iff : Site.read ins = some site ↔ ins = site.instruction := by
  constructor
  · unfold Site.read; split <;> intro h <;> cases h; rfl
  · rintro rfl; cases site; rfl

theorem inventory (p : CheckedProc) : (pc,site) ∈ sites p ↔ p.code[pc]? = some site.instruction := by
  rw [sites,Analysis.Indexed.mem_entries]
  simp [Site.read_iff]

def Site.binds (q : Site) (e : Emitter) (b : Block) :=
  Exchange.place e q.dst = some b.dst ∧ q.first.mapM (Exchange.arg e) = some b.first ∧
  Exchange.arg e q.stop = some b.stop ∧ Exchange.place e q.seed = some b.seed ∧
  b.yes = C.label q.yes ∧ b.no = C.label q.no ∧ q.seed ≠ q.dst

instance : Decidable (Site.binds q e b) := by unfold Site.binds; infer_instance

structure Checked (ts : C.Resources.Types) (e : Emitter) (q : Site) (b : Block) where
  elem : Ty
  leaves : C.Compaction.Rearrange.Exchange
  binds : q.binds e b
  buffer : e.proc.decl.slots[q.dst]?.map (·.ty) = some (.buf elem)
  seed : Exchange.supplied e elem q.seed
  name : e.layout.ctype elem = b.elem
  source : Exchange.sourceLeaves e (ts.length+1) elem [] = some leaves.leaves
  element : leaves.element = b.elem
  layout : leaves.Complete ts
  capture : b.captures leaves.paths

def Site.check (ts : C.Resources.Types) (e : Emitter) (q : Site) (b : Block) : Option (Checked ts e q b) := do
  match ty : (e.proc.decl.slots[q.dst]?.map (·.ty) : Option Ty) with
  | some (.buf elem) =>
    let leaves ← C.Compaction.Rearrange.exchange? ts b.elem
    if ok : q.binds e b ∧ Exchange.supplied e elem q.seed ∧ e.layout.ctype elem = b.elem ∧
        Exchange.sourceLeaves e (ts.length+1) elem [] = some leaves.val.leaves ∧ b.captures leaves.val.paths then
      return ⟨elem,leaves.val,ok.1,ty,ok.2.1,ok.2.2.1,ok.2.2.2.1,leaves.property.1,leaves.property.2,ok.2.2.2.2⟩
    none
  | _ => none

def survey : Rendered.Survey Site Block :=
  ⟨"fill",sites,fun _ => C.Filling.Parser.packet,fun ts e _ => Checked ts e,fun ts e _ => Site.check ts e⟩

def readAt (unit : C.TranslationUnit) := C.WorkerSource.readAt C.Filling.Parser.packet unit.definitions

structure Linked {l : Lowering} (out : Rendered.Emitted l) (f : Frame) (pc : Nat) (site : Site) (p : Profile) where
  block : Block
  decoded : readAt out.unit p (Rendered.signature (l.emitter f)) (C.label pc) = some block
  checked : Checked (Exchange.declarations out) (l.emitter f) site block

theorem selected {l : Lowering} {f : Frame} {site : Site} (v : survey.Verified l) (chosen : f ∈ l.workerFrames)
    (code : f.proc.code[pc]? = some site.instruction) (p : Profile) : Nonempty (Linked v.product f pc site p) := by
  obtain ⟨b,sel,⟨proof⟩⟩ := v.complete f chosen p (pc,site) ((inventory f.proc).mpr code)
  exact ⟨⟨b,sel,proof⟩⟩

end Vive.Compiler.Optimization.Filling
