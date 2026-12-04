-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Passage

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Machine (Frame Continuation Stop Next)
open ViveProofs.Concurrency.Serial (Known)

variable {p : Checked} {pol : RunPolicy} {f : Frame} {driver : Provider.Oracle σ}
open Vive.Compiler.Correspondence.Lexical (Packet HostFrame emitted resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Program Actuals aligned returned)
open Vive.Compiler.Correspondence.Lexical.Task (answer)

abbrev Cursor (σ : Type) := Bits × σ
abbrev Store (σ : Type) := Memory × Cursor σ

def tag (policy : RunPolicy) (m : Memory) (b : Bits) : Effect :=
  ⟨policy.admitParallel && b 0,#[],m⟩

/-- Multiplex a private launch supplier and an arbitrary external
    relation. The latter alone owns the external host state. -/
def offered (key : String) (pol : RunPolicy) (base : Provider.Oracle σ) : Provider.Oracle (Cursor σ) :=
  fun leaf args m s out t =>
    (leaf = .external key ∧ out = tag pol m s.1 ∧ t = (s.1.tail,s.2)) ∨
    (leaf ≠ .external key ∧ base leaf args m s.2 out t.2 ∧ t.1 = s.1)

theorem own : offered key pol driver (.external key) args m x out y ↔
    out = tag pol m x.1 ∧ y = (x.1.tail,x.2) := by simp [offered]

theorem other {leaf : NativeLeaf} (ne : leaf ≠ .external key) : offered key pol driver leaf args m x out y ↔
    driver leaf args m x.2 out y.2 ∧ y.1 = x.1 := by simp [offered,ne]

abbrev supply (p : Checked) := @offered σ (Virtual.symbol p)

theorem picked (found : Machine.findProc p name = .ok q) (native : q.decl.nativeLeaf = some leaf) :
    supply p pol driver leaf args m x out y ↔ driver leaf args m x.2 out y.2 ∧ y.1 = x.1 :=
  other (Virtual.private_leaf (List.mem_of_find?_eq_some (Provider.resolved found)) native)

theorem responsive : Vive.Compiler.Correspondence.Lexical.Launch.Responsive (offered key pol driver) (some key) := by
  intro _ h _ _
  cases h
  exact ⟨_,_,own.mpr ⟨rfl,rfl⟩⟩

private theorem formal {h : HostFrame} (src : HostFrame.identify (Virtual.service key).decl = some h) :
    h.formals = [] := by
  have eq : HostFrame.identify (Virtual.service key).decl = some ⟨key,[]⟩ := rfl
  cases Option.some.inj (eq.symm.trans src)
  rfl

theorem conforms (h : HostFrame.conforms p driver) : HostFrame.conforms (Virtual.graph p) (supply p pol driver) := by
  intro name hdr sel args m x out y width reply
  obtain ⟨q,found,native⟩ := HostFrame.selected sel
  by_cases key : name = Virtual.symbol p
  · rw [key,Virtual.active] at found
    cases Except.ok.inj found
    intro i
    have := i.isLt
    simp [formal native] at this
  · rw [Virtual.resolve key] at found
    cases got : Machine.findProc p name <;> simp only [got,Except.map] at found
    · contradiction
    cases Except.ok.inj found
    rename_i q
    have exists_ : HostFrame.offered p name = some hdr := by
      rw [HostFrame.offered,Checked.findProc?_eq,Provider.resolved got]
      exact native
    exact h exists_ width ((picked got (HostFrame.leaf native)).mp reply).1

end ViveProofs.Scheduling.Admission.Dynamic.External
