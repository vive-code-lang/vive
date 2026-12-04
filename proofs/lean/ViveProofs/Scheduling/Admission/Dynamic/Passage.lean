-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Transition
import ViveProofs.Concurrency.Serial.Family

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Machine (Frame Continuation Stop)
open ViveProofs.Concurrency.Serial (Known)

abbrev State := Memory × Bits

/-- One serial invocation in the selected graph. The cursor
    advances only at discretionary gate instructions. The
    index counts actual machine steps through the return. -/
inductive Passage (p : Checked) (pol : RunPolicy) : Frame → List Continuation → State → Nat → Stop → State → Prop where
  | stop {x z : State} (last : Transition p pol f ks x.1 x.2 (.stop tag z.1) z.2) : Passage p pol f ks x 1 tag z
  | more {x y : State} (step : Transition p pol f ks x.1 x.2 (.next g stack y.1) y.2)
      (tail : Passage p pol g stack y n tag z) : Passage p pol f ks x (n+1) tag z

variable {p : Checked} {pol : RunPolicy} {f : Frame}

theorem Passage.offered (r : Passage p pol f ks x n tag z) (known : Known p f ks) :
    Provider.Execution (Virtual.graph p) pol (oracle pol) ((Virtual.map p).frame f) ((Virtual.map p).stack ks)
      x.1 x.2 tag z.1 z.2 := by
  induction r with
  | stop last => exact .stop (Virtual.forward known.1 last)
  | more first _ ih => exact .next (Virtual.forward known.1 first) (ih (known.next first.1))

private theorem actual (closed : p.procs.all (·.decl.nativeLeaf.isNone))
    (r : Provider.Execution (Virtual.graph p) pol (oracle pol) copy_ callers m b tag u k)
    (here : copy_ = (Virtual.map p).frame f) (saved : callers = (Virtual.map p).stack ks) (known : Known p f ks) :
    ∃ n, Passage p pol f ks (m,b) n tag (u,k) := by
  induction r generalizing f ks with
  | stop last =>
    rw [here,saved] at last
    obtain ⟨g,move,edge⟩ := Virtual.backward closed known.1 last
    cases g <;> cases edge
    exact ⟨1,.stop move⟩
  | next first rest ih =>
    rw [here,saved] at first
    obtain ⟨g,move,edge⟩ := Virtual.backward closed known.1 first
    cases g <;> cases edge
    obtain ⟨n,more⟩ := ih rfl rfl (known.next move.1)
    exact ⟨n+1,.more move more⟩

theorem passage_iff (closed : p.procs.all (·.decl.nativeLeaf.isNone)) (known : Known p f ks) :
    (∃ n, Passage p pol f ks x n tag z) ↔
      Provider.Execution (Virtual.graph p) pol (oracle pol) ((Virtual.map p).frame f) ((Virtual.map p).stack ks)
        x.1 x.2 tag z.1 z.2 :=
  ⟨fun ⟨_,run⟩ => run.offered known,fun h => actual closed h rfl rfl known⟩

open Vive.Compiler.Correspondence.Lexical (resultWidth emitted)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned)

abbrev entry (q : CheckedProc) (xs : Actuals) :=
  Vive.Compiler.Correspondence.Lexical.Borrowed.start q xs (resultWidth q)

/-- Exact finite correspondence on the original serial instruction
    graph with a fresh policy decision at each launch. -/
theorem Sequential.serial_iff (s : Sequential src p name target nominal) (closed : p.procs.all (·.decl.nativeLeaf.isNone))
    (ok : s.valid xs) :
    (source src pol).produces name xs before v after_ ↔
      aligned s.proc xs ∧ ∃ slots n, Passage p pol (entry s.proc xs) [] before n (.returned v.isSome slots) after_ ∧
        emitted xs.length (resultWidth s.proc) v slots ∧ returned xs slots := by
  rw [s.produces_iff ok]
  have found : Machine.findProc p target = .ok s.proc := by rw [Machine.findProc,s.selected]
  have known : Known p (entry s.proc xs) [] := Known.entry found
  constructor
  · rintro ⟨fit,slots,run,vals,views⟩
    obtain ⟨n,path⟩ := (passage_iff closed known).mpr run
    exact ⟨fit,slots,n,path,vals,views⟩
  · rintro ⟨fit,slots,n,path,vals,views⟩
    exact ⟨fit,slots,path.offered known,vals,views⟩

end ViveProofs.Scheduling.Admission.Dynamic
