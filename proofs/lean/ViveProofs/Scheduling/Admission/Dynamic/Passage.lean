-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Traversal

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Machine (Frame Continuation Stop)
open ViveProofs.Concurrency.Serial (Known)

abbrev State := Memory × Bits

/-- One serial invocation in the selected graph. The cursor
    advances only at discretionary gate instructions. The
    index counts actual machine steps through the return. -/
abbrev Passage (p : Checked) (pol : RunPolicy) := Traversal (Transition p pol)

variable {p : Checked} {pol : RunPolicy} {f : Frame}

private theorem forward : Extends (Transition p pol) p pol (oracle pol) :=
  ⟨fun seen h => seen.next h.1,Virtual.forward⟩

theorem Passage.offered (r : Passage p pol f ks x n tag z) (known : Known p f ks) :
    Provider.Execution (Virtual.graph p) pol (oracle pol) ((Virtual.map p).frame f) ((Virtual.map p).stack ks)
      x.1 x.2 tag z.1 z.2 := r.transfer forward known

theorem passage_iff (closed : p.procs.all (·.decl.nativeLeaf.isNone)) (known : Known p f ks) :
    (∃ n, Passage p pol f ks x n tag z) ↔
      Provider.Execution (Virtual.graph p) pol (oracle pol) ((Virtual.map p).frame f) ((Virtual.map p).stack ks)
        x.1 x.2 tag z.1 z.2 :=
  traversal_iff forward (Virtual.backward closed) known

open Vive.Compiler.Correspondence.Lexical (resultWidth emitted)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned)

/-- Exact finite correspondence on the original serial instruction
    graph with a fresh policy decision at each launch. -/
theorem Sequential.serial_iff (s : Sequential src p name target nominal) (closed : p.procs.all (·.decl.nativeLeaf.isNone))
    (ok : s.valid xs) :
    (source src pol).produces name xs before v after_ ↔
      aligned s.proc xs ∧ ∃ slots n, Passage p pol (entry s.proc xs) [] before n (.returned v.isSome slots) after_ ∧
        emitted xs.length (resultWidth s.proc) v slots ∧ returned xs slots :=
  (s.produces_iff ok).trans (executes_iff forward (Virtual.backward closed) s.selected)

end ViveProofs.Scheduling.Admission.Dynamic
