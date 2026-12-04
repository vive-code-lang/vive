-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Assembly.Header

/-! At its refusal return, the fallback still owns the declared input frame, including the named origins of live readers. -/
namespace ViveProofs.Execution.Assembly
open Vive.Core Vive.Core.Typing
open ViveProofs.Typing.Producer

theorem Header.layout (h : Header d) : (env p d plan).slots = d.args.toArray := by
  simp [env,Proc.slots,h.locals]

theorem bounded (sig : Signature g) (layout : g.slots = g.caller.slots.toArray) :
    Flow.Scoped g ⟨entry g,none⟩ := by
  refine ⟨by simp [entry],?_⟩
  intro x member
  obtain ⟨i,read⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp member)
  have size : i < g.slots.size := by simpa [entry] using (Array.getElem?_eq_some_iff.mp read).1
  rw [at_entry size] at read
  cases Option.some.inj read
  split
  · cases roots : g.roots i
    · simp [States.Bounded,SlotState.parents]
    exact fun _ pos => (sig.declared size).2.bound layout roots pos
  simp [States.Bounded,SlotState.parents]

theorem Header.declined {q : CheckedProc} (h : Header q.decl) (asm : q.decl.isAssembly) :
    Header q.declineAssembly.decl := by
  rw [(q.assembly_declined asm).1]
  exact ⟨h.locals,h.incoming,h.free⟩

theorem Header.returns (h : Header d) : Returns (env p d plan) (entry (env p d plan)) false := by
  let g := env p d plan
  change Returns g (entry g) false
  rintro ⟨s,i⟩ hit
  have layout : g.slots = d.args.toArray := h.layout
  have present : g.slots[i]? = some s := by simpa using List.mk_mem_zipIdx_iff_getElem?.mp hit
  have bound := (Array.getElem?_eq_some_iff.mp present).1
  have slot : g.slot i = s := by simp [Env.slot,present]
  have arg : d.args[i]? = some s := by simpa [layout] using present
  have yes := h.incoming _ (List.mem_of_getElem? arg)
  have hi : i < g.caller.args.length := (List.getElem?_eq_some_iff.mp arg).1
  change g.caller.liveOnExit false s = s.live at yes
  simp only [hi,↓reduceIte,yes]
  cases live : s.live
  · exact ⟨by simp [Holds,at_entry bound,slot,live],by simp⟩
  refine ⟨(entrant bound).mpr (slot.symm ▸ live),?_⟩
  intro _ want member
  left
  rw [at_entry bound,slot,live,Option.mem_toList.mp member]
  rfl

end ViveProofs.Execution.Assembly
