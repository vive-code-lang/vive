-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Admission
import Vive.Compiler.Correspondence.Lexical.Hosted.Reply
import Vive.Compiler.Correspondence.Lexical.Borrowed.Permissions

/-! Execute the same source body in a byte memory, optionally paired
    with a provider's state. A view operation changes only the memory
    component. A host operation uses its declared transition. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Borrowed

structure Channel where
  carrier : Type
  memory : carrier → Memory
  replace : carrier → Memory → carrier
  external : HostFrame → Packet → carrier → Option Packet → carrier → Prop
  launch : Launch.Relation carrier := Launch.direct

abbrev Channel.closed : Channel := ⟨Memory,id,fun _ x => x,fun _ _ _ _ _ => False,Launch.direct⟩

abbrev Channel.host (enabled : Bool) (oracle : Provider.Oracle σ) (arbiter : Option String := none) : Channel :=
  ⟨Region.Reference.World σ,Prod.fst,fun a m => (m,a.2),
    fun f args a val b => enabled ∧ f.response oracle args a val b,Launch.provider oracle arbiter⟩

def Channel.perform (c : Channel) (k : Access) (d : Borrow) (state : c.carrier) (args : Packet) :=
  let result := k.apply d (c.memory state) args
  (result.1,c.replace state result.2)

@[simp] theorem Channel.closed_perform : Channel.closed.perform k d m args = k.apply d m args := rfl

@[simp] theorem Channel.host_perform {oracle : Provider.Oracle σ} :
    (Channel.host enabled oracle arbiter).perform k d (m,x) args = (v,(s,z)) ↔ k.apply d m args = (v,s) ∧ z = x := by
  change ((k.apply d m args).1, ( (k.apply d m args).2, x)) = (v,(s,z)) ↔ _
  cases k.apply d m args
  simp only [Prod.mk.injEq]
  constructor
  · exact fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,c.symm⟩
  · exact fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c.symm⟩

end Borrowed

end Vive.Compiler.Correspondence.Lexical
