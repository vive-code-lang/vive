-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link.Instances.Provider
import ViveProofs.Divergence
import ViveProofs.Divergence.Stuck

/-! A live frame can correspond to any specialization of its named
body. Its continuation retains the caller's particular instance. -/
namespace ViveProofs.Divergence.Instances
open Vive.Core Reference Reference.Machine
open Vive.Compiler.Correspondence.Link.Instances
variable {p q : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ}

private theorem reverseActive (h : Active keys f g) : Active (keys.map Prod.swap) g f := by
  cases h with
  | here same => exact .here same.reverse

private theorem reverseStack (h : Stack keys ks ls) : Stack (keys.map Prod.swap) ls ks := by
  induction h with
  | nil => exact .nil
  | cons f _ ih => exact .cons (reverseActive f) ih

private theorem block (v : Valid p q keys) (cur : Active keys f g) (stk : Stack keys ks ls)
    (h : CanBlock p policy oracle f ks m host) : CanBlock q policy oracle g ls m host := by
  induction h generalizing g ls with
  | stop stuck =>
    apply CanBlock.stop
    intro n state other
    obtain ⟨_,step,_⟩ := v.reverse.provider_step (reverseActive cur) (reverseStack stk) other
    exact stuck _ _ step
  | next step _ ih =>
    obtain ⟨_,other,eq⟩ := v.provider_step cur stk step
    cases eq with
    | next head tail => exact .next other (ih head tail)

private theorem infinite (v : Valid p q keys) (cur : Active keys f g) (stk : Stack keys ks ls)
    (d : Diverges p policy oracle ⟨f,ks,m,host⟩) : Diverges q policy oracle ⟨g,ls,m,host⟩ := by
  let live := fun x : Configuration σ => ∃ a stack, Active keys a x.frame ∧ Stack keys stack x.stack ∧
    Diverges p policy oracle ⟨a,stack,x.memory,x.host⟩
  apply Diverges.coinduct (live := live) ⟨_,_,cur,stk,d⟩
  rintro ⟨b,ls,mem,state⟩ ⟨a,ks,frames,stack,src⟩
  obtain ⟨⟨_,_,_,_⟩,step,rest⟩ := src.tail
  obtain ⟨_,other,eq⟩ := v.provider_step frames stack step
  cases eq with
  | next head tail => exact ⟨⟨_,_,_,_⟩,other,_,_,head,tail,rest⟩

theorem blocked_iff (c : Certificate p q key) (one : p.findProc? key.1 = some a)
    (two : q.findProc? key.2 = some b) :
    CanBlock p policy oracle (frame a args) [] m h ↔ CanBlock q policy oracle (frame b args) [] m h := by
  have same := c.bodies one two
  exact ⟨block c.valid (.enter same _) .nil,block c.valid.reverse (.enter same.reverse _) .nil⟩

theorem diverges_iff (c : Certificate p q key) (one : p.findProc? key.1 = some a)
    (two : q.findProc? key.2 = some b) :
    Diverges p policy oracle ⟨frame a args,[],m,h⟩ ↔ Diverges q policy oracle ⟨frame b args,[],m,h⟩ := by
  have same := c.bodies one two
  exact ⟨infinite c.valid (.enter same _) .nil,infinite c.valid.reverse (.enter same.reverse _) .nil⟩

end ViveProofs.Divergence.Instances
