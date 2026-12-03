-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Divergence.Transitions

/-!
# From lexical divergence to an instruction stream

Each visible step makes physical progress. A pending opaque worker
can instead supply its own infinite execution. Attaching its saved
caller preserves that stream.
-/
namespace ViveProofs.Ownership.Divergence
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical.Owned.Exact
open ViveProofs.Divergence (Configuration Advances Segment Diverges)
variable {g : Checked} {ctx : Session g σ} {prog : Lexical.Owned.Exact.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}


private theorem busy {a : Paths.Location σ} (fetch : a.proc.code[a.pc]? = some (.step (.call name ty args ws) y z))
    (prep : prepareCall a.slots args ws = .ok (some (xs,parents)))
    (runs : Busy g policy oracle name xs a.mem a.host) (ks : List Machine.Continuation) :
    Diverges g policy oracle (config a ks) := by
  obtain ⟨q,found,local_,inf⟩ := runs
  have tail := inf.under (saved a args parents y z) ks
  apply Segment.infinite _ tail
  refine .cons ?_ .nil
  exact .ordinary (Marked.stepCall fetch prep found local_)

private theorem waiting (family : Family prog g) (live : Paths.Active prog ctx a)
    (out : Paths.Outside prog (Busy g ctx.policy ctx.oracle) (a.expose prog)) (ks : List Machine.Continuation) :
    Diverges g ctx.policy ctx.oracle (config a ks) := by
  obtain ⟨_,_,query,_,forever⟩ := out
  obtain ⟨pc,slots,path,at_⟩ := (live.next_iff family).mp query
  cases at_ with
  | call fetch prep _ =>
    exact (approach path ks).infinite (busy (a := a.advance pc slots) fetch prep forever ks)

theorem forward (family : Family prog g) (ready : Paths.Active prog ctx a)
    (run : Forever prog ctx (a.expose prog)) (ks : List Machine.Continuation) :
    Diverges g ctx.policy ctx.oracle (config a ks) := by
  let live := fun c => Diverges g ctx.policy ctx.oracle c ∨
    ∃ x stack, config x stack = c ∧ Paths.Active prog ctx x ∧ Forever prog ctx (x.expose prog)
  have next {c} (known : Diverges g ctx.policy ctx.oracle c) : ∃ b, Advances g ctx.policy ctx.oracle c b ∧ live b := by
    obtain ⟨t,go,later⟩ := known.tail
    exact ⟨t,Advances.one go,.inl later⟩
  apply Diverges.blocks (live := live) (.inr ⟨a,ks,rfl,ready,run⟩)
  rintro c (div | ⟨x,stack,rfl,active,source⟩)
  · exact next div
  rcases Paths.Diverges.more source with (search | outside) | ⟨_,_,go,more⟩
  · obtain ⟨_,query⟩ := active.progress family
    exact (Paths.not_searching query search).elim
  · exact next (waiting family active outside stack)
  · obtain ⟨b,actual,rfl⟩ := Paths.forward family active go
    obtain ⟨tail,moves⟩ := step actual stack
    exact ⟨config b tail,moves,.inr ⟨b,tail,rfl,actual.active family active,more⟩⟩

end ViveProofs.Ownership.Divergence
