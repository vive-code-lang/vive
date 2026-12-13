-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Blocks

/-! A live label belongs to the parsed function. Every explicit
    continuation names another live label, including both return
    edges of a nested call. -/
namespace Vive.C.Views

def Block.targets : Block → List String
  | .seeking p => [p.direct]
  | .spanCopy p => [p.fallback]
  | .prefixScan p => [p.fallback]
  | .lanes p => [p.fallback]
  | .scan p => [p.testLabel,p.direct,p.edges.less,p.edges.equal,p.edges.greater]
  | .copying p => [p.fallback,p.exit]
  | .mapping p => [p.fallback,p.exit,p.binding.site.no]
  | .rectangle p => p.fallback :: p.exit :: p.body.flatMap Affine.Action.targets
  | .affine p => p.fallback :: p.exit :: p.body.flatMap Affine.Action.targets
  | .fill p => [p.fallback,p.exit]
  | .tiled s => [s.loop.head,s.loop.gate.no]
  | .counted t => [t.head,t.gate.no]
  | .calculation d => d.targets
  | .product p => [p.finish]
  | .memmove p => [p.project.fallback,p.direct]
  | .relocate p => [p.fallback,p.body]
  | .mark p => [p.target]
  | .opening o => [o.gate.yes,o.gate.no]
  | .increment i => [i.target]
  | .preheader p => [p.yes,p.no]
  | .capacity c => [c.trip.yes,c.trip.no]
  | .bounded b => [b.edges.yes,b.edges.no]
  | .gate t => [t.yes,t.no]
  | .jump l | .assign _ _ l | .equal _ _ _ l => [l]
  | .branch _ y n | .window _ y n => [y,n]
  | .borrow _ _ l => [l]
  | .byte _ t => t.success :: t.failure.toList
  | .packed t => t.success :: (t.refusal.map Prod.snd).toList
  | .call s => [s.yes,s.no,s.refusal]
  | .ret _ => []

def linked (w : Worker) :=
  (w.fetch w.entry).isSome ∧ ∀ block ∈ w.blocks, ∀ label ∈ block.2.targets, (w.fetch label).isSome

instance : Decidable (linked w) := by unfold linked; infer_instance

end Vive.C.Views
