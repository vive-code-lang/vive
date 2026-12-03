-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Paint.Opening
import ViveProofs.Renderer.Views.Paint.Trace

/-! # Contiguous byte fills in generated C

    The parser identifies the guarded library call and its final
    counter update. `permission` determines the chosen branch from
    the initial operands. `helper` links the unit span to the parsed
    runtime header. `fill` specifies the resulting shared heap at
    every location and the exact publication to the counter slot. -/
namespace ViveProofs.Renderer.Views.Paint
open Vive C.Views C.Views.Paint
open C.Views.Counted (operand constant bump)

theorem fill (space : Room j) (data : j.target.data = some base) (written : (j:Job).publish vars slots = some final)
    (valid : ∀ i < j.count.toNat, (base.plus (j.start.toNat+i)).live m) :
    ∃ out, Cursor.run vars slots (4*j.count.toNat+1) (.more j.begin m) = some (.done j.plan.exit final out) ∧
      ∀ q, q.load? out = if interval base j.start.toNat j.count.toNat q then some j.color.toUInt8 else q.load? m := by
  obtain ⟨out,e,pointwise⟩ := memset data space valid
  exact ⟨out,by simp [complete space,e,written],pointwise⟩

end ViveProofs.Renderer.Views.Paint
