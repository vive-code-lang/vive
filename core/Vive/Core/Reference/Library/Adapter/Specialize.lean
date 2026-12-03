-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Reader

/-! Specialize a reader’s facts to a family of inputs built from another request. -/
namespace Vive.Core.Reference.Library.Adapter

def Reader.specialize {e : World I W V} (r : Reader e p) (f : J → I) : Reader (e ∘ f) p where
  trips := r.trips
  compare op a b := (r.compare op a b).map fun c => ⟨c.val,fun x => c.property (f x)⟩
  calculate op a b := (r.calculate op a b).map fun c => ⟨c.val,fun x => c.property (f x)⟩
  primitive op s m := (r.primitive op s m).map fun c => ⟨c.ok,c.out,c.final,fun x => c.sound (f x)⟩
  worker q s m := (r.worker q s m).map fun c => ⟨c.ok,c.out,c.final,c.cost,c.guardOnly,
    fun x => c.returns (f x),fun h x => c.preflight h (f x)⟩
  window? s args ws := (r.window? s args ws).map fun b => ⟨b.passed,b.resumed,b.parents ∘ f,
    fun x => b.prepare (f x),fun x => b.resume (f x)⟩

end Vive.Core.Reference.Library.Adapter
