-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Reading

namespace Vive.Core.Native.ObjectC
open Reference Reference.ObjectCodec
open C.Objects (Inputs View)
open ScalarC (Homes)
variable {h : Homes} {env : Inputs Value} {slots : Slots} {m : Memory}
variable {v : View} {s : ObjectShape} {i : UInt64}

theorem push (ok : Printable s) (live : Resident m v s.layout.size) (out : ¬i ≥ v.length)
    (input : Incoming env p s item) :
    C.Objects.write (α := Value) m.regions v i s.layout.size (block s).moves (fun _ => env.bytes p (stage s)) yes no =
      some (C.Objects.save m.regions yes v.region (writeObject s m.regions[v.region]! (address s (logical v) i.toNat) item)) := by
  have inside := outside out
  obtain ⟨buf,actual,width,value⟩ := input.materialized
  simp only [C.Objects.write,if_neg out,actual,live.region,live.position inside,bind,pure,Option.bind,
    store_exec ok.1 width (live.room inside) value]

theorem write (ok : Printable s) (live : Resident m v s.layout.size)
    (dst : readByteView slots a = .ok (logical v)) (idx : readArg slots arg = .ok i)
    (input : i < v.length → SourceAt env slots src p s) :
    Paired policy h yes no slots m (.write a arg src s)
      (C.Objects.write m.regions v i s.layout.size (block s).moves (fun _ => env.bytes p (stage s)) yes no) := by
  by_cases out : i ≥ v.length
  · refine ⟨_,_,?_,?_,.refused⟩
    · have bound : (logical v).length ≤ i.toNat := UInt64.le_iff_toNat_le.mp out
      simp [runOp,objectOp,dst,idx,bind,pure,Except.bind,Except.pure,bound]
    · simp [C.Objects.write,out]
  have inside := outside out
  have hit : i.toNat < (logical v).length := UInt64.lt_iff_toNat_lt.mp inside
  obtain ⟨x,source,incoming⟩ := input inside
  obtain ⟨buf,actual,width,item⟩ := incoming.materialized
  have value := item.forget 0
  have at_ := live.room inside
  let result := writeObject s m.regions[v.region]! (address s (logical v) i.toNat) x
  refine ⟨_,_,?_,?_,.store (region := v.region) (bytes := result)⟩
  · apply (writing ok.1 live.valid dst idx source value).mpr
    rw [Writing,if_pos (show i.toNat < (logical v).length ∧ (logical v).external from ⟨hit,rfl⟩)]
    exact ⟨result,pattern_write ok.1 value at_,rfl⟩
  · exact push ok live out incoming

end Vive.Core.Native.ObjectC
