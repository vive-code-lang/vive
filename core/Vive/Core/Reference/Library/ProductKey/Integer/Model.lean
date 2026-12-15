-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ProductKey.Model

namespace Vive.Core.Reference.Library.ProductKey

structure Integer (d : IntDomain) where
  raw : UInt64
  deriving DecidableEq, Inhabited

namespace Integer
variable {d : IntDomain} (x : Integer d)

def stored := integerValue d x.raw
def carrier := if d == .octet then x.raw.toUInt8.toUInt64 else x.raw
def logical := d.rep.decode x.carrier
def bits := intWord x.logical

instance : ContentKey (Integer d) where
  stored := stored
  units _ := 0
  contents x := [x.bits]
  fold x s := Digest.update s x.bits
  agree h _ := by rw [(List.cons.inj h).1]

private theorem decoded (r : IntRep) (n : UInt64) : r.decode (intWord (r.decode n)) = r.decode n := by
  obtain ⟨sign,width⟩ := r
  cases sign <;> cases width <;>
    simp [intWord,IntRep.decode,IntRep.lower,IntRep.bits,IR.WordWidth.bits,IntegerBounds.lower] <;> omega

theorem agreement (y : Integer d) : ContentKey.same x y ↔ x.logical = y.logical := by
  change decide ([x.bits]=[y.bits])=true ↔ _
  simp only [decide_eq_true_eq,List.cons.injEq,and_true]
  constructor
  · intro h
    simpa only [bits,logical,decoded] using congrArg d.rep.decode h
  · exact congrArg intWord

theorem read (v : liveAt t i = .ok x.stored) : readInteger t (.reg i) = .ok x.carrier := by
  by_cases octet : d == .octet <;>
    simp [readInteger,v,stored,integerValue,carrier,octet,bind,Except.bind,pure,Except.pure]

end Integer
end Vive.Core.Reference.Library.ProductKey
