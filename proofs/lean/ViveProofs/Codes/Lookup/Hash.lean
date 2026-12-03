-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Loads

namespace ViveProofs.Codes.Lookup

open Vive.Core Reference

variable (k : Kernel p q) (a : Input)

abbrev Input.key (a : Input) (mask : UInt64) := hash mask a.data

def Locals.sized (s : Locals) (a : Input) := s.put 2 a.n

def Locals.keyed (s : Locals) (a : Input) (mask : UInt64) := (s.sized a).put 3 (a.key mask)

theorem Kernel.hash (nonempty : 0 < a.len)
    (next : ∀ r : Locals, Ends k a 15 (r.keyed a k.mask) result)
    (s : Locals) : Ends k a 3 (s.sized a) result := by
  let base := a.n * 257
  let x := a.data[0]!.toUInt64 * 131
  let y := a.data[a.len/2]!.toUInt64 * 17
  let z := a.data[a.len-1]!.toUInt64
  have key : (base + x + y + z) &&& k.mask = a.key k.mask := by
    simp [Input.key,Input.data,Lookup.hash,base,x,y,z]
  refine k.write (k.form.site 3) 11 base rfl ?_
  refine k.byte (k.form.site 4) 0 rfl nonempty (fun _ => rfl) ?_
  refine k.write (k.form.site 5) 13 x rfl ?_
  refine k.write (k.form.site 6) 14 (base+x) rfl ?_
  refine k.write (k.form.site 7) 16 (a.len/2).toUInt64 ?_ ?_
  · rw [←half a.sized]
    rfl
  refine k.byte (k.form.site 8) (a.len/2) rfl (by omega) (fun _ => rfl) ?_
  refine k.write (k.form.site 9) 17 y rfl ?_
  refine k.write (k.form.site 10) 18 (base+x+y) rfl ?_
  refine k.write (k.form.site 11) 20 (a.len-1).toUInt64 ?_ ?_
  · rw [←Library.word_sub (by omega : 1 ≤ a.len)]
    rfl
  refine k.byte (k.form.site 12) (a.len-1) rfl (by omega) (fun _ => rfl) ?_
  refine k.write (k.form.site 13) 21 (base+x+y+z) rfl ?_
  refine k.write (k.form.site 14) 3 (a.key k.mask) ?_ ?_
  · rw [←key]
    rfl
  exact k.rebase next rfl

end ViveProofs.Codes.Lookup
