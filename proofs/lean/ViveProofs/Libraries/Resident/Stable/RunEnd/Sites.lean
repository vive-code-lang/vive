-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.RunEnd.Code

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace RunEnd

/-- The two scans have the same body with opposite branches on code 2. -/
structure Sites (q : CheckedProc) (cmp : String) (back : Bool) (a z : Nat) : Prop where
  inc_ : q.code[a]? = some (.step (.bin .add 7 (.reg 7) (.lit 1)) (a+1) (a+1))
  test : q.code[a+1]? = some (.step (.cmp .lt (.reg 7) (.reg 3)) (a+2) z)
  prev : q.code[a+2]? = some (.step (.bin .sub 8 (.reg 7) (.lit 1)) (a+3) (a+3))
  call : q.code[a+3]? = some (.step (.call cmp [] [0,1,8,7,6] []) (a+4) 31)
  select_ : q.code[a+4]? = some (.step (.cmp .eq (.reg 6) (.lit 2))
    (if back then a+5 else z) (if back then z else a+5))
  clear : q.code[a+5]? = some (.step (.drop 6) (a+6) (a+6))
  branch : q.code[a+6]? = some (.jump a)
  cut : q.code[z]? = some (.step (.set 4 (.reg 7)) (z+1) (z+1))
  flag : q.code[z+1]? = some (.step (.set 5 (.lit (bit back))) (z+2) (z+2))
  ret_ : q.code[z+2]? = some (.ret true)

theorem Layout.sites (g : Layout p q) (back : Bool) : Sites q g.cmp.name back (advance back) (finish back) := by
  have b := g.body
  cases back
  · exact ⟨b.site 7,b.site 8,b.site 9,b.site 10,b.site 11,b.site 12,b.site 13,b.site 22,b.site 23,b.site 24⟩
  · exact ⟨b.site 15,b.site 16,b.site 17,b.site 18,b.site 19,b.site 20,b.site 21,b.site 25,b.site 26,b.site 27⟩

theorem Sites.choose (s : Sites q name back a z) (read : readArg (packed 11 t) (.reg 6) = .ok r)
    (yes : follows back r → PC p pol q (a+5) m t P) (no : ¬follows back r → PC p pol q z m t P) :
    PC p pol q (a+4) m t P := by
  cases back with
  | true => exact At.eq s.select_ r read yes no
  | false => exact At.eq s.select_ r read (fun eq => no fun h => h eq) yes

variable {w : Window}

theorem publish (g : Layout p q) (run_ : Span w lo hi k back) (tmp : Option Value) (s : Bank) :
    PC p pol q (finish back) m ((state w lo hi k s).set 6 tmp) (result w lo hi m) := by
  have sites := g.sites back
  refine At.write sites.cut 4 k.toUInt64 rfl ?_
  refine At.write sites.flag 5 (bit back) rfl ?_
  exact At.finish sites.ret_ (args w lo hi (some (k,back))) rfl ⟨some (k,back),rfl,rfl,rfl,run_⟩

theorem deny (g : Layout p q) (refused : w.mayRefuse) (prefix_ : Prefix (args w lo hi none) (packed 11 s)) :
    PC p pol q 31 m s (result w lo hi m) :=
  At.finish (g.body.site 31) _ prefix_ ⟨none,rfl,rfl,rfl,refused⟩

end RunEnd

end ViveProofs.Libraries.Resident.Stable
