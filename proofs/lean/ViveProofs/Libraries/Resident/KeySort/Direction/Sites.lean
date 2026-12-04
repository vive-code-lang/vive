-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Direction.Code

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Direction

open Stable.RunEnd (follows)

structure Sites (q : CheckedProc) (cmp : String) (back : Bool) (a : Nat) : Prop where
  test : q.code[a]? = some (.step (.cmp .lt (.reg 4) (.reg 2)) (a+1) (endPC (orient back)))
  prior : q.code[a+1]? = some (.step (.bin .sub 5 (.reg 4) (.lit 1)) (a+2) (a+2))
  call : q.code[a+2]? = some (.step (.call cmp [] [0,5,4,3] []) (a+3) 26)
  choose : q.code[a+3]? = some (.step (.cmp .eq (.reg 3) (.lit 2))
    (if back then a+4 else 24) (if back then 24 else a+4))
  inc_ : q.code[a+4]? = some (.step (.bin .add 4 (.reg 4) (.lit 1)) (a+5) (a+5))
  jump_ : q.code[a+5]? = some (.jump a)

theorem Layout.sites (g : Layout p q projection) (b : Bool) : Sites q g.cmp.name b (first b) := by
  have h := g.body
  cases b
  · exact ⟨h.site 8,h.site 9,h.site 10,h.site 11,h.site 12,h.site 13⟩
  · exact ⟨h.site 14,h.site 15,h.site 16,h.site 17,h.site 18,h.site 19⟩

theorem Sites.split (s : Sites q name back a) (read : readArg (packed 8 t) (.reg 3) = .ok r)
    (yes : follows back r → PC p pol q (a+4) m t P) (no : ¬follows back r → PC p pol q 24 m t P) :
    PC p pol q (a+3) m t P := by
  cases back with
  | true => exact At.eq s.choose r read yes no
  | false => exact At.eq s.choose r read (fun eq => no fun h => h eq) yes

theorem finish {v : Rows} (g : Layout p q v.plan) {c : Class} (answer : Matches v c) (s : Bank) :
    PC p pol q (endPC c) m (base v s) (result v m) := by
  have write : q.code[endPC c]? = some (.step (.set 1 (.lit c.word)) (endPC c+1) (endPC c+1)) := by
    cases c
    · exact g.body.site 20
    · exact g.body.site 22
    · exact g.body.site 24
  have ret_ : q.code[endPC c+1]? = some (.ret true) := by
    cases c
    · exact g.body.site 21
    · exact g.body.site 23
    · exact g.body.site 25
  refine At.write write 1 c.word rfl ?_
  exact At.finish ret_ (args v (some c)) rfl ⟨c,rfl,rfl,rfl,answer⟩

end Direction

end ViveProofs.Libraries.Resident.KeySort
