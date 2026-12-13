-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.RunEnd.Code

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace RunEnd

theorem Layout.site (g : Layout p q) (back : Bool) (i : Nat) (small : i < 10 := by decide) :
    q.code[start back+i]? = (scanCode g.cmp.name back)[i]? := by
  have span : ((code g.cmp.name).drop (start back)).take 10 = scanCode g.cmp.name back := by
    cases back <;> rfl
  rw [g.body.site, ← List.getElem?_drop, ← span, List.getElem?_take, if_pos small]

theorem branch (site : q.code[pc]? = some (.step (.cmp .eq x (.lit 2))
      (if back then cont else stop) (if back then stop else cont)))
    (read : readArg (packed n t) x = .ok r)
    (yes : follows back r → At p pol q n cont m t P)
    (no : ¬follows back r → At p pol q n stop m t P) :
    At p pol q n pc m t P := by
  cases back with
  | true => exact At.eq site r read yes no
  | false => exact At.eq site r read (fun eq => no fun h => h eq) yes

variable {w : Window}

theorem publish (g : Layout p q) (run_ : Span w lo hi k back) (tmp : Option Value) (s : Bank) :
    PC p pol q (start back+7) m ((state w lo hi k s).set 6 tmp) (result w lo hi m) := by
  refine At.set (g.site back 7) k.toUInt64 rfl ?_
  refine At.set (g.site back 8) (bit back) rfl ?_
  exact At.finish (g.site back 9) (args w lo hi (some (k,back))) rfl ⟨some (k,back),rfl,rfl,rfl,run_⟩

theorem deny (g : Layout p q) (refused : w.mayRefuse) (prefix_ : Prefix (args w lo hi none) (packed 11 s)) :
    PC p pol q 29 m s (result w lo hi m) :=
  At.finish (g.body.site 29) _ prefix_ ⟨none,rfl,rfl,rfl,refused⟩

end RunEnd

end ViveProofs.Libraries.Resident.Stable
