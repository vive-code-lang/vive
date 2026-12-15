-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Set.Replace

namespace ViveProofs.Libraries.BTree.Insert.Set.Replace

open Vive.Core Reference Library IndexedSort
open Entry.Ticket.Exchange (updated)
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena}

theorem worker (g : Layout p q v.projection) (x : Entry.Needle v) (state : Available v) :
    Produces p pol (Machine.frame q (input v x.needle)) m (Result x pol m) := by
  obtain ⟨_,_,_,mem,ran,result,keep⟩ := Vacant.exchange (x:=x) (pol:=pol) (m:=m) g.search state
  subst mem
  let s := (Bank.empty.set 0 (some (value v))).set 1 (some x.needle)
  refine Produces.start g.body (n:=8) (s:=s) ?_ rfl
  refine Records.unpack (g.body.site 0) [v.object] rfl ?_
  cases result with
  | @hit i yes =>
    let u := updated x yes
    let key := v.key i
    have ready : Available u := state.replace ((x.exact_ i).mp yes).1 _ _
    let found := fun b : Bank => ((b.set 7 (some u.object)).set 1 none).set 3 (some key)
    refine At.call g.lookup (g.body.site 1) found ran rfl (restore_three rfl) ?_
    refine Records.inject (g.body.site 2) [key] rfl ?_
    let after := (Bank.empty.set 7 (some u.object)).set 2 (some (displaced (some key)))
    refine At.advance (g.body.site 3) (t:=after) (ok:=true) (after:=m) rfl ?_
    refine Records.pack (g.body.site 4) [u.object] rfl ?_
    exact At.finish (g.body.site 5) (output u (some key)) rfl (.replaced yes ready)
  | @miss a i ticket =>
    let open_ := fun b : Bank => ((b.set 7 none).set 1 none).set 4 (some (Entry.Ticket.vacant x a i))
    refine At.call g.lookup (g.body.site 1) open_ ran rfl (restore_three rfl) ?_
    refine At.set (g.body.site 6) 0 rfl ?_
    obtain ⟨_,ok,_,after,put,u,rfl,done⟩ := Vacant.worker (m:=m) (pol:=pol) g.add ticket (.word 0)
    cases ok with
    | true =>
      let insert := fun b : Bank => ((b.set 4 none).set 6 none).set 7 (some u.object)
      refine At.call g.put (g.body.site 7) insert put rfl (restore_three rfl) ?_
      refine Records.inject (g.body.site 8) [] rfl ?_
      refine Records.pack (g.body.site 9) [u.object] rfl ?_
      exact At.finish (g.body.site 10) (output u none) rfl (.added done)
    | false =>
      obtain ⟨y,eq,_,_⟩ := Vacant.replay ticket done
      obtain ⟨_,close⟩ := Entry.Ticket.Vacant.worker (p:=p) (pol:=pol) (m:=after) g.close y 0 i
      simp only [Entry.Ticket.Vacant.args,Entry.Ticket.Vacant.result,Entry.Ticket.vacant,eq] at close
      refine At.call g.put (g.body.site 7) (·.set 4 (some (Vacant.reset u i x.needle))) put rfl (restore_set rfl) ?_
      let recover := fun b : Bank => ((b.set 4 none).set 7 (some u.object)).set 1 (some x.needle)
      refine At.call g.finish (g.body.site 11) recover close rfl (restore_three rfl) ?_
      refine Records.pack (g.body.site 12) [u.object] rfl ?_
      exact At.finish (g.body.site 13) (input u x.needle) rfl (.denied done)

end ViveProofs.Libraries.BTree.Insert.Set.Replace
