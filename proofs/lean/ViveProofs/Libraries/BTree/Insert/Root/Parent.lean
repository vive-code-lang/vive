-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Index
import ViveProofs.Libraries.BTree.Pages.New

namespace ViveProofs.Libraries.BTree.Insert

open Pages
open Resident.Stable (Indices)
variable {w : Indices} {t : Part}

def raisedRoot (w : Indices) (a root : Nat) := (New.blank w a).write (a+10) root

theorem parent (tree : Root w t h) (full_ : w.map t.addr=9) (p : Pool w (a::t.pages) s) :
    let v := raisedRoot w a t.addr
    v.map t.addr=9 ∧ Block v a (h+1) (.one t) ∧ Expansion w v [] t.pages (a::t.pages) s := by
  obtain ⟨kid,inside⟩ := tree.live.addr (by omega)
  let u := New.blank w a
  let v := raisedRoot w a t.addr
  obtain ⟨begin_,zero,_⟩ := New.reset p.address
  have write : Changed u v [a] := .write (p.address.moved begin_.toSame) (by simp) (by omega) (by omega)
  have edit := begin_.trans write
  have keep : Clear t.pages [a] := by
    intro i mem yes
    have : i=a := by simpa using yes
    subst i
    exact p.fresh mem
  have nine : v.map t.addr=9 := (edit.kept _ kid (keep _ inside) _ (by omega) (by omega)).trans full_
  have ready : Ready v (h+1) t := ⟨tree.live.moved edit keep,fun _ => by omega⟩
  have := p.width
  have := kid.size
  have room : a+20 ≤ u.size := (p.address.moved begin_.toSame).size
  have edge : v.map (a+10)=t.addr := u.at_write (by omega) (by omega)
  have head : Header v a (h+1) 0 :=
    ⟨p.address.moved edit.toSame,by omega,(u.kept (by omega)).trans zero,by omega⟩
  exact ⟨nine,⟨head,Read.one (fun _ => edge),Family.one ready⟩,
    Expansion.addPage p (.refl _) (edit.enlarge (by simp))⟩

end ViveProofs.Libraries.BTree.Insert
