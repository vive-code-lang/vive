-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Grow.Slots

namespace ViveProofs.Libraries.BTree.Insert.Grow

open Pages
variable {v : Arena}

def empty := (Row.one Part.gap).part 20
def firstPage : Supply := ⟨40,0,[]⟩

theorem seed (root : v.root=20) (top : v.topNode=40) (free : v.freeNode=0) (none_ : v.n=0)
    (reserve : 20*(v.cells.size/4+3) ≤ v.nodes.size) (zero : v.nodes.map 20=0) (marker : v.nodes.map 30=0) :
    Stock v empty 0 firstPage := by
  have address : Extent v.nodes 20 := ⟨by decide,by decide,by omega⟩
  have block : Block v.nodes 20 0 (.one Part.gap) :=
    ⟨⟨address,by decide,zero,fun _ => marker⟩,Read.one (by omega),Family.one ⟨.gap,by omega⟩⟩
  have pool_ : Pool v.nodes [20] firstPage :=
    ⟨v.words,by change 40 ≤ v.nodes.size;omega,rfl,by
      intro i mem
      have eq : i=20 := by simpa [firstPage] using mem
      subst i
      exact ⟨address,by decide⟩,by decide,.nil⟩
  have placed : Placed v empty 0 :=
    ⟨⟨block.live,by omega,by decide⟩,root.symm,none_.symm,⟨by change 0 ≤ v.n;omega,by simp [empty,Row.part,Row.slots,Part.gap]⟩⟩
  exact ⟨placed,pool_,reserve,top,free⟩

def rooted (v : Arena) := {v with root:=20,topNode:=40}

theorem start (b : Blank v) (ok : possible v) : Stock (rooted (entries v ok)) empty 0 firstPage :=
  seed rfl rfl b.free b.length (total ok) ((same _ _ _).trans b.count) ((same _ _ _).trans b.marker)

def install (v : Arena) := if v.root=0 then rooted v else v

theorem installed (ok : possible v) (good : Available v) :
    ∃ t h s, Stock (install (entries v ok)) t h s := by
  rcases good.index with no | ⟨t,h,s,yes⟩
  · have fresh : (entries v ok).root=0 := no.root
    rw [install,if_pos fresh]
    exact ⟨_,_,_,start no ok⟩
  have live : (entries v ok).root≠0 := by
    change v.root≠0
    rw [←yes.addr]
    exact Nat.ne_of_gt (yes.root.live.addr (by omega)).1.positive
  rw [install,if_neg live]
  exact ⟨t,h,s,entryStock yes ok⟩

theorem installedSlots (good : SlotsReady v holes) : SlotsReady (install v) holes := by
  unfold install
  split
  · exact ⟨good.links,good.capacity,good.count,good.used,good.unique,good.empty,good.free,good.chain⟩
  exact good

theorem installedStore (v : Arena) : (install v).toStore=v.toStore := by unfold install;split <;>rfl

end ViveProofs.Libraries.BTree.Insert.Grow
