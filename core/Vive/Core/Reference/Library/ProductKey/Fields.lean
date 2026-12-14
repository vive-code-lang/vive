-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ProductKey.Domain

namespace Vive.Core.Reference.Library.ProductKey

structure Fields where
  Key : Type
  [dec : DecidableEq Key]
  [inh : Inhabited Key]
  columns : List (Field Key)
  zero : words columns default = 0
  stream : Key → List UInt64
  folded : ∀ k s, hash columns k s = (stream k).foldl Digest.update s
  unique : ∀ a b u v, stream a ++ u = stream b ++ v ↔ matchAll columns a b ∧ u=v

attribute [instance] Fields.inh Fields.dec

namespace Fields

private theorem hashMap (fs : List (Field Y)) (f : X → Y) (x : X) (s) :
    hash (fs.map (·.map f)) x s=hash fs (f x) s := by
  unfold hash; rw [List.foldl_map];rfl

private theorem matchMap (fs : List (Field Y)) (f : X → Y) (x y : X) :
    matchAll (fs.map (·.map f)) x y=matchAll fs (f x) (f y) := by
  unfold matchAll;rw [List.all_map];rfl

private theorem wordsMap (fs : List (Field Y)) (f : X → Y) (x : X) :
    words (fs.map (·.map f)) x=words fs (f x) := by
  unfold words;rw [List.map_map];rfl

def empty : Fields where
  Key := Unit
  columns := []
  stream _ := []
  zero := rfl
  folded _ _ := rfl
  unique _ _ _ _ := by simp [matchAll]

def cons (head : Domain) (tail : Fields) : Fields where
  Key := head.Key × tail.Key
  columns := ⟨head.Key,Prod.fst⟩ :: tail.columns.map (·.map Prod.snd)
  stream k := head.stream k.1 ++ tail.stream k.2
  zero := by
    change ContentKey.units (default : head.Key) +
      words (tail.columns.map (·.map Prod.snd)) (default : head.Key × tail.Key) = 0
    rw [wordsMap,head.zero]
    exact Nat.zero_add _ |>.trans tail.zero
  folded k s := by
    change hash (tail.columns.map (·.map Prod.snd)) k (ContentKey.fold k.1 s) = _
    rw [hashMap,tail.folded,head.folded,List.foldl_append]
  unique a b u v := by
    change _ ↔ (ContentKey.same a.1 b.1 && matchAll (tail.columns.map (·.map Prod.snd)) a b)=true ∧ _
    rw [List.append_assoc,List.append_assoc,head.unique,tail.unique,matchMap,Bool.and_eq_true,and_assoc]

theorem agreement (r : Fields) (a b : r.Key) : r.stream a = r.stream b ↔ matchAll r.columns a b := by
  simpa using r.unique a b [] []

instance model (r : Fields) : ContentKey r.Key where
  stored x := .record (r.columns.map (·.stored x))
  units := words r.columns
  contents := r.stream
  fold := hash r.columns
  agree h _ := by rw [r.folded,r.folded,h]

def layout (r : Fields) : Layout r.Key where
  fields := r.columns
  stored _ := rfl
  units _ := rfl
  fold _ _ := rfl
  same x y := by
    change decide (r.stream x=r.stream y) = _
    simp [r.agreement]

end Fields
end Vive.Core.Reference.Library.ProductKey
