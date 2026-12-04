-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.VisitProof
import Vive.Core.Reference.Library.Collection.Linked.RemoveProof

/-! A lazy extraction walk owns a processed prefix and its original
    suffix. A held visit lies between them. Keeping it can replace
    the resident value while taking it closes the vacancy. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Extract
structure Scan extends State where
  prior : List Node
  todo : List Node
  live : arena.Represents (prior++todo)
def Scan.whole (s : Scan) : Full := ⟨s.toState,s.prior++s.todo,s.live⟩
def focus (l r : List Node) := match r with
  | [] => Focus.off l | n::ns => Focus.on l.reverse n ns
@[simp] theorem items (l r) : (focus l r).items=l++r := by cases r <;> simp [focus,Focus.items]
@[simp] theorem node (l r) : (focus l r).node=r.head? := by cases r <;> rfl
@[simp] theorem current (l r) : (focus l r).handle=first r := by cases r <;> rfl
def Scan.cursor (s : Scan) : Cursor.Point := ⟨s.toState,focus s.prior s.todo,by rw [items]; exact s.live⟩
def Scan.value (s : Scan) := Value.record [point s.arena (first s.todo)]
def Scan.input (s : Scan) := s.cursor.input
def start (s : Full) : Scan := ⟨s.toState,[],s.items,s.represents⟩
def make (s : Full) := s.toState.call #[some s.arena.pack,none] true #[none,some (start s).value]
def close (s : Scan) := s.toState.call #[some s.value,none] true #[none,some s.arena.pack]
def inspect (s : Scan) := Visit.pull s.toState s.value s.todo.head? (visit s.arena)
theorem opening (s : Scan) : Visit.inspect true s.cursor=inspect s := by
  simp [Visit.inspect,Scan.cursor,Cursor.Point.value,Linked.cursor,inspect,Scan.value,point]

structure Held extends State where
  prior : List Node
  node : Node
  todo : List Node
  live : arena.Represents (prior++node::todo)
def acquire (s : Scan) (n : Node) (ns : List Node) (e : s.todo=n::ns) : Held :=
  ⟨s.toState,s.prior,n,ns,e ▸ s.live⟩
def Held.value (u : Held) := visit u.arena u.node
theorem Held.selected (u : Held) : u.arena.At (last u.prior) u.node (first u.todo) := Arena.position u.live.chain

theorem patch_eq (d : distinct (l++n::r)) (v : Value) :
    patched (l++n::r) n.id v=l++(n.set v)::r := by
  have away := (middle d).2
  simp only [ids,List.map_append,List.mem_append,not_or] at away
  unfold patched
  rw [List.map_append,List.map_cons]
  change patched l n.id v ++ patch n.id v n :: patched r n.id v = _
  rw [skip away.1,skip away.2,patch,if_pos rfl]
theorem Held.updated (u : Held) (v : Value) :
    (u.arena.fill u.node v).Represents (u.prior ++ u.node.set v::u.todo) := by
  rw [←patch_eq u.live.distinct]; exact preserved u.selected.item u.live v
def Held.kept (u : Held) (v : Value) : Scan :=
  ⟨{u.toState with arena:=u.arena.fill u.node v},u.prior++[u.node.set v],u.todo,by rw [←List.append_cons]; exact u.updated v⟩
def Held.dropped (u : Held) : Scan :=
  ⟨{u.toState with arena:=u.arena.release u.node},u.prior,u.todo,Arena.remove u.live⟩
def Held.retained (u : Held) (v : Value) : Cursor.Point :=
  ⟨(u.kept v).toState,focus u.prior (u.node.set v::u.todo),by rw [items]; exact u.updated v⟩
def Held.give (u : Held) (v : Value) : Visit.Keep :=
  ⟨⟨u.toState,u.node,u.selected.item,v⟩,u.selected.valid,by rw [u.selected.after]; rfl⟩
def keep (u : Held) (v : Value) := u.toState.call #[some u.value,some v,none] true #[none,none,some (u.kept v).value]
def remove (u : Held) := u.toState.call #[some u.value,none] true #[none,some u.dropped.value]
def resume (u : Held) (v : Value) := u.toState.call #[some u.value,some v,none] true #[none,none,some (u.retained v).value]
theorem give (u : Held) (v : Value) : Visit.keep (u.give v)=keep u v := by
  unfold Visit.keep Visit.extract
  rw [show (u.give v).arena.near (u.give v).node.id false=some (first u.todo) from u.selected.after]
  rfl
theorem stop (u : Held) (v : Value) : Visit.cursor (u.give v).toReturn=resume u v := rfl
end Extract
end Linked

end Vive.Core.Reference.Library.Collection
