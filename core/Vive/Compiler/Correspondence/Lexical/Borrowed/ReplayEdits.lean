-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Writes
import Vive.Compiler.Correspondence.Regions.Interpretation

/-! A frame property records the ordered edits of one completed
    action. It can replay its behavior on any memory agreeing on
    the readable area. Consecutive replies compose their edit lists. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Borrowed.Writes

def Replays (reads writes : Area) (action : Memory → Memory → Prop) (before final : Memory) :=
  ∃ xs, confined writes xs ∧ replay xs before = final ∧
    ∀ m, agree reads before m → action m (replay xs m)

namespace Replays

theorem none (h : ∀ m, action m m) : Replays reads writes action m m :=
  ⟨[],by simp [confined],rfl,fun m _ => h m⟩

theorem map (r : Replays reads writes a m s) (f : ∀ m s, a m s → b m s) : Replays reads writes b m s := by
  obtain ⟨xs,auth,e,h⟩ := r
  exact ⟨xs,auth,e,fun t same => f _ _ (h t same)⟩

theorem widen (r : Replays reads writes a m s) (left : inside reads x) (right : inside writes y) : Replays x y a m s := by
  obtain ⟨ws,auth,e,h⟩ := r
  exact ⟨ws,fun w hw => right _ _ (auth w hw),e,fun t eq => h t (fun i j b => eq i j (left _ _ b))⟩

theorem append (a : Replays reads writes x m s) (b : Replays reads writes y s t)
    (both : ∀ m s t, x m s → y s t → z m t) : Replays reads writes z m t := by
  obtain ⟨xs,wx,rfl,left⟩ := a
  obtain ⟨ys,wy,rfl,right⟩ := b
  refine ⟨xs++ys,List.forall_mem_append.mpr ⟨wx,wy⟩,replay_append,?_⟩
  intro k eq
  rw [replay_append]
  exact both _ _ _ (left k eq) (right _ (same eq xs))

theorem trail {action : Region.Meaning α Memory} (path : Region.Trace action m log final)
    (safe : ∀ x m s, action x m s → Replays reads writes (action x) m s) :
    Replays reads writes (fun m s => Region.Trace action m log s) m final := by
  induction path with
  | nil => exact none (fun _ => .nil)
  | cons h _ ih => exact (safe _ _ _ h).append ih (fun _ _ _ a b => .cons a b)

theorem unchanged (r : Replays reads writes a m s) (outside : ¬ writes region i) : byte s region i = byte m region i := by
  obtain ⟨xs,auth,rfl,_⟩ := r
  exact other auth outside

theorem readOnly (r : Replays reads writes a m s) (empty : ∀ b i, ¬writes b i) : m = s := by
  obtain ⟨_|⟨x,xs⟩,auth,rfl,_⟩ := r
  · rfl
  · exact (empty x.region x.position (auth x (List.mem_cons_self ..))).elim

end Replays
end Borrowed.Writes

end Vive.Compiler.Correspondence.Lexical
