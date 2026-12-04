-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.Execution

namespace Vive.C.Storage
namespace Observations

def Reading (r : Trace) := r.library = false ∧ ∀ a ∈ r.history, a.write = false

theorem empty : Reading {} := by simp [Reading]

theorem joined (h : Reading x) (k : Reading y) : Reading (x.join y) := by
  refine ⟨by simp [Trace.join,h.1,k.1],?_⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (h.2 a) (k.2 a)

theorem concurrent (h : Reading x) (k : Reading y) : x.allows y := by
  simp [Trace.allows,h.1,k.1]
  intro a ha b hb
  simp [Access.together,h.2 a ha,k.2 b hb]

/-- An expression beginning at an ordinary sequence point returns
    a value and only reads the store. -/
def Read (x : Code α β) (w : α) (v : β) := ∃ r, x (w,{}) = some (v,w,r) ∧ Reading r

theorem bind {m : Code α β} (go : m (w,t) = some (v,s,r))
    {g : β → Code α γ} (rest : g v (s,r) = some z) : (m >>= g) (w,t) = some z :=
  Option.bind_eq_some.mpr ⟨_,go,rest⟩

theorem lift {o : Option β} (h : o = some v) : (liftM o : Code α β) (w,t) = some (v,w,t) := by cases h; rfl

theorem together (x : Read c w v) (y : Read d w u) : Read (unsequenced c d) w (v,u) := by
  obtain ⟨r,hr,h⟩ := x
  obtain ⟨t,ht,k⟩ := y
  refine ⟨Trace.join {} (r.join t),?_,joined empty (joined h k)⟩
  simp [unsequenced,hr,ht,guard,concurrent h k]

theorem thenPure {c : Code α β} {g : β → Code α γ} (x : Read c w v) (y : ∀ t,g v (w,t) = some (z,w,t)) : Read (c >>= g) w z := by
  obtain ⟨r,hr,h⟩ := x
  exact ⟨r,bind hr (y r),h⟩

def ValueAt (ctx : Context α) (w : α) (t : Term) (v : Value) := Read (ctx.val (evaluate ctx t)) w v

theorem rvalue (h : Read (evaluate ctx t) w (.rvalue v)) : ValueAt ctx w t v := by
  exact thenPure h fun _ => rfl

theorem literal (n : Scalar.Number) : ValueAt ctx w (.literal n) (.number n) := by
  apply rvalue
  refine ⟨{},?_,empty⟩
  simp only [evaluate]
  rfl

theorem expression (left : ValueAt ctx w a x) (right : ValueAt ctx w b y)
    (h : binary ctx.types op x y = some val) : ValueAt ctx w (.binary op a b) val := by
  apply rvalue
  simp only [evaluate]
  apply thenPure (together left right)
  intro t
  apply bind (lift h)
  rfl

theorem negate (x : ValueAt ctx w a v) (h : v.truth = some b) :
    ValueAt ctx w (.unary .logicalNot a) (.bool !b) := by
  apply rvalue
  simp only [evaluate]
  apply thenPure x
  intro t
  have go : (do return Value.bool !(← v.truth)) = some (.bool !b) := by simp [h]
  cases v <;> apply bind (lift go) <;> rfl

theorem assign {ctx : Context α} (left : Read (Code.place (evaluate ctx dst)) w l)
    (right : ValueAt ctx w src v) (range_ : l.access ctx.types true = some addr)
    (put_ : ctx.store w l v = some out) :
    ((Action.assign dst src).run ctx).runOne w = some (none,out) := by
  obtain ⟨t,go,h⟩ := together left right
  have allowed : ∀ a ∈ t.history, a.write = false ∨ addr.together a := fun a ha => .inl (h.2 a ha)
  have saved : ctx.write l v true (w,t) = some ((),out,{t with history := addr::t.history}) := by
    simp [Context.write,range_,guard,put_]
    rw [if_pos allowed]; rfl
  have step : (Action.assign dst src).run ctx (w,{}) = some (none,out,{t with history := addr::t.history}) := by
    apply bind go
    apply bind saved
    rfl
  simp [Code.runOne,step]

theorem branch {ctx : Context α} (r : ValueAt ctx w src v) (test : v.truth = some b) :
    ((Action.branch src label).run ctx).runOne w = some (if b then some label else none,w) := by
  obtain ⟨t,go,h⟩ := r
  have step : (Action.branch src label).run ctx (w,{}) = some (if b then some label else none,w,t) := by
    apply bind go
    apply bind (lift test)
    rfl
  simp [Code.runOne,step]
end Observations

end Vive.C.Storage
