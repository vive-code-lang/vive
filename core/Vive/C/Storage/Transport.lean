-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.Execution

namespace Vive.C.Storage
namespace Transport

/-- A successful expression over an abstract store transports its
    entire value, modified store and access trace to a concrete store. -/
def Lifts (f : α → β) (x : Code α γ) (y : Code β γ) : Prop :=
  ∀ {s past v w trace}, x (s,past) = some (v,w,trace) → y (f s,past) = some (v,f w,trace)

structure Model (f : α → β) (a : Context α) (b : Context β) : Prop where
  types : b.types = a.types
  variable_ : ∀ s n, b.variable_ (f s) n = a.variable_ s n
  load : ∀ {s l v}, a.load s l = some v → b.load (f s) l = some v
  store : ∀ {s l v w}, a.store s l v = some w → b.store (f s) l v = some (f w)
  invoke : ∀ {s n x args v w}, a.invoke s n x args = some (v,w) → b.invoke (f s) n x args = some (v,f w)

variable {f : α → β} {a : Context α} {b : Context β} (h : Model f a b)

theorem Lifts.runOne (l : Lifts f x y) (hit : x.runOne s = some (v,w)) : y.runOne (f s) = some (v,f w) := by
  obtain ⟨⟨i,t,r⟩,run,eqn⟩ := Option.bind_eq_some.mp hit
  cases eqn
  simp [Code.runOne, l run]

theorem constant (m : Option γ) : Lifts f (liftM m) (liftM m) := by
  cases m
  · intro s past v w trace hit; cases hit
  · intro s past v w trace hit; cases hit; rfl

theorem result (v : γ) : Lifts f (pure v) (pure v) := constant (some v)

theorem combine (x : Lifts f u v) (y : ∀ i, Lifts f (g i) (k i)) : Lifts f (u >>= g) (v >>= k) := by
  intro s t z w r hit
  obtain ⟨⟨i,m,p⟩,go,next⟩ := Option.bind_eq_some.mp hit
  exact Option.bind_eq_some.mpr ⟨(i,f m,p), x go, y i next⟩

theorem peek (m : α → Option γ) (n : β → Option γ) (same : ∀ s,n (f s) = m s) :
    Lifts f (do liftM (m (← get).1)) (do liftM (n (← get).1)) := by
  intro s t z w r hit
  change (liftM (n (f s)) : Code β γ) (f s,t) = _
  rw [same]
  exact constant _ hit

theorem concurrent (x : Lifts f u v) (y : Lifts f g k) : Lifts f (unsequenced u g) (unsequenced v k) := by
  intro s t z w r hit
  obtain ⟨⟨i,m,p⟩,go,next⟩ := Option.bind_eq_some.mp hit
  obtain ⟨⟨j,m',p'⟩,go',next⟩ := Option.bind_eq_some.mp next
  obtain ⟨_,allowed,eqn⟩ := Option.bind_eq_some.mp next
  cases eqn
  exact Option.bind_eq_some.mpr ⟨_,x go,Option.bind_eq_some.mpr ⟨_,y go',Option.bind_eq_some.mpr ⟨_,allowed,rfl⟩⟩⟩

theorem place (x : Lifts f u v) : Lifts f (Code.place u) (Code.place v) := combine x fun _ => constant _

theorem reading (h : Model f a b) : Lifts f (a.read l) (b.read l) := by
  intro s t z w r hit
  obtain ⟨i,go,next⟩ := Option.bind_eq_some.mp hit
  obtain ⟨j,addr,eqn⟩ := Option.bind_eq_some.mp next
  cases eqn
  simp [Context.read,h.types,h.load go,addr]

theorem converted (h : Model f a b) (x : Lifts f u v) : Lifts f (a.val u) (b.val v) := by
  apply combine x
  rintro (l | v)
  · dsimp only
    split
    · exact result _
    · exact reading h
  · exact result _

theorem writing (h : Model f a b) : Lifts f (a.write l v assign) (b.write l v assign) := by
  intro s t z w r hit
  unfold Context.write at hit ⊢
  rw [h.types]
  cases e : l.access a.types true with
  | none => simp [e] at hit
  | some addr =>
    cases go : a.store s l v with
    | none =>
      cases assign <;> simp [e,go] at hit
    | some s' =>
      cases assign <;> simp [e,go,h.store go,guard] at hit ⊢
      all_goals (try split at hit) <;> simp_all <;> cases hit

theorem calling (h : Model f a b) : Lifts f (a.call name x args) (b.call name x args) := by
  intro s t z w r hit
  obtain ⟨⟨i,m⟩,go,eqn⟩ := Option.bind_eq_some.mp hit
  cases eqn
  simp [Context.call,h.invoke go]

theorem type (h : Model f a b) (t : Term) (s : α) : typeOf b (f s) t = typeOf a s t := by
  induction t using typeOf.induct <;> simp [typeOf,h.types,h.variable_, *]

private theorem tested (p : Prop) [Decidable p] : Lifts f (guard p) (guard p) := by
  by_cases ok : p
  · simp only [guard,ok,↓reduceIte]
    exact result _
  · simp only [guard,ok,↓reduceIte]
    intro hit; cases hit

private theorem typed {g : Ty → Code α γ} {k : Ty → Code β γ} (h : Model f a b) (t : Term)
    (next : ∀ i, Lifts f (g i) (k i)) :
    Lifts f (do let ty ← liftM (typeOf a (← get).1 t); g ty)
      (do let ty ← liftM (typeOf b (← get).1 t); k ty) :=
  by
    intro s past v w trace hit
    change ((liftM (typeOf a s t) : Code α Ty) >>= g) (s,past) = _ at hit
    change ((liftM (typeOf b (f s) t) : Code β Ty) >>= k) (f s,past) = _
    rw [type h]
    exact combine (constant _) next hit

local macro "transfer_expr" h:term : tactic => `(tactic|
  repeat' first
    | assumption
    | with_reducible apply converted $h
    | with_reducible apply place
    | with_reducible apply concurrent
    | with_reducible apply reading $h
    | with_reducible apply writing $h
    | with_reducible apply calling $h
    | with_reducible apply constant
    | with_reducible apply result
    | with_reducible apply tested
    | with_reducible apply typed $h
    | with_reducible apply combine
    | with_reducible intro x
    | split)

theorem expression (h : Model f a b) (t : Term) : Lifts f (evaluate a t) (evaluate b t) := by
  induction t using evaluate.induct (motive_2 := fun xs => Lifts f (arguments a xs) (arguments b xs))
  all_goals simp only [evaluate,arguments,bump,h.types]
  case case3 n => exact peek (fun s => a.variable_ s n) (fun s => b.variable_ s n) (fun s => h.variable_ s n)
  all_goals transfer_expr h

theorem action (h : Model f a b) (t : Action) : Lifts f (t.run a) (t.run b) := by
  have all := expression h
  cases t <;> simp only [Action.run,h.types]
  all_goals transfer_expr h <;> apply all

theorem sequence (h : Model f a b) (xs : List Action)
    (hit : steps a stop s xs = some (dst,w)) : steps b stop (f s) xs = some (dst,f w) := by
  induction xs generalizing s with
  | nil => cases hit; rfl
  | cons op xs ih =>
    obtain ⟨⟨target,next⟩,go,more⟩ := Option.bind_eq_some.mp hit
    simp only [steps,Lifts.runOne (action h op) go]
    cases target with
    | some _ => cases more; rfl
    | none => exact ih more

theorem block (h : Model f a b) (t : Block) (hit : t.run a s = some (dst,w)) :
    t.run b (f s) = some (dst,f w) := sequence h t.actions hit

end Transport

end Vive.C.Storage
