-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Results.Scalar

/-! The postcondition of each scope records the types of its surviving
    bindings or the declared function result. Repetition preserves
    those types through every backedge and both local transfers. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Results
structure Hoare (r : Replies) (p : α → Prop) (q : β → Prop) (body : Region Event α β) : Prop where
  get : ∀ {s tr out}, p s → body s tr out → Accepted r tr → q out

def Either (p : α → Prop) (q : β → Prop) := Sum.elim p q

namespace Hoare
variable {r : Replies} {p : α → Prop} {q : β → Prop} {u : γ → Prop} {body : Region Event α β}

theorem pure (ok : ∀ x, p x → q (f x)) : Hoare r p q (.pure f) := by
  constructor
  rintro v _ _ given ⟨_,rfl⟩ _
  exact ok v given

theorem seq (h : Hoare r p q body) (k : Hoare r q u other) : Hoare r p u (body.seq other) := by
  constructor
  rintro _ _ _ ctx ⟨_,_,_,seen,out,rfl⟩ good
  obtain ⟨first,later⟩ := Accepted.append.mp good
  exact k.get (h.get ctx seen first) out later

theorem map (h : Hoare r p q body) (f : β → γ) (ok : ∀ v, q v → u (f v)) :
    Hoare r p u (body.seq (.pure f)) := h.seq (pure ok)

theorem cases (h : Hoare r p q body) (k : Hoare r u q other) : Hoare r (Either p u) q (.cases body other) := by
  constructor
  intro v _ _ ctx out ok
  cases v
  · exact h.get ctx out ok
  · exact k.get ctx out ok

theorem andThen {body : Region Event α (β ⊕ δ)} {k : Region Event β (γ ⊕ δ)} {done : δ → Prop}
    (h : Hoare r p (Either q done) body) (later : Hoare r q (Either u done) k) :
    Hoare r p (Either u done) (body.seq (.cases k (.pure Sum.inr))) :=
  h.seq (later.cases (pure (fun _ h => h)))

theorem loop {body : Region Event α (α ⊕ β)} (step : Hoare r p (Either p q) body) : Hoare r p q (.Repeat body) := by
  constructor
  intro _ _ _ good run ok
  induction run with
  | stop h => exact step.get good h ok
  | more h _ ih =>
    obtain ⟨first,later⟩ := Accepted.append.mp ok
    exact ih (step.get good h first) later

end Hoare

def Ending (d : Shape) (ctx : Context) : Signal → Prop
  | .answer v => (Range.shape d).accepts v
  | .leave vars | .again vars => Ready ctx vars

abbrev Fits (d : Shape) (ctx : Context) := Either (Ready ctx) (Ending d ctx)

abbrev Valid (r : Replies) (d : Shape) (ctx : Context) := Hoare r (Ready ctx) (Fits d ctx)

abbrev Start (r : Replies) (d : Shape) (ctx locals : Context) :=
  Hoare r (Ready ctx) (Either (Ready locals) (Ending d ctx))

namespace Fits
variable {d : Shape} {ctx : Context}

theorem pop {v : Flow} (val : Fits d (k::ctx) v) : Fits d ctx (Flow.pop v) := by
  rcases v with _|(_|_|_) <;> first | exact val | exact Ready.pop val

theorem recur {v : Flow} (val : Fits d ctx v) :
    Either (Ready ctx) (Either (Ready ctx) (Ending d outer)) (Flow.recur v) := by
  rcases v with _|(_|_|_) <;> exact val

theorem remove {v : Flow} (val : Fits d (extra ++ ctx) v) : Fits d ctx (Flow.remove extra.length v) := by
  rcases v with _|(_|_|_) <;> first | exact val | exact Ready.drop val

theorem finish {v : Flow} (val : Fits d ctx v) : Fits d ctx (Count.finish v) := by
  rcases v with _|(_|_|_) <;> exact val

end Fits

def locals (arms : Arms) (ctx : Context) (range : Range) (i : Fin arms.size) := Context.fields arms[i].names range ++ ctx

def introduced (arms : Arms) (ctx : Context) (range : Range) (entry : Fin arms.size × Scope) := Ready (locals arms ctx range entry.1) entry.2

theorem route (arms : Arms) (x : Scope) (ok : Ready ctx x) {range : Range} (v : Option Packet) (val : range.accepts v) :
    Either (introduced arms ctx range) (Ending d ctx) (arms.route x v) := by
  cases v
  · trivial
  · simp only [Arms.route]
    split
    · trivial
    · exact ok.capture _ val

theorem handles {evaluate : Scope → Computation β} (proof : ∀ x, Ready ctx x → Sound r s p (evaluate x))
    (normal : Scope → β → γ ⊕ Signal) (ok : ∀ x y, Ready ctx x → p y → Either q (Ending s outer) (normal x y)) :
    Hoare r (Ready ctx) (Either q (Ending s outer)) (Computation.action (fun x => (evaluate x).handle (normal x) publishNow)) := by
  constructor
  intro x _ _ vars run good
  exact ((proof x vars).handle (publish := publishNow) (fun y => ok x y vars) (fun _ h => h)).run good run

end Results

end Vive.Compiler.Correspondence.Lexical
