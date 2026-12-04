-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Safety
import Vive.Compiler.Correspondence.Lexical.SmallStep.Plan
import Vive.Compiler.Correspondence.Lexical.SmallStep.Phases

/-! Connect the current activation's response contract to a source
    continuation. A pending request satisfies its declaration before
    a response exists, even if the requested computation diverges. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
abbrev Permission := Request → Packet → Prop

structure Environment (ι : Type) (permit : Permission) (meaning : Region.Meaning Event ω) where
  site : ι
  offers : Offers ι
  reply : Responses ι ω
  allows : offers site = permit
  local_ : reply site = meaning

inductive Pending (permit : Permission) (meaning : Region.Meaning Event ω) : Computation α → ω → Prop where
  | done : Pending permit meaning (.done v) s
  | ask (ready : permit name args)
      (rest : ∀ {v z}, meaning ⟨name,args,v⟩ s z → Pending permit meaning (next v) z) :
      Pending permit meaning (.ask name args next) s

theorem Pending.safe (h : Pending permit reply c m) (e : Environment ι permit reply) :
    Safe e.offers e.reply (Code.compute e.site c) m := by
  induction h with
  | done => exact .done
  | ask ready _ ih =>
    refine .request (by rwa [e.allows]) ?_
    intro v z ans
    rw [e.local_] at ans
    exact ih ans

structure Relates (m : Region.Machine Empty σ) (permit : Permission) (focus : Focus ω σ) (reply : Region.Meaning Event ω)
    (enter : Rel α ω σ) {body : Region Event α β} (cmd : Plan ι body) (leave : Rel β ω σ) (min := 0) : Prop where
  tracks : Region.Tracks m reply enter body leave min
  safe : ∀ (ctx : Environment ι permit reply) {a w x}, enter a w x →
    Safe ctx.offers ctx.reply (cmd.code ctx.site a) w
  visible : ∀ (env : Listener ι focus reply) {a w x}, enter a w x → Sees m env (cmd.code env.site a) w x leave min

namespace Relates
variable {m : Region.Machine Empty σ} {permit : Permission} {reply : Region.Meaning Event ω}
  {pre : Rel α ω σ} {mid : Rel β ω σ} {post : Rel γ ω σ}

theorem reached {f : Region Event α β} {act : Plan ι f}
    (sim : Relates m permit focus reply pre act mid k) (ctx : Environment ι permit reply)
    (init : pre x s a) (run : Run ctx.reply (act.code ctx.site x) s val z) : ∃ b, mid val z b := by
  obtain ⟨log,seen,answer⟩ := act.exact.mp run
  rw [ctx.local_] at answer
  obtain ⟨_,b,_,out,_⟩ := sim.tracks.forward (a := (x,s)) (b := (val,z)) init ⟨rfl,log,seen,answer⟩
  exact ⟨b,out⟩

theorem carries {f : Region Event α β} {act : Plan ι f} (h : Relates m permit focus reply pre act mid k)
    (e : Listener ι focus reply) (init : pre x s a) : Carries m e.supply (act.code e.site x) s a mid := by
  intro v z run
  obtain ⟨log,seen,answer⟩ := act.exact.mp run
  rw [e.responds] at answer
  obtain ⟨_,b,w,out,_⟩ := h.tracks.forward (a := (x,s)) (b := (v,z)) init ⟨rfl,log,seen,answer⟩
  exact ⟨_,b,w,out⟩

theorem pure (h : ∀ {a state x}, pre a state x → mid (f a) state x) : Relates m permit focus reply pre (.pure (ι := ι) f) mid :=
  ⟨Region.Tracks.pure h,fun _ {_ _ _} _ => .done,fun _ {_ _ _} ok => Sees.done (h ok)⟩

theorem seq {f : Region Event α β} {g : Region Event β γ} {a : Plan ι f} {b : Plan ι g}
    (first : Relates m permit focus reply pre a mid k) (tail : Relates m permit focus reply mid b post j) :
    Relates m permit focus reply pre (a.seq b) post (k+j) where
  tracks := first.tracks.seq tail.tracks
  visible := fun e {_ _ _} p => Sees.seq (first.visible e p) (first.carries e p) (tail.visible e)
  safe := by
    intro e _ _ _ input
    apply Safe.seq (first.safe e input)
    intro v s run
    obtain ⟨_,give⟩ := first.reached e input run
    exact tail.safe e give

theorem cases {f : Region Event α γ} {g : Region Event β γ} {a : Plan ι f} {b : Plan ι g}
    (left : Relates m permit focus reply pre a post) (right : Relates m permit focus reply mid b post) :
    Relates m permit focus reply (Sum.elim pre mid) (a.cases b) post where
  tracks := Region.Tracks.cases left.tracks right.tracks
  visible := by
    rintro e (x|y) _ _ init
    · exact left.visible e init
    · exact right.visible e init
  safe := by
    rintro e (x|y) _ _ init
    · exact left.safe e init
    · exact right.safe e init

theorem loop {f : Region Event α (α ⊕ β)} {cmd : Plan ι f}
    (body : Relates m permit focus reply pre cmd (Sum.elim pre mid) 1) :
    Relates m permit focus reply pre cmd.loop mid where
  tracks := Region.Tracks.loop body.tracks
  visible := fun e {_ _ _} p => Sees.loop (body.visible e) (body.carries e) p
  safe := by
    intro e a w x init
    refine .loop (fun u v => ∃ y, pre u v y) ⟨x,init⟩ ?_ ?_
    · rintro _ _ ⟨_,h⟩
      exact body.safe e h
    · rintro _ _ _ _ ⟨_,h⟩ next
      exact body.reached e h next

theorem consequence {f : Region Event α β} {body : Plan ι f} (h : Relates m permit focus reply pre body mid k)
    (input : ∀ {a : α × ω} {x}, pre' a.1 a.2 x → pre a.1 a.2 x)
    (out : ∀ {b : β × ω} {y}, mid b.1 b.2 y → mid' b.1 b.2 y)
    (le : j ≤ k) : Relates m permit focus reply pre' body mid' j where
  tracks := h.tracks.consequence input out le
  visible := fun e {a w _} init => (h.visible e (input (a := (a,w)) init)).weaken (fun {_ _ v z} _ end_ => out (b := (v,z)) end_) le
  safe := fun e {a w _} init => h.safe e (input (a := (a,w)) init)

end Relates

end SmallStep

end Vive.Compiler.Correspondence.Lexical
