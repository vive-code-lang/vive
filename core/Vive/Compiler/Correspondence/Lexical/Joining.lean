-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Computation

/-! One launch grants its child or refuses the remaining launches.
    The serial schedule runs the remaining jobs, then drains the
    admitted child regardless of their result. Worker refusal takes
    precedence over launch refusal. Joined values follow source order. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Task

def answer (permit : Bool) : Option Packet := if permit then some [] else none

abbrev Work := Unit → Computation (Option Packet)

def denied : Packet := [1,0]

def joined (rest child : Option Packet) : Option Packet :=
  match rest,child with
  | some (tag::fields),some x => if tag = 0 then some (0 :: (x ++ fields)) else some denied
  | _,_ => none

@[simp] theorem success : joined (some (0::xs)) (some ws) = some (0::(ws++xs)) := rfl
@[simp] theorem rejected : joined (some denied) (some ws) = some denied := rfl
@[simp] theorem pending_refusal : joined none r = none := by cases r <;> rfl
@[simp] theorem child_refusal : joined r none = none := by rcases r with _|(_|_) <;> rfl

def drain (rest child : Work) :=
  (rest ()).bind fun later => (child ()).bind fun value => .done (joined later value)

def queue (scope name : String) (rest child : Work) :=
  Computation.ask (.launch scope name) [] fun r =>
    if r.isSome then drain rest child else .done (some denied)

theorem no_launch : (queue scope name rest child).Run [⟨.launch scope name,[],none⟩] (some denied) :=
  .ask .done

theorem granted {rest child : Work} (later : (rest ()).Run a xs) (here : (child ()).Run b ys) :
    (queue scope name rest child).Run (⟨.launch scope name,[],some []⟩::(a++b)) (joined xs ys) := by
  apply Computation.Run.ask
  unfold drain
  apply later.bind
  simpa using here.bind (k := fun z => .done (joined xs z)) .done

private theorem unpack {m : Computation α} {k : α → Computation β} (run : (m.bind k).Run log out) :
    ∃ a leading suffix, m.Run leading a ∧ (k a).Run suffix out ∧ log = leading ++ suffix := by
  induction m generalizing log with
  | done a => exact ⟨a,[],log,.done,run,rfl⟩
  | early _ => cases run
  | ask n args more ih =>
    cases run with
    | ask r =>
      obtain ⟨v,x,y,h,g,rfl⟩ := ih _ r
      exact ⟨v,_,y,.ask h,g,rfl⟩

theorem drain_iff {rest child : Work} : (drain rest child).Run trace out ↔
    ∃ xs ys a b, (rest ()).Run a xs ∧ (child ()).Run b ys ∧ trace = a++b ∧ out = joined xs ys := by
  constructor
  · intro run
    obtain ⟨xs,a,_,later,next,rfl⟩ := unpack run
    obtain ⟨ys,b,_,here,result,rfl⟩ := unpack next
    cases result
    exact ⟨xs,ys,a,b,later,here,by simp,rfl⟩
  · rintro ⟨xs,ys,a,b,later,here,rfl,rfl⟩
    apply later.bind
    simpa using here.bind (k := fun z => .done (joined xs z)) .done

/-- A refused launch skips the suffix. A granted launch drains its
    child even when a later launch or worker refuses. -/
theorem queue_iff {rest child : Work} : (queue scope name rest child).Run trace out ↔
    (trace = [⟨.launch scope name,[],none⟩] ∧ out = some denied) ∨
    ∃ ws xs ys a b, (rest ()).Run a xs ∧ (child ()).Run b ys ∧
      trace = ⟨.launch scope name,[],some ws⟩::(a++b) ∧ out = joined xs ys := by
  constructor
  · intro run
    cases run with
    | ask h =>
      rename_i permit
      cases permit with
      | none => cases h; exact .inl ⟨rfl,rfl⟩
      | some ws =>
        obtain ⟨xs,ys,a,b,later,here,rfl,rfl⟩ := drain_iff.mp h
        exact .inr ⟨ws,xs,ys,a,b,later,here,rfl,rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨_,xs,ys,a,b,later,here,rfl,rfl⟩)
    · exact no_launch
    · exact .ask (drain_iff.mpr ⟨xs,ys,a,b,later,here,rfl,rfl⟩)

end Task

end Vive.Compiler.Correspondence.Lexical
