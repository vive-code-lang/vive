-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceOperands
import Vive.Core.Result.Lists

namespace Vive.Core.Check.PlaceOperands

/-- A property preserved by opening one product holds after a
    successful traversal of any field path. -/
theorem Builder.place_preserves {b : Builder} (ok : b.place rs d root path = .ok pair)
    (p : Builder → Prop) (start : p b)
    (step : ∀ {prior i next slots}, p prior → prior.expose rs d i = .ok (next,slots) → p next) :
    p pair.1 := by
  induction path generalizing b root with
  | nil => cases Except.ok.inj ok; exact start
  | cons key rest ih =>
    rw [Builder.place,List.foldlM_cons] at ok
    obtain ⟨_,one,more⟩ := Result.bind_ok ok
    obtain ⟨_,_,one⟩ := Result.bind_ok one
    obtain ⟨⟨_,_⟩,opened,done⟩ := Result.bind_ok one
    cases Except.ok.inj done
    exact ih more (step start opened)

theorem Builder.priorityPlaces_preserves {b : Builder} (ok : b.priorityPlaces rs d = .ok out)
    (p : Builder → Prop) (start : p b)
    (step : ∀ {prior root fields next i}, p prior → prior.place rs d root fields = .ok (next,i) → p next) :
    p out := by
  unfold Builder.priorityPlaces at ok
  split at ok
  · apply Result.foldlM_inv (Check.atSource_ok ok) p start
    intro name _ state target prior hit
    dsimp only at hit
    split at hit
    · cases hit
      exact prior
    split at hit <;> try contradiction
    obtain ⟨_,_,hit⟩ := Result.bind_ok hit
    obtain ⟨_,_,hit⟩ := Result.bind_ok hit
    obtain ⟨⟨_,_⟩,opened,done⟩ := Result.bind_ok hit
    cases Except.ok.inj done
    exact step prior opened
  · cases ok
    exact start

/-- A field operand can reuse a place, expose its leaves, or add a
    temporary read or loan at the referring line. -/
inductive Actual (rs : List Record) (d : Proc) (line : Line) (b : Builder) (key : String) : Builder × String → Prop
  | same : Actual rs d line b key (b,key)
  | reuse {path : List String} (hit : b.entryFields[path]? = some ref) : Actual rs d line b key (b,ref)
  | place (hit : b.place rs d root fields = .ok (out,i)) : Actual rs d line b key (out,out.slots[i]!.name)
  | project (name fields ty borrow) : Actual rs d line b key (b.project line key name fields ty borrow)
  | borrow (src) : Actual rs d line b key (b.borrow line key src)

private theorem field_cases (ok : fieldActual rs d line b key formal snap = .ok pair) :
    Actual rs d line b key pair := by
  simp only [fieldActual,Builder.fieldRef,pure_bind] at ok
  repeat' first
    | (cases Except.ok.inj ok
       first | exact .same | exact .project .. | exact .place work | exact .reuse (by assumption))
    | obtain ⟨_,work,ok⟩ := Result.bind_ok ok
    | split at ok
    | contradiction

theorem actual_cases (ok : actual rs d line b key formal snap = .ok pair) :
    Actual rs d line b key pair := by
  simp only [actual,pure_bind] at ok
  repeat' first
    | exact field_cases ok
    | (cases Except.ok.inj ok; exact .borrow _)
    | split at ok

/-- Resolving a row can rewrite a field read, open its destination,
    or expand its operands in their source order. -/
inductive Resolved (rs : List Record) (d : Proc) (line : Line) (b : Builder) : Builder × Line → Prop
  | same : Resolved rs d line b (b,line)
  | projection (op dst root : String) (fields : List String) :
      Resolved rs d line b (b,{line with content := FieldProjection.words dst root fields (op == "ref.local")})
  | destination (hit : b.place rs d root fields = .ok (out,i)) : Resolved rs d line b (out,line)
  | operands (src : line.words = cmd :: args)
      (ran : args.zipIdx.foldlM (resolveArg rs d line cmd) (b,[]) = .ok (out,names)) :
      Resolved rs d line b (out,{line with content := placedOp cmd args names.reverse :: names.reverse})

theorem resolvePlaces_cases (ok : resolvePlaces rs d line b = .ok pair) :
    Resolved rs d line b pair := by
  simp only [resolvePlaces,pure_bind] at ok
  repeat' first
    | (cases Except.ok.inj ok
       first
       | exact .same
       | exact .projection ..
       | exact .destination work
       | exact .operands (by assumption) work)
    | obtain ⟨_,work,ok⟩ := Result.bind_ok ok
    | split at ok
    | contradiction

/-- Transport a frame invariant through every exposure and operand. -/
theorem Resolved.preserves (resolved : Resolved rs d line b pair) (p : Builder → Prop) (start : p b)
    (member : ∀ {root path next i}, b.place rs d root path = .ok (next,i) → p next)
    (arg : ∀ {prior name snap next n}, p prior → actual rs d line prior name none snap = .ok (next,n) → p next) :
    p pair.1 := by
  cases resolved with
  | same | projection => exact start
  | destination hit => exact member hit
  | operands src ran =>
    suffices ∀ {cmd xs init result}, p init.1 →
        List.foldlM (resolveArg rs d line cmd) init xs = .ok result → p result.1 from this start ran
    intro cmd xs init result prev ok
    induction xs generalizing init with
    | nil => cases ok; exact prev
    | cons item xs ih =>
      rw [List.foldlM_cons] at ok
      obtain ⟨_,step,rest⟩ := Result.bind_ok ok
      obtain ⟨⟨next,n⟩,use_,done⟩ := Result.bind_ok step
      cases Except.ok.inj done
      exact ih (arg prev use_) rest

/-- A window can borrow its elements. A projected storage query can
    borrow the descriptor or reuse an earlier field address. -/
inductive Opened (b : Builder) (site : Line) : Builder × Line → Prop where
  | direct : Opened b site (b,site)
  | view (op : site.words = "view.open" :: dst :: src :: args)
      (source : b.index src = .ok i) (target : b.index dst = .ok j)
      (storage : ¬b.slots[i]!.ty.isWindow) (compatible : lendsRange b.slots[i]!.ty (windowParent b.slots[j]!.ty)) :
    Opened b site (b.lend site b.slots[i]! (windowParent b.slots[j]!.ty),
      {site with content := ["view.open",dst,(b.lend site b.slots[i]! (windowParent b.slots[j]!.ty)).slots.back!.name] ++ args})
  | measure (dst token root : String) (fields : List String) (ty : Ty) (attr : String) (edge : List String) :
      Opened b site ((b.fieldRef site token root fields ty).1,
        {site with content := ["read.place",dst,(b.fieldRef site token root fields ty).2,attr] ++ edge})

theorem operation_cases (ok : operation rs d site b = .ok pair) :
    ∃ mid row, resolvePlaces rs d site b = .ok (mid,row) ∧ Opened mid row pair := by
  unfold operation at ok
  obtain ⟨⟨mid,row⟩,placed,ok⟩ := Result.bind_ok ok
  refine ⟨mid,row,placed,?_⟩
  dsimp only at ok
  repeat' first
    | cases Except.ok.inj ok
      first | exact .direct | exact .measure .. | apply Opened.view <;> assumption
    | obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    | split at ok
    | contradiction

end Vive.Core.Check.PlaceOperands
