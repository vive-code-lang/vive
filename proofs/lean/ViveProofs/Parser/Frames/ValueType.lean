-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Frames.ValueFrame

/-! Physical inputs projected into the value call signature in their
    original order. A word is a scalar, byte spans distinguish shared
    and mutable access, and a word span is a shared view. -/
namespace ViveProofs.Parser.Frames
open Vive.Source (Signature)
open Vive.Surface (Ty ParamMode FunctionType)
open Vive.Surface.Frame (valueInput? valueFunction? isValueFrame)

inductive Input : Option String → Ty → ParamMode → Prop
  | word : Input (some "word") (.named "Word") .value
  | bytes : Input (some "bytes") (.view .bytes) .view
  | mutable : Input (some "mutbytes") (.view .mutableBytes) .edit
  | span : Input (some "span") (.view .words) .view

theorem input_iff : valueInput? name = some (ty,mode) ↔ Input name ty mode := by
  constructor
  · intro h
    unfold valueInput? at h
    split at h <;> cases h <;> constructor
  · intro h
    cases h <;> rfl

inductive Bindings : List Slot → List (String × Ty) → List ParamMode → Prop
  | empty : Bindings [] [] []
  | bind (head : Input f.type ty mode) (tail : Bindings fs ps ms) :
      Bindings (f :: fs) ((f.name,ty) :: ps) (mode :: ms)

theorem Bindings.names (h : Bindings fs ps ms) : ps.map Prod.fst = fs.map (·.name) := by
  induction h <;> simp_all

theorem Bindings.length (h : Bindings fs ps ms) : fs.length = ps.length ∧ fs.length = ms.length := by
  induction h <;> simp_all; omega

def signature (params : List (String × Ty)) (modes : List ParamMode) : FunctionType :=
  {params := params.toArray,modes := modes.toArray,result := .named "Word"}

inductive ValueType (frame : Signature) : FunctionType → Prop
  | callable (shape : ValueFrame frame inputs out) (slots : Bindings inputs params modes) :
      ValueType frame (signature params modes)

private abbrev Built := MProd (Array ParamMode) (Array (String × Ty))

private def add (f : Slot) (r : Built) : Option (ForInStep Built) := do
  let (ty,mode) ← valueInput? f.type
  return .yield ⟨r.fst.push mode,r.snd.push (f.name,ty)⟩

private theorem built (inputs : List Slot) :
    forIn inputs (⟨m,p⟩ : Built) add = some ⟨modes,params⟩ ↔
      ∃ ps ms, Bindings inputs ps ms ∧ m.toList ++ ms = modes.toList ∧ p.toList ++ ps = params.toList := by
  induction inputs generalizing m p with
  | nil =>
    simp
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨[],[],.empty,by simp⟩
    · rintro ⟨_,_,base,e,f⟩; cases base; simpa using And.intro e f
  | cons x xs ih =>
    rw [List.forIn_cons]
    simp [add,Option.bind_eq_some,Prod.exists,input_iff,and_assoc,exists_and_left]
    constructor
    · rintro ⟨_,⟨ty,mode,arg,rfl⟩,rest⟩
      obtain ⟨ps,ms,tail,e,f⟩ := ih.mp rest
      exact ⟨_,_,.bind arg tail,by simpa using e,by simpa using f⟩
    · rintro ⟨_,_,items,e,f⟩
      cases items with
      | bind arg tail =>
        refine ⟨_,⟨_,_,arg,rfl⟩,ih.mpr ?_⟩
        exact ⟨_,_,tail,by simpa using e,by simpa using f⟩

private def fn (r : Built) : FunctionType := {params := r.snd,modes := r.fst,result := .named "Word"}

theorem valueFunction_iff : valueFunction? frame = some val ↔ ValueType frame val := by
  change (guard (isValueFrame frame frame.formals = true) >>= fun _ =>
    forIn frame.formals.dropLast (⟨#[],#[]⟩ : Built) add >>= fun r => some (fn r)) = some val ↔ _
  by_cases shape : isValueFrame frame frame.formals
  · obtain ⟨inputs,out,h⟩ := isValueFrame_iff.mp shape
    simp only [guard,shape,↓reduceIte,pure_bind,Option.bind_eq_bind,Option.bind_eq_some,Option.some.injEq]
    constructor
    · rintro ⟨⟨m,p⟩,read,rfl⟩
      rw [h.args] at read
      obtain ⟨ps,ms,bindings,modes,params⟩ := (built _).mp read
      simp at bindings modes params
      subst ms; subst ps
      exact .callable h bindings
    · rintro ⟨h,bindings⟩
      rw [h.args]
      refine ⟨⟨_,_⟩,?_,rfl⟩
      apply (built _).mpr
      exact ⟨_,_,by simpa using bindings,rfl,rfl⟩
  · simp only [guard,shape,↓reduceIte,Option.bind_eq_bind]
    constructor
    · intro h; cases h
    · rintro ⟨h,_⟩
      exact (shape (isValueFrame_iff.mpr ⟨_,_,h⟩)).elim

theorem ValueType.arity (h : ValueType frame sig) :
    sig.params.size+1 = frame.entry.length ∧ sig.params.size = sig.modes.size := by
  cases h with
  | callable shape bindings =>
    have len := bindings.length
    simp [signature,shape.1]
    omega

end ViveProofs.Parser.Frames
