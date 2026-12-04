-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Syntax

/-! Execute both sides of the native argument wiring. The parameter shapes prove that flattening the submitted arguments and packing the callback arguments preserve order and each pointer/extent pair. -/
namespace Vive.C.Callback

inductive Data (α : Type)
  | value (item : α)
  | view (ptr : α) (length : Nat)
  deriving DecidableEq, Repr

inductive Raw (α : Type)
  | value (item : α)
  | extent (length : Nat)
  deriving DecidableEq, Repr

def Data.viewed : Data α → Bool
  | .view .. => true
  | _ => false

def Data.raw : Data α → List (Raw α)
  | .value v => [.value v]
  | .view p len => [.value p,.extent len]

def flat (vs : List (Data α)) := vs.flatMap Data.raw
def Fits (is_ : List Input) (vs : List (Data α)) := is_.map Input.view = vs.map Data.viewed

def Projection.load (vs : List (Data α)) : Projection → Option (Raw α)
  | .value i => match vs[i]? with | some (.value v) => some (.value v) | _ => none
  | .data i => match vs[i]? with | some (.view p _) => some (.value p) | _ => none
  | .count i => match vs[i]? with | some (.view _ n) => some (.extent n) | _ => none

def Use.load (vs : List (Raw α)) (u : Use) : Option (Data α) :=
  match u.source with
  | .argument i => match vs[i]? with | some (.value v) => some (.value v) | _ => none
  | .descriptor _ i j =>
    match vs[i]?,vs[j]? with | some (.value v), some (.extent n) => some (.view v n) | _,_ => none

def Trampoline.pack (t : Trampoline) (vs : List (Raw α)) := t.inputs.mapM (Use.load vs)
def Adapter.send (a : Adapter) (vs : List (Data α)) := a.inputs.mapM (Projection.load vs)

private theorem next {l : List α} (h : l.drop i = x::xs) : l[i]? = some x ∧ l.drop (i+1) = xs := by
  have a := congrArg (fun l : List α => l[0]?) h
  have b := congrArg (List.drop 1) h
  simpa [List.getElem?_drop,List.drop_drop] using And.intro a b

theorem sends_load (slots : List Input) (vs : List (Data α)) (fit : Fits slots vs)
    (available : xs.drop i = vs) : (sends slots i).mapM (Projection.load xs) = some (flat vs) := by
  induction slots generalizing vs i with
  | nil => cases vs <;> simp_all [Fits,sends,flat]
  | cons head tail ih =>
    cases vs with
    | nil => simp [Fits] at fit
    | cons v vs =>
      obtain ⟨shape,f⟩ := List.cons.inj fit
      obtain ⟨hit,rem⟩ := next available
      have rest := ih vs f rem
      cases v <;> simp [sends,Input.send,shape,Data.viewed,List.mapM_cons,Projection.load,hit,rest,flat,Data.raw]

theorem takes_load (slots : List Input) (vs : List (Data α)) (fit : Fits slots vs)
    (available : xs.drop i = flat vs) : (takes slots i).mapM (Use.load xs) = some vs := by
  induction slots generalizing vs i with
  | nil => cases vs <;> simp_all [Fits,takes]
  | cons head tail ih =>
    cases vs with
    | nil => simp [Fits] at fit
    | cons v vs =>
      obtain ⟨shape,f⟩ := List.cons.inj fit
      cases v with
      | value v =>
        obtain ⟨hit,rem⟩ := next (show xs.drop i = Raw.value v :: flat vs from available)
        simp [takes,Input.params,Input.take,shape,Data.viewed,List.mapM_cons,Use.load,hit,ih _ f rem]
      | view p n =>
        obtain ⟨hit,rem⟩ := next (show xs.drop i = Raw.value p :: .extent n :: flat vs from available)
        obtain ⟨len,rem⟩ := next rem
        simp [takes,Input.params,Input.take,shape,Data.viewed,List.mapM_cons,Use.load,hit,len,ih _ f rem]

end Vive.C.Callback
