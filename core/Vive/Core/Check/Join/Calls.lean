-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Join.Inputs
import Vive.Core.Typing.Traversal

/-! A call relabels formal origins with actual slot indices.
    Their bounds and their type survive generic substitution. -/
namespace Vive.Core.Check.Join
open Typing

variable {g : Env} {d : Proc} {args : List Nat} {s : Slot} {i : Nat}

private theorem actual (types : HasOperands g (.call name ts args ws)) (mem : i ∈ args) : i < g.slots.size := by
  have slots := types.2.1
  rw [Traversal.calling] at slots
  exact slots (.actual,i) (List.mem_map_of_mem (List.mem_reverse.mpr mem))

private theorem no_origin (decl : Signature.Claims (g.withProc d)) (app : Application g d ts args ws)
    (pair : (i,s) ∈ args.zip d.args) (valid : Requirements.Valid g.records .forget (g.ty i)) : s.origins = none := by
  have match_ : RootsMatch (g.withProc d) s := (decl.1 s (List.mem_append_left _ (zip_formal pair))).2
  rcases app.member pair with eq | shared
  · rw [eq] at valid
    exact unnamed match_ (plain_subst valid)
  have not_ := (plain valid).1
  rcases Ty.sharedView_cases shared with ⟨_ | _,bad,_⟩ | ⟨_,bad,_⟩ <;> rw [bad] at not_ <;> contradiction

private theorem formal (src : Source g) (decl : Signature.Claims (g.withProc d)) (hi : i < g.slots.size)
    (positions : ∀ i ∈ args, i < g.slots.size) (app : Application g d ts args ws)
    (pair : (i,s) ∈ args.zip d.args) (named : formalRoots d args s = some r) : Legal g i (.loan r) := by
  constructor
  · intro j parent
    change j ∈ r.roots at parent
    rw [origin_indices named] at parent
    obtain ⟨n,mem,rfl⟩ := List.mem_map.mp parent
    have name : n ∈ d.args.map (·.name) := decl.2.1 s (zip_formal pair) n mem
    have index : (d.args.map (·.name)).idxOf n < args.length := by
      simpa only [List.length_map,app.2.1] using List.idxOf_lt_length name
    dsimp only [Function.comp_apply]
    rw [getElem?_pos args _ index,Option.getD_some]
    exact positions _ (List.getElem_mem index)
  · intro can
    simp [formalRoots,origins,no_origin decl app pair (src.forget hi can)] at named
  exact fun p f eq => (noField named p f (SlotState.loan.inj eq)).elim

theorem Source.capture (src : Source g) (types : HasOperands g (.call name ts args ws)) (hi : i < g.slots.size)
    (arg : (i,s) ∈ args.zip ((g.callee name).getD default).args)
    (made : Typing.capture g ((g.callee name).getD default) args i s ok = some v) : Legal g i v := by
  obtain ⟨target,found,app⟩ := types.1
  rw [found,Option.getD_some] at arg made
  unfold Typing.capture at made
  split at made
  · exact Option.some.inj made ▸ src.vacant hi
  split at made
  · rename_i r named
    have initial := formal src (src.callee found) hi (fun _ => actual types) app arg named
    exact Option.some.inj made ▸ src.issue initial
  split at made <;> first | contradiction | exact Option.some.inj made ▸ src.live hi

end Vive.Core.Check.Join
