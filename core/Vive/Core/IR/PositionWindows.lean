-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Core.IR.Operation
import Std.Data.HashSet.Lemmas

namespace Vive.Core

/-- Fill backwards to retain the first window at each argument position. -/
@[inline] def CallWindow.byPosition (n : Nat) (ws : List CallWindow) (value : CallWindow → α) :=
  ws.foldr (fun w (ranges : Array (Option α)) =>
    ranges.setIfInBounds w.position (some (value w))) (Array.replicate n none)

theorem CallWindow.byPosition_eq (ws : List CallWindow) (value : CallWindow → α) (inside : pos < n) :
    (byPosition n ws value).size = n ∧
    (byPosition n ws value)[pos]?.join = (ws.find? (·.position == pos)).map value := by
  induction ws with
  | nil => simp [byPosition,inside]
  | cons w rest ih =>
    rw [byPosition,List.foldr_cons,← byPosition]
    by_cases atPos : w.position = pos
    · simp [List.find?_cons,Array.getElem?_setIfInBounds,atPos,inside,ih.1]
    · simpa [List.find?_cons,atPos] using ih

/-- A returned window carries its own extent and retains the caller's backing.
    A position in that backing requires the original descriptor. -/
def Proc.positionUses (d : Proc) (root : String) : Bool :=
  d.args.any fun s =>
    !s.ty.isWindow && s.roots.contains root &&
      (s.live || d.liveOnExit true s || d.liveOnExit false s)

/-- A single projection needs one slot lookup. For sibling windows, visit
    each position holder once, looking up its roots among the projected names. -/
def Proc.projectsPosition (d : Proc) (ws : List CallWindow) : Bool :=
  match ws with
  | [] => false
  | [w] => d.args[w.position]?.any (fun root => d.positionUses root.name)
  | _ =>
    let holders := d.args.filter (fun s => s.origins.isSome && !s.ty.isWindow)
    if holders.isEmpty then false else
      let slots := d.args.toArray
      let names := Std.HashSet.ofList (ws.filterMap fun w => slots[w.position]?.map (·.name))
      holders.any fun s =>
        s.roots.any names.contains && (s.live || d.liveOnExit true s || d.liveOnExit false s)

private theorem projected_name (d : Proc) (ws : List CallWindow) (name : String) :
    (Std.HashSet.ofList (ws.filterMap fun w => d.args.toArray[w.position]?.map (·.name))).contains name ↔
    ∃ w ∈ ws, ∃ root, d.args[w.position]? = some root ∧ root.name = name := by
  simp [Std.HashSet.contains_ofList]

private theorem holders_projected (d : Proc) (ws : List CallWindow) :
    let holders := d.args.filter (fun s => s.origins.isSome && !s.ty.isWindow)
    let names := Std.HashSet.ofList (ws.filterMap fun w => d.args.toArray[w.position]?.map (·.name))
    (holders.any fun s => s.roots.any names.contains &&
      (s.live || d.liveOnExit true s || d.liveOnExit false s)) =
    ws.any (fun w => d.args[w.position]?.any (fun root => d.positionUses root.name)) := by
  dsimp only
  have found (o : Option Slot) (p : Slot → Bool) : o.any p ↔ ∃ s, o = some s ∧ p s := by
    cases o <;> simp
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_filter,found,Proc.positionUses,
    Bool.and_eq_true,List.contains_iff_mem,projected_name]
  constructor
  · rintro ⟨s,⟨used,_,position⟩,⟨name,has,w,hw,root,slot,rfl⟩,live⟩
    exact ⟨w,hw,root,slot,s,used,⟨position,has⟩,live⟩
  · rintro ⟨w,hw,root,slot,s,used,⟨position,has⟩,live⟩
    have origin : s.origins.isSome := by
      cases o : s.origins <;> simp_all [Slot.roots]
    exact ⟨s,⟨used,origin,position⟩,⟨root.name,has,w,hw,root,slot,rfl⟩,live⟩

theorem Proc.projectsPosition_eq (d : Proc) (ws : List CallWindow) :
    d.projectsPosition ws = ws.any (fun w => d.args[w.position]?.any (fun root => d.positionUses root.name)) := by
  cases ws with
  | nil => rfl
  | cons w rest =>
    cases rest with
    | nil => simp [projectsPosition]
    | cons v vs =>
      simp only [projectsPosition,← holders_projected]
      split
      · rename_i empty
        rw [List.isEmpty_iff.mp empty]
        rfl
      · rfl

end Vive.Core
