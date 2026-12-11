import Vive.Core.Check.CallTyping.Access
import Vive.Core.Check.Arguments
import Vive.Core.Check.CallTyping.Windows

/-! Argument checks establish each slot's permissions and preserve position roots.
    Indexed and direct slot reads give the same call decisions. -/
namespace Vive.Core

open Check

/-- The concrete invocation checker grants only the formal's permission, and
    an owning or exclusive whole-view formal cannot share a repeated actual. -/
theorem checkCallArg_admitted {d : Proc} {indices : List Nat} {i : Nat} {formal : Ty}
    (ok : checkCallArg d indices i formal = .ok ()) :
    (formal.requiresUniqueActual && indices.count i > 1) = false ∧
    formal.acceptsCallArg d.slots[i]!.ty = true := by
  simp only [checkCallArg, checkCallType, Ordinals.direct, slotAt_eq] at ok
  split at ok
  · cases ok
  · split at ok
    · simp_all [slotAt_eq]
    · cases ok

private theorem multiplicities_count (indices : List Nat) (i : Nat) :
    (multiplicities indices).getD i 0 = indices.count i := by
  rw [multiplicities,List.foldl_eq_foldr_reverse,← List.count_reverse]
  generalize indices.reverse = xs
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [List.foldr_cons]
    by_cases same : j = i
    · subst j
      simp [← Std.HashMap.getD_eq_getD_getElem?,ih]
    · simp [Std.HashMap.getD_alter,same,ih]

/-- The indexed checker returns the first refusal in declaration order. -/
theorem checkCallArgs_eq (d : Proc) (indices : List Nat) (args : List (Nat × Ty))
    (read : Ordinals d) :
    checkCallArgs d indices args read = args.forM fun (i,t) => checkCallArg d indices i t read := by
  induction args with
  | nil => rfl
  | cons arg rest ih =>
    obtain ⟨i,t⟩ := arg
    rw [checkCallArgs]
    split
    · simp only [multiplicities_count,checkCallArg]
    · rw [ih]
      rfl

/-- Every argument in a checked call satisfied the actual slot check. -/
theorem checkCallArgs_member {d : Proc} {indices : List Nat} {args : List (Nat × Ty)}
    (ok : checkCallArgs d indices args = .ok ()) :
    ∀ a ∈ args, checkCallArg d indices a.1 a.2 = .ok () := by
  rw [checkCallArgs_eq] at ok
  change (args.forM fun (i,t) => checkCallArg d indices i t) = .ok () at ok
  induction args with
  | nil => simp
  | cons a rest ih =>
    change (checkCallArg d indices a.1 a.2 >>= fun _ => rest.forM fun (i,t) => checkCallArg d indices i t) = .ok () at ok
    cases h : checkCallArg d indices a.1 a.2 with
    | error e => rw [h] at ok; cases ok
    | ok u =>
      cases u
      rw [h] at ok
      exact List.forall_mem_cons.mpr ⟨h, ih ok⟩

/-- An admitted nominal argument has the declared name and all its type arguments,
    and the argument list uses its slot exactly once. Its field layout is irrelevant. -/
theorem checkCallArgs_named {d : Proc} {indices : List Nat} {args : List (Nat × Ty)}
    {i : Nat} {name : String} {params : List Ty} (slots : args.map Prod.fst = indices)
    (ok : checkCallArgs d indices args = .ok ()) (member : (i, .named name params) ∈ args) :
    d.slots[i]!.ty = .named name params ∧ indices.count i = 1 := by
  obtain ⟨unique, matchesTy⟩ := checkCallArg_admitted (checkCallArgs_member ok _ member)
  have atMost : indices.count i ≤ 1 := by simpa [Ty.requiresUniqueActual] using unique
  have present : i ∈ indices := slots ▸ List.mem_map.mpr ⟨_, member, rfl⟩
  rcases (Ty.acceptsCallArg_iff _ _).mp matchesTy with eq | shared
  · exact ⟨eq, Nat.le_antisymm atMost (List.count_pos_iff.mpr present)⟩
  rcases Ty.sharedView_cases shared with ⟨_ | _,_,bad⟩ | ⟨_,_,bad⟩ <;> cases bad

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

theorem checked_position_unprojected {d : Proc} {ws : List CallWindow} {j : Nat} {root : Slot}
    (ok : checkPositionWindows d ws = .ok ()) (atRoot : d.args[j]? = some root)
    (held : d.positionUses root.name = true) : ∀ w ∈ ws, w.position ≠ j := by
  intro w hw equal
  have conflict : ws.any (fun v => d.args[v.position]?.any (fun s => d.positionUses s.name)) = true :=
    List.any_eq_true.mpr ⟨w, hw, by simp [equal, atRoot, held]⟩
  simp [checkPositionWindows, Proc.projectsPosition_eq, conflict] at ok

/-- A projected call must pass both the pairwise permission test and each slot's type check. -/
theorem checkWindowArgs_iff (d : Proc) (args : List WindowActual) (read : Ordinals d) :
    checkWindowArgs d args read = .ok () ↔
      args.Pairwise (fun a b => a.compatible b = true) ∧
      args.forM (fun a => checkCallType d a.slot a.formal read) = .ok () := by
  rw [← WindowSeparation.conflict_none_iff]
  cases h : WindowSeparation.conflict args <;> simp [checkWindowArgs,h,bind,Except.bind,pure,Except.pure]

theorem checkWindowArgs_pairs {d : Proc} {args : List WindowActual}
    (ok : checkWindowArgs d args = .ok ()) : args.Pairwise (fun a b => a.compatible b = true) :=
  ((checkWindowArgs_iff d args (.direct d)).mp ok).1

/-- An owning or reference actual stays unique even in a windowed call. -/
theorem checkWindowArgs_distinct {d : Proc} {args : List WindowActual} {a b : WindowActual}
    (ok : checkWindowArgs d args = .ok ()) (pair : List.Sublist [a,b] args)
    (other : a.formal.isByteView = false ∨ b.formal.isByteView = false)
    (nonScalar : a.formal.isScalar = false ∨ b.formal.isScalar = false) : a.slot ≠ b.slot := by
  intro same
  have allowed := List.pairwise_iff_forall_sublist.mp (checkWindowArgs_pairs ok) pair
  rcases other with h | h <;> rcases nonScalar with n | n <;>
    simp [WindowActual.compatible, same, h, n] at allowed

theorem Check.resolveCall_direct (read : Ordinals d) :
    resolveCall p m d f ts xs read = resolveCall p m d f ts xs := by rw [read.eq_direct]

theorem Check.callTypes_direct (read : Ordinals d) :
    callTypes f d ts xs m read = callTypes f d ts xs m := by rw [read.eq_direct]

end Vive.Core
