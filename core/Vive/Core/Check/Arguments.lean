import Vive.Core.TypeBindings
import Vive.Source.Call
import Vive.Core.ValueInputs
import Vive.Core.Aliases
import Vive.Core.Check.Operands
import Vive.Core.SourceScope

/-! Check call arguments and projected byte windows, then resolve the target procedure. -/
namespace Vive.Core

open Check

/-- Pair each actual slot with its formal type after substitution. -/
def callArguments (indices : List Nat) (formals : List Slot) (bindings : List (String × Ty)) :=
  List.zipWith (fun i (formal : Slot) => (i, formal.ty.subst bindings)) indices formals

private def multiplicities (indices : List Nat) : Std.HashMap Nat Nat :=
  indices.foldr (fun i table => table.insert i (table.getD i 0 + 1)) {}

private theorem multiplicities_count (indices : List Nat) (i : Nat) :
    (multiplicities indices).getD i 0 = indices.count i := by
  induction indices with
  | nil => simp [multiplicities]
  | cons a rest ih =>
    change ((multiplicities rest).insert a ((multiplicities rest).getD a 0 + 1)).getD i 0 = _
    by_cases same : a = i
    · subst a; simp [Std.HashMap.getD_insert, ih]
    · simp [Std.HashMap.getD_insert, same, ih]

def checkCallArgs (d : Proc) (indices : List Nat) (args : List (Nat × Ty)) : Result Unit :=
  let counts := multiplicities indices
  args.forM fun (i,formal) =>
    if formal.requiresUniqueActual && counts.getD i 0 > 1 then .error "duplicate slot in call"
    else checkCallType d i formal

/-- Every argument in a checked call satisfied the actual slot check. -/
theorem checkCallArgs_member {d : Proc} {indices : List Nat} {args : List (Nat × Ty)}
    (ok : checkCallArgs d indices args = .ok ()) :
    ∀ a ∈ args, checkCallArg d indices a.1 a.2 = .ok () := by
  simp only [checkCallArgs,multiplicities_count] at ok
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
  exact ⟨eq_of_beq matchesTy, Nat.le_antisymm atMost (List.count_pos_iff.mpr present)⟩

private def WindowActual.spelling (d : Proc) (a : WindowActual) : String :=
  let name := d.slots[a.slot]!.name
  let word : Arg → String := fun | .lit v => toString v | .reg i => d.slots[i]!.name
  match a.window with
  | none => name
  | some w => s!"{name}[{word w.start},{word w.count}]"

private def duplicateMessage (d : Proc) : List WindowActual → String
  | [] => "duplicate slot in call"
  | a :: rest => match rest.find? (fun b => !a.compatible b) with
    | some b => if a.formal.isByteView && b.formal.isByteView then
        s!"duplicate slot in call: cannot prove {a.spelling d} and {b.spelling d} disjoint"
      else "duplicate slot in call"
    | none => duplicateMessage d rest

private abbrev WindowsByHome := Std.HashMap Nat (List WindowActual)

/-- Different homes always satisfy the separation rule. Keep each home's
    own earlier arguments, in source order for asymmetric admission rules. -/
private def compatibleWindows (seen : WindowsByHome) : List WindowActual → Bool
  | [] => true
  | a :: rest =>
    (seen.getD a.slot []).all (fun old => old.compatible a) &&
      compatibleWindows (seen.insert a.slot (a :: seen.getD a.slot [])) rest

private theorem compatibleWindows_sound {seen : WindowsByHome} {args : List WindowActual}
    (good : compatibleWindows seen args = true) :
    args.Pairwise (fun a b => a.compatible b = true) ∧
    ∀ a ∈ args, ∀ old ∈ seen.getD a.slot [], old.compatible a = true := by
  induction args generalizing seen with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨pairs,previous⟩ := ih tail
    constructor
    · apply List.pairwise_cons.mpr
      refine ⟨?_,pairs⟩
      intro b member
      by_cases same : a.slot = b.slot
      · exact previous b member a (by simp [same,Std.HashMap.getD_insert])
      · simp [WindowActual.compatible,same]
    · intro b member old held
      rcases List.mem_cons.mp member with rfl | later
      · exact List.all_eq_true.mp first old held
      · apply previous b later old
        by_cases same : a.slot = b.slot
        · simpa [Std.HashMap.getD_insert,same] using (List.mem_cons_of_mem a held)
        · simpa [Std.HashMap.getD_insert,same,Ne.symm same] using held

private def literalStart (a : WindowActual) : Option Nat :=
  if a.formal.isByteView then
    match a.window with
    | some w => match w.start with | .lit i => some i.toNat | _ => none
    | none => none
  else none

private def literalEnd (a : WindowActual) : Option Nat :=
  match literalStart a,a.window with
  | some i,some w => match w.count with | .lit n => some (i+n.toNat) | _ => none
  | _,_ => none

private theorem literal_before {a b : WindowActual}
    (left : literalEnd a = some n) (right : literalStart b = some j) (order : n ≤ j) :
    a.compatible b = true := by
  cases av : a.formal.isByteView <;> cases bv : b.formal.isByteView <;>
    simp [literalEnd,literalStart,av,bv] at left right
  cases aw : a.window with
  | none => simp [aw] at left
  | some x =>
    cases bw : b.window with
    | none => simp [bw] at right
    | some y =>
      cases xs : x.start <;> cases xn : x.count <;> cases ys : y.start <;>
        simp_all [WindowActual.compatible,windowsApart,windowBefore]

private structure WindowPrefix where
  /-- Greatest literal end so far in the source-order sweep for this home. -/
  stop : Std.HashMap Nat Nat := {}

private def WindowPrefix.push (p : WindowPrefix) (a : WindowActual) (end_ : Nat) :=
  {stop := p.stop.insert a.slot (max end_ (p.stop.getD a.slot 0)) : WindowPrefix}

private def orderedWindows (p : WindowPrefix) : List WindowActual → Bool
  | [] => true
  | a :: rest => match literalStart a,literalEnd a with
    | some j,some n => decide (p.stop.getD a.slot 0 ≤ j) && orderedWindows (p.push a n) rest
    | _,_ => false

private theorem orderedWindows_sound {p : WindowPrefix} {xs : List WindowActual}
    (good : orderedWindows p xs = true) :
    xs.Pairwise (fun a b => a.compatible b = true) ∧
    ∀ b ∈ xs, ∃ j, literalStart b = some j ∧ p.stop.getD b.slot 0 ≤ j := by
  induction xs generalizing p with
  | nil => simp
  | cons a rest ih =>
    cases st : literalStart a with
    | none => simp [orderedWindows,st] at good
    | some j =>
      cases en : literalEnd a with
      | none => simp [orderedWindows,st,en] at good
      | some n =>
        obtain ⟨le,tail⟩ := (show p.stop.getD a.slot 0 ≤ j ∧ orderedWindows (p.push a n) rest = true by
          simpa [orderedWindows,st,en] using good)
        obtain ⟨pairs,cover⟩ := ih tail
        refine ⟨List.pairwise_cons.mpr ⟨?_,pairs⟩,?_⟩
        · intro b member
          by_cases same : a.slot = b.slot
          · obtain ⟨k,start,after⟩ := cover b member
            apply literal_before en start
            simp [WindowPrefix.push,same,Std.HashMap.getD_insert] at after
            omega
          · simp [WindowActual.compatible,same]
        · intro b member
          rcases List.mem_cons.mp member with rfl | later
          · exact ⟨j,st,le⟩
          · obtain ⟨k,first,after⟩ := cover b later
            refine ⟨k,first,?_⟩
            by_cases same : a.slot = b.slot
            · simp [WindowPrefix.push,same,Std.HashMap.getD_insert] at after
              omega
            · simpa [WindowPrefix.push,Std.HashMap.getD_insert,same,Ne.symm same] using after

private theorem compatible_symmetric {a b : WindowActual} (h : a.compatible b = true) :
    b.compatible a = true := by
  cases aw : a.window <;> cases bw : b.window <;>
    simp only [WindowActual.compatible,aw,bw,windowsApart,Bool.or_eq_true,Bool.and_eq_true,
      bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at *
    <;> grind

private def orderedByStart (xs : List WindowActual) :=
  xs.mergeSort fun a b => (literalStart a).getD 0 ≤ (literalStart b).getD 0

private def windowPairs (xs : List WindowActual) : Bool :=
  if xs.all (fun a => (literalEnd a).isSome) then
    orderedWindows {} xs || orderedWindows {} (orderedByStart xs) || compatibleWindows {} xs
  else compatibleWindows {} xs

private theorem windowPairs_sound {xs : List WindowActual} (ok : windowPairs xs = true) :
    xs.Pairwise (fun a b => a.compatible b = true) := by
  unfold windowPairs at ok
  split at ok
  · rcases Bool.or_eq_true_iff.mp ok with sweeps | byHome
    · rcases Bool.or_eq_true_iff.mp sweeps with ordered | sorted
      · exact (orderedWindows_sound ordered).1
      · exact (List.mergeSort_perm xs _).pairwise (orderedWindows_sound sorted).1 (fun hit => compatible_symmetric hit)
    · exact (compatibleWindows_sound byHome).1
  · exact (compatibleWindows_sound ok).1

def checkWindowArgs (d : Proc) (args : List WindowActual) : Result Unit := do
  unless windowPairs args do throw (duplicateMessage d args)
  args.forM fun a => checkCallType d a.slot a.formal

/-- A position that enters or leaves the call belongs to this exact descriptor. -/
def Proc.positionUses (d : Proc) (root : String) : Bool :=
  d.args.any fun s =>
    !s.ty.isByteView && s.roots.contains root &&
      (s.live || d.liveOnExit true s || d.liveOnExit false s)

def checkPositionWindows (d : Proc) (ws : List CallWindow) : Result Unit :=
  if ws.any (fun w => d.args[w.position]?.any (fun root => d.positionUses root.name)) then
    throw "a scoped position requires its original byte view across the call"
  else pure ()

theorem checked_position_unprojected {d : Proc} {ws : List CallWindow} {j : Nat} {root : Slot}
    (ok : checkPositionWindows d ws = .ok ()) (atRoot : d.args[j]? = some root)
    (held : d.positionUses root.name = true) : ∀ w ∈ ws, w.position ≠ j := by
  intro w hw equal
  have conflict : ws.any (fun v => d.args[v.position]?.any (fun s => d.positionUses s.name)) = true :=
    List.any_eq_true.mpr ⟨w, hw, by simp [equal, atRoot, held]⟩
  simp [checkPositionWindows, conflict] at ok

theorem checkWindowArgs_pairs {d : Proc} {args : List WindowActual}
    (ok : checkWindowArgs d args = .ok ()) : args.Pairwise (fun a b => a.compatible b = true) := by
  by_cases h : windowPairs args
  · exact windowPairs_sound h
  · simp [checkWindowArgs,h,bind,Except.bind] at ok

/-- An owning or reference actual stays unique even in a windowed call. -/
theorem checkWindowArgs_distinct {d : Proc} {args : List WindowActual} {a b : WindowActual}
    (ok : checkWindowArgs d args = .ok ()) (pair : List.Sublist [a,b] args)
    (other : a.formal.isByteView = false ∨ b.formal.isByteView = false)
    (nonScalar : a.formal.isScalar = false ∨ b.formal.isScalar = false) : a.slot ≠ b.slot := by
  intro same
  have allowed := List.pairwise_iff_forall_sublist.mp (checkWindowArgs_pairs ok) pair
  rcases other with h | h <;> rcases nonScalar with n | n <;>
    simp [WindowActual.compatible, same, h, n] at allowed

/-- A projected actual still occupies its original slot for call compatibility;
    its scalar bounds are read before any actual is transferred. -/
def Check.callActual (d : Proc) (token : String) (position : Nat) : Result (Nat × Option CallWindow) := do
  if !token.contains '[' then return (← slotIndex d token, none)
  let malformed : Result (Nat × Option CallWindow) := throw s!"expected view[offset,count], got '{token}'"
  let [base, range] := token.splitOn "[" | malformed
  if !range.endsWith "]" then return ← malformed
  let [start, count] := (range.dropRight 1).splitOn "," | malformed
  let i ← slotIndex d base
  unless (slotAt d i).ty.isByteView do throw s!"'{base}' is not a byte view"
  return (i, some { position, start := ← wordArg d start, count := ← wordArg d count })

def Check.inferredCallTypes (name : String) (params : List String) (bindings : List (String × Ty)) : Result (List Ty) :=
  params.mapM fun param => match bindings.lookup param with
    | some ty => pure ty
    | none => throw s!"spell the type arguments for '{name}' (no slot determines '{param}')"

/-- Infer omitted type arguments once from the known actuals. A vacant discarded
    result contributes no type evidence. -/
def Check.callTypes (callee : Proc) (d : Proc) (spelled : List Ty)
    (actuals : List (Option (Nat × Option CallWindow))) : Result (List Ty) := do
  if callee.params.isEmpty || !spelled.isEmpty then return spelled
  let bindings ← (callee.args.zip actuals).foldlM (init := []) fun bs (formal, actual) =>
    match actual with
    | some (i,_) => inferCallBinding callee.name bs formal.ty (slotAt d i).ty
    | none => pure bs
  inferredCallTypes callee.name callee.params bindings

def Check.resolveCall (p : Program) (methods : MethodTable) (d callee : Proc) (types : List Ty)
    (actuals : List (Nat × Option CallWindow)) : Result Op := do
  let name := callee.name
  unless callee.params.length == types.length do throw s!"'{name}' expects {callee.params.length} type arguments"
  let bindings := callee.params.zip types
  types.forM (validTy p d.params false)
  Requirements.checkArguments p.records callee bindings
  for ((i,window), formal) in actuals.zip callee.args do
    if !formal.live && formal.ty.isByteView then
      unless (slotAt d i).ty == formal.ty && window.isNone do throw "a byte view result needs its exact descriptor type"
    let actual := (slotAt d i).brand
    let owned := fun (b : Option Vive.Core.IR.FieldIdentity) => b.all (·.owner == d.origin)
    unless actual == formal.brand || (d.origin == callee.origin && owned actual && owned formal.brand) do
      throw s!"frame mismatch calling '{name}' at '{formal.name}'"
  let indices := actuals.map Prod.fst
  let windows := actuals.filterMap Prod.snd
  if windows.isEmpty then
    checkCallArgs d indices (callArguments indices callee.args bindings)
  else
    checkWindowArgs d (actuals.zipWith (fun (i, w) (f : Slot) =>
      ⟨i, f.ty.subst bindings, w⟩) callee.args)
    checkPositionWindows callee windows
  if callee.floatFamily then
    let [Ty.fp precision] := types | throw s!"'{name}' requires one concrete f32 or f64 argument"
    return .call (callee.floatInstanceName precision) [] indices windows
  -- Binding tuples are concrete. A known implementation gives flow and fault
  -- checking its exact effects; open calls are resolved at reachable instances.
  if callee.isMethod || !callee.params.isEmpty then
    if let some target := methods.target? callee.name types then
      return .call target [] indices windows
  return .call callee.name types indices windows

end Vive.Core
