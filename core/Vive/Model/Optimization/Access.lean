import Vive.Analysis.CursorBounds
import Vive.Analysis.ForwardLoads

namespace Vive.Model.Optimization.Access

open Vive.Analysis

open Language System

/-- A successful access keeps its effect, including when both labels coincide.
Only a proven cell value permits replacing a load by a scalar assignment. -/
def specialize (bounded : Bool) (value : Option Arg) : Constants.Statement → Constants.Statement
  | .prim (.inl (.system (.load dst s i))) yes no =>
    match value with
    | some a => .prim (.inl (.system (.set dst a))) yes yes
    | none => .prim (.inl (.system (.load dst s i))) yes (if bounded then yes else no)
  | .prim (.inl (.system op@(.store ..))) yes no =>
    .prim (.inl (.system op)) yes (if bounded then yes else no)
  | stmt => stmt

private def isLoad : Constants.Statement → Bool
  | .prim (.inl (.system (.load ..))) .. => true
  | _ => false

/-- Both analyses consume the admitted source procedure. The rewritten edges
feed reachability and native rendering. The per-PC flag independently licenses
an unchecked access, even if the source already used the same two labels. -/
def prepare (f : Proc Standard.Ctx Standard.Op Standard.Cut) (code : Array (Option Constants.Statement)) :
    Array Bool × Array (Option Constants.Statement) :=
  if !code.any (·.any fun stmt => (Bounds.access stmt).isSome) then (#[], code) else
    let bounded := Cursor.analyze f
    let forwarded := if code.any (·.any isLoad) then ForwardLoads.analyze f else #[]
    (bounded, code.mapIdx fun pc stmt =>
      stmt.map (specialize (bounded[pc]?.getD false) (forwarded[pc]?).join))

private theorem anyAt {code : Array (Option α)} {p : α → Bool} {pc : Nat} (atPC : code[pc]? = some (some v)) (hit : p v = true) :
    code.any (fun a : Option α => a.any p) = true :=
  Array.any_eq_true'.mpr ⟨some v, Array.mem_of_getElem? atPC, hit⟩

/-- For every retained access its renderer flag comes from the bounds proof.
Equal source successors alone cannot enable an unchecked read or write. -/
theorem flags_at {pc : Nat} {code : Array (Option Constants.Statement)} (atPC : code[pc]? = some (some stmt))
    (mem : (Bounds.access stmt).isSome = true) : (prepare f code).1 = Cursor.analyze f := by
  simp [prepare, anyAt (p := fun stmt => (Bounds.access stmt).isSome) atPC mem]

theorem load_at {pc : Nat} {code : Array (Option Constants.Statement)}
    (atPC : code[pc]? = some (some (.prim (.inl (.system (.load dst s i))) yes no))) :
    (prepare f code).2[pc]? = some (some (specialize ((Cursor.analyze f)[pc]?.getD false)
      (ForwardLoads.analyze f)[pc]?.join (.prim (.inl (.system (.load dst s i))) yes no))) := by
  have access := anyAt (p := fun stmt => (Bounds.access stmt).isSome) atPC rfl
  have load := anyAt (p := isLoad) atPC rfl
  simp [prepare, access, load, Array.getElem?_mapIdx, atPC]

theorem store_at {pc : Nat} {code : Array (Option Constants.Statement)}
    (atPC : code[pc]? = some (some (.prim (.inl (.system (.store s i a))) yes no))) :
    (prepare f code).2[pc]? = some (some (.prim (.inl (.system (.store s i a))) yes
      (if (Cursor.analyze f)[pc]?.getD false then yes else no))) := by
  have access := anyAt (p := fun stmt => (Bounds.access stmt).isSome) atPC rfl
  simp [prepare,access,Array.getElem?_mapIdx,atPC,specialize]

private theorem dispatchAccess {x : Standard.Local} {g : Standard.Shared bits} {turn : Turn Standard.Event}
    (ran : exec op x.1.1 turn.env.1.1 = some (true,y)) :
    dispatch (Standard.runtime cap tk) turn procId pc x g (.prim (.inl (.system op)) yes no) =
      some (.active procId yes ((y,x.1.2),x.2),g) := by
  obtain ⟨⟨heap,ch⟩,libs⟩ := x
  obtain ⟨⟨⟨⟩,queue⟩,world⟩ := g
  obtain ⟨path,branch,⟨⟨choice,io⟩,event⟩⟩ := turn
  simp only at ran
  simp [dispatch, Standard.runtime, Link.left_effect, LinkProgram.runtime, System.runtime, ran, pick]

private theorem checkedBound {o : Option Bool} (h : o.getD false = true) : o = some true := by
  simpa using (Option.getD_eq_iff.mp h)

private theorem compiledSuccess {f : Proc Standard.Ctx Standard.Op Standard.Cut} {x : Standard.Local}
    {g : Standard.Shared bits} {turn : Turn Standard.Event}
    (visited : Constants.VisitBlock f init pc x.1.1)
    (located : f.blocks[pc]? = some (ctx, .prim (.inl (.system op)) yes no))
    (compiled : (Constants.optimize f)[pc]? = some (some emitted))
    (ran : exec op x.1.1 turn.env.1.1 = some (true,y)) :
    dispatch (Standard.runtime cap tk) turn procId pc x g emitted =
      some (.active procId yes ((y,x.1.2),x.2),g) := by
  have atCode : (Constants.statements f)[pc]? = some (.prim (.inl (.system op)) yes no) :=
    by simp [Constants.statements, located]
  obtain ⟨stmt, found, took⟩ := Constants.optimize_on_visit f visited atCode (dispatchAccess (no := no) ran)
  exact Option.some.inj (Option.some.inj (found.symm.trans compiled)) ▸ took

private theorem redirectSuccess {rt : Runtime X A C E G}
    (took : dispatch rt e f pc x g (.prim op yes no) = some (.active f yes y,h)) :
    dispatch rt e f pc x g (.prim op yes yes) = some (.active f yes y,h) := by
  cases raw : rt.prim op x g e.env with
  | none => simp [dispatch, raw] at took
  | some eff =>
    cases eff with
    | wait => simpa [dispatch,raw] using took
    | next b z w => cases b <;> simp_all [dispatch, raw, pick]

/-- Forwarding writes the same word and redirecting a bounded load takes the same
success edge. The input index may already have been replaced by an equal operand. -/
theorem specialize_load_on_visit {f : Proc Standard.Ctx Standard.Op Standard.Cut} {x : Standard.Local}
    {g : Standard.Shared bits} {turn : Turn Standard.Event}
    (trace : Visit (Bounds.Step (Bounds.graph f)) start pc x.1.1)
    (atPC : f.blocks[pc]? = some (ctx, .prim (.inl (.system (.load dst s i))) yes no))
    (rep : Rep d ctx.1.1 x.1.1) (checked : checkOp (.load dst s i) ctx.1.1 = some arms)
    (visited : Constants.VisitBlock f init pc x.1.1)
    (compiled : (Constants.optimize f)[pc]? = some (some (.prim (.inl (.system (.load dst s i'))) yes no))) :
    let ins : Constants.Statement := .prim (.inl (.system (.load dst s i'))) yes no
    dispatch (Standard.runtime cap tk) turn procId pc x g
        (specialize ((Cursor.analyze f)[pc]?.getD false) (ForwardLoads.analyze f)[pc]?.join ins) =
      dispatch (Standard.runtime cap tk) turn procId pc x g ins := by
  dsimp only
  cases selected : (ForwardLoads.analyze f)[pc]?.join with
  | none =>
    simp only [specialize]
    split
    · rename_i bounded
      simp [checkOp] at checked
      obtain ⟨⟨_,typed⟩,_⟩ := checked
      obtain ⟨y,ran⟩ := Bounds.inBounds_load (env := turn.env.1.1) (dst := dst)
        (Cursor.analyze_sound trace atPC rfl (typed_arg rep typed) (checkedBound bounded))
      have took := compiledSuccess (g := g) (procId := procId) (tk := tk) (cap := cap) visited atPC compiled ran
      exact (redirectSuccess took).trans took.symm
    · rfl
  | some a =>
    simp [checkOp] at checked
    obtain ⟨⟨⟨writable,_⟩,typed⟩,_⟩ := checked
    obtain ⟨v, value, loaded⟩ := ForwardLoads.analyze_sound (env := turn.env.1.1) trace atPC rep typed
      (Option.join_eq_some.mp selected)
    have present : ∃ row, x.1.1[dst]? = some row := by
      cases hit : ctx.1.1[dst]? with
      | none => simp [System.writable, hit] at writable
      | some k => obtain ⟨r,found,_⟩ := rep.slotAt hit; exact ⟨r,found⟩
    obtain ⟨r, hit⟩ := present
    have assigned : exec (.set dst a) x.1.1 turn.env.1.1 = some (true,putWord x.1.1 dst v) := by
      simp [exec, value, hit]
    exact (dispatchAccess assigned).trans (compiledSuccess visited atPC compiled loaded).symm

/-- A bounded store still writes to the actual owner. Replacing its failure
label preserves every row and the next PC, even after operand substitution. -/
theorem specialize_store_on_visit {f : Proc Standard.Ctx Standard.Op Standard.Cut} {x : Standard.Local}
    {g : Standard.Shared bits} {turn : Turn Standard.Event}
    (trace : Visit (Bounds.Step (Bounds.graph f)) start pc x.1.1)
    (atPC : f.blocks[pc]? = some (ctx, .prim (.inl (.system (.store s i a))) yes no))
    (rep : Rep d ctx.1.1 x.1.1) (checked : checkOp (.store s i a) ctx.1.1 = some arms)
    (visited : Constants.VisitBlock f init pc x.1.1)
    (compiled : (Constants.optimize f)[pc]? = some (some (.prim (.inl (.system (.store s i' a'))) yes no))) :
    let ins : Constants.Statement := .prim (.inl (.system (.store s i' a'))) yes no
    dispatch (Standard.runtime cap tk) turn procId pc x g
        (specialize ((Cursor.analyze f)[pc]?.getD false) selected ins) =
      dispatch (Standard.runtime cap tk) turn procId pc x g ins := by
  dsimp only [specialize]
  split
  · rename_i bounded
    simp [checkOp] at checked
    obtain ⟨⟨⟨_,idx⟩,typed⟩,_⟩ := checked
    obtain ⟨w,hv⟩ := typed_arg rep typed
    obtain ⟨y,ran⟩ := Bounds.inBounds_store (env := turn.env.1.1)
      (Cursor.analyze_sound trace atPC rfl (typed_arg rep idx) (checkedBound bounded)) hv
    have took := compiledSuccess (g := g) (procId := procId) (tk := tk) (cap := cap) visited atPC compiled ran
    exact (redirectSuccess took).trans took.symm
  · rfl

end Vive.Model.Optimization.Access
