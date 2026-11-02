import Vive.Compiler.Native
open Vive Vive.Core Vive.Analysis

theorem refusedStoreKeeps (h : Vive.System.exec (.store s i a) x env = some (false,y)) : y = x := by
  simp only [Vive.System.exec, Option.bind_eq_bind, Option.bind_eq_some] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h
  · contradiction
  · split at h <;> cases h
    rfl

def main (args : List String) : IO Unit := do
  let graph ← IO.ofExcept (Core.lowerKeys (← Compiler.load args.head!) "compact")
  let plan ← IO.ofExcept (Optimizer.run graph "compact")
  let some h := plan.procedures.find? (·.proc.decl.name == "compact") | throw <| IO.userError "missing procedure"
  let q := h.proc
  IO.println s!"code {q.code.size} slots {repr (q.decl.slots.map fun s => (s.name,s.ty))}"
  match h.version with
  | none => IO.println "selected none"
  | some v => IO.println s!"selected {v.header} first {v.region.first} length {v.region.size}"
  let g : RangeVersion.Guard := ⟨3,.reg 2,0⟩
  let d := g.domain
  let region : LoopVersion.Region := ⟨11,8⟩
  let effects := Optimizer.effects q plan.inputs .extent
  let facts := Cursor.solve d (region.graph effects) (g.seed d)
  IO.println s!"cursor solved {facts.isSome} domain {repr d.keys}"
  let raw := graph.procs.find? (·.decl.name == "compact")
  let .some orig := raw | throw <| IO.userError "missing source procedure"
  IO.println s!"original store {repr orig.code[16]!}; optimized {repr q.code[16]!}"
  let restored := {q with code := q.code.set! 16 orig.code[16]!}
  let restoredVersion := Optimizer.loopVersion restored plan.inputs (h.bounds.map (·.ordinary))
  match restoredVersion with
  | none => IO.println "restore original store target: selected none"
  | some v => IO.println s!"restore original store target: header {v.header} region {v.region.first}..{v.region.first+v.region.size} unchecked PC13 {v.unchecked 13}"
  let fixedFacts := Cursor.solve d (region.graph (Optimizer.effects restored plan.inputs .extent)) (g.seed d)
  let kept := effects.set! 16 ((effects[16]!).map fun (dst,e) =>
    match e with
    | .system (.store ..) false => (dst,Bounds.Effect.unchanged)
    | _ => (dst,e))
  let keepFacts := Cursor.solve d (region.graph kept) (g.seed d)
  IO.println s!"Preserve refused-store state, same targets: PC13 read < length {((keepFacts.getD #[])[2]?).join.any fun f => d.read f (.word (.reg 3)) (.size 0) == .strict}"
  for pc in [11:19] do
    let readings := fun (fs : Option (Array (Option Cursor.Facts))) => (fs.getD #[])[pc-11]?.join.map fun f =>
      (d.read f (.word (.reg 3)) (.word (.reg 2)),d.read f (.word (.reg 2)) (.size 0),d.read f (.word (.reg 3)) (.size 0))
    IO.println s!"PC{pc} (read~n,n~length,read~length) stock {repr (readings facts)} restored {repr (readings fixedFacts)}"
  for pc in [0:q.code.size] do
    let access := Optimizer.Access.atInstr q.code[pc]!
    let verdict := access.map fun a => (a.owner, a.index, a.width,
      ((facts.getD #[])[pc-region.first]?).join.any fun f =>
        d.read f (.word a.index) (.size a.owner) == .strict)
    IO.println s!"{pc}: live {q.occupied[pc]?.getD 0} ordinary {h.inBounds pc} {repr q.code[pc]!} {repr verdict}"
