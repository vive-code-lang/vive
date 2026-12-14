import Vive.Core.Optimize.EffectSummary
import Vive.Core.SSA.Build
import Vive.Core.Optimize.Loops.Backing
import Vive.Core.Optimize.Loops.Effects
import Vive.Core.Optimize.Elision.Stream

open Vive.Core Vive.Core.Loops

private def formal (name : String) (ty : Ty) : Slot := {name,ty,live := true}
private def proc (name : String) (args : List Slot) (code : Array Instr)
    (locals : List Slot := []) (callees : List Proc := []) : CheckedProc :=
  let decl := { (default : Proc) with name, args, locals, yes := args.map (·.name), no := args.map (·.name) }
  CheckedProc.ofCode decl code (calls := SSA.signatures (decl :: callees))

-- The callee writes only on the path which refuses. Its two exits and the
-- caller's untouched window preflight all reach the same continuation.
private def publishedPrefix : Bool := Id.run do
  let dst := formal "dst" .mutbytes
  let mode := formal "mode" .word
  let writer := proc "writer" [dst, mode] #[
    .step (.cmp .eq (.reg 1) (.lit 0)) 1 3,
    .step (.byteStore 0 (.lit 0) (.lit 17) .u8) 2 2, .ret false, .ret true]
  let caller := proc "caller" [mode, dst] #[
    .step (.call "writer" [] [1,0] [⟨0,.lit 0,.lit 1,1⟩]) 1 1, .ret true] (callees := [writer.decl])
  let plan := EffectPlan.build {records := [], procs := [caller,writer]} {}
  let changed := fun exit => (plan.onEdge caller 0 exit).writes
  return changed .success == 0 && changed .refusal == 2 &&
    plan.onEdge caller 0 .preflight == {} && plan.stableExtent caller #[0] 1 &&
    (plan.summary "caller").success.any (·.writes == 2)

#guard publishedPrefix

-- A forwarding call rebases an imported store and its effect onto different slots.
private def linkedStore : Bool :=
  let args := [formal "dst" .mutbytes,formal "index" .word]
  let target := proc "target" args #[]
  let target := {target with decl := {target.decl with nativeLeaf := some (.linked default)}}
  let forward := proc "forward" args.reverse #[.step (.call "target" [] [1,0] []) 1 2,.ret true,.ret false]
    (callees := [target.decl])
  let store : ExactAccess := ⟨0,.reg 1,some .u8,.write (.lit 17)⟩
  let row : CallSummary := {success := some {writes := 1},refusal := some {},exactAccess := some store}
  let plan := EffectPlan.build {records := [],procs := [forward,target]} {} {lookup := fun _ _ => row}
  let expected := {store with view := 1,index := .reg 0}
  plan.exactAccess? "forward" == some expected && (plan.summary "forward").exactAccess == some expected &&
    (plan.summary "forward").success.any (·.writes == 2)

#guard linkedStore

-- Both occurrences of an actual must keep its descriptor on the selected
-- exit. A window at the other position still prevents the exemption.
#guard Id.run do
  let base := Optimizer.Elision.Stream.frame [("read",0,true),("read",1,true),("read",0,false)]
  return [[0],[0,2]].all fun retained =>
    let inputs := {base with retained := base.retained.insert "read" retained}
    let changes := fun windows ok =>
      (Optimizer.Elision.writes inputs (.call "read" [] [4,4,5] windows) ok).any (·.contains 4)
    !changes [] true && changes [] false && changes [⟨0,.lit 0,.lit 2,1⟩] true

-- Retaining formal 64 must leave the same actual at formal 0 writable.
#guard InputPlan.writes (.ofList [("wide",[64,63])]) "wide" (List.range 64 ++ [0]) == List.range 63

-- A reversed call maps writes across the machine-word boundary in both directions.
private def wideActuals : Bool := Id.run do
  let slots := (List.range 66).map fun i => formal s!"v{i}" .mutbytes
  let writer := proc "writer" slots #[
    .step (.byteStore 0 (.lit 0) (.lit 1) .u8) 1 4,
    .step (.byteStore 63 (.lit 0) (.lit 2) .u8) 2 4,
    .step (.byteStore 64 (.lit 0) (.lit 3) .u8) 3 4, .ret true, .ret false]
  let caller := proc "caller" slots #[
    .step (.call "writer" [] (List.range 66).reverse []) 1 2, .ret true, .ret false] (callees := [writer.decl])
  let graph : Checked := {records := [], procs := [caller,writer]}
  let s := (EffectPlan.build graph (InputPlan.analyze graph)).summary "caller"
  return s.success.any (·.writes == 2^65 + 6) && s.refusal.any (·.writes == 2^65 + 4)

#guard wideActuals

private def storageAndControl : Bool := Id.run do
  let owner := formal "owner" .owner
  let scalar := formal "i" .word
  let growing := proc "growing" [owner,scalar] #[.step (.reserve 0 (.reg 1)) 1 2, .ret true, .ret false]
  let fallible := proc "filter" [scalar] #[.step (.cmp .lt (.reg 0) (.lit 42)) 1 2, .ret true, .ret false]
  let reordered := proc "reordered" [scalar] #[.jump 2, .ret true, .jump 1]
  let recursion := proc "recursion" [] #[.step (.call "recursion" [] [] []) 1 2, .ret true, .ret false]
  -- A call can diverge without changing any payload or descriptor.
  let caller := proc "caller" [] #[.step (.call "recursion" [] [] []) 1 2, .jump 0, .ret false]
    (callees := [recursion.decl])
  let plan := EffectPlan.build {records := [], procs := [growing,fallible,reordered,recursion,caller]} {}
  let #[loop] := (RegionEffects.analyze plan caller.slotTable (discover caller)).get | return false
  let failed := plan.onEdge growing 0 .refusal
  return failed.allocation && failed.descriptors == 0 && !plan.stableExtent growing #[0] 0 &&
    (plan.summary "filter").pure && !(plan.summary "filter").total &&
    (plan.summary "reordered").total && loop.footprint == {} && loop.barrier == some (0,.divergence)

#guard storageAndControl

-- The write uses a moved local descriptor. The summary names the backing
-- formal, and ordinary scalar output slots do not acquire that memory effect.
private def movedView : Bool := Id.run do
  let dst := formal "dst" .mutbytes
  let p := proc "move-view" [dst] #[.step (.move 0 1) 1 1,
    .step (.byteStore 1 (.lit 2) (.lit 99) .u8) 2 2, .step (.move 1 0) 3 3,
    .ret true] [{dst with name := "local",live := false}]
  return ((EffectPlan.build {records := [], procs := [p]} {}).summary "move-view").success.any fun e =>
    e.writes == 1 && e.descriptors == 1

#guard movedView

-- Either input may back the local view after a call. Only refusal
-- writes through it. The third input never reaches that call.
private def exchangedViews : Bool := Id.run do
  let a := formal "a" .mutbytes
  let b := formal "b" .mutbytes
  let tmp := {a with name := "tmp", live := false}
  let swap := proc "swap" [a,b] #[.step (.move 0 2) 1 1, .step (.move 1 0) 2 2,
    .step (.move 2 1) 3 3, .ret true] [tmp]
  let p := proc "p" [a,b,formal "c" .bytes,formal "flag" .word] #[
    .step (.call "swap" [] [0,1] []) 1 1, .step (.cmp .eq (.reg 3) (.lit 0)) 2 6,
    .step (.move 0 4) 3 3, .step (.byteStore 4 (.lit 0) (.lit 1) .u8) 4 4,
    .step (.move 4 0) 5 5, .ret false, .ret true] [tmp] [swap.decl]
  let s := (EffectPlan.build {records := [], procs := [p,swap]} {}).summary "p"
  return s.success.any (·.writes == 0) && s.refusal.any (·.writes == 3) && s.during.writes == 3

#guard exchangedViews

private def separation : Bool := Id.run do
  let d := proc "windows" [formal "a" .bytes, formal "b" .bytes, formal "c" .mutbytes, formal "cut" .word] #[.ret true]
  let origins := (EffectPlan.build {records := [],procs := [d]} {}).backings d.slotTable #[0,1,2]
  let a : Window := ⟨2,some ⟨0,.lit 0,.reg 3,1⟩⟩
  let b : Window := ⟨2,some ⟨1,.reg 3,.lit 3,1⟩⟩
  return origins.windowSeparationAt 0 false a b == .proved &&
    origins.separationAt 0 true 0 1 == .guard 0 1 &&
    origins.separationAt 0 false 0 2 == .guard 0 2 &&
    origins.separationAt 0 true 0 2 == .proved && origins.separationAt 0 true 2 2 == .unknown

#guard separation

private def joinedWindows : Bool := Id.run do
  let span := fun name => {name,ty := .span,live := false : Slot}
  let p := proc "project" [formal "root" .owner, formal "flag" .word] #[
    .step (.openSpan 2 0 (.lit 0) (.lit 4)) 1 7,
    .step (.openSpan 3 0 (.lit 4) (.lit 4)) 2 7,
    .step (.cmp .eq (.reg 1) (.lit 0)) 3 4,
    .step (.move 2 4) 5 5, .step (.move 3 4) 5 5,
    .step (.len 1 4) 6 6, .ret true, .ret false] [span "a",span "b",span "choice"]
  let b := (EffectPlan.build {records := [],procs := [p]} {}).backings p.slotTable #[2,3,4]
  return b.separationAt 2 false 2 3 == .proved &&
    b.at? 5 4 == some ⟨.formal 0,none,some 4,{}⟩ &&
    (b.at? 7 4).isNone

#guard joinedWindows

-- The first descending row is adjacent to the fixed window, but later
-- rows overlap it. Only a separate mutable loan is disjoint from every row.
private def rowWindows : Bool := Id.run do
  let view := fun name => {name,ty := .bytes,live := false : Slot}
  let p := proc "rows" [formal "src" .bytes, formal "dst" .mutbytes, formal "i" .word] #[
    .step (.openWindow ⟨3,0,.lit 11,.lit 10,none⟩) 1 5,
    .step (.openWindow ⟨4,3,.lit 2,.lit 4,none⟩) 2 5,
    .step (.openWindow ⟨5,3,.lit 6,.lit 4,some ⟨.lit (0-2),.lit 3,.reg 2⟩⟩) 3 4,
    .ret true, .ret false, .ret false] [view "parent",view "fixed",view "row"]
  let b := (EffectPlan.build {records := [],procs := [p]} {}).backings p.slotTable #[1,4,5]
  return b.at? 3 4 == some ⟨.formal 0,some 13,some 4,{}⟩ &&
    b.at? 3 5 == some ⟨.formal 0,none,some 4,{}⟩ &&
    b.separationAt 3 true 4 5 == .guard 4 5 &&
    b.separationAt 3 true 5 1 == .proved && b.separationAt 3 false 5 1 == .guard 5 1 &&
    (b.at? 4 5).isNone && b.at? 4 4 == b.at? 3 4

#guard rowWindows

-- A mutual recursion may run forever. Its returning paths can still be
-- read-only, and a write before a refused return reaches both callers,
-- whether it belongs to the cycle or to a leaf outside it.
private def recursiveExits (throughLeaf : Bool) : Bool := Id.run do
  let args := [formal "dst" .mutbytes, formal "n" .word]
  let bDecl := { (default : Proc) with name := "b", args, yes := args.map (·.name), no := args.map (·.name) }
  let a := proc "a" args #[.step (.cmp .eq (.reg 1) (.lit 0)) 1 2, .ret true,
    .step (.call "b" [] [0,1] []) 3 4, .ret true, .ret false] (callees := [bDecl])
  let store := Op.byteStore 0 (.lit 0) (.lit 17) .u8
  let writer := proc "write" args #[.step store 1 1, .ret true]
  let write := if throughLeaf then Op.call "write" [] [0,1] [] else store
  let b := proc "b" args #[.step (.cmp .eq (.reg 1) (.lit 1)) 1 3,
    .step write 2 2, .ret false,
    .step (.call "a" [] [0,1] []) 4 2, .ret true] (callees := [a.decl,writer.decl])
  let graph : Checked := {records := [],procs := if throughLeaf then [a,b,writer] else [a,b]}
  let effect := (EffectPlan.build graph (InputPlan.analyze graph)).summary "a" 2
  return effect.mayDiverge && !effect.mayFault && !effect.during.external &&
    effect.success.any (·.writes == 0) && effect.refusal.any (·.writes == 1)

#guard recursiveExits false
#guard recursiveExits true

-- The caller grows the buffer only if the conversion refuses. A wide
-- operand cannot reach the growth. A rejected narrow operand never reaches
-- floating arithmetic. On success the buffer length survives either call.
private def ambientFallback (narrow : Bool) : Bool := Id.run do
  let raw := formal "raw" .word
  let result := {name := "value", ty := .fp .binary64, live := false : Slot}
  let formula := Vive.IEEE.Expression.convertInput (if narrow then .u32 else .u64) 0
  let op := AmbientOp.expressionCall .binary64 formula .nativeCall
  let decl : Proc := {(default : Proc) with
    name := "convert", args := [raw,result], yes := ["raw","value"], no := ["raw"],
    isPrivate := true, nativeLeaf := some (.ambient op)}
  let leaf := CheckedProc.ofCode decl #[]
  let caller := proc "sample" [formal "buf" .owner,raw] #[
    .step (.call "convert" [] [1,2] []) 1 2, .ret true,
    .step (.reserve 0 (.reg 1)) 3 3, .ret false] [result] [leaf.decl]
  let s := (EffectPlan.build {records := [], procs := [leaf,caller]} {}).summary "sample"
  return s.mayFault && s.success.any (fun e => e.fpEnvironment && e.stableExtent 0) &&
    if narrow then s.refusal.any (fun e => !e.fpEnvironment && !e.stableExtent 0) else s.refusal.isNone

#guard ambientFallback true
#guard ambientFallback false

-- Multiplying by two erases the index's top bit. Changing the first
-- operand of the comparison leaves the high product unchanged.
private def scaledFits (bias delta : UInt64) : Bool := Id.run do
  let slots := [formal "bytes" .mutbytes, formal "start" .word, formal "count" .word]
  let locals := ["i","word","high","offset","left"].map (fun n => formal n .word)
  let p := proc "scaled" slots #[
    .step (.set 3 (.lit 0)) 1 1,
    .step (.cmp .lt (.reg 3) (.reg 2)) 2 10,
    .step (.bin .add 4 (.reg 1) (.reg 3)) 3 3,
    .step (.bin .add 4 (.reg 4) (.lit bias)) 4 4,
    .step (.bin .add 7 (.reg 1) (.lit delta)) 5 5,
    .step (.cmp .le (.reg 7) (.reg 4)) 6 10,
    .step (.bin .mulHi 5 (.reg 4) (.lit 2)) 7 7,
    .step (.bin .mul 6 (.lit 2) (.reg 4)) 8 8,
    .step (.byteStore 0 (.reg 6) (.lit 1) .u16le) 9 10,
    .step (.bin .add 3 (.reg 3) (.lit 1)) 1 1, .ret true] locals
  let trip : Trip := ⟨1,3,1,0,.reg 2,.less,2,10,false,.upper⟩
  let check := fun facts => (Optimizer.Elision.Stream.validate p 1 (.ofList [1,2,3,4,5,6,7,8,9]) trip []
    [⟨8,0,2,.reg 1,2,0,2⟩] .opaque facts).isSome
  let high : Optimizer.Elision.Stream.Arithmetic := [(6,⟨0,2,.high⟩)]
  return check [] && check high == (bias == 0) &&
    check ((5,⟨0,2,.aboveBase⟩) :: high) == (bias == 0 && delta == 0)

#guard scaledFits 0 0 && scaledFits 0x8000000000000000 0 && scaledFits 0 1

-- The second cut shares its parent's separation from the first prefix.
-- A view rebound to either child at a join keeps only that outer cut.
private def nestedCuts : Bool := Id.run do
  let view := fun name => formal name .bytes
  let slot := fun name => { (view name) with live := false }
  let cut := proc "cut" [view "data",formal "offset" .word,slot "left",slot "right"] #[.ret false]
  let row := proc "row" [view "data",formal "offset" .word] #[
    .step (.call "cut" [] [0,1,2,3] []) 1 6,
    .step (.call "cut" [] [3,1,4,5] []) 2 6,
    .step (.openWindow ⟨6,5,.lit 0,.lit 1,none⟩) 3 6,
    .step (.cmp .eq (.reg 1) (.lit 4)) 4 5,
    .step (.openWindow ⟨6,4,.lit 0,.lit 1,none⟩) 5 6,
    .ret true, .ret false] (["prefix","tail","low","high","item"].map slot) [cut.decl]
  let effect : CallSummary := { success := some {descriptors := 12}, refusal := some {}, split? := some ⟨0,2,3⟩ }
  let plan := EffectPlan.build {records := [], procs := [row]} {} { lookup := fun _ _ => effect }
  let backing := plan.backings row.slotTable #[2,4,6]
  let apart := fun pc i => (backing.at? pc i).any fun x =>
    (backing.at? pc 6).any (x.splitApart ·)
  -- Keep the previous prefix across a second trip through the same
  -- instruction. Reducing the width makes it overlap the new tail.
  let repeatCut := proc "repeatCut" row.decl.args #[
    .step (.openWindow ⟨4,0,.lit 0,.reg 1,none⟩) 1 4,
    .step (.call "cut" [] [0,1,2,3] []) 2 4,
    .step (.openWindow ⟨4,2,.lit 0,.reg 1,none⟩) 3 4,
    .step (.bin .sub 1 (.reg 1) (.lit 1)) 1 4, .ret false] row.decl.locals [cut.decl]
  let paths := plan.backings repeatCut.slotTable #[2,3,4]
  let some old := paths.at? 2 4 | return false
  let some x := paths.at? 2 2 | return false
  let some y := paths.at? 2 3 | return false
  return apart 3 2 && apart 3 4 && apart 5 2 && !apart 5 4 && x.splitApart y && !old.splitApart y

#guard nestedCuts
