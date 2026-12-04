-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Ownership.Termination

open Vive.Compiler.Correspondence
open ViveProofs.Expressions.Resources (Text)
open ViveProofs.Ownership.Termination

private def fixture (text provider : String) : IO Text := do
  let path := "example.vive"
  let graph := Vive.Surface.ModuleGraph.single path text (← IO.ofExcept (Vive.Surface.parseModule path text))
  return .client (.capture (.ofGraph (← Vive.Source.load provider) graph))

private def transfer := "module example;
domain Done = 0..0;
domain Word = 0..255;
resource Numbers using finish;
create(cap:Word) -> Result[Numbers,Done] = vector_init[word];
push(edit vec:Numbers,item:Word) -> Result[Done,Done] = vector_push[word];
join(edit vec:Numbers,edit donor:Numbers) -> Result[Done,Done] = vector_append[word];
finish(take vec:Numbers) -> Result[Done,Done] = vector_drop[word];
pub run() -> Result[Done,Done] {
    using keep a := create(2);
    using keep b := create(1);
    pushed := push(b,1)?;
    moved := join(a,b)?;
    closed := finish(b)?;
    return finish(a);
}"

private def mapping := "module mapping;
pub domain Done = 0..0;
pub domain Word = 0..18446744073709551615;
pub resource Map using finish;
put(edit map:Map,key:Word,value:Word) -> Result[Done,Done] = map_put[word,word];
finish(take map:Map) -> Result[Done,Done] = map_drop[word,word];
pub run(edit map:Map,key:Word,value:Word) -> Result[Done,Done] {
    return put(map,key,value);
}"

run_cmd do
  let tests := "../../surface/tests/"
  let host := "host-ordering/algorithm/"
  let bounded := "iteration/readonly-count-helpers/candidate/application.vive"
  for (file,lib,name) in [
      (host ++ "source.vive",tests ++ host ++ "provider.vive","run"),
      ("records/field-scopes/source.vive","../../core/std/owned_vector.vive","keep"),
      (bounded,"../../core/std/vector_transfer.vive","prefix")] do
    let snap ← ViveProofs.Supplied.Snapshot.load (tests ++ file) lib
    let src ← IO.ofExcept ((Text.client (.capture snap)).read name)
    let _ ← IO.ofExcept (intrinsic src name)
    let _ ← IO.ofExcept (check src name)
    let some q := src.suppliers.procs.head? | throwError "missing provider"
    if (acyclic (supplied src.suppliers) (q.withCode #[.jump 0])).isOk then
      throwError "accepted an infinite provider loop"
  -- A successful provider pop shortens the collection restored by the client.
  let reader := tests ++ "resources/resident-word-count/candidate/source.vive"
  let snap ← ViveProofs.Supplied.Snapshot.load reader "../../core/std/vector_transfer.vive"
  let src ← IO.ofExcept ((Text.client (.capture snap)).read "run")
  let _ ← IO.ofExcept (check src "run")
  let some q := src.suppliers.procs.find? (fun p => (pop? src.suppliers p).isSome) | throwError "missing pop"
  if (pop? src.suppliers (q.withCode #[.step (.take 0 1) 1 1,.ret true])).isSome then
    throwError "accepted a positive reply after a refused take"
  -- The deque receives the updated record through a forwarded helper.
  let deque := tests ++ "stdlib/deque-get/candidate/application.vive"
  let bundle ← ViveProofs.Supplied.Snapshot.load deque "../../core/std/owned_deque.vive"
  let body ← IO.ofExcept ((Text.client (.capture bundle)).read "run")
  let _ ← IO.ofExcept (client body "run")
  let lower := fun q => boxed? (extract (g := body.suppliers)) q 0 3
  let some method := body.suppliers.procs.find? (fun p => (lower p).isSome) | throwError "missing deque take"
  let changed := method.withCode (method.code.map fun ins =>
    match ins with | .step (.stake ..) y _ => .jump y | op => op)
  if (lower changed).isSome then throwError "accepted a deque pop with every cell retained"
  -- Append relies on the representation of both vector inputs.
  let file := tests ++ "collections/retained-forwarders/alias/entry.vive"
  let input ← ViveProofs.Supplied.Snapshot.load file "../../core/std/vector_transfer.vive"
  let model ← IO.ofExcept ((Text.client (.capture input)).read "bag.append")
  let auth ← IO.ofExcept (Models.check model "bag.append")
  unless decide (auth.inputs = Models.Append.roles) do throwError "wrong input requirements for append"
  let some raw := model.suppliers.findProc? ":provider:vector_append<word>" | throwError "missing vector append"
  let skipped := raw.withCode (raw.code.set! 2 (.jump 3))
  if (Models.Append.check model.suppliers skipped).isSome then throwError "allowed transfer without reservation"
  -- Constructing both owners satisfies the transfer premises inside the client.
  let input ← fixture transfer "../../core/std/vector_transfer.vive"
  let value ← IO.ofExcept (input.read "run")
  let needed ← IO.ofExcept (Models.check value "run")
  unless needed.inputs.isEmpty do throwError "required a locally constructed vector as input"
  -- Map update relies on a valid map and two word inputs.
  let input ← fixture mapping "../../core/std/owned_hash_map.vive"
  let catalog ← IO.ofExcept (ViveProofs.Expressions.Resources.check (input.read "run") (input.prepare.map Prod.fst) "run" "run")
  let proof ← IO.ofExcept (Models.verified catalog.verified)
  unless proof.inputs.any (·.model == Models.mapModel) do throwError "missing map representation"
  let extra := Models.InputTypes.residual catalog.graph.records catalog.verified.worker.decl proof.inputs
  unless decide (extra = [Models.contains Models.mapModel 0]) do throwError "unexpected map update input requirements"
  let _ ← IO.ofExcept (Models.preserved catalog.verified (fun _ => [Models.contains Models.mapModel 0]))
  if (Models.preserved catalog.verified (fun _ => [Models.contains Models.vector 0])).isOk then
    throwError "claimed a vector after returning a map"
  -- Doubling requires both a positive starting point and a guard against wrapping.
  let doubling := method.withCode #[.step (.set 0 (.lit 1)) 1 1,
    .step (.cmp .le (.reg 0) (.lit 0x7fffffffffffffff)) 2 3,
    .step (.bin .add 0 (.reg 0) (.reg 0)) 1 1,.ret true]
  let decideLoop := loops ranked (supplied body.suppliers)
  let _ ← IO.ofExcept (decideLoop doubling)
  let zeroStart := doubling.withCode (doubling.code.set! 0 (.step (.set 0 (.lit 0)) 1 1))
  if (decideLoop zeroStart).isOk then throwError "accepted a repeated zero"
  let wraps := doubling.withCode (doubling.code.set! 1 (.jump 2))
  if (decideLoop wraps).isOk then throwError "accepted an unguarded wrapping double"
  -- A selected tag determines whether a syntactic refusal cycle is reachable.
  let tagged := method.withCode #[.step (.inject 1 0 [0]) 1 1,.step (.caseOf 1 0 [0] false) 2 1,.ret true]
  let propagate := fun q => (Propagation.inspect (checkWorkers body.suppliers) Propagation.builtin 8 q 0
    #[.any,.vacant]).run.run' 16
  let _ ← IO.ofExcept (propagate tagged)
  let mismatch := tagged.withCode (tagged.code.set! 0 (.step (.inject 1 1 [0]) 1 1))
  if (propagate mismatch).isOk then throwError "accepted an unmatched tag repeating forever"
  -- A private constructor produces either one of two stored owners.
  let choice := tests ++ "resources/stored-choice/surface/"
  let stored ← ViveProofs.Supplied.Snapshot.load (choice ++ "client.vive") (choice ++ "provider.vive")
  let model ← IO.ofExcept ((Text.client (.capture stored)).read "run")
  unless (Models.Produced.discover model "run").isSome do throwError "missing constructed resource family"
  -- Re-entering the same source phase with identical bindings has no descent.
  let cyclic : Marked.Protocol := .enter ⟨[.literal 1],[]⟩ fun _ => .again [⟨0,.input 0⟩]
  let loop := {src.program with source := fun _ => none,operations := fun _ => some cyclic}
  if (Lexical.Owned.Exact.Termination.intrinsic loop [] "run").isOk then
    throwError "accepted an infinite lexical loop"
