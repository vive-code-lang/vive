-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.Adapter.Lending
import Vive.Core.Reference.Library.WordVector.Methods
import Vive.Core.Reference.Library.ByteCopy.Methods
import Vive.Core.Reference.Library.WordVector.Indexed
import Vive.Core.Reference.Library.Collection.Dense.Methods
import Vive.Core.Reference.Library.Collection.Methods.Allocation
import Vive.Core.Reference.Library.Collection.Methods.Capacity
import Vive.Core.Reference.Library.Collection.Methods.Linked
import Vive.Core.Reference.Library.Collection.Methods.Storage
import Vive.Core.Reference.Library.VectorDrain.Methods
import Vive.Core.Reference.Library.VectorInto.Methods
import Vive.Core.Reference.Library.WordVector.Read.Reader
import Vive.Core.Reference.Library.Collection.Dense.Query
import Vive.Core.Reference.Library.WordVector.Capacity.Reader
import Vive.Core.Reference.Library.WordVector.Insert.Reader
import Vive.Core.Reference.Library.WordVector.Erase.Reader
import Vive.Core.Reference.Library.WordVector.Transfer.Reader
import Vive.Core.Reference.Library.WordVector.Resize.Reader

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library

private def anchor : String → String
  | "vector_init" | "vector_len" | "vector_push" | "vector_push_reserved" | "vector_pop"
  | "vector_reserve" | "vector_reserve_exact" | "vector_shrink_to" | "vector_shrink_to_fit"
  | "vector_release" | "vector_drop" | "vector_release_empty" | "vector_append" | "vector_split_off" => "S-LIBRARY-023"
  | "vector_capacity" => "S-LIBRARY-025"
  | "vector_get" | "vector_copy_at" | "slice_get" => "S-LIBRARY-026"
  | "vector_is_empty" | "vector_compare_at" => "S-LIBRARY-027"
  | "vector_insert" | "vector_insert_reserved" | "vector_remove" | "vector_swap_remove" => "S-LIBRARY-028"
  | "vector_replace" | "vector_exchange" => "S-LIBRARY-031"
  | "vector_swap" | "vector_clear" | "vector_truncate" => "S-LIBRARY-039"
  | "vector_iter" | "vector_iter_clone" | "vector_iter_len" | "vector_iter_next" | "vector_iter_next_back"
  | "vector_into_slice" | "vector_drain_slice" => "S-LOAN-003"
  | _ => "VC-007"

private def collectionMethod (proc : CheckedProc) : Adapter.Raw.Registry
  | "vector_from_slice",[_] => some (Collection.Cloning.Repeat.method proc)
  | "vector_compare_at",[.word] => some WordVector.Indexed.method
  | "vector_init",[_] => some (WordVector.Methods.initAt (proc.decl.args.head?.any (·.live)))
  | name,types =>
    [WordVector.Methods.get,Collection.Dense.Methods.registry,VectorInto.Methods.registry,
     VectorDrain.Methods.registry,Collection.Methods.Windows.registry,Collection.Methods.Capacity.registry,
     Collection.Methods.Storage.registry,Collection.Methods.Linked.registry,ByteCopy.Methods.registry].findSome? (fun get => get name types) <|>
      Collection.Methods.Allocation.registry (proc.decl.args.head?.any (·.live)) name types

def collectionCaller? (p : Checked) (proc : CheckedProc) (name : String) (types : List Ty) : Option JsonOutput.Value := do
  let some rule := collectionMethod proc name types | none
  let family := if name.startsWith "vector_" then "vector."
    else if name.startsWith "slice_" then "slice." else ""
  return operation (anchor name) (family ++ name.drop family.length) (← method? p proc rule)

private def shared : Ty → Option (String × Ty × {s // Collection.Laws.dense s})
  | .slice t => some ("slice.",t,⟨Collection.Sequence.view,by trivial⟩)
  | .ref (.buf t) => some ("vector.",t,⟨Collection.Sequence.buffer,by trivial⟩)
  | _ => none

/-- Direct syntax needs no named callee. The signature selects the
    candidate, then the reader proves the result on both exits. -/
def indexedRead? (p : Checked) (proc : CheckedProc) : Option JsonOutput.Value := do
  let (src,true)::(Ty.word,true)::results := proc.decl.args.map (fun x => (x.ty,x.live)) | none
  let (family,t,s) ← shared src
  let claim (op : String) (rule : Adapter.Raw.Contract) :=
    (method? p proc rule).map (operation "S-LIBRARY-026" (family ++ op))
  let tagged (format : Collection.Dense.Edit.Format) := claim "get" (Collection.Methods.Windows.tagged s.val s.property (t == .word) format)
  match results with
  | [(dst,false)] =>
    if dst == .ref t then claim "get" (Collection.Methods.Windows.get s.val s.property)
    else if dst == t then claim "copy_at" (Collection.Methods.Windows.copyAt s.val s.property (t == .word))
    else if let .named .. := dst then Collection.Dense.Edit.Format.sums.findSome? tagged else none
  | [(.word,false),(.word,false)] => if t == .word then tagged .pair else none
  | _ => none

open ProofReport
open JsonOutput (Value)
open Collection.Dense.Edit (Format)
open Collection.Dense.Edit.Format (Flow)

private def replyClaim : Format → Flow → String
  | .pair,.offer => "It keeps the offer and returns (0, 0) on success or (1, 0) on refusal"
  | .optional,.offer => "It consumes the offer. Tag 0 means success. Tag 1 returns the refused item"
  | .result,.offer => "It consumes the offer. Tag 0 carries zero on success. Tag 1 returns the refused item"
  | _,.exchange => "It consumes the item slot. Tag 0 carries the displaced item. Tag 1 returns the refused item"
  | f,k =>
    let item := if k == .status then "zero" else "the result"
    if f == .optional then s!"Tag 1 carries {item} on success. Refusal returns tag 0 alone"
    else s!"Tag 0 carries {item} on success. Refusal returns tag 1 and zero"

/-- Reuse the modeled SDK exits only with a proof that the whole
    caller encodes those exact exits, including its final memory. -/
private def taggedIn (frame : Option Adapter.Layout) (name : String) (m : Adapter.Raw.Contract) (f : Format) (k : Flow)
    {I : Type} {input : I → m.Input} {p : Checked} {proc : CheckedProc}
    (proof : Adapter.Implementation (fun i => f.returned (frame.elim id Adapter.Layout.apply (m.spec (input i))) k) p proc) : Value :=
  let reply := "The caller returns normally. " ++ replyClaim f k ++ ". The remaining claims describe the modeled operation before reply encoding"
  let text := if frame.isSome then
    {m.meaning with input := "One-field vector records wrap " ++ m.meaning.input.decapitalize} else m.meaning
  operation (anchor ("vector_" ++ name)) ("vector." ++ name) (methodReport text proof (some reply))

private abbrev tagged := taggedIn none

private def vectorMetadata (p : Checked) (proc : CheckedProc) (frame : Option Adapter.Layout := none) : Option Value := do
  let (_,true)::out := proc.decl.args.map fun s => (s.ty,s.live) | none
  -- A total query has no refusal branch to distinguish encodings.
  -- Use the declared sum or the ordinary tag-zero reply.
  let f ← (Format.outputs p out).head?
  for q in [Collection.Dense.Query.len,.capacity,.isEmpty] do
    let some d := f.adapt? frame (q.contract.paths p).family (fun _ _ => ⟨_,rfl⟩) proc | continue
    match q with
    | .len => return taggedIn frame "len" (Collection.Methods.Storage.count .dense true) f .extract d
    | .capacity => return taggedIn frame "capacity" (Collection.Methods.Storage.capacity .dense) f .extract d
    | .isEmpty => return taggedIn frame "is_empty" (Collection.Methods.Storage.empty .dense) f .extract d
  none

private def vectorInit (p : Checked) (proc : CheckedProc) : Option Value := do
  for f in Collection.Dense.Edit.allocationReplies p proc do
    if let some d := f.read? ((WordVector.Capacity.Init.plan true).paths p) (fun _ _ => ⟨_,rfl⟩) proc then
      return tagged "init" (WordVector.Methods.initAt true) f .extract d
  none

private def vectorTransfer (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Transfer.Operation.all do
    let some d := WordVector.Transfer.certify? p proc q | continue
    match q with
    | .append => return tagged "append" Collection.Dense.Methods.append d.form .status d.worker
    | .splitOff => return tagged "split_off" Collection.Dense.Methods.split d.form .extract d.worker
  none

private def vectorReplace (p : Checked) (proc : CheckedProc) : Option Value := do
  for form in Collection.Dense.Edit.itemShapes p proc 1 do
    let f := form.format
    let w := form.scalar
    if let some d := Collection.Indexed.replace? w f p proc then
      return tagged "replace" (Collection.Methods.Windows.displaced true w) f .extract d
    let change := Collection.Indexed.changes false w p
    let flows := if f == .result then [Flow.status,.exchange] else [.status]
    for k in flows do
      if let some d := f.read? change (fun _ _ => ⟨_,rfl⟩) proc k then
        return tagged "exchange" (Collection.Methods.Windows.displaced false w) f k d
  none

private def vectorResize (p : Checked) (proc : CheckedProc) : Option Value := do
  let d ← WordVector.Resize.certify? p proc
  let name := if d.exactGrowth then "resize_exact" else "resize"
  return tagged name (WordVector.Methods.resize d.form.scalar d.exactGrowth) d.form.format .status d.worker

private def vectorDedup (p : Checked) (proc : CheckedProc) : Option Value := do
  let (t,out) ← Collection.Dense.Edit.receiver? proc 0
  for f in Format.outputs p out do
    match t with
    | .word =>
      if let some d := WordVector.Dedup.words? p proc f then
        return tagged "dedup" WordVector.Methods.dedup f .status d
    | .owner =>
      if let some d := WordVector.Dedup.owners? p proc f then
        return tagged "dedup" WordVector.Methods.dedupOwners f .status d
    | _ => break
  none

private def vectorCapacity (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Capacity.Operation.public do
    if let some d := WordVector.Capacity.certify? p proc q then
      let raw := Collection.Methods.Capacity.vector q.mode
      return tagged q.name raw d.form.format .status d.worker
  none

private def vectorEdit (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Edit.Operation.all do
    if let some d := WordVector.Edit.certify? p proc q then
      return tagged q.name (WordVector.Methods.edit q d.form.scalar) d.form.format q.flow d.worker
  none

private def vectorErase (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Erase.Operation.all do
    let some d := WordVector.Erase.certify? p proc q | continue
    match q with
    | .remove => return tagged q.name (WordVector.Methods.remove d.form.scalar) d.form.format .extract d.worker
    | .truncate => return tagged q.name WordVector.Methods.trim d.form.format .status d.worker
    | .clear => return tagged q.name WordVector.Methods.clear d.form.format .status d.worker
  none

private def vectorInsert (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Insert.Operation.all do
    if let some d := WordVector.Insert.certify? p proc q then
      let raw := WordVector.Methods.insertion q.grow q.indexed d.form.scalar
      return tagged q.name raw d.form.format .offer d.worker
  none

private def vectorRelease (p : Checked) (proc : CheckedProc) : Option Value := do
  let (_,[(Ty.named name _,false)]) ← Collection.Dense.Edit.receiver? proc 0 | none
  for f in Format.alternatives p name do
    if let some d := f.read? (flow:=.offer) (Collection.Dense.releasing p) (fun _ _ => ⟨_,rfl⟩) proc then
      return tagged "release_empty" (Collection.Methods.Storage.finish .dense) f .offer d
  none

private def vectorReadClaim : WordVector.Read.Query → String
  | .find .pair => "Returns Found with the first matching index, or Missing if the key never occurs"
  | .find .result => "Tag 0 carries the first matching index, or tag 1 carries zero if the key never occurs"
  | .find .optional => "Tag 1 carries the first matching index, or tag 0 alone if the key never occurs"
  | .contains none => "Returns one if the key occurs in the live prefix and zero otherwise"
  | .contains (some .optional) => "Tag 1 carries one if the key occurs in the live prefix and zero otherwise"
  | .search _ => "Tag 0 carries the first matching index. A miss returns tag 1 alone. The third alternative is unreachable"
  | .member _ => "Tag 0 carries one if the key occurs in the live prefix and zero otherwise"
  | .contains _ => "Returns Ok(true) exactly when the key occurs in the live prefix"

private def vectorRead (p : Checked) (proc : CheckedProc) : Option Value := do
  let d ← WordVector.Read.certify? p proc
  let ns := "Vive.Core.Reference.Library.WordVector."
  let search := ["Read.Certificate.read","Find.Certificate.finds","Buffer.first","Buffer.contains"]
  let spec := proved (search.map (ns ++ ·))
    [vectorReadClaim d.form,"Preserves the vector view, scalar snapshots and the entire memory, including allocation counters"]
    ["A word vector with live length ≤ backing capacity < 2^64, word scalar inputs and fresh outputs"]
  return linearBound "S-LIBRARY-027" ("vector." ++ d.form.name) spec d.worker.cost "earlier word"

def vectorValue? (p : Checked) (proc : CheckedProc) (elem : Ty) : Option Value := do
  let view := Adapter.Raw.reframe 2 fun i x => if i = 0 then Adapter.Raw.wrapper proc x else x
  if let some d := vectorMetadata p proc view then return d
  if elem == .word then
    if let some d := vectorRead p proc then return d
  let owners := Adapter.Raw.reframe 2 fun _ v => .box v
  let d ← Format.result.adapt? owners (Collection.Dense.Append.paths p).family (fun _ _ => ⟨_,rfl⟩) proc .status
  return taggedIn owners "append" Collection.Dense.Methods.append .result .status d

def vector? (p : Checked) (proc : CheckedProc) : Option Value :=
  match proc.decl.args.head?.map (fun s => s.ty) with
  | some (Ty.ref (.buf e)) => vectorMetadata p proc <|> (if e == .word then vectorRead p proc else none)
  | some (Ty.buf _) =>
    vectorEdit p proc <|> vectorCapacity p proc <|> vectorReplace p proc <|>
      vectorInsert p proc <|> vectorErase p proc <|> vectorTransfer p proc <|>
      vectorResize p proc <|> vectorDedup p proc <|> vectorRelease p proc
  | some Ty.word => vectorInit p proc
  | _ => none

end Vive.Compiler.Coverage.Libraries
