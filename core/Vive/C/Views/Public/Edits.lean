-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Public.Parser

namespace Vive.C.Views.Public

/-- Word pointers in the input prefix name editable worker slots.
    Trailing word pointers receive the staged results on success.
    Both appear, in pointer order, in the public range tests. -/
structure Edits where
  call : Wrapper
  words : List (Nat × String)
  taken : List (Nat × String)

def Edits.slots (e : Edits) := e.words.map Prod.fst
def Edits.sources (e : Edits) := e.taken.map Prod.fst
def Edits.captures (e : Edits) := (e.slots.filter fun i => e.call.inputs[i]?.any (!·.pointer)) ++ e.sources
def Edits.ranges (e : Edits) : Wrapper :=
  {e.call with outputs := (e.words ++ e.taken).map (fun _ => Kind.word) ++ e.call.outputs}
def Edits.aligned (e : Edits) (a : Addresses) :=
  (List.range e.words.length).all fun i => (a.result i).toNat % 8 == 0
/-- A group has one writable input and zero-based result indices. In
    a word entry the input is pointer zero and the results follow it. -/
private def physical : Region → Region
  | .view .. => .result 0
  | .result i => .result (i+1)

private def groupedWords (a : Addresses) : Addresses :=
  ⟨fun _ => a.result 0,fun _ => 8,fun i => a.result (i+1)⟩

def Edits.guarded (e : Edits) :=
  match e.call.grouped with
  | none => Covers e.ranges.regions e.call.tests
  | some g => g.edit ∧ e.ranges.regions = g.regions.map physical ∧ Coverage g.regions (some g) e.call.tests

instance (e : Edits) : Decidable e.guarded := by unfold Edits.guarded; split <;> infer_instance

def Edits.admit (e : Edits) (a : Addresses) (h := Helpers.specified) :=
  e.aligned a && match e.call.grouped with
    | none => passed a e.call.tests h
    | some g => allowed (groupedWords a) (some g) e.call.tests h

theorem Edits.linked (e : Edits) (ok : e.guarded) (h : Helpers.Linked lib) (a : Addresses) :
    e.admit a lib ↔ e.aligned a ∧ Admitted a e.ranges.regions := by
  unfold guarded at ok
  unfold admit
  cases form : e.call.grouped <;> simp only [form,Bool.and_eq_true] at ok ⊢
  · rw [ok.linked h]
  · rename_i g
    obtain ⟨edit,layout_,checks⟩ := ok
    rw [checks.linked h,layout_]
    apply and_congr_right
    intro _
    apply Admitted.reindex
    · intro v hit
      cases v with
      | result _ => rfl
      | view k w =>
        simp [Grouped.regions,Grouped.view] at hit
        rw [hit.2,edit]
        rfl
    · intro v hit
      cases v with
      | result _ => rfl
      | view k w =>
        simp [Grouped.regions,Grouped.view] at hit
        rw [hit.2,edit]
        rfl
    · intro v hv w hw
      cases v <;> cases w <;> simp [Grouped.regions,Grouped.view,physical] at hv hw ⊢
      simp [hv,hw]

namespace Parser

private def alignment (ts : Scalar.Tokens) (name : String) : Option Scalar.Tokens := do
  let .name op :: rest := ts | none
  guard (op == "VV_IF_INVALID" || op == "if")
  let .name ptr :: tail ← Scalar.Header.consume "((uintptr_t)" rest | none
  guard (ptr == name)
  Scalar.Header.consume "% alignof(uint64_t)) return false;" tail

/-- The alignment tests identify the edited prefix of the word
    pointers. Consume the checks before and after this prefix. -/
private def alignments (cells : List (Nat × Scalar.Variable)) (ts : Scalar.Tokens) : List Nat × Scalar.Tokens := Id.run do
  let mut ids := []
  let mut rest := ts
  for (i,v) in cells do
    let some tail := alignment rest v.name | break
    ids := i :: ids
    rest := tail
  return (ids.reverse,rest)

private def wordGuards (cells : List (Nat × Scalar.Variable)) (r : Guards.Reader) (ts : Scalar.Tokens) :=
  let (early,_,before,ts) := r.parse ts
  let (edits,ts) := alignments cells ts
  let (later,_,after,ts) := r.parse ts
  (early ++ later,edits,before ++ after,ts)

private def groupedExtent (bytes : Guards.Extent) : Guards.Extent := fun ts => do
  let (.result j,rest) ← bytes ts | none
  return (if j == 0 then .view 0 true else .result (j-1),rest)

/-- The wrapper can publish taken inputs directly, in source result order. -/
private def assigned (names : List String) : List Scalar.Variable → Scalar.Tokens → Option (List (Nat × String))
  | [],ts => if Scalar.Parser.stores [] ts then some [] else none
  | v::vs,.symbol "*" :: .name dst :: .symbol "=" :: .name src :: .symbol ";" :: ts => do
    guard (v.name == dst)
    return (← names.findIdx? (· == src),dst) :: (← assigned names vs ts)
  | _,_ => none

def editWords (text : String) : Option Edits := do
  let (sig,cells,ts) ← editDeclaration text
  let bytes := extent {sig with outputs := cells.map Prod.snd}
  let reject := Scalar.Parser.Tuple.decline none
  let read := wordGuards cells
  let (group,cached,edits,tests,ts) ← if ts matches .name "const" :: _ then do
    let names := cells.tail.map (fun p => p.2.name)
    let (g,ids,shape,rest) ← grouped 0 true names {bytes := groupedExtent bytes,reject} ts read
    guard (shape.length == 1)
    pure (some g,ids,shape,rest)
    else pure (none,read {bytes,reject} ts)
  let names := (cells.take edits.length).map (fun (i,v) => (i,v.name))
  let outputs := (cells.drop edits.length).map Prod.snd
  let n := sig.inputs.length - outputs.length
  guard (sig.inputs.drop n == outputs.map (fun v => wordInput v.name))
  let sig := {sig with inputs := sig.inputs.take n,outputs}
  if names.isEmpty then
    guard (!outputs.isEmpty && (← inputKinds sig.inputs).all (· == .word))
    let (c,tail) ← workerCall sig cached ts []
    guard (c.staged.isEmpty && c.actuals.all (!·.pointer))
    let order ← assigned (sig.inputs.flatMap Objects.Public.Formal.names) outputs (← reject tail)
    let w : Wrapper := ⟨sig.name,c.target,List.replicate n ⟨.word,false⟩,[],none,tests,group,c.status,false,none,[]⟩
    return ⟨w,[],order⟩
  let call ← finish sig false group cached tests ts (names.map Prod.snd)
  return ⟨call,names,[]⟩

end Parser
end Vive.C.Views.Public
