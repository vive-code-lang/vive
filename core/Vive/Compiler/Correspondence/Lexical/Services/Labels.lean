-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Derivation
import Vive.Compiler.Correspondence.Lexical.Services.Live
import Vive.Core.Reference.Library.Search.Safety
import Vive.Compiler.Correspondence.Equality

/-! An independent declaration from a supplied labelled script. Straight
    segments pass their live operands on backedges. Calls use a fresh
    source frame, including its declared views and output roles. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result)
namespace Services

private def reenter (indices : List Nat) (e : Scalar) :=
  indices.zipIdx.foldr (fun (i,j) body =>
    .withVar (.slot i) (.project ⟨j,.atom .word⟩ (.var (.named "live"))) body) e

def Header.transfer (h : Header) (label : Nat) := Scalar.tuple (.lit (label+1).toUInt64 :: h.live.map slot)

private def labelled (s : Frame.Script.Reader) (find : Scripts) (t : FrameType) (marks : Array Header) : Result Block := do
  let views := t.views
  let stop := fun pc => do
    let (h,i) ← marks.toList.zipIdx.find? fun (h,_) => h.pc == pc
    return h.transfer i
  let terminal := fun ok => pure (Scalar.tuple [.lit 0,t.answer ok])
  let enter := fun pc => (readSegment (find.call views) s views terminal stop s.forms.size pc).run' {}
  let first ← match stop 0 with
    | some x => pure x
    | none => enter 0
  let cells ← marks.mapM fun h => do
    if s.fetch h.pc matches some .fault then return none
    return some (reenter h.live (← enter h.pc))
  return .labels (reenter (t.params.words 0) first) cells

structure Provider where
  frame : Core.Proc
  defn : Borrowed.Definition
  exits : Split
  calls : List String
  marks : Array Header

def Scripts.provider (find : Scripts) (name : String) : Result Provider := do
  let body := (← find name).reader
  let sig ← FrameType.read body.frame
  let marks ← headers body sig find
  let code ← labelled body find sig marks
  let inputs := [("live",words (sig.params.words 0).length)]
  let decl : Borrowed.Declaration := ⟨sig.params,inputs,sig.shape,code⟩
  let calls := (List.range body.forms.size).filterMap fun pc => match body.fetch pc with
    | some (.step (.call n ..) ..) => if (find.native n).isNone then some (serviceKey n) else none
    | _ => none
  return ⟨body.frame,⟨decl,some⟩,sig.exits,calls.eraseDups,marks⟩

private def labelSite (s actual : Core.Proc) (pc : Nat) :=
  let found := s.labels.find? (·.2 == pc)
  (found.bind (fun (tag,_) => actual.labels.lookup tag)).getD pc

private def unreachable : Labels.CheckFault := fun q pc => do
  if hit : q.code[pc]? = some .fault ∧ 8 ≤ q.decl.slots.length then
    let proof ← Core.Reference.Library.Search.kernel? q
    return ⟨fun _ _ _ _ seen => by
      obtain ⟨s,shape,visit⟩ := seen.visit
      exact proof.down.no_fault (shape.symm ▸ hit.2) visit hit.1⟩
  none

def Provider.hints (p : Provider) (q : Core.CheckedProc) : Result Hints := do
  let slots := q.decl.slots.map (·.name)
  let homes := fun (live : List Nat) => live.mapM fun i => do
    let some source := p.frame.slots[i]? | throw "unknown provider word"
    let some index := slots.findIdx? (· == source.name) | throw s!"missing '{source.name}'"
    return Core.IR.Arg.reg index
  let parameter := fun (_ : String) => homes (p.defn.decl.params.words 0)
  let label := fun (i : Nat) => do
    let some h := p.marks[i]? | throw "unknown label"
    let dst := labelSite p.frame q.decl h.pc
    let layout := [(Binding.named "live",Home.mk (← homes h.live) (words h.live.length))]
    return Position.mk dst layout
  return {pc := fun _ => .error "expected a label",home := fun _ => .error "expected a live word",parameter,label,impossible := unreachable}

end Services

end Vive.Compiler.Correspondence.Lexical
