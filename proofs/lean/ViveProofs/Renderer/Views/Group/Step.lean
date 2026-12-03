-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Calls
import ViveProofs.Renderer.Views.Group.Access

/-! Match one instruction of the original machine with the labeled
    C block and its complete call stack. Direct edits preserve the
    bounds of every suspended descriptor. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views (Worker Block)
open Interleaving (Addresses Confined)
variable {p : Checked} {unit : C.TranslationUnit} {im : Image p root sym unit}
variable {f : Member p unit.definitions} {scope : Addresses} {m initial : Memory} {pc : Nat}

private theorem advanced {get : C.Views.Program.Resolver} {w : Worker} {block : Block} (fetch : w.fetch l = some block)
    (eval : C.Views.Block.eval w.vars slots heap block = some (.running next)) :
    C.Views.Program.advance get w ⟨l,slots,heap⟩ ks = .go w next ks := by
  cases block
  case call => cases eval
  all_goals simp [C.Views.Program.advance,fetch,C.Views.step,eval]

private theorem jump {k : Nat} (rule : Rule root all f pc (.jump k) b) : b = .jump (C.label k) := by
  cases rule with
  | plain h => cases b <;> first | contradiction | cases h; rfl
  | scalar h => cases h

private theorem returnAt {flag : Bool} (rule : Rule root all f pc (.ret flag) b) : b = .ret flag := by
  cases rule with
  | plain h => cases b <;> first | contradiction | cases h; rfl
  | scalar h => cases h

private theorem noFault (rule : Rule root all f pc .fault b) : False := by
  cases rule with
  | plain h => cases b <;> contradiction
  | scalar h => cases h

variable (typed : Core.Typing.WellTyped p root notes)
variable (cur : Current im notes policy scope m f start pc s c)
variable (stack : Stack im notes policy scope m f start ks ls)
variable (edits : Confined scope initial m)

abbrev Advances (_cur : Current im notes policy scope m f start pc s c)
    (_stack : Stack im notes policy scope m f start ks ls)
    (_edits : Confined scope initial m) :=
  ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧ Related im notes policy scope initial next
    (C.Views.Program.advance (C.Views.Program.resolve unit.definitions) f.worker ⟨C.label pc,c,m.regions⟩ ls)

include typed in
private theorem transfer (ins : f.proc.code[pc]? = some (.step op y n)) (fetch : f.worker.fetch (C.label pc) = some b)
    (good : atom op) (known : ∀ out, runOp policy s m op = .ok out → Follows b f.worker.vars m c y n out) :
    Advances cur stack edits := by
  obtain ⟨e,raw,act⟩ := activeStep (m := m) good typed (dispatch im) cur.typed ins
  obtain ⟨out,eval,st,change_⟩ := known e raw
  have modified := change_.bytes.weaken cur.permits
  have current : Current im notes policy scope e.mem f start (if e.ok then y else n) e.slots out :=
    ⟨cur.member,cur.gates,nextLabel fetch eval,act,cur.history.op ins raw,C.Views.Normalized.statement cur.normalized eval,st,fun r j h => cur.permits r j (change_.permits _ _ h)⟩
  refine ⟨_,Library.advance_step ins raw,?_⟩
  rw [advanced fetch eval]
  exact .next current (stack.after modified) (edits.trans modified)

include typed in
theorem step : Advances cur stack edits := by
  obtain ⟨_,_,ins,site,_,_,_⟩ := Typed.site typed cur.typed.position.reached
  obtain ⟨b,fetch,rule⟩ := im.site cur.member site cur.live
  cases ins with
  | fault => exact (noFault rule).elim
  | ret flag =>
    obtain ⟨next,go,match_⟩ := returning typed cur stack site edits
    rw [returnAt rule] at fetch
    exact ⟨next,go,by simpa [C.Views.Program.advance,C.Views.step,fetch,Block.eval] using match_⟩
  | jump k =>
    rw [jump rule] at fetch
    have live : labeled f k := nextLabel (slots := c) (heap := m.regions) fetch rfl
    have next : Current im notes policy scope m f start k s c :=
      ⟨cur.member,cur.gates,live,cur.typed.jump typed (dispatch im) site,.jump cur.history site,cur.normalized,cur.storage,cur.permits⟩
    refine ⟨.next ⟨f.proc,k,s⟩ ks m,by simp [Machine.advance,site,pure,Except.pure],?_⟩
    simp [C.Views.Program.advance,C.Views.step,fetch,Block.eval]
    exact .next next stack edits
  | step op y n =>
    cases rule with
    | plain h => exact transfer typed cur stack edits site fetch (atomic h) (fun _ => follows cur.storage h)
    | access plan h => exact transfer typed cur stack edits site fetch (byteAtom h.1) (fun _ => guarded cur stack plan h)
    | field plan h =>
      obtain ⟨_,_,field,room,size⟩ := h
      exact transfer typed cur stack edits site fetch (packedAtom field) fun _ ran =>
        (Packed.transfer cur.storage field (fun off => positioned cur stack plan (room off))
          (fun off => narrow cur plan (size off)) ran).follows
    | scalar h => exact transfer typed cur stack edits site fetch (scalarAtom h) (fun _ => scalar typed cur.typed site cur.storage cur.normalized h cur.history)
    | call child known path =>
      obtain ⟨src,tgt,ran,actual,post⟩ := invoking typed path site known cur stack edits
      refine ⟨src,ran,?_⟩
      simpa [C.Views.Program.advance,fetch,actual] using post

end ViveProofs.Renderer.Views.Group
