-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration
import ViveProofs.Inference.Bodies.Group.Joint

/-! The ordinary phase of module inference closes the constraints
    after reading every body. With no conversion defaults its
    procedure positions keep exactly their principal answers. -/
namespace ViveProofs.Inference.Bodies.Group
open Vive.Surface Vive.Surface.Elaboration Unification

open NumericRequirements
open ViveProofs.Parser (reads_bind)

def solve (work : Array Work) := closeResult (work.mapM infer)

theorem stages (work : Array Work) :
    Parser.Reads (solve work) q rows out ↔ ∃ mid, Parser.Reads (work.mapM infer) q rows mid ∧ Parser.Reads solveConstraints mid () out := by
  simp [solve,closeResult,reads_bind,and_assoc,exists_and_left,exists_and_right]
  exact ⟨fun ⟨_,u,h,⟨_,k⟩,rfl⟩ => ⟨u,h,k⟩,fun ⟨u,h,k⟩ => ⟨_,u,h,⟨_,k⟩,rfl⟩⟩

theorem masked {op : Solve α} : Returns (closeResult ((fun _ => ()) <$> op) q) () ↔
    ∃ v, Returns (closeResult op q) v := by
  have lhs : closeResult ((fun _ => ()) <$> op) = (fun _ => ()) <$> closeResult op := by
    simp [closeResult,←bind_pure_comp,bind_assoc]
  rw [lhs]
  change Returns (EStateM.map _ _ q) () ↔ _
  rw [EStateM.map]
  cases closeResult op q <;> simp [Returns]

def Solvable (q : Problem) (work : Array Work) :=
  PrincipalType (Alternatives q (world q)) (language q work.toList) q.env ()

theorem closes (built : Builds q work) (start : FreshBody q) :
    (∃ rows z, solve work q = .ok rows z) ↔ Solvable q work := by
  have h := ignore_map (fun _ => ()) built
  change Defines (unchanged Unit) _ _ _ _ .group at h
  exact masked.symm.trans (h.close_result start)

theorem solve_iff (profile : Profile allowed q work) (start : FreshBody q) :
    (∃ rows z, solve work q = .ok rows z) ↔ Solvable q work :=
  closes (generates profile) start

theorem preserves (init : FreshBody q) (h : Change q z cs phase) (ok : solveConstraints z = .ok () out) :
    Represents out.store (Model z.store) := by
  have hints := h.same.defaults.trans init.noHints
  have no := h.same.needs.trans init.noRequirements
  have ans := solveConstraints_decides z (represents_model h.ready.valid) (by simp [hints]) (no.symm ▸ normalized_empty)
  rw [ok] at ans
  have eq : Defaults.WithHints (Model z.store) z.defaults = Model z.store := by
    funext σ
    simp [Defaults.WithHints,hints]
  rw [←eq]
  exact ans.1.represents

theorem answers_after {out : Problem} {i : Var} (h : Answers q rule z i select)
    (same : (out.store.typeOf i).1 = (z.store.typeOf i).1) : Answers q rule out i select :=
  ⟨fun t => by rw [same,h.known],by rw [same,h.free]⟩

theorem solved (profile : Profile allowed q work) (start : FreshBody q) (ok : solve work q = .ok rows out) :
    SignatureAnswers q (language q work.toList) out := by
  obtain ⟨z,built,read⟩ := (stages ..).mp ok
  have h := generates profile
  change work.mapM infer q = .ok rows z at built
  rw [built] at h
  obtain ⟨cs,h⟩ := h
  have retained := preserves start h.state read
  have same (i : Var) : (out.store.typeOf i).1 = (z.store.typeOf i).1 := by
    apply Option.ext
    intro ty
    change _ = some ty ↔ _ = some ty
    rw [retained.typeOf,(represents_model h.state.ready.valid).typeOf]
  have results := signature_answers h profile.start.inputs.captures
  exact ⟨fun name f k slot key input => answers_after (results.parameters name f k slot key input) (same _),
    fun name f key => answers_after (results.results name f key) (same _)⟩

theorem group_prefix (ok : solveGroup sources work templates publicNames q = .ok artifact z) :
    ∃ u rows v, Parser.Reads (privateInputs (work.map (·.decl))) q () u ∧ Parser.Reads (solve work) u rows v := by
  unfold solveGroup at ok
  obtain ⟨_,u,first,ok⟩ := (reads_bind ..).mp ok
  obtain ⟨rows,mid,read,ok⟩ := (reads_bind ..).mp ok
  obtain ⟨_,v,done_,_⟩ := (reads_bind ..).mp ok
  exact ⟨u,rows,v,first,(stages ..).mpr ⟨mid,read,done_⟩⟩

/-- The actual shared pass starts with private discovery. A successful
    pass satisfies the source criterion at its post-discovery state. -/
theorem accepted (ok : solveGroup sources work templates publicNames q = .ok artifact z)
    (private_ : privateInputs (work.map (·.decl)) q = .ok () ready)
    (profile : Profile allowed ready work) (fresh_ : FreshBody ready) :
    Solvable ready work ∧ ∃ rows v, Parser.Reads (solve work) ready rows v ∧ SignatureAnswers ready (language ready work.toList) v := by
  obtain ⟨_,rows,v,read,body⟩ := group_prefix ok
  cases EStateM.Result.ok.inj (private_.symm.trans read) |>.2
  exact ⟨(solve_iff profile fresh_).mp ⟨_,_,body⟩,rows,v,body,solved profile fresh_ body⟩

end ViveProofs.Inference.Bodies.Group
