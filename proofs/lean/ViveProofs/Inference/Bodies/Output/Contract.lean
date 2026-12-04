-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Output.ReadOnly
import ViveProofs.Inference.Bodies.Setup.Order

/-! The emitted types agree with the frozen signature table. Each
    result follows the ordered parameters at its source address. -/
namespace ViveProofs.Inference.Bodies.Output
open Vive.Surface Vive.Surface.Elaboration Unification

open Persistence (Recorded)
open ViveProofs.Effects.Generation (Sequence)
open Headers (specification)

theorem recorded_position (h : Recorded q f) (hit : q.signatures[f.decl.name.text]? = some sig) (i : Nat) :
    Headers.readPosition q (f.decl.name.text,i) = (Persistence.positions f)[i]? := by
  have eq := h.positions
  rw [Persistence.header_name hit] at eq
  have found := congrArg (fun xs : List (Option Ty) => xs[i]?) eq
  unfold Headers.readPosition Headers.reference
  simp only [hit,Option.bind_some]
  simp only [List.getElem?_map] at found
  change ((Headers.refs sig)[i]?).bind (Persistence.query q.store) = _
  have joined := congrArg (fun o : Option (Option Ty) => o.bind id) found
  cases left : (Headers.refs sig)[i]? <;> cases right : (Persistence.positions f)[i]? <;>
    simp only [left,right] at joined <;> exact joined

theorem recorded (ok : Sequence (Instances.emit plan ts) xs q ys z) :
    Persistence.Progress q z ∧ ∀ f ∈ ys, Recorded z f := by
  induction ok with
  | nil => exact ⟨.refl _,by simp⟩
  | cons h rest ih =>
    rw [List.forall_mem_cons]
    exact ⟨((Persistence.emit_keeps ..).success h).then ih.1,(Persistence.emit_recorded h).grow ih.1,ih.2⟩

def Named (work : Array Work) (q : Problem) :=
  ∀ w ∈ work, ∃ sig, q.signatures[w.decl.name.text]? = some sig ∧ Group.labels sig.params.toList = Group.names w

theorem names (supply : Headers.Supplies work env ts answer) (src : Setup.Profile (specification work env ts) work answer)
    (run : Setup.Computes work env ext ts rows out) : Named work out := by
  obtain ⟨checker,z,prep,load,solve⟩ := run
  have ins := Setup.installation (Headers.prepared prep).catalog load
  have p := Setup.profile prep ins (Setup.answers supply prep load) src
  obtain ⟨u,init,test⟩ := (Group.stages ..).mp solve
  have pres := (ViveProofs.Effects.Generation.Relates.array_mapM _ _ (fun w _ => Persistence.infer_keeps w)).success init
  intro w mem
  obtain ⟨sig,t,entry⟩ := (p.rows w mem).header
  exact ⟨sig,by rw [(Persistence.solve_keeps.success test).signatures,pres.signatures]; exact entry.lookup, entry.names⟩

def source (w : Work) := (w.path,w.decl)
def location (f : CheckedFunction) := (f.path,f.decl)
def Aligned (work : Array Work) (fs : Array CheckedFunction) := fs.toList.map location = work.toList.map source

theorem Aligned.original (h : Aligned work fs) (mem : f ∈ fs) : ∃ w ∈ work, location f = source w := by
  have hit : location f ∈ work.toList.map source := by rw [←h]; exact List.mem_map_of_mem (Array.mem_toList.mpr mem)
  obtain ⟨w,yes,eq⟩ := List.mem_map.mp hit
  exact ⟨w,Array.mem_toList.mp yes,eq.symm⟩

theorem Aligned.emitted (h : Aligned work fs) (mem : w ∈ work) : ∃ f ∈ fs, location f = source w := by
  have hit : source w ∈ fs.toList.map location := by rw [h]; exact List.mem_map_of_mem (Array.mem_toList.mpr mem)
  obtain ⟨f,yes,eq⟩ := List.mem_map.mp hit
  exact ⟨f,Array.mem_toList.mp yes,eq⟩

theorem location_key (h : location f = source w) : f.decl.name.text = w.decl.name.text := congrArg (fun x => x.2.name.text) h

theorem location_of_emit (ok : Parser.Reads (Instances.emit plan ts row) q f z) : location f = source row.work := by
  unfold Instances.emit at ok
  obtain ⟨f,_,read,final⟩ := (Parser.reads_bind ..).mp ok
  cases final
  have h := ViveProofs.Effects.Generation.finish_row read
  exact Prod.ext h.path h.decl

theorem location_of_infer (ok : Parser.Reads (infer w) q row z) : source row.work = source w := by
  obtain ⟨_,_,_,build⟩ := Persistence.infer_entry ok
  rw [Persistence.generate_source build]

theorem aligned (run : Setup.Computes work env ext ts rows q)
    (emit_ : Parser.Reads (rows.mapM (Instances.emit plan ts)) q fs z) : Aligned work fs := by
  obtain ⟨_,_,_,_,solve⟩ := run
  obtain ⟨_,read,_⟩ := (Group.stages ..).mp solve
  have built := (Sequence.array read).project source (fun r => source r.work) location_of_infer
  exact ((Sequence.array emit_).project (fun r => source r.work) location location_of_emit).trans built

end ViveProofs.Inference.Bodies.Output
