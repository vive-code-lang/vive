-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Plan
import Vive.C.Sync.Lock.Typed.Physical
import Vive.C.Sync.Lock.Typed.History
import Vive.C.Sync.Runtime.Storage

/-! Complete the typed source caller for a supplied finite sequence of lock errors, try-lock results and close observations. The result, logical packet transcript, physical shared table, independent atom table and reference reservation credits are all accounted for. The instruction priorities and admission policy are arbitrary. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference Interleaving
open Callback.Workers (Term)
open Core.Reference.Library.Adapter (Env)
open Segments (Clock span)
open Scheduler (World Activation)
variable {cfg : Config} {b : Bool} {x : Sample cfg b} {p : Core.Checked}
open Runtime (Installed driver)
variable {lib : Installed text} {e : Runtime.Choices}

variable {r : Ref p} {w : World} {h : Host} {t : Thread}

def Receipt (lib : Installed text) (e : Services) (p : Core.Checked) (q : Core.CheckedProc) (policy : Core.RunPolicy)
    (options : Options) (banks : Array System.Row) (admit : Permit) (clock : Clock) (w : World) (h : Host)
    (n : UInt64) (val : Option UInt64) (trace : List (Message UInt64)) :=
  ∃ len slots kept v k,
    Hosted.run (driver lib e) p options policy (Execution.start q #[some (.word n),none] banks) (w,h) (span clock 0 len) admit =
      .ok (.returned (.returned val.isSome slots) noGrants kept,v,k) ∧
    slots[0]? = some (some (.word n)) ∧ slots[1]? = some (val.map Value.word) ∧
    v.memory = returnedMem w.memory ∧ Runtime.Restored h k ∧ history k = history h ++ packets trace ∧
    Stream lib e policy ⟨w.memory,h⟩ trace ⟨v.memory,k⟩

private theorem slot_eq (x : Sample cfg b) (v : Option Term) :
    (env x).value (slot v) = (v.map x.eval).map Value.word := by cases v <;> first | rfl | exact word _ _

private theorem output {u : Head p} (yes : reports val (some u)) (out : u.at (env x) t) :
    ∃ slots bs, t = .returned (.returned (val.map x.eval).isSome slots) noGrants bs ∧
      slots[0]? = some (some (.word x.n)) ∧ slots[1]? = some ((val.map x.eval).map Value.word) := by
  cases u
  · contradiction
  · rename_i flag cells_
    obtain ⟨rfl,a,b⟩ := of_decide_eq_true yes
    obtain ⟨bs,rfl⟩ := out
    refine ⟨(env x).slots cells_,bs,by simp,?_,?_⟩
    · simp only [Env.slots,Array.getElem?_map,a,Option.map_some,word]; rfl
    · simp only [Env.slots,Array.getElem?_map,b]
      exact congrArg some (slot_eq x val)

private theorem actual (k : PathKind) :
    ((symbol cfg (cfg.compare n)).answer k).map (Lock.env n ids).eval = (values cfg n ids).answer k := by
  cases k <;> first | rfl | (rename_i _ flag _; cases flag <;> rfl)

theorem Plan.returns (pl : Plan r cfg) (ok : Valid policy w.memory h.heap ids k)
    (given : Provides lib e h.heap actor h (messages (values cfg n ids) k)) (clock : Clock) :
    Receipt lib e p r.body policy opt banks admit clock w h n ((values cfg n ids).answer k) (messages (values cfg n ids) k) := by
  let sample : Sample cfg (cfg.compare n) := ⟨n,ids,rfl,policy,w.memory⟩
  let v := symbol cfg (cfg.compare n)
  have path : reports (v.answer k) (route r cfg (cfg.compare n) (messages v k)) := pl.valid _ k
  cases selected : route r cfg (cfg.compare n) (messages v k) with
  | none => simp [selected,reports] at path
  | some a =>
    rw [selected] at path
    have offers_ := steps (cfg := cfg) (n := n) (actor := actor) lib.shared ok
    obtain ⟨last,raw,final_⟩ := offers_.stream (host := ⟨w.memory,h⟩) rfl given
    have typed : Stream lib e policy ⟨w.memory,h⟩ (mapped sample (messages v k)) last := by
      change Stream lib e policy _ ((messages v k).map (Message.map (Lock.env n ids).eval)) last
      rw [interpreted]; exact raw
    obtain ⟨len,u,v',ran,end_,memory⟩ := runs (x := sample) (options := opt) (admit := admit) (banks := banks) (w := w)
      pl.1 selected typed rfl clock
    obtain ⟨slots,bs,rfl,in_,out⟩ := output path end_
    have val : (v.answer k).map (sample.withMem last.mem).eval = (values cfg n ids).answer k := actual k
    rw [val] at out ran
    refine ⟨len,slots,bs,v',last.host,ran,in_,out,memory.trans (congrArg Store.mem final_),?_,raw.log,?_⟩
    · exact ⟨congrArg Store.table final_,raw.words⟩
    · rw [memory]; exact raw

end Vive.C.Sync.Lock.Typed
