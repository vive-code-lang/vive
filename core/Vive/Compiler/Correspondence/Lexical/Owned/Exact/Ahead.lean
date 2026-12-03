-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Member
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Approach

/-! From any reached location accessibility and operand typing lead to
a request, release or return. The intervening primitive operations
preserve memory and provider state. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference
variable {g : Checked} {ctx : Session g σ} {prog : Program}

def Continues (ctx : Session g σ) (q : CheckedProc) (m : Memory) (h : σ) (pc : Nat) (s : Slots) (dst : Nat) (t : Slots) :=
  ∀ {events ok slots n k}, Marked.History g ctx.policy ctx.oracle q dst t m h events ok slots n k →
    Marked.History g ctx.policy ctx.oracle q pc s m h events ok slots n k

inductive Boundary (prog : Program) (name : String) (ctx : Session g σ) (q : CheckedProc) (pc : Nat) (s : Slots)
    (m : Memory) : Marked.Observation → Prop where
  | ret (fetch : q.code[pc]? = some (.ret bit)) : Boundary prog name ctx q pc s m (.returned bit (prog.publicSlots name s))
  | call (fetch : q.code[pc]? = some (.step (.call target ts xs ws) y z))
      (pre : prepareCall s xs ws = .ok (some (actual,parents))) (found : Machine.findProc g target = .ok child) :
      Boundary prog name ctx q pc s m (.request (.procedure target) actual)
  | item (fetch : q.code[pc]? = some (.step (.exchange x (.lit i) y) yes no)) (diff : x ≠ y) :
      Boundary prog name ctx q pc s m (.request (.item i) #[s[x]!,s[y]!])
  | text (fetch : q.code[pc]? = some (.step (.host (.textEq x y)) yes no)) :
      Boundary prog name ctx q pc s m (.request .textEq #[s[x]!,s[y]!])
  | release (fetch : q.code[pc]? = some (.step op y z)) (ran : runOp ctx.policy s m op = .ok out)
      (site : Marked.releaseAt q op = some i) (live : liveAt s i = .ok v)
      (one : Marked.effects q op s out = [Marked.Exchange.release (some v)]) (effect : out.mem = Reference.release v m) :
      Boundary prog name ctx q pc s m (.request .release #[some v])

theorem Boundary.next (here : Boundary prog name ctx q pc s m point) (member : Member prog g name q)
    (aligned : Aligned prog g) (past : Running ctx q args pc s m h prior) :
    prog.Next name args (prog.history prior) point := by
  cases here with
  | ret fetch => exact member.finished aligned past fetch
  | call fetch prep target => exact member.invoked aligned past fetch prep target
  | item fetch _ => exact member.replaced aligned past fetch
  | text fetch => exact member.compared aligned past fetch
  | release fetch _ mark live => exact member.dropped aligned past fetch mark live

private theorem regions (regular : ordinary q op) : Typed.TextRegions s m op := by
  unfold Typed.TextRegions
  split <;> first | trivial | simp [ordinary,isText] at regular

theorem silent_of (regular : ordinary q op) (none_ : Marked.releaseAt q op = none) : silent q op := by
  unfold silent
  split <;> simp_all [ordinary,isText,Typed.direct,allowed,plain]

theorem primitive (first : ordinary q op) : allowed q op := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp first).1).1

private theorem Member.reachBy (member : Member prog g name q) (past : Running ctx q args pc s m h prior)
    (acc : Acc (Step g q) (pc,s)) :
    ∃ j t point, Running ctx q args j t m h prior ∧ Boundary prog name ctx q j t m point ∧ Approach ctx.policy q m j t pc s := by
  generalize src : (pc,s) = node at acc
  induction acc generalizing pc s with
  | intro pos _ ih =>
    subst pos
    obtain ⟨_,fetch⟩ := past.reached.fetch
    cases member.instruction fetch with
    | ret => exact ⟨_,_,_,past,.ret fetch,.here⟩
    | item diff => exact ⟨_,_,_,past,.item fetch diff,.here⟩
    | text => exact ⟨_,_,_,past,.text fetch,.here⟩
    | call hit => exact ⟨_,_,_,past,.call fetch rfl hit,.here⟩
    | jump =>
      obtain ⟨j,t,point,at_,where_,more⟩ := ih _ (Step.fromJump past fetch) (past.jump fetch) rfl
      exact ⟨j,t,point,at_,where_,.jump fetch more⟩
    | primitive plain =>
      obtain ⟨out,ran⟩ := past.reached.runs fetch (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp plain).1).2 (regions plain)
      cases changed (primitive plain) past.reached.inert ran with
      | release mark live events effect => exact ⟨_,_,_,past,.release fetch ran mark live events effect,.here⟩
      | text => simp [ordinary,isText] at plain
      | silent abs no effect =>
        have advanced := past.step fetch ran
        rw [no,List.append_nil,effect] at advanced
        obtain ⟨j,t,point,at_,where_,more⟩ := ih _ (Step.fromOp past fetch (silent_of plain abs) ran) advanced rfl
        exact ⟨j,t,point,at_,where_,.op fetch ran no effect more⟩

theorem Member.approaches (member : Member prog g name q) (past : Running ctx q args pc s m h prior) :
    ∃ j t point, Running ctx q args j t m h prior ∧ Boundary prog name ctx q j t m point ∧ Approach ctx.policy q m j t pc s :=
  member.reachBy past (member.terminating pc s)

theorem Member.locatePath (member : Member prog g name q) (aligned : Aligned prog g) (past : Running ctx q args pc s m h prior)
    (signal : prog.Next name args (prog.history prior) point) :
    ∃ j t, Running ctx q args j t m h prior ∧ Boundary prog name ctx q j t m point ∧ Approach ctx.policy q m j t pc s := by
  obtain ⟨j,t,_,at_,request,more⟩ := member.approaches past
  cases (request.next member aligned at_).unique signal
  exact ⟨j,t,at_,request,more⟩

theorem Member.ahead (member : Member prog g name q) (past : Running ctx q args pc s m h prior) :
    ∃ j t point, Running ctx q args j t m h prior ∧ Boundary prog name ctx q j t m point ∧ Continues ctx q m h pc s j t := by
  obtain ⟨j,t,point,at_,request,more⟩ := member.approaches past
  exact ⟨j,t,point,at_,request,fun run => more.follow run⟩

theorem Member.locate (member : Member prog g name q) (aligned : Aligned prog g) (past : Running ctx q args pc s m h prior)
    (signal : prog.Next name args (prog.history prior) point) :
    ∃ j t, Running ctx q args j t m h prior ∧ Boundary prog name ctx q j t m point ∧ Continues ctx q m h pc s j t := by
  obtain ⟨j,t,at_,request,more⟩ := member.locatePath aligned past signal
  exact ⟨j,t,at_,request,fun run => more.follow run⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
