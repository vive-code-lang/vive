-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorInto.Model

/-! In a scan one vacancy belongs to the pending earlier resident.
    A comparison owns two vacancies and lends neither resident. The
    remaining gaps count duplicates omitted from the initialized prefix. -/
namespace Vive.Core.Reference.Library.VectorDedup
open VectorInto (Cursor Input)

structure Window where
  kept : Array Value
  gaps : Nat
  earlier : Value
  unread : List Value

namespace Window

def cursor (w : Window) (vacant : Nat) : Cursor := ⟨w.kept,w.gaps + vacant,w.unread⟩
def scan (w : Window) (cap : Nat) : Value := .record [.compact cap (w.cursor 1),w.earlier]
def pair (w : Window) (cap : Nat) : Value := .record [.compact cap (w.cursor 2)]
def skip (w : Window) := { w with gaps := w.gaps+1 }
def keep (w : Window) (later : Value) := { w with kept := w.kept.push w.earlier, earlier := later }
def contents (w : Window) := w.kept.toList ++ w.earlier :: w.unread
def restored (w : Window) : Cursor := ⟨w.kept.push w.earlier,w.gaps,w.unread⟩

theorem finish (w : Window) : w.restored.finish = w.contents.toArray := by
  simp [restored,contents,Core.Compaction.finish,Core.Compaction.contents,List.append_assoc]

end Window

abbrev Request := Input Window

def begin_ (r : VectorInto.Start) : Adapter.Call :=
  let args := #[some (.buffer r.cap r.value),none]
  let out := match r.value.toList with
    | [] => args
    | x::xs => #[none,some ((Window.mk #[] 0 x xs).scan r.cap)]
  ⟨args,r.mem,r.policy,0,!r.value.toList.isEmpty,out,r.mem⟩

def next (r : Request) : Adapter.Call :=
  let w := r.value
  let args := #[some (w.scan r.cap),none,none,none]
  let out := match w.unread with
    | [] => args
    | later::xs => #[none,some (({w with unread := xs} : Window).pair r.cap),some later,some w.earlier]
  ⟨args,r.mem,r.policy,0,!w.unread.isEmpty,out,r.mem⟩

def same (r : Request) : Adapter.Call :=
  let w := r.value
  ⟨#[some (w.pair r.cap),some w.earlier,none],r.mem,r.policy,0,true,
    #[none,none,some (w.skip.scan r.cap)],r.mem⟩

def distinct (r : Input (Window × Value)) : Adapter.Call :=
  let (w,later) := r.value
  ⟨#[some (w.pair r.cap),some later,some w.earlier,none],r.mem,r.policy,0,true,
    #[none,none,none,some ((w.keep later).scan r.cap)],r.mem⟩

def finish (r : Request) : Adapter.Call :=
  let w := r.value
  ⟨#[some (w.scan r.cap),none],r.mem,r.policy,w.unread.length,true,
    #[none,some (.buffer r.cap w.contents.toArray)],r.mem⟩

end Vive.Core.Reference.Library.VectorDedup
