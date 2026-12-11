-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Releases.Methods
import Vive.Core.Native.Resources.Sites.Profiles
import Vive.Core.Optimize.DeadEdge

/-! Check the destructor at every reachable managed drop of every
selected worker. The source site, helper and typed C statement
belong to the same emitted unit. -/
namespace Vive.Compiler.Rendered.Releases

open Core
open Core.Native (Lowering)
open Native.Resources.Sites (Site At Located Required selection)
open C.Resources (Registry)
open C.Service (Profile)
open C (TranslationUnit)
open Optimizer.Workers (Frame)

structure Captured (r : Registry) (l : Lowering) (u : TranslationUnit) (f : Frame) (s : Site) (p : Profile) where
  at_ : At f.proc s
  method : Method r l s.ty
  packet : Located (l.emitter f) s r.types p u.definitions

def Worker (r : Registry) (l : Lowering) (u : TranslationUnit) (f : Frame) :=
  ∀ s, At f.proc s → Required (l.emitter f).graph f.proc s.pc → ∀ p, Nonempty (Captured r l u f s p)

def Covers (l : Lowering) (u : TranslationUnit) (r : Registry := C.Resources.read u.declarations) :=
  ∀ f ∈ l.workerFrames, Worker r l u f

private def method (get : Reader r l) (q : CheckedProc) (s : Site) : Certification.Result (PLift (Nonempty (Method r l s.ty))) :=
  match get s.ty with
  | .ok x => .ok ⟨⟨x⟩⟩
  | .error reason => .error ⟨q.decl.name,some s.pc,reason⟩

private def excludes (e : Native.Emitter) : Native.Resources.Sites.Exclude e.graph e.proc :=
  let plan := Thunk.mk fun _ => Optimizer.DeadEdge.prepare e.graph e.proc
  fun pc => if h : plan.get.excludes pc then
    some ⟨fun ⟨_,_,_,_,shape,path⟩ => plan.get.absent h shape path⟩
  else none

private def capture (u : TranslationUnit) (get : Reader r l) (f : Frame) : Certification.Result (PLift (Worker r l u f)) :=
  match chosen : selection f.proc with
  | .error why => .error ⟨f.proc.decl.name,none,why⟩
  | .ok sites => do
    let helpers ← Certification.all (method get f.proc) sites
    let e := l.emitter f
    let found ← Native.Resources.Sites.capture e r.types sites u.definitions (excludes e)
    return ⟨fun s reached required p => by
      have used := (Native.Resources.Sites.selected chosen).mpr reached
      obtain ⟨helper⟩ := helpers.down s used
      obtain ⟨pkt⟩ := found.down s used required p
      exact ⟨⟨reached,helper,pkt⟩⟩⟩

private def table (r : Registry) (l : Lowering) : Reader r l :=
  let infer := resolve r l
  (Resources.selection l).foldl (fun prior t =>
    let entry := Thunk.mk fun _ => infer t
    fun ty => if h : t = ty then h ▸ entry.get else prior ty) infer

def validateWith (r : Registry) (l : Lowering) (u : TranslationUnit) : Certification.Result (PLift (Covers l u r)) :=
  Certification.all (capture u (table r l)) l.workerFrames

def validate (l : Lowering) (u : TranslationUnit) : Certification.Result (PLift (Covers l u)) :=
  validateWith (C.Resources.read u.declarations) l u

def inventory (l : Lowering) : List (String × List Site) :=
  l.workerFrames.filterMap fun f => do
    let sites ← (selection f.proc).toOption
    guard (!sites.isEmpty)
    return (f.proc.decl.name,sites)

end Vive.Compiler.Rendered.Releases
