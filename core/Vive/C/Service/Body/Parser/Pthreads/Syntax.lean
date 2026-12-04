-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Fork

/-!
# Concrete pthread statements in a native scope

The create stores its handle in the automatic variable and passes
the address of the frame to the trampoline. The join consumes that
handle. The trampoline disables cancellation before entering the
worker, stores its result in the frame and returns to pthreads.
-/
namespace Vive.C.Service.Body.Parser.Pthreads

open Scalar (Tokens)

def declaration (t : Trampoline) := "{ " ++ t.frame ++ " frame = {"

def create (name : String) (mode : LaunchMode) :=
  let call := createCode name
  match mode with
  | .direct => ""
  | .fallback => "pthread_t thread; bool started = !" ++ call ++ ";"
  | .required => "pthread_t thread; if (" ++ call ++ ") _Exit(70);"
  | .conditional dst => "pthread_t thread; if (" ++ call ++ ") goto " ++ dst ++ ";"

def join (mode : LaunchMode) :=
  match mode with
  | .direct => ""
  | .fallback => "if (started) { " ++ waitCode
  | _ => waitCode

def entry (t : Trampoline) :=
  let restore := if t.channel then "vive_channel_local = frame->channel;" else ""
  let publish := if t.channel then "frame->channel = vive_channel_local;" else ""
  entryCode t.name t.frame ++ restore ++ "frame->ok = " ++ childCode t ++ publish ++ "return NULL;}"

def afterLabel (name : String) : Tokens → Option Tokens
  | [] => none
  | .name id :: .symbol ":" :: rest => if id == name then some rest else afterLabel name rest
  | _::more => afterLabel name more

def atEntry (name : String) : Tokens → Option Tokens
  | [] => none
  | ts@(.name "static" :: .name "void" :: .symbol "*" :: .name fn :: rest) =>
    if fn == name then some ts else atEntry name rest
  | _::more => atEntry name more

structure Snippet where
  label_ : Tokens
  parts : ForkParts
  function_ : Tokens

def Snippet.matches_ (s : Snippet) (site : Fork) :=
  let t := s.parts.trampoline
  s.parts.site = site ∧ t.worker = site.right.call.symbol ∧ t.start = site.right.start ∧
    t.channel = site.channel ∧ t.fields.length = site.right.call.args.length ∧
    (consume (declaration t) s.label_).isSome ∧
    (consume (create t.name site.mode) s.parts.declaring).isSome ∧
    (consume (join site.mode) s.parts.waiting).isSome ∧
    (consume (entry t) s.function_).isSome
instance : Decidable (Snippet.matches_ s f) := by unfold Snippet.matches_; infer_instance

end Vive.C.Service.Body.Parser.Pthreads
