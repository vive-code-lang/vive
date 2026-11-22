-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Server

def main : List String → IO UInt32
  | [] | ["--stdio"] => Vive.Editor.serve
  | ["--core-library",path] => Vive.Editor.serve (some path)
  | _ => do IO.eprintln "usage: viveLsp [--stdio | --core-library FILE]"; return 2
