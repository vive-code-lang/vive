"""Select the compiler or package driver in a checkout and in an installed wheel."""
from os.path import basename, isdir, normpath

USAGE = """Usage: vive COMMAND ...

  guide [TOPIC] [--json]             Read offline guidance and runnable examples
  show ENTRY --project DIR           Explain a checked declaration and its callers
  show [NAME] --declared --file FILE Read unchecked declarations during repair
  migrate DIR --help                 Compare an upgrade on both draft compilers
  check FILE|PROJECT                 Check a file through Core or check a package
  signature FILE|PROJECT [--entry NAME]
  run FILE [NAME [VALUE ...]]        Run main or a Core procedure in Reference
  run FILE|PROJECT --entry NAME --inputs VALUE...
                                     Call a named entry with arguments in order
  run PROJECT [--bin NAME] [-- ARGS...]
  build FILE -o PATH [--entry NAME] [--inputs VALUE...] [--debug | --debug-info]
  build PROJECT | test PROJECT | lock PROJECT | deps PROJECT
  package --help                     All package commands and options

  surface check FILE [--core-library FILE]
                                     Report the source profile and Core admission
  api FILE [--entry NAME]            Show the public source contract
  core-api FILE [--within] [--select NAME]...
  context FILE --entry NAME [--expand NAME] [--dependencies] [--format structured|source|auto]
  edit inspect | edit apply          Read or replace one checked function body
  holes FILE [--core-library FILE | --project DIR [--feature NAME]...] [--fill NAME EXPRESSION]...
                                     Inspect typed holes or check proposed fills
  lsp [--core-library FILE | --project DIR [--feature NAME]...]
                                     Start the language server over stdio
  emit-core FILE | emit-core-export FILE
  emit-core-exports FILE --entry NAME [--entry NAME]... --output-dir DIR
  build-lib FILE -o DIR [--entry NAME | --entries NAME...]
  inspect FILE NAME (PC | line:N) [--shorten] [--try LINE]...
  loops FILE NAME [--proc INSTANCE] [--json]
  ssa FILE NAME                      Show the procedure in SSA form
  opt probe FILE NAME -- VALUE...    Compare the native result with Reference
  opt inspect | compare | repro | replay | refresh | edit | reduce
  coverage FILE --typing | coverage FILE NAME --waits
  export FILE NAME SYMBOL | export-many FILE OUT_DIR (NAME SYMBOL)...
  request | serve                    Read one JSON request or one per line
  --version"""

_PROJECT = {"check", "run", "build", "signature", "inspect", "loops"}
_SURFACE = {"api", "signature", "build", "emit-core", "emit-core-export", "request", "serve"}
_CORE = {"check-exe", "inspect", "loops", "ssa", "opt", "coverage"}
_NATIVE = {"export", "export-many", "export-local", "export-vtable", "bind-rust", "reference",
           "tables", "--observe"}
HOST_COMMANDS = {"build-lib", "context", "core-api", "edit", "emit-core-exports"}


def dispatch(args: list[str]) -> tuple[str, list[str]]:
    """Route by the command and target. Only the compiler reads source syntax."""
    explicit = None
    if args and args[0] in ("core", "surface"):
        explicit, args = args[0], args[1:]
    if not args or args[0] in ("-h", "--help"):
        return "help", []
    command = args[0]
    if explicit is None and command in ("guide", "show", "migrate"):
        return command, args[1:]
    if command != "package" and command not in HOST_COMMANDS and args[1:] in (["--help"], ["-h"]):
        return "help", []
    if explicit is None:
        if command == "lsp":
            return "lsp", args[1:]
        if command == "holes":
            return "lsp", ["--holes", *args[1:]]
        if command == "package":
            return "package", args[1:]
        if command in ("test", "lock", "deps"):
            return "package", args
    if command in _PROJECT and explicit is None:
        path = args[1] if len(args) > 1 and not args[1].startswith("-") else "."
        stem, _, suffix = basename(normpath(path)).rpartition(".")
        if isdir(path or ".") or (stem and suffix in ("toml", "vpkg")):
            return "package", args

    if command in ("check", "run"):
        typed = {"--core-library", "--entry", "--inputs"} if command == "run" else {"--core-library"}
        return explicit or ("surface" if typed.intersection(args[2:]) else "core"), args
    if command in _SURFACE or command in HOST_COMMANDS:
        route = "surface"
    elif command in _CORE:
        route = "core"
    elif command in _NATIVE or command.endswith(".vive"):
        route = "native"
    else:
        raise SystemExit(f"Unknown Vive command '{command}'. Run vive --help.")
    if explicit and explicit != route:
        raise SystemExit(f"'{command}' is not a {explicit} command. Use vive {command}.")
    return ("host" if command in HOST_COMMANDS else route), args
