"""Count the two-worker recode sources at two Git revisions, with the native host separate."""
import argparse
import json
import tiktoken
from pathlib import Path
import subprocess
import sys

PORT = Path(__file__).resolve().parents[3]
ROOT = PORT.parents[1]
sys.path.insert(0, str(PORT))
from results.recode.authoring.count import diff, tokens, total_delta

BASE = "a096baad8cf1b459545ac04a481d6772cadd0fe6"
CHECKED = ("recode/parallel.vive", "transcode/media.vive", "encode/codec.vive", "recode/stages.vive")
NATIVE = ("recode/parallel.c", "recode/parallel.h", "recode/pipe_reader.c", "recode/host.c",
          "encode/host.c", "media_io.c", "transcode/host.c")
WIRING = ("build.py",)


def revision(ref):
    return subprocess.check_output(["git", "rev-parse", "--verify", "--end-of-options", ref+"^{commit}"],
                                   cwd=ROOT, text=True).strip()


def contents(ref, paths):
    if ref == "worktree":
        return {name: (PORT/name).read_text() if (PORT/name).is_file() else "" for name in paths}
    names = ["ports/ffmpeg/"+name for name in paths]
    tree = subprocess.check_output(["git", "ls-tree", "-r", "--name-only", ref, "--", *names],
                                   cwd=ROOT, text=True).splitlines()
    return {name: subprocess.check_output(["git", "show", ref+":"+path], cwd=ROOT, text=True)
            if path in tree else "" for name, path in zip(paths, names, strict=True)}


def report(base, after):
    paths = CHECKED + NATIVE + WIRING
    old, new = contents(base, paths), contents(after, paths)
    groups = {}
    for name, group in (("checked", CHECKED), ("native_host", NATIVE), ("build_wiring", WIRING)):
        files = {path: diff(old[path], new[path]) for path in group}
        groups[name] = {"files": files, **total_delta(files)}
    split = new[CHECKED[0]].find("# A refused offer leaves")
    if split < 0:
        raise ValueError("the selected after revision does not contain the parallel worker sections")
    authority = new[CHECKED[0]][:split]
    workers = new[CHECKED[0]][split:]
    # Separate each import + its appended gate from the old module body. These
    # chunks reproduce the original 3,423/3,418 source attribution, while net
    # whole-file changes above preserve contextual tokenizer boundaries.
    import_line = "import ../recode/parallel.vive\n"
    gates = []
    for path in CHECKED[1:3]:
        without_import = new[path].replace(import_line, "", 1)
        if not without_import.startswith(old[path]):
            raise ValueError("shared module includes changes beyond the measured additions: "+path)
        gates.append(import_line + without_import[len(old[path]):])
    return {"before_git": base, "after_git": after if after != "worktree" else None,
            "snapshot": "working tree" if after == "worktree" else "committed Git tree",
            "tiktoken": tiktoken.__version__, "groups": groups,
            "checked_incremental_authored": tokens(new[CHECKED[0]], *gates),
            "checked_parts": {"worker endpoint types and host grant wrappers": tokens(authority),
                              "decoder and encoder scheduling and cleanup": tokens(workers),
                              "new origin gates and imports in two shared modules": tokens(*gates)},
            "complete_checked_application_modules_once": tokens(*(new[p] for p in CHECKED)),
            "host_trust_grants_per_worker": list(CHECKED[:3]),
            "scope": "Comments, declarations, private wrappers, native diagnostic branches and license "
                     "headers count. Prior bindings/stages appear once in the complete checked module "
                     "total. Build/export grants are build wiring. Generated nativeC output, compiler "
                     "and FFmpeg sources, the standard storage library, tests and reports are excluded."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", default=BASE)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--after", help="committed opt-in application revision")
    group.add_argument("--worktree", action="store_true", help="explicit local preview without an after revision")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    result = report(revision(args.before), "worktree" if args.worktree else revision(args.after))
    text = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.write_text(text)
    else:
        print(text, end="")
