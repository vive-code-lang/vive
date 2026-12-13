"""Prepare map and set versions of the same public checked client."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE/".lake/build/bin"


def write(tmp, kind, template, tokens):
    source = (HERE / f"{template}.vive.in").read_text()
    for key, value in tokens.items():
        source = source.replace(f"@{key}@", value)
    path = tmp / (kind + ("_owners" if template == "owners" else "") + ".vive")
    path.write_text(source)
    return path


def prepare(tmp, kind):
    is_map = kind == "map"
    put = ("xor value i 90\n  call collection.insert_if_absent table key value added else refused"
           if is_map else "call collection.insert_if_absent table key added else refused")
    return write(tmp, kind, "words", dict(
        MODULE=kind, TABLE="collection.Map<word,word>" if is_map else "collection.Set<word>",
        PUT=put, RETURNED="drop key\n  drop value" if is_map else "drop key",
        TAKE="collection.remove" if is_map else "collection.take"))


def prepare_owners(tmp, kind):
    is_map = kind == "map"
    put = ("set key i\n  call collection.insert_if_absent table key item added else retained"
           if is_map else "call collection.insert_if_absent table item added else retained")
    take = ("set key i\n  call collection.remove table key old else missing" if is_map else
            "xor tail i 90\n  owner.from query i tail else refused\n  call collection.take table query old else missing")
    return write(tmp, kind, "owners", dict(
        MODULE=kind, TABLE="collection.Map<word,owner>" if is_map else "collection.Set<owner>",
        PUT=put, TAKE=take, RETURNED="drop key" if is_map else "",
        DROP_QUERY="drop key" if is_map else "drop query"))
