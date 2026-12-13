"""Render the fill and removal workers with the selected table history."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"


def prepare(tmp, kind, owned=False, body=None):
    is_map = kind == "map"
    value = "owner" if owned else "word"
    table = f"collection.Map<word,{value}>" if is_map else f"collection.Set<{value}>"
    take = "remove" if is_map else "take"
    if owned:
        offer = ["tail := i ^ 90", "let item:owner", "owner.from item i tail ?", "using on fail item"]
        args = "move key, move item" if is_map else "move item"
        remove = ["using old := collection.remove(edit table, &i)?"] if is_map else [
            "tail := i ^ 90", "let query:owner", "owner.from query i tail ?", "using query",
            "using old := collection.take(edit table, &query)?"]
    else:
        offer = []
        args = "move key, i ^ 90" if is_map else "move key"
        remove = [f"if try invoke collection.{take} table i old", "  drop old"]
    if is_map or not owned:
        offer.append("key := i")
    offer.append(f"added := collection.insert_if_absent(edit table, {args})?")
    if body is None:
        body = (HERE / ("owners.vive.in" if owned else "words.vive.in")).read_text()
    source = (HERE / "table.vive.in").read_text() + body
    for k,v in dict(MODULE=kind, KIND=kind+"_"+value, TABLE=table,
                    OFFER="\n    ".join(offer), TAKE="\n    ".join(remove)).items():
        source = source.replace(f"@{k}@", v)
    path = tmp / (kind + ("_owners" if owned else "") + ".vive")
    path.write_text(source)
    return path
