"""Exercise inferred interfaces at open, recursive, and specialized calls."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
BIN = CORE / ".lake/build/bin"


def declarations(source, *, within=False):
    args = ["--within"] if within else []
    rows = json.loads(subprocess.check_output([BIN / "declarations", *args, source]))
    return {r["name"]: r for r in rows["procedures"]}


def reexports(folder):
    (folder / "leaf.vive").write_text("""pub record Tag n:word
pub record Box<T> item:T
pub record Spare x:word
pub fn wrap(n:word):Box<Tag> => Box(Tag(n))
pub interface Transform<Item>
  fn apply(edit self:Self, item:Item) -> value:Item
pub fn other(n:word):word => n
""")
    (folder / "api.vive").write_text('pub import "leaf.vive" (Box as Parcel, wrap, Transform, other)\n')
    root = folder / "client.vive"
    root.write_text('pub import "api.vive" (Parcel as Envelope, wrap as next, Transform as Change)\n')
    public = json.loads(subprocess.check_output([BIN / "declarations", root]))
    rows = {p["name"]: p for p in public["procedures"]}
    assert rows.keys() == {"next", "Change_apply"}
    assert rows["Change_apply"]["interface"]["name"] == "Change"
    result = rows["next"]["formals"][1]["ty"]
    assert result["name"] == "Envelope"
    shapes = {r["name"]: r for r in public["nominals"]}
    tag = result["arguments"][0]["name"]
    assert shapes.keys() == {"Envelope", tag}
    assert shapes[tag]["fields"][0]["name"] == "n"
    assert "api.other" in declarations(root, within=True)


def check():
    source = HERE / "library.vive"
    library = declarations(source, within=True)
    assert library["odd"]["keyParams"] == ["A"] and library["even"]["keyParams"] == ["Y"]
    assert library["even"]["requirements"][0]["operation"] == "call 'odd'"
    assert library["compare_jobs"]["orderParams"] == ["K"]
    binding, = library["via"]["requirements"]
    assert binding["kind"] == "binding" and binding["method"] == "score"
    assert [t["name"] for t in binding["types"]] == ["P", "T"]
    public = declarations(source)
    assert "location" in binding and "location" not in public["via"]["requirements"][0]

    duties = public["windows"]["requirements"]
    assert {(u["procedure"], u["types"][0]["name"], u["position"]) for u in duties
            if u["kind"] == "sharedBank"} == {("deliver", "T", 1), ("deliver", "T", 2)}

    # Worker names in requirements must resolve to the same visible declaration.
    def calls(row):
        return {(u["kind"], u["procedure"]) for u in row["requirements"] if "procedure" in u}

    for within, hidden in [(False, ("selectedCall", "pair")), (True, ("workerSafe", "hidden"))]:
        pair = declarations(HERE / "workers.vive", within=within)["pair"]
        assert calls(pair) == {("workerSafe", "inspect"), hidden}

    local = declarations(HERE / "shadow.vive", within=True)
    assert calls(local["local_pair"]) == {("workerSafe", "inspect")}
    assert calls(local["pair"]) == {("workerSafe", "workers.inspect"), ("selectedCall", "pair")}
    assert calls(declarations(HERE / "shadow.vive")["pair"]) == {("selectedCall", "pair")}

    # Only the stored parameter needs a C representation. Label is phantom.
    layout = declarations(HERE.parent / "objects/packets.vive", within=True)
    pattern, = layout["plain_rows"]["requirements"]
    assert (pattern["kind"], pattern["type"]["name"]) == ("cObject", "T")

    selected = declarations(CORE / "bench/static-methods/duties.vive", within=True)
    assert selected["finish"]["requirements"][0]["kind"] == "dispose"
    assert selected["finish"]["defaultOverrides"][0][0]["name"] == "Ticket"
    assert {(u["kind"], u["procedure"]) for u in selected["visit_and_finish"]["requirements"]} == {
        ("selectedCall", "visit"), ("selectedCall", "finish")}
    assert not selected["ticket_id"].get("requirements")

    receiver = HERE / "receiver.vive"
    external = declarations(receiver)
    for name in ("direct", "forwarded", "repeated"):
        duty, = external[name]["requirements"]
        assert (duty["kind"], duty["method"]) == ("binding", "observe")
        assert [t["name"] for t in duty["types"]] == (["T", "T"] if name == "repeated" else ["P", "T"])
    for name in ("direct_choice", "forwarded_choice"):
        duty, = external[name]["requirements"]
        assert (duty["kind"], duty["procedure"]) == ("selectedCall", name)
    choice, = declarations(receiver, within=True)["forwarded_choice"]["requirements"]
    assert choice["procedure"] == "route" and choice["types"][0]["name"] == "Special"
    answer = json.loads(subprocess.check_output([BIN / "nativeC", "reference", receiver, "main"]))
    assert answer == {"status": "ok", "result": 141}

    # Placement overrides are private and nonfaulting for every key.
    # Neither resizing nor a resident loan should require a protocol.
    mapping = declarations(CORE / "std/owned_hash_map.vive")
    assert not mapping["map_reserve"].get("requirements")
    key, = mapping["map_get"]["requirements"]
    assert key["kind"] == "key" and key["type"]["name"] == "K"

    child = declarations(CORE / "std/slice_stable_by.vive")["slice_sort_by_cached_key"]
    assert child["orderParams"] == ["K"]

    with TemporaryDirectory() as temp:
        reexports(Path(temp))
        bad = Path(temp) / "bad.vive"
        bad.write_text(source.read_text().replace("call even unused v n h", "call even v unused n h"))
        failure = subprocess.run([BIN / "vive", "check", bad], text=True, capture_output=True)
        assert failure.returncode == 1 and "call 'even': 'Ticket' does not satisfy the key bound" in failure.stderr

        # A mutable child lowers to an adapter. Name the operation the caller can edit.
        bad.write_text("""fn visit<T,K>(edit child:mutslice<T>)
  return
pub fn caller<T>(edit child:mutslice<T>)
  visit(edit child)?
""")
        failure = subprocess.run([BIN / "vive", "check", bad], text=True, capture_output=True)
        assert failure.returncode == 1 and "'visit'" in failure.stderr and "'K'" in failure.stderr

        # A fixed signature bound also applies to the concrete fallback body when
        # a different tuple has an override and the call went through an open wrapper.
        bad.write_text("""pub resource Ticket id:word
proc keep<T:key> in item:ref<T> ok = err =
  return ok
end
proc keep_word in item:ref<word> ok = err =
  return ok
end
bind keep<word> keep_word
proc through<U> in item:ref<U> ok = err =
  call keep item ?
  return ok
end
pub proc entry in item:ref<Ticket> ok = err =
  call through item ?
  return ok
end
""")
        failure = subprocess.run([BIN / "vive", "check", bad], text=True, capture_output=True)
        assert failure.returncode == 1 and "'Ticket' does not satisfy the key bound" in failure.stderr

    print("Recursive parameter substitution, projected fields, policy bindings and selected bodies passed.")


if __name__ == "__main__":
    check()
