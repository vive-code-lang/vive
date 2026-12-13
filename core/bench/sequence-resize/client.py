"""Instantiate the same checked resize client for an ownership replay or successful-cost run."""
from pathlib import Path

here = Path(__file__).resolve().parent

def fixture(directory, kind, payload="owner", *, interrupt=True, repeated_words=False):
    if kind == "vector":
        fields = {
            "IMPORTS": ("import std.owned_vector (Vector, vector_len, vector_push)\n"
                        "import std.vector_resize (VectorResize, vector_resize_with, vector_resize_put, vector_resize_finish)\n"
                        "import std.sequence_resize (vector_resize_words)"),
            "C": "Vector<@T@>", "G": "VectorResize<@T@>",
            "INIT": "buffer.init seq cap else refused", "FILL_POSITION": "jump build",
            "INSERT": "call vector_push<@T@> seq item -> placed discard",
            "TAKE": "buffer.take seq item else discard",
        }
    else:
        fields = {
            "IMPORTS": ("import std.owned_deque (Deque, deque_init, deque_len, deque_push_front, deque_push_back, deque_pop_back, deque_resize_words)\n"
                        "import std.sequence_resize (DequeResize, deque_resize_with, deque_resize_put, deque_resize_finish)"),
            "C": "Deque<@T@>", "G": "DequeResize<@T@>",
            "INIT": "call deque_init<@T@> seq cap else refused",
            "FILL_POSITION": "lt i pivot -> prepend build\nprepend:\n  sub id pivot i\n  sub id id 1",
            "INSERT": "lt i pivot -> front back\nfront:\n  call deque_push_front<@T@> seq item -> placed discard\nback:\n  call deque_push_back<@T@> seq item -> placed discard",
            "TAKE": "call deque_pop_back<@T@> seq item else discard",
        }
    def make(slot, tag, refusal):
        if payload == "word":
            return f"set {slot} {tag}"
        return f"xor tail {tag} 90\n  owner.from {slot} {tag} tail else {refusal}"
    fields.update(
        P=kind,
        FILL_ITEM=make("item", "id", "refused"), SEED=make("seed", "tag", "no_seed"),
        READ_SEED="ref.word tag original" if payload == "word" else "ref.load tag original 0 else bad_original",
        READ_FAILURE="" if payload == "word" else "bad_original:\n  drop original",
        NO_SEED="" if payload == "word" else "no_seed:\n  set phase 4\n  return ok",
        TAKE_TAG="set tag item" if payload == "word" else "owner.load tag item 0 else corrupt",
        TAKE_FAILURE="" if payload == "word" else "corrupt:\n  drop item",
        DRAIN_LOCALS="",
    )
    clone = make("copy", "tag", "interrupted")
    generate = "add tag calls 50000\n  " + make("item", "tag", "interrupted")
    if interrupt:
        clone = "add calls calls 1\n  eq calls stop -> interrupted clone\nclone:\n  add tag tag calls\n  " + clone
        generate = "eq calls stop -> interrupted make\nmake:\n  " + generate
    elif payload == "owner":
        fields["READ_SEED"] += "\n  ref.load tail original 1 else bad_original"
        clone = "owner.from copy tag tail else interrupted"
        fields["DRAIN_LOCALS"] = " tail:word"
        fields["TAKE_TAG"] += "\n  owner.load tail item 1 else corrupt\n  xor tail tail tag\n  eq tail 90 else corrupt"
    fields["SEED_LOCALS"] = ""
    fields["SEED_CALL"] = "call seeded seq target stop phase calls -> done refused"
    if repeated_words:
        fields["SEED_LOCALS"] = "locals value:word"
        fields["SEED_CALL"] = (f"set value 60000\n  call {kind}_resize_words seq target value -> filled no_space\n"
                               "filled:\n  set phase 1\n  jump done\nno_space:\n  set phase 3\n  jump done")
    fields.update(CLONE=clone, GENERATE=generate, T=payload)
    template = (here / "workload.vive.in").read_text()
    for name, value in fields.items():
        template = template.replace(f"@{name}@", value)
    source = directory / "trace.vive"
    source.write_text(template)
    return source
