import os
from pathlib import Path

HERE = Path(__file__).resolve().parent


def trace(directory, kind, *, cost=False):
    values = {"T": kind, "MAP": os.path.relpath(HERE.parents[1] / "std/owned_hash_map.vive", directory)}
    if kind == "word":
        values.update(NEW_KEY="set key tag", NEW_VALUE="set value head", READ_KEY_REF="ref.word read view",
                      TAKEN_KEY="set read key", TAKEN_VALUE="set read value", DRAIN_KEY="set read key", VISIT_VALUE="set read value", DRAIN_VALUE="set read value", EDIT_VALUE="set value head",
                      NEW_REPLACEMENT="set fresh head")
    else:
        def create(name, head, refusal):
            return f"xor tail {head} 90\n  owner.from {name} {head} tail else {refusal}"
        values.update(NEW_KEY=create("key", "tag", "refused"), NEW_VALUE=create("value", "head", "held_key"),
                      READ_KEY_REF="ref.load read view 0 else bad_borrow", TAKEN_KEY="owner.load read key 0 else abort_taken",
                      TAKEN_VALUE="owner.load read value 0 else abort_taken",
                      DRAIN_KEY="owner.load read key 0 else bad_pair",
                      VISIT_VALUE="owner.load read value 0 else abort_visit", DRAIN_VALUE="owner.load read value 0 else bad_pair",
                      EDIT_VALUE="xor tail head 90\n  owner.store value 0 head else abort_visit\n  owner.store value 1 tail else abort_visit",
                      NEW_REPLACEMENT=create("fresh", "head", "restore"))
    source = (HERE / "workload.vive.in").read_text()
    if cost:
        source += "\n" + (HERE / "cost.vive.in").read_text()
    for name, value in values.items():
        source = source.replace("@" + name + "@", value)
    assert "@" not in source
    target = directory / "trace.vive"
    target.write_text(source)
    return target
