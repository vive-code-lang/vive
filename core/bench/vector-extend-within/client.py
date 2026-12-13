from pathlib import Path
import os

here = Path(__file__).resolve().parent

generic = """  locals edit:VectorExtendWithin<@T@> view:ref<VectorExtendWithin<@T@>> source:ref<@T@> item:@T@ tag:word tail:word
  call vector_extend_from_within<@T@> vec first stop edit else refused
read:
  ref.local view edit
  call vector_extend_within_source<@T@> view source else exhausted
  @COPY_SOURCE@
  drop source
  drop view
  @MAKE_COPY@
  call vector_extend_within_put<@T@> edit item -> read bad_item
bad_item:
  drop item
  jump partial
@BAD_SOURCE@
exhausted:
  drop view
  call vector_extend_within_finish<@T@> edit vec -> done partial
partial:
  call vector_extend_within_into_partial<@T@> edit vec -> refused refused
refused:
  return err
done:
  return ok"""

direct = """  call vector_extend_copy_within vec first stop ?
  return ok"""

def fixture(directory, payload, *, direct_words=False, provider=None):
    lib = "std.vector_extend_within" if provider is None else f'"{os.path.relpath(provider, directory)}"'
    names = ("vector_extend_copy_within" if direct_words else
             "VectorExtendWithin, vector_extend_from_within, vector_extend_within_finish, "
             "vector_extend_within_into_partial, vector_extend_within_put, vector_extend_within_source")
    fields = dict(EXTENSION=direct if direct_words else generic, LIB=lib, NAMES=names, T=payload)
    if payload == "word":
        fields.update(COPY_SOURCE="ref.word tag source", MAKE_COPY="set item tag", BAD_SOURCE="",
                      FILL_ITEM="set item i", TAKE_TAG="set tag item")
    else:
        fields.update(COPY_SOURCE="ref.load tag source 0 else bad_source\n  ref.load tail source 1 else bad_source",
                      MAKE_COPY="owner.from item tag tail else partial",
                      BAD_SOURCE="bad_source:\n  drop source\n  drop view\n  jump partial",
                      FILL_ITEM="mul tail i 257\n  add tail tail 19\n  owner.from item i tail else discard",
                      TAKE_TAG="owner.load tag item 0 else bad_item\n  owner.load tail item 1 else bad_item\n"
                               "  mul at tag 257\n  add at at 19\n  eq at tail else bad_item")
    source = (here/"workload.vive.in").read_text()
    for name, value in fields.items():
        source = source.replace(f"@{name}@", value)
    path = directory/"trace.vive"
    path.write_text(source)
    return path
