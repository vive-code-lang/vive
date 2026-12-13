"""Give the frozen first attempt an explicit signature without changing its instructions."""


def write_source(root, work):
    original = root / "core/bench/optimizer/holdout/compact.vive"
    _, _, body = original.read_text().split("\n", 2)
    output = work / "compact.vive"
    output.write_text("pub proc compact(data:owner, digest? n? read? kept? previous? word?:word) "
                      "ok data digest err data digest\n" + body)
    return output
