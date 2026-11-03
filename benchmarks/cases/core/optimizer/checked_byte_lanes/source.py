def write_source(root, work):
    original = root / "benchmarks/studies/core/checked_lanes/fixtures/byte/multiview.vive"
    source = work / "combine.vive"
    source.write_text(original.read_text().replace("import storage\n", ""))
    return source
