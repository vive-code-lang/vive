from benchmarks.source_builder import physical_workers


def write_source(root, work):
    original = root / "benchmarks/studies/core/checked_lanes/fixtures/byte/multiview.vive"
    return physical_workers(original, work / "combine.vive")
