from runpy import run_path


def write_source(root, directory):
    builders = run_path(str(root / "benchmarks/cases/stdlib/slices/std_slice_common/source.py"))
    return builders["resident"](root, directory, "core/bench/slice-chunks/traversal/workload.vive", "traversal_owner")
