from runpy import run_path


def write_source(root, directory):
    builders = run_path(str(root / "benchmarks/cases/stdlib/slices/std_slice_common/source.py"))
    return builders["mutation"](root, directory, "core/bench/slice-disjoint/measure.vive", "measure_pair")


def write_fixtures(root, directory, destination):
    builders = run_path(str(root / "benchmarks/cases/stdlib/slices/std_slice_common/source.py"))
    builders["mutable_rust"](root, destination, "core/bench/slice-disjoint/measure.rs", ['n', 'a', 'b', 'c', 'd', 'nested'], indices=True)
