from runpy import run_path


def write_source(root, directory):
    builders = run_path(str(root / "benchmarks/cases/stdlib/slices/std_slice_common/source.py"))
    return builders["mutation"](root, directory, "core/bench/slice-split/mutable/measure.vive", "split_words")


def write_fixtures(root, directory, destination):
    builders = run_path(str(root / "benchmarks/cases/stdlib/slices/std_slice_common/source.py"))
    builders["mutable_rust"](root, destination, "core/bench/slice-split/mutable/measure.rs", ['n', 'mask', 'kind', 'alternate', 'limit'], indices=False)
