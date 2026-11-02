from runpy import run_path


def write_source(root, directory):
    builders = run_path(str(root / "benchmarks/cases/stdlib/slices/std_slice_common/source.py"))
    return builders["assignment"](root, directory, "clone", "words")


def write_fixtures(root, directory, destination):
    builders = run_path(str(root / "benchmarks/cases/stdlib/slices/std_slice_common/source.py"))
    builders["assignment_controls"](root, destination, "clone", "words", replacing=False)
