from runpy import run_path


def write_source(root, work):
    source = run_path(str(root / "benchmarks/cases/stdlib/vectors/std_vector_common/sources.py"))
    return source["whole_call"](root, work, 'vector-flatten', 'meter')
