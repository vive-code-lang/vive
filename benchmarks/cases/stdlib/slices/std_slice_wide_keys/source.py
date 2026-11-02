from runpy import run_path


def write_source(root, directory):
    builders = run_path(str(root / "benchmarks/cases/stdlib/slices/std_slice_common/source.py"))
    path = builders["unmeter"](root, directory, "core/bench/slice-bound-sort/cached_wide.vive")
    text = path.read_text()
    text = text.replace("  buffer.init vec n ?", """  eq n 18446744073709551615 -> clock build
clock:
  call slice_elapsed cut result ?
  return ok
build:
  buffer.init vec n ?""")
    text = text.replace("  split.call sort_right vec cut policy", """  call slice_begin cut -> sort sort
sort:
  split.call sort_right vec cut policy""")
    text = text.replace("close:\n  drop policy", """close:
  call slice_end cut -> finished finished
finished:
  drop policy""")
    path.write_text("import repo/benchmarks/cases/stdlib/slices/std_slice_common/clock.vive\n" + text)
    return path
