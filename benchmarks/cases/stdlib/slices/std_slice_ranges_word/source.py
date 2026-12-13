"""Time the transfer inside the retained word-range workload and C++ control."""
from runpy import run_path


def write_source(root, directory):
    client = run_path(str(root / "core/bench/slice-range-transforms/client.py"))
    path = client["make"](directory, "word")
    text = path.read_text()
    text = text.replace("  eq mode 0 -> separate sibling_test",
                        "  call slice_begin 0 -> ranges_ready ranges_ready\nranges_ready:\n  eq mode 0 -> separate sibling_test")
    text = text.replace("fold:\n  call drain",
                        "fold:\n  call slice_end 0 -> ranges_done ranges_done\nranges_done:\n  call drain")
    path.write_text('import "repo/benchmarks/cases/stdlib/slices/std_slice_common/clock.vive" '
                    '(slice_begin, slice_end, slice_elapsed)\n' + text + """
pub proc timed_case(n:word, m:word, a:word, b:word, c:word, d:word, mode:word, same:word, result?:word) ok = result err =
  eq n 18446744073709551615 -> clock run
clock:
  call slice_elapsed m result ?
  return ok
run:
  call ranges n m a b c d mode same result ?
  return ok
end
""")
    return path


def write_fixtures(root, directory, destination):
    path = destination / "baseline.cpp"
    text = path.read_text()
    text = text.replace("    auto left = bank(n, 0, same);",
                        "    if (n == UINT64_MAX) return slice_clock_elapsed(m, result);\n"
                        "    auto left = bank(n, 0, same);")
    text = text.replace("    bool ok;\n    if (mode == 0)",
                        "    bool ok;\n    slice_clock_begin(0);\n    if (mode == 0)")
    text = text.replace("    *result = drain(right,", "    slice_clock_end(0);\n    *result = drain(right,")
    path.write_text("""#include <cstdint>
extern "C" bool slice_clock_begin(std::uint64_t), slice_clock_end(std::uint64_t);
extern "C" bool slice_clock_elapsed(std::uint64_t, std::uint64_t *);
""" + text)
