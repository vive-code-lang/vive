"""Place the same two observer calls around the original query loop in each language."""
from pathlib import Path


def instrument(tree: Path, program: Path, driver: Path):
    workload = tree / program
    core = workload / "set_relations.vive"
    prelude, entry = core.read_text().split("proc set_relations_run ", 1)
    declarations = (
        "private foreign trusted nounwind proc observe_begin c ordered_query_begin in mode:word ok = err =\n"
        "private foreign trusted nounwind proc observe_end c ordered_query_end in mode:word ok = err =\n\n"
    )
    entry = entry.replace("  eq active 0 -> done queries",
                          "  call observe_begin mode -> observed observed\nobserved:\n  eq active 0 -> done queries")
    entry = entry.replace("done:\n  set result h",
                          "done:\n  call observe_end mode -> folded folded\nfolded:\n  set result h")
    core.write_text(prelude + declarations + "proc set_relations_run " + entry)

    rust = workload / "controls.rs"
    declarations = 'extern "C" { fn ordered_query_begin(mode: u64) -> bool; fn ordered_query_end(mode: u64) -> bool; }\n'
    body = rust.read_text().replace("    if mode & 1 != 0 {", "    unsafe { ordered_query_begin(mode); }\n    if mode & 1 != 0 {")
    rust.write_text(declarations + body.replace("    *out = h;", "    unsafe { ordered_query_end(mode); }\n    *out = h;"))

    cpp = workload / "controls.cpp"
    declarations = 'extern "C" bool ordered_query_begin(Word);\nextern "C" bool ordered_query_end(Word);\n'
    body = cpp.read_text().replace('extern "C" bool run_set_relations', declarations + 'extern "C" bool run_set_relations')
    body = body.replace("    if (mode & 1) {", "    ordered_query_begin(mode);\n    if (mode & 1) {")
    cpp.write_text(body.replace("    *out = h;", "    ordered_query_end(mode);\n    *out = h;"))

    clock = tree / driver
    body = clock.read_text().replace("int main(", "extern uint64_t ordered_query_elapsed(void);\n\nint main(")
    body = body.replace("    uint64_t start = now();\n", "")
    clock.write_text(body.replace("uint64_t elapsed = now() - start;", "uint64_t elapsed = ordered_query_elapsed();"))
