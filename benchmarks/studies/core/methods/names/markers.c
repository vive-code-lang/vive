#include <lean/lean.h>
#include <valgrind/callgrind.h>

LEAN_EXPORT lean_obj_res vive_aliases_start(b_lean_obj_arg program, b_lean_obj_arg instances, lean_obj_arg world) {
    CALLGRIND_ZERO_STATS;
    CALLGRIND_START_INSTRUMENTATION;
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res vive_aliases_end(b_lean_obj_arg names, lean_obj_arg world) {
    CALLGRIND_STOP_INSTRUMENTATION;
    return lean_io_result_mk_ok(lean_box(0));
}
