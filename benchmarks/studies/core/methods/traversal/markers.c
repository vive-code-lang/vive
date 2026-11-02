#include <lean/lean.h>
#include <valgrind/callgrind.h>

LEAN_EXPORT lean_obj_res vive_instance_walk_start(b_lean_obj_arg roots, b_lean_obj_arg edges, lean_obj_arg world) {
    CALLGRIND_ZERO_STATS;
    CALLGRIND_START_INSTRUMENTATION;
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res vive_instance_walk_stop(b_lean_obj_arg outcome, lean_obj_arg world) {
    CALLGRIND_STOP_INSTRUMENTATION;
    return lean_io_result_mk_ok(lean_box(0));
}
