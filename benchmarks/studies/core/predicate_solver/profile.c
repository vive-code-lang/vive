#include <lean/lean.h>
#include <valgrind/callgrind.h>
lean_obj_res vive_profile_start(lean_obj_arg w) {
    (void)w; CALLGRIND_ZERO_STATS; CALLGRIND_START_INSTRUMENTATION;
    return lean_io_result_mk_ok(lean_box(0));
}
lean_obj_res vive_profile_stop(lean_obj_arg w) {
    (void)w; CALLGRIND_DUMP_STATS_AT("solve"); CALLGRIND_STOP_INSTRUMENTATION;
    return lean_io_result_mk_ok(lean_box(0));
}

