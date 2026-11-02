#include <lean/lean.h>
#include <valgrind/callgrind.h>

/* Query construction has already finished when the first window opens. */
lean_obj_res vive_profile_start(lean_obj_arg world) {
    (void)world;
    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_ZERO_STATS;
    return lean_io_result_mk_ok(lean_box(0));
}

/* The next window resets counters after the unmeasured result has printed. */
lean_obj_res vive_profile_stop(lean_obj_arg world) {
    (void)world;
    CALLGRIND_DUMP_STATS_AT("solve");
    return lean_io_result_mk_ok(lean_box(0));
}
