#include "runtime.h"

struct task {
    vv_rt_procedure run;
    struct vive_row *rows;
    uint64_t *words;
    bool result;
};

static void *run_task(void *ptr) {
    struct task *t = ptr;
    t->result = t->run(t->rows, t->words);
    return NULL;
}

uint8_t fork_status(vv_rt_procedure left, vv_rt_procedure right,
                    struct vive_row *rows, uint64_t *words, size_t cut) {
    struct task a = {left, rows, words, false};
    struct task b = {right, rows + cut, words + cut, false};
    vv_rt_parallel(run_task, &a, &b, false);
#if defined(COLLAPSE)
    return a.result && b.result;
#elif defined(EAGER)
    return a.result & b.result;
#else
    return (uint8_t)((a.result << 1) | b.result);
#endif
}
