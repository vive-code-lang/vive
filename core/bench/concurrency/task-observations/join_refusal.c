/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define main ordinary_histories
#include "host.c"
#undef main
#include <errno.h>

static unsigned attempts, successes, refuse_at;
int __real_pthread_join(pthread_t, void **);

int __wrap_pthread_join(pthread_t thread, void **result) {
    if (++attempts == refuse_at) return EAGAIN;
    int status = __real_pthread_join(thread, result);
    successes += status == 0;
    return status;
}

int main(int argc, char **argv) {
    REQUIRE(argc == 2);
    refuse_at = (unsigned)strtoul(argv[1], NULL, 10);
    REQUIRE(refuse_at == 1 || refuse_at == 2);
    uint64_t handle, key;
    bool ok = task_scope_open(&handle);
    REQUIRE(ok);
    for (unsigned i = 0; i < 2; ++i) {
        ok = task_scope_spawn(handle, 17, &key);
        REQUIRE(ok && key == i);
    }
    retire_log = stdout;
    struct group *g = &groups[handle - 1];
    ok = task_scope_close(handle);
    REQUIRE(!ok);
    if (refuse_at == 2) {
        REQUIRE(g->joined == 1);
        ok = task_scope_close(handle);
        REQUIRE(!ok);
    }
    REQUIRE(g->open && g->closing && g->joined == refuse_at - 1 && retired_count == 0);
    REQUIRE(g->children[0].joined == (refuse_at == 2) && !g->children[1].joined);
    ok = task_scope_close(handle);
    REQUIRE(ok && !g->open && g->joined == 2 && retired_count == 2);
    REQUIRE(successes == 2 && attempts == 3);
    printf(" %u %u %u\n", refuse_at, attempts, successes);
}
