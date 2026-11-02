#define vive_projected_workload refusal_fixture
#include "unit.c"
#include <assert.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t run_query(const void *, uint64_t);
static void expected_abort(int signal_number) { (void)signal_number; _Exit(42); }

int main(int argc, char **argv) {
    (void)argv;
    vv_owner owner = {0};
    vv_slice rows = {&owner, 1};
    uint64_t needle = 4;
    uint64_t answer = 0;
    if (argc > 1) {
        signal(SIGABRT, expected_abort);
        (void)run_query(&rows, needle);
        return 1;
    }
    assert(!QUERY(&rows, &needle, &answer));
    assert(owner.data == NULL && owner.len == 0);
    uint64_t words[2] = {8, 99};
    assert(vv_owner_from(&owner, words, 2));
    assert(QUERY(&rows, &needle, &answer) && answer == 1);
    assert(owner.len == 2 && owner.data[0] == 8 && owner.data[1] == 99);
    vv_owner_drop(&owner);
    puts("refused missing payload, retried and retained both words");
}
