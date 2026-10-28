/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "provider.c"
#include <string.h>

bool vive_pair(uint64_t, uint64_t, uint64_t *);
bool vive_absence(uint64_t, uint64_t, uint64_t *);
bool vive_rejected_spawn(uint64_t, uint64_t *);
bool vive_reuse(uint64_t, uint64_t, uint64_t *);
bool vive_joined_unobserved(uint64_t, uint64_t *);

bool lr_deliver(uint64_t group, uint64_t key) {
    struct group *g = &groups[group];
    REQUIRE(g->live && key < g->count);
    struct job *j = &g->jobs[key];
    pthread_mutex_lock(&lock);
    REQUIRE(!j->released);
    release_locked(j);
    while (!j->done) pthread_cond_wait(&changed, &lock);
    pthread_mutex_unlock(&lock);
    return true;
}

static void run(unsigned mode, uint64_t a, uint64_t b) {
    static const struct {
        unsigned jobs, files, empty, growth, polls;
    } expected[] = {
        {2, 2, 0, 0, 1}, /* observed and recovered files */
        {2, 2, 0, 1, 1}, /* second vector push refused */
        {2, 0, 2, 0, 1}, /* observed and recovered absence */
        {0, 0, 0, 0, 0}, /* group acquisition refused */
        {1, 1, 0, 0, 0}, /* second spawn refused */
        {3, 3, 0, 0, 0}, /* retired group reused with live peer */
        {2, 2, 0, 1, 1}, /* initial vector allocation refused */
        {1, 1, 0, 0, 1}, /* joined child still owns its unclaimed file */
    };
    REQUIRE(!groups[0].live && !groups[1].live && !held);
    started = made = absent = joined = transferred = closed = closes_refused = 0;
    pending = finish_refused = growth_refused = picks_pending = empty_taken = 0;
    joined_file_refused = retained_reads = 0;
    deny_open = mode == 3;
    deny_initial = mode == 6;
    deny_growth = mode == 1;
    char *history = NULL;
    size_t n = 0;
    events = open_memstream(&history, &n);
    REQUIRE(events);
    uint64_t result = 151, answer;
    bool ok;
    switch (mode) {
    case 2: ok = vive_absence(a, b, &result); answer = 2; break;
    case 4: ok = vive_rejected_spawn(a, &result); answer = a; break;
    case 5: ok = vive_reuse(a, b, &result); answer = ((a ^ 1) * 33 + a) * 33 + b; break;
    case 7: ok = vive_joined_unobserved(a, &result); answer = a; break;
    default: ok = vive_pair(a, b, &result); answer = mode == 3 || mode == 6 ? 151 : a * 33 + b;
    }
    REQUIRE(ok == (mode != 3 && mode != 6) && result == answer);
    REQUIRE(!groups[0].live && !groups[1].live && !held);
    REQUIRE(started == expected[mode].jobs && joined == started);
    REQUIRE(made == expected[mode].files && transferred == made && closed == transferred);
    REQUIRE(absent == expected[mode].empty && empty_taken == absent && closes_refused == closed);
    REQUIRE(retained_reads == closed && joined_file_refused == (mode == 7));
    REQUIRE(growth_refused == expected[mode].growth && pending == expected[mode].polls);
    REQUIRE(mode == 3 || finish_refused > 0);
    int log_status = fclose(events);
    REQUIRE(log_status == 0);
    printf("%u %" PRIu64 " %" PRIu64 " %d %" PRIu64 " %u %u %u %u %u %u %u %u %u %u %u%s\n",
           mode, a, b, ok, result, started, joined, made, absent, transferred, closed, pending,
           finish_refused, growth_refused, picks_pending, empty_taken, history);
    free(history);
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "fd-zero") == 0) {
        if (fcntl(0, F_GETFD) != -1) {
            int status = close(0);
            REQUIRE(status == 0);
        }
        run(0, 0, UINT64_MAX);
        int remaining = fcntl(0, F_GETFD);
        REQUIRE(remaining == -1 && errno == EBADF);
        return 0;
    }
    const uint64_t word[] = {0, 1, UINT64_C(1) << 63, UINT64_MAX};
    for (unsigned mode = 0; mode < 8; ++mode) {
        if (mode == 0 || mode == 1 || mode == 5) {
            for (unsigned i = 0; i < 4; ++i)
                for (unsigned j = 0; j < 4; ++j) run(mode, word[i], word[j]);
        } else run(mode, 11, 19);
    }
    return 0;
}
