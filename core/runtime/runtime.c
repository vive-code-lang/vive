#include "runtime.h"
#include "allocation.h"
#include <stdatomic.h>
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct vive_node {
    uint64_t value;
    struct vive_node *tail;
};

bool vv_rt_branch = true;
bool vv_rt_cancel, vv_rt_ack = true, vv_rt_delivered = true, vv_rt_channel_io_ok = true;
struct vv_rt_allocation_policy vv_rt_allocation_policy;

static bool decimal(const char *text, uint64_t *out) {
    if (*text < '0' || *text > '9') return false;
    char *end;
    errno = 0;
    uintmax_t value = strtoumax(text, &end, 10);
    if (*end || errno || value > UINT64_MAX) return false;
    *out = value;
    return true;
}

bool vv_rt_config(int argc, char **argv) {
    vv_rt_branch = true;
    vv_rt_cancel = false;
    vv_rt_ack = true;
    vv_rt_delivered = true;
    vv_rt_channel_io_ok = true;
    vv_rt_allocation_policy.fail_all = false;
    vv_rt_allocation_policy.deny_identity = false;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--allocation-fails")) vv_rt_allocation_policy.fail_all = true;
        else if (!strcmp(argv[i], "--branch-false")) vv_rt_branch = false;
        else if (!strcmp(argv[i], "--cancel")) vv_rt_cancel = true;
        else if (!strcmp(argv[i], "--lost-ack")) vv_rt_ack = false;
        else if (!strcmp(argv[i], "--undelivered")) vv_rt_delivered = false;
        else if (!strcmp(argv[i], "--channel-io-error")) vv_rt_channel_io_ok = false;
        else if (!strcmp(argv[i], "--deny") && !vv_rt_allocation_policy.deny_identity && argc - i >= 3) {
            if (!decimal(argv[i + 1], &vv_rt_allocation_policy.bank) || !decimal(argv[i + 2], &vv_rt_allocation_policy.epoch))
                return false;
            vv_rt_allocation_policy.deny_identity = true;
            i += 2;
        } else return false;
    }
    return true;
}

void vv_rt_init(struct vive_row *rows, size_t count) {
    for (size_t i = 0; i < count; i++) rows[i] = (struct vive_row){.bank = i};
}

static void push(struct vive_node **head, uint64_t value) {
    struct vive_node *node = malloc(sizeof *node);
    if (!node) _Exit(70);
    *node = (struct vive_node){value, *head};
    *head = node;
}

#if VIVE_OBSERVE
/* The closed service owns the journal until all its workers have joined. */
struct receipt {
    uint64_t bank, epoch;
    struct receipt *next;
};
static pthread_mutex_t receipt_lock = PTHREAD_MUTEX_INITIALIZER;
static struct receipt *receipts;
static struct receipt **next_receipt = &receipts;

void vv_rt_record_receipt(uint64_t bank, uint64_t epoch) {
    struct receipt *entry = malloc(sizeof *entry);
    if (!entry) _Exit(70);
    *entry = (struct receipt){bank, epoch, NULL};
    pthread_mutex_lock(&receipt_lock);
    *next_receipt = entry;
    next_receipt = &entry->next;
    pthread_mutex_unlock(&receipt_lock);
}

void vv_rt_collect_receipts(struct vive_row *rows, size_t count) {
    while (receipts) {
        struct receipt *entry = receipts;
        receipts = entry->next;
        for (size_t i = 0; i < count; ++i) {
            if (rows[i].bank == entry->bank) {
                push(&rows[i].receipts, entry->epoch);
                break;
            }
        }
        free(entry);
    }
    next_receipt = &receipts;
}
#endif

static void discard(struct vive_node **head) {
    while (*head) {
        struct vive_node *node = *head;
        *head = node->tail;
        free(node);
    }
}

bool vv_rt_heap_enabled(void) { return !vv_rt_allocation_policy.fail_all; }

bool vv_rt_allocation_allowed(const struct vive_row *row, uint64_t count) {
    return vv_rt_admits_allocation(row->bank, row->next)
        && count <= SIZE_MAX / sizeof(uint64_t);
}

void vv_rt_issue(struct vive_row *row) {
#if VIVE_OBSERVE
    row->v.owner.epoch = row->next;
#endif
    row->next++;
}

void vv_rt_retire(struct vive_row *row) {
#if VIVE_OBSERVE
    push(&row->receipts, row->v.owner.epoch);
#endif
#if !VIVE_OBSERVE
    (void)row;
#endif
}

uint64_t vv_rt_reserve_private(size_t count) {
    static _Atomic uint64_t next = UINT64_C(1) << 63;
    return atomic_fetch_add_explicit(&next, count, memory_order_relaxed);
}

void vv_rt_init_private_at(struct vive_row *rows, size_t count, uint64_t first) {
    for (size_t i = 0; i < count; ++i)
        rows[i].bank = first + i;
}

void vv_rt_init_private(struct vive_row *rows, size_t count) {
    vv_rt_init_private_at(rows, count, vv_rt_reserve_private(count));
}

uint64_t vv_rt_pair_first(struct vive_bank_pair *pair) {
    static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
    pthread_mutex_lock(&lock);
    if (pair->pending) {
        pair->first = vv_rt_reserve_private(pair->pending);
        pair->pending = 0;
    }
    uint64_t first = pair->first;
    pthread_mutex_unlock(&lock);
    return first;
}

bool vv_rt_allocate(struct vive_row *row, uint64_t count) {
    if (!vv_rt_allocation_allowed(row, count) || row->next == UINT64_MAX) return false;
    uint64_t *cells = count ? vv_allocation_result(calloc((size_t)count, sizeof *cells)) : NULL;
    if (count && !cells) return false;
    row->v.owner.cells = cells;
    row->v.owner.length = count;
    vv_rt_issue(row);
    return true;
}

bool vv_rt_grow(struct vive_row *row, uint64_t count) {
    if (!vv_rt_allocation_allowed(row, count)) return false;
    uint64_t old = row->v.owner.length;
    if (count <= old) return true;
    uint64_t *cells = vv_allocation_result(realloc(row->v.owner.cells, count * sizeof *cells));
    if (!cells) return false;
    memset(cells + old, 0, (count - old) * sizeof *cells);
    row->v.owner.cells = cells;
    row->v.owner.length = count;
    return true;
}

void vv_rt_release(struct vive_row *row) {
    free(row->v.owner.cells);
    vv_rt_retire(row);
    row->v.word = 0;
}

void vv_rt_save(struct vive_row *row, uint64_t value) {
    push(&row->saved, value);
}

bool vv_rt_restore(struct vive_row *row, uint64_t *out) {
    struct vive_node *node = row->saved;
    if (!node) return false;
    *out = node->value;
    row->saved = node->tail;
    free(node);
    return true;
}

void vv_rt_forget_saved(struct vive_row *row) {
    discard(&row->saved);
}

void vv_rt_dispose(struct vive_row *rows, size_t count) {
    for (size_t i = 0; i < count; i++) {
        vv_rt_forget_saved(&rows[i]);
#if VIVE_OBSERVE
        discard(&rows[i].receipts);
#endif
    }
}

struct worker {
    vv_rt_procedure run;
    struct vive_row *rows;
    uint64_t *words;
    bool result;
};

static void *work(void *arg) {
    struct worker *worker = arg;
    worker->result = worker->run(worker->rows, worker->words);
    return NULL;
}

void vv_rt_parallel(void *(*run)(void *), void *left, void *right, bool may_wait) {
    pthread_t thread;
    if (pthread_create(&thread, NULL, run, right)) {
        // A sibling can be the only thread able to complete a blocked library call.
        if (may_wait) _Exit(70);
        run(left);
        run(right);
        return;
    }
    run(left);
    if (pthread_join(thread, NULL)) _Exit(70);
}

static bool fork_workers(vv_rt_procedure left, vv_rt_procedure right,
                         struct vive_row *all, uint64_t *words, size_t cut, bool may_wait) {
    struct worker caller = {left, all, words, false};
    struct worker sibling = {right, all + cut, words + cut, false};
    vv_rt_parallel(work, &caller, &sibling, may_wait);
    return caller.result && sibling.result;
}

bool vv_rt_fork(vv_rt_procedure left, vv_rt_procedure right,
                struct vive_row *all, uint64_t *words, size_t cut) {
    return fork_workers(left, right, all, words, cut, false);
}

bool vv_rt_blocking_fork(vv_rt_procedure left, vv_rt_procedure right,
                         struct vive_row *all, uint64_t *words, size_t cut) {
    return fork_workers(left, right, all, words, cut, true);
}

#if VIVE_OBSERVE
static void print_stack(const struct vive_node *node) {
    putchar('[');
    while (node) {
        printf("%" PRIu64, node->value);
        node = node->tail;
        if (node) putchar(',');
    }
    putchar(']');
}

void vv_rt_report_rows(bool success, struct vive_row *rows, size_t count, const unsigned char *word_slots) {
    printf("{\"status\":\"%s\",\"rows\":[", success ? "ok" : "err");
    for (size_t i = 0; i < count; i++) {
        struct vive_row *row = &rows[i];
        if (i) putchar(',');
        printf("{\"bank\":%" PRIu64 ",\"next\":%" PRIu64 ",\"word\":", row->bank, row->next);
        if (word_slots[i]) printf("%" PRIu64, row->v.word);
        else fputs("null", stdout);
        fputs(",\"receipts\":", stdout);
        print_stack(row->receipts);
        fputs(",\"saved\":", stdout);
        print_stack(row->saved);
        putchar('}');
    }
    putchar(']');
    vv_rt_dispose(rows, count);
}

void vv_rt_report(bool success, struct vive_row *rows, size_t count, const unsigned char *word_slots) {
    vv_rt_report_rows(success, rows, count, word_slots);
    puts("}");
}
#endif
