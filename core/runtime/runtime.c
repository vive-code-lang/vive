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

bool vive_branch = true;
bool vive_cancel, vive_ack = true, vive_delivered = true, vive_channel_io_ok = true;
struct vive_allocation_policy vive_allocation_policy;

static bool decimal(const char *text, uint64_t *out) {
    if (*text < '0' || *text > '9') return false;
    char *end;
    errno = 0;
    uintmax_t value = strtoumax(text, &end, 10);
    if (*end || errno || value > UINT64_MAX) return false;
    *out = value;
    return true;
}

bool vive_config(int argc, char **argv) {
    vive_branch = true;
    vive_cancel = false;
    vive_ack = true;
    vive_delivered = true;
    vive_channel_io_ok = true;
    vive_allocation_policy.fail_all = false;
    vive_allocation_policy.deny_identity = false;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--allocation-fails")) vive_allocation_policy.fail_all = true;
        else if (!strcmp(argv[i], "--branch-false")) vive_branch = false;
        else if (!strcmp(argv[i], "--cancel")) vive_cancel = true;
        else if (!strcmp(argv[i], "--lost-ack")) vive_ack = false;
        else if (!strcmp(argv[i], "--undelivered")) vive_delivered = false;
        else if (!strcmp(argv[i], "--channel-io-error")) vive_channel_io_ok = false;
        else if (!strcmp(argv[i], "--deny") && !vive_allocation_policy.deny_identity && argc - i >= 3) {
            if (!decimal(argv[i + 1], &vive_allocation_policy.bank) || !decimal(argv[i + 2], &vive_allocation_policy.epoch))
                return false;
            vive_allocation_policy.deny_identity = true;
            i += 2;
        } else return false;
    }
    return true;
}

void vive_init(struct vive_row *rows, size_t count) {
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

void vive_record_receipt(uint64_t bank, uint64_t epoch) {
    struct receipt *entry = malloc(sizeof *entry);
    if (!entry) _Exit(70);
    *entry = (struct receipt){bank, epoch, NULL};
    pthread_mutex_lock(&receipt_lock);
    *next_receipt = entry;
    next_receipt = &entry->next;
    pthread_mutex_unlock(&receipt_lock);
}

void vive_collect_receipts(struct vive_row *rows, size_t count) {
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

bool vive_heap_enabled(void) { return !vive_allocation_policy.fail_all; }

bool vive_allocation_allowed(const struct vive_row *row, uint64_t count) {
    return vv_admits_allocation(row->bank, row->next)
        && count <= SIZE_MAX / sizeof(uint64_t);
}

void vive_issue(struct vive_row *row) {
#if VIVE_OBSERVE
    row->v.owner.epoch = row->next;
#endif
    row->next++;
}

void vive_retire(struct vive_row *row) {
#if VIVE_OBSERVE
    push(&row->receipts, row->v.owner.epoch);
#endif
#if !VIVE_OBSERVE
    (void)row;
#endif
}

uint64_t vive_reserve_private(size_t count) {
    static _Atomic uint64_t next = UINT64_C(1) << 63;
    return atomic_fetch_add_explicit(&next, count, memory_order_relaxed);
}

void vive_init_private_at(struct vive_row *rows, size_t count, uint64_t first) {
    for (size_t i = 0; i < count; ++i)
        rows[i].bank = first + i;
}

void vive_init_private(struct vive_row *rows, size_t count) {
    vive_init_private_at(rows, count, vive_reserve_private(count));
}

uint64_t vive_pair_first(struct vive_bank_pair *pair) {
    static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
    pthread_mutex_lock(&lock);
    if (pair->pending) {
        pair->first = vive_reserve_private(pair->pending);
        pair->pending = 0;
    }
    uint64_t first = pair->first;
    pthread_mutex_unlock(&lock);
    return first;
}

bool vive_allocate(struct vive_row *row, uint64_t count) {
    if (!vive_allocation_allowed(row, count) || row->next == UINT64_MAX) return false;
    uint64_t *cells = count ? vv_allocation_result(calloc((size_t)count, sizeof *cells)) : NULL;
    if (count && !cells) return false;
    row->v.owner.cells = cells;
    row->v.owner.length = count;
    vive_issue(row);
    return true;
}

bool vive_grow(struct vive_row *row, uint64_t count) {
    if (!vive_allocation_allowed(row, count)) return false;
    uint64_t old = row->v.owner.length;
    if (count <= old) return true;
    uint64_t *cells = vv_allocation_result(realloc(row->v.owner.cells, count * sizeof *cells));
    if (!cells) return false;
    memset(cells + old, 0, (count - old) * sizeof *cells);
    row->v.owner.cells = cells;
    row->v.owner.length = count;
    return true;
}

void vive_release(struct vive_row *row) {
    free(row->v.owner.cells);
    vive_retire(row);
    row->v.word = 0;
}

void vive_save(struct vive_row *row, uint64_t value) {
    push(&row->saved, value);
}

bool vive_restore(struct vive_row *row, uint64_t *out) {
    struct vive_node *node = row->saved;
    if (!node) return false;
    *out = node->value;
    row->saved = node->tail;
    free(node);
    return true;
}

void vive_forget_saved(struct vive_row *row) {
    discard(&row->saved);
}

void vive_dispose(struct vive_row *rows, size_t count) {
    for (size_t i = 0; i < count; i++) {
        vive_forget_saved(&rows[i]);
#if VIVE_OBSERVE
        discard(&rows[i].receipts);
#endif
    }
}

struct worker {
    vive_procedure run;
    struct vive_row *rows;
    uint64_t *words;
    bool result;
};

static void *work(void *arg) {
    struct worker *worker = arg;
    worker->result = worker->run(worker->rows, worker->words);
    return NULL;
}

void vive_parallel(void *(*run)(void *), void *left, void *right, bool may_wait) {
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

static bool fork_workers(vive_procedure left, vive_procedure right,
                         struct vive_row *all, uint64_t *words, size_t cut, bool may_wait) {
    struct worker caller = {left, all, words, false};
    struct worker sibling = {right, all + cut, words + cut, false};
    vive_parallel(work, &caller, &sibling, may_wait);
    return caller.result && sibling.result;
}

bool vive_fork(vive_procedure left, vive_procedure right,
               struct vive_row *all, uint64_t *words, size_t cut) {
    return fork_workers(left, right, all, words, cut, false);
}

bool vive_blocking_fork(vive_procedure left, vive_procedure right,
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

void vive_report_rows(bool success, struct vive_row *rows, size_t count, const unsigned char *word_slots) {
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
    vive_dispose(rows, count);
}

void vive_report(bool success, struct vive_row *rows, size_t count, const unsigned char *word_slots) {
    vive_report_rows(success, rows, count, word_slots);
    puts("}");
}
#endif
